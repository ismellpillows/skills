"""Recover delivered messages from Codex read_thread pages without promoting a summary to user speech."""
import json
import re
from pathlib import Path


PRIORITY = """Start with the owner's opening request and actual user messages, in order. Their later corrections update their earlier instructions. Assistant replies tell you what the owner was asked or told. Project records tell you what was written or observed. Neither is user approval. For a short reply such as OK, read the actual preceding exchange to establish what it answers. Open original turns by id when a recap, ticket or memory conflicts. Never attribute a summary, quoted question, tool default, or option the owner did not select to the owner."""

CLOSEOUTS = """Read the original owner turns first, including the opening message from each relevant chat. Use the earlier assistant turns to identify questions that were actually put to the owner. Open the original messages for disputed context. A ticket question, a draft, and an assistant's assertion that the owner agreed cannot establish that the user was asked or that they answered.
For each nominated topic, distinguish an ordinary new detail from an earlier assistant-raised issue whose loop now needs closing. For a new or internal-only routine detail use 'internal' and leave it to the agent. Use 'owner-direction' when the owner stated a requirement or choice without a corresponding earlier assistant question. Cite the user's actual words in owner, leave raised empty, and keep any more specific implementation inference separate. Use 'active' for a genuine ongoing choice that belongs in the current round. Use 'unknown' if the available history does not establish who raised it. Do not pretend you searched sources that were unavailable.
If an earlier assistant unnecessarily asked the owner to choose, do not silently remove the topic. Locate a literal, distinctive passage from the actual assistant message. In particular, an actual user-facing question about a detail now classified as agent-handled needs a visible disposition. If the owner already answered or explicitly delegated that very choice, use 'settled', quote their own applicable words, and describe the visible closure. If they explicitly parked it, use 'deferred' with their words. Otherwise use 'confirm' with an obvious, concrete proposed disposition. Own the earlier misframing briefly, group compatible corrections, and let the owner accept or adjust quickly. That is a closure of an old question, not a fresh debate. A broad statement of intent may support the recommendation without authorizing a new consequential detail. A bare OK to a different proposal cannot close it. Focus on issues in the active round. Earlier chats establish intent without reopening an unrelated old agenda.
Write the resolution as one concise outcome clause. Use the reason field for the private explanation and evidence. When the owner delegated ordinary judgment, that delegation is the resolution. Avoid prescribing a script, phrase, timer, or universal rule of implementation when different details produce the same user outcome. In covers, list only subsidiary nominated topics that the same brief closure can answer. An independent live authorization or explicitly requested substantive comparison remains separate. Group compatible earlier questions into a quick confirmation with their subjects named.
Previously pending closeouts keep their original id and question. Use 'waiting' for one already presented when the owner did not answer it on an unrelated turn. Avoid repeated polling. Change its disposition only on real owner evidence. Supply every nominated id once. For internal, active, waiting or unknown, use empty unused quotations. Never read later feedback or work performed after this cutoff."""

TRACE_SPEAKER = """Trace speaker identity only. For each topic the first reading supplied an instruction from the owner or an unverified quotation where it needed an actual assistant question. Search the supplied original assistant turns and inspect the exchange before the owner's words. If the assistant actually put this specific matter to the owner, return that message id and its exact question or choice. A recap, quoted user wording, illustrative question addressed to someone else, or a project note does not establish an assistant ask. If the owner introduced it directly or there is no verified earlier assistant ask, return an empty source and quotation. Preserve the ids. Do not infer any new approval."""


def repair_source_roles(rows, messages, previous, lookup):
    sources={m["id"]:m for m in messages}
    prior={c["id"]:c for c in previous}
    normalized=[dict(row) for row in rows]
    missing=[]
    directions=[]
    def matches(anchor,role):
        m=sources.get(anchor["source"])
        return bool(m and m["role"]==role and anchor["quote"].strip() and anchor["quote"] in m["text"])
    for row in normalized:
        if row["state"]=="owner-direction":
            directions.extend({"item":row["id"],"owner":a} for a in row["owner"] if matches(a,"user"))
        if row["state"] not in ("confirm","settled","deferred"):continue
        if row["id"] in prior:
            row["raised"]=prior[row["id"]]["raised"]
            continue
        anchor=row["raised"]
        if matches(anchor,"assistant"):continue
        original_user = anchor if matches(anchor,"user") else None
        if original_user:
            directions.append({"item":row["id"],"owner":original_user})
        quote=anchor["quote"].strip()
        exact=[m for m in messages if m["role"]=="assistant" and quote in m["text"]] if len(quote.split())>=3 and not original_user else []
        if len(exact)==1:
            row["raised"]={"source":exact[0]["id"],"quote":quote}
        else:
            missing.append(row)
    if missing:
        found=lookup(missing)
        by_id={v["id"]:v["assistantQuestion"] for v in found.get("topics",[])}
        for row in missing:
            candidate=by_id.get(row["id"],{"source":"","quote":""})
            if matches(candidate,"assistant"):
                row["raised"]=candidate
            else:
                # The human's original direction is retained separately. A lack of
                # evidence for an assistant ask must never become a made-up closeout.
                row["state"]="unknown"
    return normalized,directions


def author_views(messages, origins):
    indexed = {r["id"]:r for r in origins}
    owners, assistants = [], []
    last_assistant = {}
    for pos,m in enumerate(messages):
        if m["role"] not in ("user","assistant"):
            continue
        origin = indexed.get(m["id"],{})
        thread = origin.get("thread","current")
        if m["role"] == "user":
            owners.append({"id":m["id"],"thread":thread,"position":pos,"text":m["text"],
                           "immediatelyAfter":origin.get("replyTo") or last_assistant.get(thread,"")})
        else:
            lines=[s.strip() for s in m["text"].splitlines() if "?" in s or "？" in s]
            assistants.append({"id":m["id"],"thread":thread,"position":pos,"opening":m["text"][:180],
                               "questionPreviews":[s[:230] for s in lines[:8]],"characters":len(m["text"])})
            last_assistant[thread]=m["id"]
    return {"ownerMessages":owners,"assistantContextIndex":assistants,
            "currentOwnerMessage":owners[-1]["id"] if owners else ""}


def linked_procedures(messages, records, origins):
    """Locate actual procedure text named in the latest applicable owner turn."""
    if not records:return []
    available={}
    for key in records:
        parts=key.replace("\\","/").strip("/").split("/")
        if len(parts)>=2 and parts[-1].lower()=="skill.md":
            available.setdefault(parts[-2].casefold(),[]).append(key)
    thread_by_id={o["id"]:o["thread"] for o in origins}
    owner_turns=[m for m in messages if m["role"]=="user"]
    latest_thread=thread_by_id.get(owner_turns[-1]["id"]) if owner_turns else None
    pattern=r"https?://[^\s<>\[\]()]+?/([^/\s<>\[\]()]+)/SKILL\.md\b"
    for m in reversed(owner_turns):
        if latest_thread and thread_by_id.get(m["id"])!=latest_thread:continue
        found=[]
        for link in re.finditer(pattern,m["text"],re.I):
            for key in available.get(link.group(1).casefold(),[]):
                if any(v["source"]==key for v in found):continue
                body=records[key]
                ref={"source":key,"userMessage":m["id"],"userLink":link.group(0),"characters":len(body)}
                if len(body)<=3500:ref["procedure"]=body
                found.append(ref)
        if found:return found
    return []


def validated_closeouts(rows, candidates, previous, messages):
    sources = {m["id"]:m for m in messages}
    prior = {c["id"]:c for c in previous}
    expected = {n["id"] for n in candidates} | set(prior)
    if {r["id"] for r in rows} != expected or len(rows) != len(expected):
        raise ValueError("The history reading must account for each nominated topic exactly once.")
    def literal(a,role):
        m=sources.get(a["source"])
        return m and m["role"]==role and a["quote"].strip() and a["quote"] in m["text"]
    result=[]
    for row in rows:
        state=row["state"]
        if state not in ("confirm","settled","deferred"):
            continue
        original=prior.get(row["id"])
        raised=original["raised"] if original else row["raised"]
        if not literal(raised,"assistant") or not row["resolution"].strip():
            raise ValueError("Recover the actual earlier assistant question and its concrete disposition for "+row["id"])
        owners=[a for a in row["owner"] if literal(a,"user")]
        if state!="confirm" and (not owners or len(owners)!=len(row["owner"])):
            state="confirm"
        result.append({"id":row["id"],"raised":raised,"state":state,"owner":owners,"resolution":row["resolution"],
                       "covers":[k for k in dict.fromkeys(row.get("covers",[])) if k in expected and k!=row["id"]]})
    return result


def owner_decision_rows(context, review, closeouts):
    """Index verified dispositions by the original owner's words for the next handoff."""
    users = {m["id"]:m for m in context["messages"] if m["role"]=="user"}
    origins = {v["id"]:v for v in context.get("historyOrigins",[])}
    rows=[]
    entries=[(f["id"],f["status"],f["authority"]) for f in review["findings"] if f["status"] in ("closed","deferred")]
    entries.extend((c["id"],c["state"],c["owner"]) for c in closeouts if c["state"] in ("settled","deferred"))
    for item,status,anchors in entries:
        evidence=[]
        for anchor in anchors:
            msg=users.get(anchor["source"])
            if msg and anchor["quote"] in msg["text"]:
                evidence.append({**anchor,"origin":origins.get(msg["id"],{"id":msg["id"],"role":"user"})})
        if evidence:
            rows.append({"item":item,"disposition":status,"ownerEvidence":evidence})
    return rows


def consolidate_closeouts(context, closeouts):
    """Keep one thread of closure when a later reply quotes the original confirmation again."""
    previous={c["id"]:c for c in context.get("previousCloseouts",[])}
    prompts={p["id"]:p["invitation"] for p in context.get("closeoutPrompts",[])}
    positions={m["id"]:i for i,m in enumerate(context["messages"])}
    def overlap(left,right):
        if left["source"]!=right["source"]:return False
        a,b=left["quote"].strip(),right["quote"].strip()
        return bool(a and b and (a==b or a in b or b in a))
    def substantive_overlap(left,right):
        common=min((left["quote"],right["quote"]),key=len).strip()
        return len(common.split())>=3 and overlap(left,right)
    def latest(c):
        return max((positions.get(a["source"],-1) for a in c["owner"]),default=-1)
    result=[]
    for candidate in sorted(closeouts,key=lambda c:c["id"] not in previous):
        same=None
        for i,known in enumerate(result):
            prior_invitation=prompts.get(known["id"])
            from_that_reply=prior_invitation and prior_invitation["source"]==candidate["raised"]["source"]
            repeats_answer=any(substantive_overlap(a,b) for a in known["owner"] for b in candidate["owner"])
            same_disposition = (repeats_answer or (not known["owner"] and not candidate["owner"] and
                                known["resolution"].strip()==candidate["resolution"].strip()))
            if (known["id"]==candidate["id"] or (overlap(known["raised"],candidate["raised"]) and same_disposition) or
                    (from_that_reply and (overlap(prior_invitation,candidate["raised"]) or repeats_answer))):
                same=i
                break
        if same is None:
            result.append(candidate)
        else:
            kept=result[same]
            if latest(candidate)>latest(kept):
                result[same]=dict(candidate,id=kept["id"],raised=kept["raised"])
    return result


def _message_text(item):
    parts = item.get("content", [])
    return "\n".join(p["text"] for p in parts if isinstance(p, dict) and isinstance(p.get("text"), str))


def chat_references(text):
    if not text.lstrip().startswith("## Referenced chats with Codex:"):
        return []
    header=text.split("## My request:",1)[0]
    for line in header.splitlines():
        if line.lstrip().startswith("["):
            try:
                references=json.loads(line)
            except ValueError:
                continue
            if isinstance(references,list):
                return [{"thread":r["threadId"],"host":r.get("hostId","")} for r in references
                        if isinstance(r,dict) and isinstance(r.get("threadId"),str) and r["threadId"]]
    return []


def _visible_messages(thread, turn, item):
    raw_id = item.get("id", "")
    key = f"chat/{thread}/{raw_id}"
    if item.get("type") == "agentMessage":
        text = item.get("text", "")
        if item.get("phase") in (None, "commentary", "final_answer") and text.strip():
            yield key, "assistant", text, ""
        return
    if item.get("type") in ("mcpToolCall", "dynamicToolCall", "requestUserInput"):
        name = item.get("tool", item.get("name", ""))
        if (name in ("request_user_input", "request_user_input_async") or item["type"]=="requestUserInput") and item.get("status")!="failed":
            arguments = item.get("arguments", item.get("params", item))
            if isinstance(arguments, dict):
                for index, q in enumerate(arguments.get("questions", [])):
                    question = q.get("question", q.get("title",""))
                    if isinstance(question,str) and question.strip():
                        yield f"form/{thread}/{raw_id}/{index}", "assistant", question, ""
        return
    if item.get("type") != "userMessage":
        return
    text = _message_text(item)
    if not text.strip() or text.lstrip().startswith("<environment_context>"):
        return
    form = re.fullmatch(r"\s*<send_user_message_question_reply>(.*?)</send_user_message_question_reply>\s*",
                        text, re.DOTALL)
    if form:
        for index, row in enumerate(json.loads(form.group(1)), 1):
            question, answer = row.get("question", ""), row.get("answer", "")
            if not isinstance(answer, str) or not answer.strip():
                continue
            question_key = ""
            if isinstance(question, str) and question.strip():
                question_key = f"{key}/question-{index}"
                try:
                    form_id=json.loads(row.get("questionItemId",""))
                    if isinstance(form_id,list) and len(form_id)==3 and isinstance(form_id[1],str) and type(form_id[2]) is int:
                        question_key=f"form/{thread}/{form_id[1]}/{form_id[2]}"
                except (ValueError, TypeError):
                    pass
                yield question_key, "assistant", question, ""
            yield f"{key}/answer-{index}", "user", answer, question_key
        return
    # Codex app reference metadata is not the owner's own request.
    if text.lstrip().startswith("## Referenced chats with Codex:") and "## My request:" in text:
        text = text.split("## My request:", 1)[1].lstrip("\r\n")
    if text.strip():
        yield key, "user", text, ""


def _response(page):
    response = page["response"]
    if "content" in response and "turns" not in response and "items" not in response:
        response = json.loads(response["content"][0]["text"])
    return response


def import_pages(export):
    thread = export["threadId"]
    host = export.get("hostId", "")
    through = export.get("through", "")
    turns_by_cursor, items_by_cursor = {}, {}
    for page in export["pages"]:
        response = _response(page)
        if "turns" in response:
            meta = response["thread"]
            if meta["id"] != thread or (host and meta.get("hostId",host) != host):
                raise ValueError("Chat-history page belongs to a different chat or host.")
            cursor, table = page.get("cursor"), turns_by_cursor
        elif "items" in response:
            if response["threadId"] != thread:
                raise ValueError("Chat item page belongs to a different chat.")
            cursor, table = page["itemCursor"], items_by_cursor
        else:
            raise ValueError("Expected a read_thread turn or item page.")
        if cursor in table and table[cursor] != response:
            raise ValueError("Conflicting chat-history pages for one cursor.")
        table[cursor] = response
    if None not in turns_by_cursor:
        raise ValueError("Include the first read_thread page for the chat.")
    turns, missing, seen = [], [], set()
    cursor = None
    while cursor in turns_by_cursor:
        if cursor in seen:
            raise ValueError("Cyclic chat-history turn cursor.")
        seen.add(cursor)
        page = turns_by_cursor[cursor]
        turns.extend(page["turns"])
        cursor = page["page"].get("nextCursor")
        if not cursor:
            break
    if cursor:
        missing.append({"kind":"turns", "cursor":cursor})
    messages, origins, by_id = [], [], {}
    found = not through
    stop = False
    last_assistant = ""
    linked = {}
    for turn in reversed(turns):
        chunks = [turn["items"]]
        position = turn.get("nextItemCursor")
        seen_items = set()
        while position:
            if position in seen_items:
                raise ValueError("Cyclic chat-history item cursor.")
            seen_items.add(position)
            older = items_by_cursor.get(position)
            if older is None:
                missing.append({"kind":"items","turn":turn["id"],"cursor":position})
                break
            if older["turnId"] != turn["id"]:
                raise ValueError("Chat item cursor returned a different turn.")
            chunks.append(older["items"])
            position = older.get("nextItemCursor")
        for chunk in reversed(chunks):
            for item in chunk:
                if item.get("type")=="userMessage":
                    for ref in chat_references(_message_text(item)):
                        linked[(ref["host"],ref["thread"])]=ref
                for key, role, text, reply_to in _visible_messages(thread,turn["id"],item):
                    entry = {"id":key,"role":role,"text":text}
                    if key in by_id:
                        if by_id[key] != entry:
                            raise ValueError("Conflicting role or text for the same original message.")
                        continue
                    by_id[key] = entry
                    messages.append(entry)
                    origins.append({"id":key,"thread":thread,"turn":turn["id"],"item":item["id"],
                                    "role":role,"replyTo":(reply_to or last_assistant) if role=="user" else ""})
                    if role=="assistant":
                        last_assistant=key
                if through and item.get("id") == through:
                    found,stop = True,True
                    break
            if stop:
                break
        if stop:
            break
    if not found:
        raise ValueError("The specified history cutoff is absent. Retrieve the missing source page before using this export.")
    owners = [m["id"] for m in messages if m["role"] == "user"]
    limits={(g.get("kind"),g.get("cursor")):g for g in export.get("unavailable",[]) if
            isinstance(g.get("result"),str) and g["result"].strip()}
    for gap in missing:
        limit=limits.get((gap["kind"],gap["cursor"]))
        if limit:
            gap["lookupResult"]=limit["result"]
    coverage = {"thread":thread, "host":host, "through":through, "fromBeginning":not missing,
                "openingOwner":owners[0] if owners and not missing else "", "ownerCount":len(owners),
                "references":list(linked.values())}
    return messages,origins,coverage,missing


def merge_exports(context, paths):
    messages, origins = [], []
    coverage = []
    recovery = []
    for path in paths:
        entries, refs, scope, gaps = import_pages(json.loads(Path(path).read_bytes()))
        messages.extend(entries)
        origins.extend(refs)
        coverage.append(scope)
        recovery.extend(dict(gap,thread=scope["thread"],host=scope["host"]) for gap in gaps)
    unique = {}
    for item in [*messages,*context["messages"]]:
        key = item["id"]
        if key in unique and unique[key] != item:
            raise ValueError("A context entry conflicts with the original message of the same id.")
        unique[key] = item
    source_origins = {r["id"]:r for r in [*context.get("historyOrigins",[]),*origins]}
    source_coverage = {r["thread"]:r for r in [*context.get("historyCoverage",[]),*coverage]}
    requested = [ref for source in source_coverage.values() for ref in source.get("references",[])]
    for message in context["messages"]:
        if message["role"]=="user":
            requested.extend(chat_references(message["text"]))
    unavailable={r["thread"]:r["result"] for r in context.get("historyLookupFailures",[])
                 if r.get("thread") and isinstance(r.get("result"),str) and r["result"].strip()}
    missing_chats={}
    for ref in requested:
        if ref["thread"] not in source_coverage:
            request=dict(ref,kind="chat")
            if ref["thread"] in unavailable:
                request["lookupResult"]=unavailable[ref["thread"]]
            missing_chats[ref["thread"]]=request
    recovery.extend(missing_chats.values())
    observed={(r["thread"],r["kind"],r["locator"]):r for r in context.get("historyLookupResults",[])
              if not source_coverage.get(r["thread"],{}).get("fromBeginning")}
    for gap in recovery:
        if gap.get("lookupResult"):
            receipt={"thread":gap["thread"],"kind":gap["kind"],"locator":gap.get("cursor",gap["thread"]),
                     "result":gap["lookupResult"]}
            observed[(receipt["thread"],receipt["kind"],receipt["locator"])]=receipt
    return dict(context,messages=list(unique.values()),historyOrigins=list(source_origins.values()),
                historyCoverage=list(source_coverage.values()),historyLookupResults=list(observed.values())),recovery


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description="Inspect original message coverage without starting a model.")
    parser.add_argument("exports",nargs="+",type=Path)
    args=parser.parse_args()
    context,gaps=merge_exports({"messages":[]},args.exports)
    print(json.dumps({"sources":context["historyCoverage"],"remainingPages":gaps},ensure_ascii=False,indent=2))
