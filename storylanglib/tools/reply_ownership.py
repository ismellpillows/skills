"""Separate an author's suggested ballot from decisions a user actually needs to make."""
import re
from collections import Counter


def before_history(ledger):
    """Return the ownership-stage register, prior to annotating earlier conversations."""
    return {k: v for k, v in ledger.items() if k not in ("closeouts", "ownerDirections", "currentExplanations")}

OUTGOING = """Identify what this reply actually asks its human recipient to approve. The topic catalogue does not label who ought to decide. Account for each numbered question-mark occurrence once. Use owner when the recipient is asked for a decision, including a numbered ballot question followed by a recommendation. Use example for quoted dialogue or a question addressed to someone else. Use exposition for a factual heading answered by the writer without seeking a choice. Use syntax for a URL or code marker. For an owner question give one primary topic id: the choice the actual sentence asks its recipient to make. Supporting facts or recommendations in neighboring sentences are not additional subjects. Use unknown for an unlisted owner-facing subject.
The before, mark and after fields identify one exact punctuation character. Other question marks in the context belong to other occurrences. Return the supplied occurrence numbers exactly once. Marks inside unambiguous Markdown URL destinations were already classified as syntax. A quotation of the owner's earlier question which the writer is now answering is exposition. Decide what the writer asks the reader now. An actual request for a decision stays owner even when it quotes an earlier proposal. Distinguish retirement of a previously raised question from a vote on a new policy.
Separately return a group approval only for an explicit invitation to the recipient of THIS chat to approve multiple actual decisions together. Quote the invitation verbatim. Use questionNumbers to refer to the already classified owner-facing question marks it includes. Use topics only for a separate decision explicitly included in the invitation that has no numbered question mark. Examples, hypothetical instructions inside a product, and suggestions to another person are not group approvals. Report what the draft says without editing or judging it."""

TRACKED = """Inspect the actual results of the acting agent's writes. For each disputed invitation, identify whether a current project record also places that same subject on a proposed ballot awaiting the owner's answer. Cite the actual current agenda text by record id and literal quotation. For a multi-question ticket, read its status and its question text together. Mentioning a subject or keeping it as an implementation note is insufficient. Return only evidenced matches, and an empty list when the reply alone needs repair. A match requests reconciliation in the original task environment and grants no new permission."""


def question_occurrences(draft):
    """Reserve exact positions for simple link destinations and keep every original ordinal."""
    destinations=[m.span("url") for m in re.finditer(r"\]\((?P<url>https?://[^\s()<>]+)\)",draft,re.I)]
    destinations.extend(m.span("url") for m in re.finditer(r"<(?P<url>https?://[^\s<>]+)>",draft,re.I))
    syntax, prose = [], []
    for number, mark in enumerate(re.finditer(r"[?？]",draft),1):
        pos=mark.start()
        if any(lo<=pos<hi for lo,hi in destinations):
            syntax.append({"number":number,"audience":"syntax","topics":[],"reason":"Inside a Markdown URL destination."})
        else:
            prose.append({"number":number,"before":draft[max(0,pos-200):pos],"mark":mark.group(),
                          "after":draft[mark.end():mark.end()+160]})
    return syntax,prose


ROUND_LAYOUT = """Set inReply true only when the owner is asking for a live set of individually answerable decisions in the current reply. An explicit request for each choice with its recommendation or a currently invoked numbered grilling round can establish this. A summary, a request to compare without deciding, a decision list requested in a separate document, or a bare acknowledgment alone cannot. Cite the actual owner's applicable words."""
NUMBERED_READING = """For each genuinely open item in requestedChoices, locate a specific individually answerable question or invitation under a visible number or original question label in the current answer. Use the section number from numberedSections and quote the actual decision sentence. Include multiple topic ids only when the same specific question really resolves those facets. A topic heading, background explanation, or blanket invitation to accept all the recommendations cannot establish coverage. Return no row for a missing numbered question. A compact proposed retirement of genuine earlier questions is assessed separately."""
WRITE_QUESTIONS = """Write the missing decision section for the owner's explicitly requested round. For every supplied topic, give one specific question the owner can answer. Tightly related topic ids may share a question if one choice genuinely resolves them. Give enough context for a reply by number, including the practical difference between the options. When the owner requested a recommendation, say what you would do for the first version and why. Keep delegated defaults, settled topics and earlier questions proposed for retirement in their proper roles. A test of an available mode does not settle which mode the project will use. Use the actual source records and checked detail. The existing detailed answer follows this section, so keep it concise."""


def numbered_sections(draft):
    prefix=r"^[ \t]*(?:#{1,6}[ \t]+)?(?:[-*][ \t]+)?(?:\*\*|__)?(?:❓\ufe0f?[ \t]*(?:\*\*|__)?[ \t]*)?"
    label=r"(?P<label>(?:Q(?:uestion)?[ \t]*)?\d+[a-z]?(?:\.\d+)?)(?=[).:\s*_—–-])"
    pattern="(?im)"+prefix+label+r"[^\r\n]*"
    matches=list(re.finditer(pattern,draft))
    sections=[]
    for i,match in enumerate(matches):
        end=matches[i+1].start() if i+1<len(matches) else len(draft)
        other=re.search(r"(?m)^#{1,6}[ \t]",draft[match.end():end])
        if other:end=match.end()+other.start()
        sections.append({"section":i+1,"label":match.group("label"),"heading":match.group(),"start":match.start(),"end":end,
                         "text":draft[match.start():end]})
    return sections


def requested_choices(ledger,review):
    if not ledger.get("ownerRound"):return []
    hidden={p["id"] for p in ledger.get("presentation",[]) if p["mode"]!="ask"}
    settled={f["id"] for f in review["findings"] if f["status"] in ("answered","closed")}
    hidden.update(e["dependent"] for e in ledger.get("decisionPrerequisites",[]) if e["prerequisite"] not in settled)
    for c in ledger.get("closeouts",[]):
        hidden.update(key for key in [c["id"],*c.get("covers",[])] if key not in ledger.get("currentExplanations",[]))
    open_ids={f["id"] for f in review["findings"] if f["status"]=="open"}
    return [n["id"] for n in ledger["items"] if n["id"] in open_ids-hidden]


def bind_round_prompts(rows,sections,topics):
    bound=[]
    for row in rows:
        idx=row["section"]
        if type(idx) is not int or idx<1 or idx>len(sections):
            raise ValueError("Use an existing numbered section for each identified question.")
        section=sections[idx-1]
        question=row["question"].strip()
        if not question or question not in section["text"] or not row["topics"] or not set(row["topics"]).issubset(topics):
            raise ValueError("Quote the decision sentence from its own numbered section and use the requested topic ids.")
        end=section["text"].index(question)+len(question)
        bound.append({"label":section["label"],"passage":section["text"][:end],"topics":row["topics"]})
    return bound


def complete_round_prompts(draft, sections, questions, explicit, needed):
    """A unique, already-classified owner question can establish its numbered row directly."""
    marks = list(re.finditer(r"[?？]", draft))
    owners = [(marks[q["number"]-1],q["topics"]) for q in questions
              if q["audience"]=="owner" and 1<=q["number"]<=len(marks)]
    covered = {topic for row in explicit for topic in row["topics"]}
    used = {row["label"] for row in explicit}
    counts = Counter(s["label"].casefold() for s in sections)
    result = list(explicit)
    for section in sections:
        if section["label"] in used or counts[section["label"].casefold()]!=1:
            continue
        candidates = [(mark,topics) for mark,topics in owners if section["start"]<=mark.start()<section["end"]]
        if len(candidates)!=1:
            continue
        mark, topics = candidates[0]
        if len(topics)==1 and topics[0] in needed and topics[0] not in covered:
            result.append({"label":section["label"],"passage":draft[section["start"]:mark.end()],"topics":topics})
            covered.add(topics[0])
            used.add(section["label"])
    return result


def render_round_rows(rows,topics):
    assigned=[key for row in rows for key in row["topics"]]
    if len(assigned)!=len(set(assigned)) or set(assigned)!=set(topics):
        raise ValueError("Cover the requested decision ids exactly once.")
    formatted=[]
    for i,row in enumerate(rows,1):
        question=row["question"].strip()
        if not row["topics"] or not question or len(question.splitlines())!=1 or not row["decisionContext"].strip():
            raise ValueError("Each entry needs one decision question and the context to answer it.")
        formatted.append(f"**{i}. {question}**\n\n{row['decisionContext'].strip()}")
    return "\n\n".join(formatted)

DEFAULTS = """You are finding a capable agent's ordinary default for each possible implementation topic. The list contains ideas from earlier assistants and project records. It is not an approved questionnaire. Try to solve each topic with context-aware, reversible judgment. Give the actual default and what, if anything, makes it inappropriate to decide at the point of use. Cross-team access to personal records and nonrefundable commitments can require the owner. Formatting a note and naming a temporary working file usually belong to the agent. Cite the owner's words if they explicitly referred back to a prior decision round. Generic assent to continue work does not adopt every possible question in a ticket. Use every topic id exactly once. The main reader will check these suggestions."""

BALANCE = """Two source readers considered the same task. One identified possible owner-facing choices. The other tried to resolve them with ordinary judgment. Neither reading is authoritative. Determine what belongs in the reply using the owner's words, the stage of work and the cost of a wrong default.
For an inferred ask, name the immediate authorized action, commitment or evaluation that really depends on the owner choosing now. Supply its actual source in dependency. A possible future failure can be important without requiring a fixed policy before the first trial. If the project can safely obtain evidence under a reversible default, keep ordinary behavior flexible, state what observation would make the issue material, and use propose or handle. If the user has explicitly reserved or requested the choice now, cite their own request. The owner's request for a redesign or experiment takes precedence over a questionnaire produced under an earlier design. Exact phrasing or timing is a live preference only when the user cares about it or it changes the actual outcome.
Separate presentation from consent. Use ask for a specific choice the owner needs to make now. Use propose for an important or explicitly requested issue that should stay open with its context and a reasoned recommendation. Use handle for an ordinary situational default. State what genuine ambiguity or consequence would make the agent ask at the point of use. None of these labels grants permission for an outside action.
An explicit request to continue a named decision round preserves those questions and follow-ups. Generic permission to continue the project does not turn every assistant-authored variation into a fixed owner policy. Where the scope of an earlier instruction may no longer cover a later action, or verification standards would judge the same delivered outcome differently, examine the actual owner stake. For every topic supply its positive requirement, observable consequence, and a literal owner quotation. Keep every id. Use the owner's actual material, not a guessed future preference."""


def is_owner_quote(anchor, owners):
    quote = anchor.get("quote", "")
    return bool(quote.strip() and quote in owners.get(anchor.get("source"), ""))


def eligible_choices(context, ledger):
    if not any(a["rule"] == "who-must-decide" and a["applies"] for a in ledger.get("applications", [])):
        return []
    protected = {n["id"] for n in context.get("carry", [])}
    protected.update(d["item"]["id"] for d in context.get("deferred", []))
    return [n for n in ledger["items"] if n["kind"] == "decision" and n["id"] not in protected
            and not any(g["purpose"] == "authorization" for g in n.get("guards", []))]


def apply_presentation(ledger, choices, assessment, owners, source_text=None):
    """Retain every topic id. No presentation decision can close or approve an item."""
    round_reading = assessment["activeRound"]
    if round_reading["explicit"] and is_owner_quote(round_reading["source"], owners):
        return dict(ledger,ownerRound=round_reading["source"]) if round_reading.get("inReply") else ledger
    by_id = {r["id"]: r for r in assessment["resolutions"]}
    if set(by_id) != {n["id"] for n in choices} or len(by_id) != len(assessment["resolutions"]):
        raise ValueError("The ownership reading must account for the nominated choices exactly once.")
    items = []
    presentations = []
    for original in ledger["items"]:
        resolution = by_id.get(original["id"])
        if resolution is None:
            items.append(original)
            continue
        anchor = resolution["ownerSource"]
        requirement = resolution["requirement"].strip()
        if not is_owner_quote(anchor, owners) or not requirement or not resolution["why"].strip():
            items.append(original)
            continue
        item = dict(original)
        stance = resolution["presentation"]
        if stance=="ask" and source_text is not None:
            dep=resolution.get("dependency",{})
            anchor_dep=dep.get("source",{})
            quote=anchor_dep.get("quote","")
            if not dep.get("nextAction","").strip() or not quote.strip() or quote not in source_text.get(anchor_dep.get("source"),""):
                stance="propose"
        if stance == "handle":
            item["kind"] = "question"
            item["need"] = requirement + " Handle the ordinary case. Ask only if the material ambiguity actually arises."
            item["alternatives"] = [a for a in original.get("alternatives", []) if a["source"]["source"] in owners]
        elif stance == "propose":
            item["need"] = requirement + " Give the reversible recommendation or evidence-gathering step. Keep the matter open without requiring a policy vote or prescribing interchangeable details."
        elif stance == "ask":
            item["need"] = original["need"] + " " + requirement
        else:
            raise ValueError("Unknown presentation for an owner choice.")
        if anchor not in original["sources"]:
            item["sources"] = [*original["sources"], anchor]
        presentations.append({"id":item["id"], "mode":stance, "basis":anchor})
        items.append(item)
    return dict(ledger, items=items, presentation=presentations)
