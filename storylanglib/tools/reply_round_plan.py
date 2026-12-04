"""Resolve disputed owner-facing choices and the ready frontier from the original task."""
from reply_closeout_note import resuming_closeouts
from reply_history import author_views

INSTRUCTIONS = """Read the original owner messages, the proposal they are answering and the actual procedure for the current work. A style direction can accompany a planning procedure. Decide whether the owner currently needs a decision round. An active Grilling ticket asks for the full frontier of presently answerable decisions with recommendations. An explicit request to explain only or stop can change that endpoint.
For that round, find later choices whose meaning, options or relevance change under different outcomes of a specific unresolved prerequisite. State two distinct branch consequences and cite the task evidence for both the relationship and the still-open prerequisite. Keep independent choices together. Implementation sequence, shared subject matter or an earlier assistant's preference alone creates no dependency. An owner may explicitly choose a conditional policy in advance.
For each disputed default, consider a second plausible result that would satisfy the owner's actual words. Would the owner receive something materially different, use it differently, or be responsible for different ongoing work? A reversible draft can illustrate a proposal; reversibility alone does not settle what the owner wants delivered. Restore an owner choice only when two such outcomes really remain compatible with the owner's words, the difference matters now and the owner has neither selected a specific one nor delegated the choice. Explain the two outcomes, their practical difference and the original user goal that gives the distinction its importance. An implementation detail with equivalent results can stay with the agent. Respect established or deferred choices. A pointer to an earlier assistant question is evidence of what the person saw, not agreement. Return no restoration when the current disposition already fits.
The other readers' topic descriptions are proposals for checking coverage. The original conversation and records establish the scope. You have no draft or later feedback. Use the supplied ids exactly."""
INSTRUCTIONS += """
Test each proposed dependency against the whole downstream choice. In commonChoiceTest try to name a concrete binding choice between alternatives that still exist under either parent answer. If the owner could sensibly choose that common part now, set commonChoiceAvailable true and state that independent question concisely. Include such a partial relationship only when seeking a vote on the conditional detail would be a material mistake in the current round. Omit incidental technical interactions. The controller will keep the common choice ready and explain the branch-specific detail conditionally. A generic intention to use whatever works later is not a concrete choice. Mark the whole downstream question as blocked only when that test fails."""


def planning_request(context, ledger, before_ownership, procedures):
    if resuming_closeouts(ledger,context):
        return None
    original_items=(before_ownership or ledger)["items"]
    originals={n["id"]:n for n in original_items}
    stances={p["id"]:p["mode"] for p in ledger.get("presentation",[])}
    closed={i for c in [*ledger.get("closeouts",[]),*context.get("previousCloseouts",[])]
            if c["state"] in ("settled","deferred") for i in [c["id"],*c.get("covers",[])]}
    protected={n["id"] for n in context.get("carry",[])}|{r["item"]["id"] for r in context.get("deferred",[])}
    protected.update(i for c in context.get("previousCloseouts",[]) for i in [c["id"],*c.get("covers",[])])
    disputed=[n["id"] for n in original_items if n["kind"]=="decision" and stances.get(n["id"])=="handle"
              and n["id"] not in closed|protected]
    applied={a["rule"] for a in ledger.get("applications",[]) if a["applies"]}
    delivery=bool(disputed and "reusable-delivery" in applied)
    grilling=any(p["source"].replace("\\","/").casefold().endswith("/grilling/skill.md") for p in procedures)
    decisions=[n["id"] for n in original_items if n["kind"]=="decision" and n["id"] not in closed]
    review_round=(len(decisions)>=2 and grilling and
                  (not ledger.get("ownerRound") or not ledger.get("decisionPrerequisites")))
    if not (delivery or review_round):
        return None
    messages=context["messages"]
    owners=[m for m in messages if m["role"]=="user"]
    if not owners:
        return None
    views=author_views(messages,context.get("historyOrigins",[]))
    by_id={m["id"]:m["text"] for m in messages}
    index=[{"id":n["id"],"kind":n["kind"],"need":n["need"],"sources":n["sources"]} for n in original_items]
    current={n["id"]:n for n in ledger["items"]}
    payload={"ownerMessages":views["ownerMessages"],"previousProposal":by_id.get(views["ownerMessages"][-1]["immediatelyAfter"],""),
             "procedures":procedures,"topicIndex":index,"checkDecisionRound":bool(review_round),
             "disputedDefaults":[{"id":key,"proposedTreatment":current[key]["need"],"mode":stances[key]}
                                 for key in disputed] if delivery else [],"sourceIds":list(by_id)}
    return payload,by_id,originals


def apply_plan(context, ledger, primary, payload, reading):
    owners={m["id"]:m["text"] for m in context["messages"] if m["role"]=="user"}
    def owner_anchor(a):
        return bool(a["quote"].strip() and a["quote"] in owners.get(a["source"],""))
    changed=dict(ledger)
    if reading["roundNow"]:
        if not payload["checkDecisionRound"] or not owner_anchor(reading["roundSource"]):
            raise ValueError("A current decision round must identify the original owner's applicable instruction.")
        changed["ownerRound"]=reading["roundSource"]
    links={(e["dependent"],e["prerequisite"]):e for e in ledger.get("decisionPrerequisites",[])}
    original_sources={m["id"]:m["text"] for m in context["messages"]}
    branch_notes={}
    considered=set()
    for edge in reading["dependencies"]:
        if not payload["checkDecisionRound"] or not reading["roundNow"]:
            raise ValueError("Decision prerequisites need a current round to investigate.")
        pair=edge["dependent"],edge["prerequisite"]
        if (pair in considered or pair[0]==pair[1] or not all(key in primary for key in pair) or not edge["commonChoiceTest"].strip()
                or not edge["firstBranch"].strip() or not edge["otherBranch"].strip() or edge["firstBranch"]==edge["otherBranch"]
                or any(not a["quote"].strip() or a["quote"] not in original_sources.get(a["source"],"")
                       for a in (edge["relationship"],edge["stillOpen"]))):
            raise ValueError("Ground the proposed dependency and test whether a concrete independent choice survives.")
        considered.add(pair)
        if edge["commonChoiceAvailable"]:
            links.pop(pair,None)
            branch_notes.setdefault(pair[0],[]).append(
                f" The binding question for the present round concerns the common choice. {edge['commonChoiceTest']} "
                f"Explain what depends on {pair[1]} without requesting a binding decision on those details yet. "
                f"{edge['firstBranch']} {edge['otherBranch']}")
        else:
            links[pair]={k:v for k,v in edge.items() if k not in ("commonChoiceAvailable","commonChoiceTest")}
    if links or ledger.get("decisionPrerequisites"):
        changed["decisionPrerequisites"]=list(links.values())
    allowed={d["id"] for d in payload["disputedDefaults"]}
    restores={r["id"]:r for r in reading["ownerChoices"]}
    if len(restores)!=len(reading["ownerChoices"]) or not set(restores).issubset(allowed):
        raise ValueError("Restore only distinct original owner choices under review.")
    items=[]
    presentation=[p for p in ledger.get("presentation",[]) if p["id"] not in restores]
    for item in ledger["items"]:
        key=item["id"]
        branch_text="".join(branch_notes.get(key,[]))
        if key not in restores:
            items.append(dict(item,need=item["need"]+branch_text) if branch_text else item)
            continue
        row=restores[key];basis=row["ownerScope"]
        if (not owner_anchor(basis) or not row["firstOutcome"].strip() or not row["secondOutcome"].strip()
            or row["firstOutcome"]==row["secondOutcome"] or not row["difference"].strip()):
            raise ValueError("Ground two materially distinct owner-facing alternatives in the original request.")
        original=primary[key]
        why=(f" The owner's words remain compatible with both {row['firstOutcome']} and {row['secondOutcome']}. "
             f"The difference for the owner is {row['difference']} Ask this preference independently from other choices.")
        sources=list(original["sources"])
        sources.extend(a for a in item["sources"] if a not in sources)
        if basis not in sources:sources.append(basis)
        prior=next((c["raised"] for c in ledger.get("closeouts",[]) if c["id"]==key),None)
        if prior and prior not in sources:sources.append(prior)
        choices={o["id"]:o for o in original.get("alternatives",[])}
        choices.update({o["id"]:o for o in item.get("alternatives",[])})
        items.append(dict(item,kind="decision",need=original["need"]+why+branch_text,
                          alternatives=list(choices.values()),sources=sources))
        presentation.append({"id":key,"mode":"ask","basis":basis})
    changed["items"]=items
    if restores:
        changed.update(presentation=presentation,currentExplanations=[i for i in ledger.get("currentExplanations",[]) if i not in restores],
                       closeouts=[dict(c,covers=[i for i in c.get("covers",[]) if i not in restores])
                                  for c in ledger.get("closeouts",[]) if c["id"] not in restores])
    return changed
