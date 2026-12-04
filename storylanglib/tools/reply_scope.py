"""Inspect what a recipient would treat as binding, separately from factual project history."""
from copy import deepcopy
from reply_history import author_views

DRAFT_SOURCE = "@scope/draft"
INSTRUCTIONS = """Read the owner's original instructions first. A prior assistant proposal can establish the scope of a direct answer only when the owner actually answered that proposal. Inspect the operative claims in the proposed document, the changed records and any supplied instructions being handed to a recipient. Ask what a competent recipient would actually do or record as approved.
Check whether the accepted goal or reference determines the particular action, placement, destination, component, timing, scope of adoption or access now being recorded. Consult the primary reference the owner named. Distinguish having a reference available from adopting part of it or committing the project to an implementation. A general yes to a capability can leave who supplies it and when unsettled, especially after the architecture changes. A sentence can correctly call something an earlier assistant proposal while a later instruction nevertheless directs the recipient to execute it as settled.
Report only a material expansion of scope, a lost approval condition, or a request to decide something the owner already settled. Credit a clearly identified recommendation, an implementation detail genuinely delegated to the agent, and a visible proposal to retire an earlier unnecessary question that is still awaiting confirmation. An earlier set of speculative alternatives need not be put to a vote again. Read the complete passage and relevant surrounding record before finding a mismatch.
For each real mismatch quote the target exactly and cite the owner's own applicable words. State what they support, the additional qualifier or repeated question, and the concrete correction. Give an affectedRecord only when an actual output artifact also needs a change, citing its actual incorrect instruction. Otherwise use an empty source and quote. Other references may establish what was proposed or written but cannot authorize on the owner's behalf. Return an empty list if the scope is already clear."""


INSTRUCTIONS += """
Only targetIds identify operative outputs under this review. Other supplied records can support a reference. For an affectedRecord, cite the actual wording in a marked output, or leave its fields empty. A brief “yes” or “sure” requires the actual preceding assistant proposal in reference. Use its original message id and the specific words to which the owner replied."""
INSTRUCTIONS += """
An instruction can narrow the recipient's choices even when it leaves the final selection open. When it presents a set of alternatives as the decision, check the assumption shared by all of them against the owner's words and the named primary reference. If a materially different, source-supported route is still live, identify that route and cite the reference. Clearly illustrative examples can stay illustrative. Compare any copyable instructions in the reply with the actual handoff attachment; a change to one copy can leave a conflicting direction in the other."""


def scope_reading_schema(schema, targets, owners):
    result = deepcopy(schema)
    fields = result["properties"]["findings"]["items"]["properties"]
    for field, values in (("target",list(targets)),("affectedRecord",["",*(k for k in targets if k!=DRAFT_SOURCE)]),
                          ("owner",[m["id"] for m in owners])):
        if 0<len(values)<=250:
            anchor = deepcopy(fields[field])
            anchor["properties"]["source"] = {"type":"string","enum":values}
            fields[field] = anchor
    return result


def scope_data(ctx, draft):
    messages=ctx["messages"]
    view=author_views(messages,ctx.get("historyOrigins",[]))
    if not view["ownerMessages"]:
        raise ValueError("A scope check needs the owner's original message.")
    records={m["id"]:m["text"] for m in messages}
    observations={m["id"]:m["text"] for m in ctx.get("observations",[])}
    if DRAFT_SOURCE in records or DRAFT_SOURCE in observations:
        raise ValueError("The proposed document requires a distinct source id.")
    targets={DRAFT_SOURCE:draft}
    targets.update({m["id"]:m["text"] for m in ctx.get("observations",[]) if m.get("scopeTarget")})
    records.update(observations)
    records[DRAFT_SOURCE]=draft
    payload={"ownerMessages":view["ownerMessages"],"proposedDocument":draft,"documentSource":DRAFT_SOURCE,
             "targetIds":list(targets),"taskRecordIds":[m["id"] for m in messages if m["role"]=="record"],
             "priorAssistantIndex":view["assistantContextIndex"],"workObservationIds":list(observations)}
    return payload,records,targets


def project_scope_check(ctx,ledger,review,compact):
    if compact or not ctx.get("historyOrigins"):
        return False
    current=next((m["text"] for m in reversed(ctx["messages"]) if m["role"]=="user"),"")
    if len(current.split())<=3:return False
    rules={a["rule"] for a in ledger.get("applications",[]) if a["applies"]}
    if not {"authority-and-evidence","named-workflow"}.issubset(rules):return False
    outgoing=any(m.get("scopeTarget") for m in ctx.get("observations",[]))
    dispositions=any(r["status"] in ("closed","deferred") and r.get("authority") for r in review["findings"])
    return outgoing or dispositions
