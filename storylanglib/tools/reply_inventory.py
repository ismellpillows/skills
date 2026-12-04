"""Recover owner-named dependencies and actual choices from the original project conversation."""
import hashlib


INSTRUCTIONS = """Read the original owner messages in order, including the opening goal. Two different things can be lost in a continuing project. First, the owner may have named a particular source, example, model, service, tool, or capability because a part of the plan depends on what it can do. Check where its purpose, access requirements and verification have actually been established. A neighboring ticket can settle a user-facing preference without settling that dependency. For a material dependency still relevant to the plan, quote where the owner named it, distinguish a comparison example from a chosen requirement, and identify the actual evidence or outstanding work. An unrelated old reference or something already established and properly recorded needs no new work.
Second, when the current owner asks what proceeding means, identify the concrete choices a first version would commit to. Look for mutually exclusive operating modes, defaults and settings that a cited trial or implementation actually varied. Explain what would change while keeping the user outcome fixed, which actual option is being proposed or remains open, and whose decision that is. A report that both modes exist or were tested does not say which the project would use. A delegated behavior policy and an underlying technical choice may have different owners or consequences. An old agenda of hypothetical variations is insufficient to invent new settings to decide. For research, comparison, a pure closeout or a non-project task, return only what the current stage warrants. The working register and draft are unavailable to you. An empty list is valid.
When the current planning ticket is being resolved and a related next decision is ready, inspect that next ticket and the owner's continuing goal. Give an answerable handoff that groups independent choices on that next topic without claiming the second ticket resolved. If the intended use crosses a restart or a new session, distinguish persistence of the result, its change history and the context a returning participant needs to interpret a follow-up. Include only distinctions that affect the owner's outcome. If the owner asked to end at a handoff update, preserve that endpoint.
For each entry cite exact source quotations and use the original source ids. Read relevant records. The owner's own cited message supplies their scope. Keep an unverified status explicit. Do not claim a check was performed merely because an assistant said it was."""


def eligible(ledger, owners, compact):
    applicable={v["rule"] for v in ledger.get("applications",[]) if v["applies"]}
    relevant_stage = "continuing-decisions" in applicable or "reusable-delivery" in applicable
    return (not compact and len(owners)>=4 and len(owners[-1]["text"].split())>3
            and "named-workflow" in applicable and relevant_stage)


def requirements(reading, messages, existing):
    """Add source-bound duties. The source scout has no authority to choose on the owner's behalf."""
    sources={m["id"]:m for m in messages}
    used={n["id"] for n in existing}
    result=[]
    def add(kind, owner, evidence, subject, need):
        actual=sources.get(owner["source"],{})
        if actual.get("role")!="user" or not owner["quote"].strip() or owner["quote"] not in actual["text"]:
            return
        if any(not a["quote"].strip() or a["quote"] not in sources.get(a["source"],{}).get("text","") for a in evidence):
            return
        identity=(owner["source"]+"\n"+owner["quote"]+"\n"+subject).encode()
        key=f"owner-{kind}-"+hashlib.sha256(identity).hexdigest()[:16]
        if key in used:return
        used.add(key)
        anchors=[owner]
        anchors.extend(a for a in evidence if a not in anchors)
        result.append({"id":key,"kind":"question","need":need,
                       "sources":anchors,"alternatives":[],"guards":[],"usable":False,"qualifyingSet":False})

    for item in reading["dependencies"]:
        work=item["workStillNeeded"].strip()
        if not work:continue
        need=(f"Account for the owner's named dependency in the current project plan. Purpose: {item['purpose']} "
              f"Check the scope of adoption against the owner's words: {item['adoption']} "
              f"The independent source reading identified this outstanding work: {work} "
              "Investigate what the authorized research can establish now. Record remaining access or trial work on the "
              "appropriate ticket when that is the agreed project workflow. For an access dependency, identify which party or "
              "component supplies access, what the supported interface requires, and the smallest observable result that "
              "would establish it. Keep secret values out of the record. Distinguish a planned experiment from an observed "
              "result. A comparison example supplies a reference until the owner selects an implementation.")
        add("dependency",item["namedByOwner"],item["evidence"],item["namedByOwner"]["quote"],need)
    for item in reading["commitments"]:
        if not item["evidence"] or not item["subject"].strip():continue
        need=(f"Make the version decision explicit for {item['subject']}. Check the distinction between "
              f"{item['defaultOrRoute']} and {item['otherRoute']} against the cited sources. "
              f"The practical difference to check is {item['observableDifference']} "
              f"The source reader described the first version this way. {item['firstVersionDisposition']} "
              "Check that interpretation against the owner's words and the recorded trial. Explain which route the version "
              "would use and why, or what decision or test keeps it open. Say who proposed or accepted the route. "
              "This explanatory item is answered when the owner can understand the disposition, including a choice that "
              "remains open. Give a consequential choice the owner still needs to make one place in the live round. "
              "Where an existing question or proposed closeout covers it, give the explanation there. If a separate "
              "owner decision still needs an answer and is missing from the register, identify that decision as unlisted "
              "with its original source so it can be added and tracked.")
        add("choice",item["ownerScope"],item["evidence"],item["subject"],need)
    return result
