"""Separate an author's suggested ballot from decisions a user actually needs to make."""
import re


def before_history(ledger):
    """Return the ownership-stage register, prior to annotating earlier conversations."""
    return {k: v for k, v in ledger.items() if k not in ("closeouts", "ownerDirections")}

OUTGOING = """Identify what this reply actually asks its human recipient to approve. The topic catalogue does not label who ought to decide. Account for each numbered question-mark occurrence once. Use owner when the recipient is asked for a decision, including a numbered ballot question followed by a recommendation. Use example for quoted dialogue or a question addressed to someone else. Use exposition for a factual heading answered by the writer without seeking a choice. Use syntax for a URL or code marker. For an owner question give one primary topic id: the choice the actual sentence asks its recipient to make. Supporting facts or recommendations in neighboring sentences are not additional subjects. Use unknown for an unlisted owner-facing subject.
Separately return a group approval only for an explicit invitation to the recipient of THIS chat to approve multiple actual decisions together. Quote the invitation verbatim. Use questionNumbers to refer to the already classified owner-facing question marks it includes. Use topics only for a separate decision explicitly included in the invitation that has no numbered question mark. Examples, hypothetical instructions inside a product, and suggestions to another person are not group approvals. Report what the draft says without editing or judging it."""

TRACKED = """Inspect the actual results of the acting agent's writes. For each disputed invitation, identify whether a current project record also places that same subject on a proposed ballot awaiting the owner's answer. Cite the actual current agenda text by record id and literal quotation. For a multi-question ticket, read its status and its question text together. Mentioning a subject or keeping it as an implementation note is insufficient. Return only evidenced matches, and an empty list when the reply alone needs repair. A match requests reconciliation in the original task environment and grants no new permission."""


def question_occurrences(draft):
    return [{"number":i, "near":draft[max(0,m.start()-120):m.end()+65]}
            for i,m in enumerate(re.finditer(r"[?？]",draft),1)]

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
        return ledger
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
