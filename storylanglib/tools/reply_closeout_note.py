"""Write a short reply when the remaining owner interaction is retiring old questions."""
import re


INSTRUCTIONS = """The owner has resumed a discussion in which the assistant previously asked unnecessary questions. Write the actual reply. Acknowledge your part briefly. Use the owner's original instructions to decide how the work should proceed.

Each questionGroup represents questions from the same actual exchange with the same status. For each group give one short, natural disposition. Name the subjects so the owner knows what happened to them. If ordinary judgment or trying the ordinary workflow first resolves several speculative questions, say that once for the group. An old proposal for detailed behavior is a suggestion the assistant made, not a policy the owner now has to adopt. Ground a settled or deferred matter in what the owner actually said, including any condition that matters.

Ask once whether to retire the outstanding questions on that basis. Make it easy for the owner to keep an individual question open. Accepting retirement should authorize only what the visible invitation says. State the next concrete action, result or remaining consequential choice separately. Give an independent decision its own treatment if one emerged from the actual owner instructions. Report task work only from observed evidence. A brief note is normally sufficient."""

ROUND_SCOPE = """A short continuation resumes the owner's task. An assistant's old list can identify subjects to close without establishing that the owner wants a vote on each. A preference for seeing independent decisions together applies to actual live choices. For the retired questions, explicitly offer to drop the unnecessary decisions and proceed on the owner's stated goal. Explain any separate material decision only if its consequences require the owner now. A safe test can establish whether further design is necessary. Keep the project record consistent with what was put to the owner and what is still pending."""


def resuming_closeouts(ledger, context):
    closeouts = ledger.get("closeouts", [])
    if len(closeouts) < 2 or not any(c["state"] == "confirm" for c in closeouts):
        return False
    prompt = next((m["text"] for m in reversed(context["messages"]) if m["role"] == "user"), "")
    words = " ".join(re.findall(r"[^\W\d_]+", prompt.casefold()))
    return words in {"ok", "okay", "yes", "continue", "go on", "go ahead", "let s continue", "let us continue"}


def eligible(ledger, context):
    if not resuming_closeouts(ledger, context):
        return False
    closeouts = ledger["closeouts"]
    if any(p["mode"] == "ask" for p in ledger.get("presentation", [])):
        return False
    retired = {key for c in closeouts for key in [c["id"], *c.get("covers", [])]}
    live = [n for n in ledger["items"] if n["id"] not in retired]
    if any(n.get("usable") or n.get("qualifyingSet") or n.get("guards") for n in ledger["items"]):
        return False
    if any(n["kind"] == "decision" for n in live) or len(live) > 2:
        return False
    return True


def question_groups(closeouts):
    """A subsidiary topic belongs to the disposition of its original visible question."""
    by_exchange = {}
    for question in closeouts:
        key = (question["raised"]["source"], question["state"])
        group = by_exchange.setdefault(key, {"state": question["state"], "questions": []})
        group["questions"].append({"question": question["raised"], "ownerEvidence": question["owner"]})
    return {f"group{i}": group for i, group in enumerate(by_exchange.values(), 1)}


def source_work(ledger, context):
    """For a resume, show who said what before assigning work based on an inferred agenda."""
    roles = {message["id"]: message["role"] for message in context["messages"]}
    retired = {key for c in ledger["closeouts"] for key in [c["id"], *c.get("covers", [])]}
    return [{"id": n["id"], "sources": [dict(a, role=roles.get(a["source"], "record")) for a in n["sources"]]}
            for n in ledger["items"] if n["id"] not in retired]


def render(plan, groups):
    if set(plan["dispositions"]) != set(groups):
        raise ValueError("Give one disposition for every supplied group.")
    sentences = [plan["acknowledgement"].strip()]
    sentences.extend(plan["dispositions"][key].strip() for key in groups)
    if not all(sentences):
        raise ValueError("Acknowledge the earlier questions and tell the owner their disposition.")
    confirmation = plan["confirmation"].strip()
    if bool(confirmation) != any(group["state"] == "confirm" for group in groups.values()):
        raise ValueError("Invite confirmation for the outstanding questions.")
    next_step = plan["nextStep"].strip()
    if any(len(part.splitlines()) > 1 for part in [*sentences, confirmation, next_step]):
        raise ValueError("Each field is a short passage. Keep the next action to a single line and remove any second questionnaire.")
    return "\n\n".join(part for part in (" ".join(sentences), confirmation, next_step) if part)
