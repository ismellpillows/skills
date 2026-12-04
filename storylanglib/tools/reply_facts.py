"""Recheck disputed factual citations while keeping the original draft and unaffected findings."""
from copy import deepcopy


INSTRUCTIONS = """An independent reader has checked this draft. The verifier found factual citations to an assistant message, a missing record, or wording absent from the cited source. Reassess each supplied factual check from the eligible evidence. The question is whether the named candidate meets the particular condition at the time and scope asserted in the draft. A source that establishes an identity or URL may still leave availability or price unknown. An assistant recap, an earlier proposal and the text of the draft cannot independently establish an external fact.

Use read_record with a listed source number. Give an exact whole-word quotation from evidence covering the condition and the right candidate. If the available evidence establishes neither yes nor no, return unknown with empty support. If the draft claims more than that evidence establishes, quote its actual unsupported assertion in unsupportedClaim and explain what would make it accurate. A clearly identified lead or a report of what was previously said may already state the appropriate uncertainty. Give each slot once. Do not change an owner decision or repair the prose."""


INSTRUCTIONS += """
Where a condition has an explicit onlyFor scope, check its applicability to the named candidate first. For a genuinely different route use inapplicable with evidence identifying that candidate. Keep a lack of evidence on an applicable condition unknown. An unrestricted condition applies to every candidate."""


def citation_task(ctx, ledger, review, issues, draft):
    repairable = {"fact-source","question-coverage","unknown-guard","guard-applicability","candidate-scope"}
    if not issues or any(i["code"] not in repairable for i in issues):
        return None
    scope_errors = {i["item"] for i in issues if i["code"]=="guard-applicability"}
    affected = scope_errors | {i["item"] for i in issues if i["code"] == "fact-source"}
    if not affected:
        return None
    sources = [m for m in ctx["messages"] + ctx.get("observations", []) if m["role"] in ("record","user","observation")]
    source_by_id = {m["id"]:m["text"] for m in sources}
    needs = {n["id"]:n for n in ledger["items"]}
    slots, locations = [], []
    for fi, finding in enumerate(review["findings"]):
        if finding["id"] not in affected or finding["id"] not in needs:
            continue
        guards = {g["id"]:g for g in needs[finding["id"]].get("guards", [])}
        for ci, candidate in enumerate(finding.get("candidates", [])):
            for xi, fact in enumerate(candidate["checks"]):
                guard = guards.get(fact["id"])
                if not guard or guard["purpose"] not in ("eligibility","access") or fact["truth"] == "waived":
                    continue
                independent = [a for a in fact["support"] if a["source"] in source_by_id
                               and a["quote"].strip() and a["quote"] in source_by_id[a["source"]]]
                disputed_scope = finding["id"] in scope_errors and fact["truth"]=="inapplicable"
                if independent and len(independent) == len(fact["support"]) and not disputed_scope:
                    continue
                if fact["truth"] == "unknown" and not fact["support"]:
                    continue
                slots.append({"slot": len(slots)+1, "item":finding["id"], "candidate":candidate["name"],
                              "statedStatus":candidate["status"], "passage":candidate["passage"], "condition":guard["test"],
                              "onlyFor":guard.get("onlyFor",[]), "priorIndependentCitations":independent})
                locations.append((fi,ci,xi))
    if not slots:
        return None
    catalog = [{"number":i, "source":m["id"], "role":m["role"]} for i,m in enumerate(sources,1)]
    records = {str(i):m["text"] for i,m in enumerate(sources,1)}
    return {"draft":draft,"slots":slots,"eligibleSources":catalog}, records, locations


def apply_citations(review, reading, payload, records, locations):
    rows = reading["checks"]
    by_slot = {row["slot"]:row for row in rows}
    if len(rows)!=len(locations) or set(by_slot)!=set(range(1,len(locations)+1)):
        raise ValueError("Return exactly one assessment per disputed factual check.")
    result = deepcopy(review)
    catalog = {s["number"]:s["source"] for s in payload["eligibleSources"]}
    for i,(fi,ci,xi) in enumerate(locations,1):
        row=by_slot[i]
        allowed={"yes","no","unknown"}
        if payload["slots"][i-1].get("onlyFor"):
            allowed.add("inapplicable")
        if row["truth"] not in allowed or (row["truth"]=="unknown") != (not row["support"]):
            raise ValueError("A definite factual result needs evidence. An unknown result has no supporting assertion.")
        anchors=[]
        for anchor in row["support"]:
            number=anchor["sourceNumber"];quote=anchor["quote"]
            if type(number) is not int or number not in catalog or not quote.strip() or quote not in records[str(number)]:
                raise ValueError("Factual support must quote its eligible source.")
            anchors.append({"source":catalog[number],"quote":quote})
        finding=result["findings"][fi]
        fact=finding["candidates"][ci]["checks"][xi]
        fact.update(truth=row["truth"],support=anchors)
        unsupported=row["unsupportedClaim"].strip()
        if unsupported:
            if unsupported not in payload["draft"] or not row["reason"].strip():
                raise ValueError("Identify the actual unsupported draft passage and what it lacks.")
            finding["status"]="gap"
            finding["reason"]=f'{row["reason"]} Draft passage: {unsupported}'
    return result
