"""Summarize recorded checker calls locally. Accept one or more private run directories."""
import argparse
import hashlib
import json
from collections import defaultdict
from pathlib import Path


def counters():
    return {"calls": 0, "seconds": 0.0, "uncachedInput": 0, "cachedInput": 0, "output": 0, "unmeteredCalls": 0}


def add(total, entry):
    for key in total:
        total[key] += entry[key]


def outcome(folder):
    for marker, state in (("error.json", "error"), ("held.json", "held"), ("released.json", "released"),
                          ("unreviewed.json", "off"), ("handoff-checked.json", "handoff"),
                          ("requirements.json", "prepared")):
        path = folder / marker
        if not path.is_file():
            continue
        if state in ("released", "off"):
            receipt = json.loads(path.read_bytes())
            draft = folder / (f"attempt-{receipt['attempt']}/draft.md" if state == "released" else "unreviewed.md")
            if hashlib.sha256(draft.read_bytes()).hexdigest() != receipt["sha256"]:
                raise ValueError(f"Recorded output differs from the stored reply in {folder}.")
        return state
    if (folder / "context.json").is_file():
        return "incomplete"
    raise ValueError(f"No checker run found in {folder}.")


def summarize(folders):
    total = counters()
    stages = defaultdict(counters)
    runs = []
    seen_threads = set()
    for folder in dict.fromkeys(Path(p).resolve() for p in folders):
        state = outcome(folder)
        calls = folder / "calls.json"
        rows = json.loads(calls.read_bytes()) if calls.is_file() else []
        subtotal = counters()
        reused = 0
        for row in rows:
            thread = row.get("thread")
            if row.get("reusedSourceResponse") or (thread and thread in seen_threads):
                reused += 1
                continue
            if thread:
                seen_threads.add(thread)
            amount = counters()
            amount.update(calls=1, seconds=row["seconds"])
            tokens = row.get("tokens") or {}
            if all(k in tokens for k in ("inputTokens", "cachedInputTokens", "outputTokens")):
                fresh = tokens["inputTokens"] - tokens["cachedInputTokens"]
                if min(fresh, tokens["cachedInputTokens"], tokens["outputTokens"]) < 0:
                    raise ValueError(f"Inconsistent token counters in {calls}.")
                amount.update(uncachedInput=fresh, cachedInput=tokens["cachedInputTokens"], output=tokens["outputTokens"])
            else:
                amount["unmeteredCalls"] = 1
            add(subtotal, amount)
            add(stages[row["stage"]], amount)
        add(total, subtotal)
        runs.append({"run": folder.name, "status": state, "reused": reused, **subtotal})
    return {"runs": runs, "stages": dict(stages), "total": total}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runs", type=Path, nargs="+", help="For a two-phase check, include the preparation and reply directories.")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        report = summarize(args.runs)
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"{error}\n")
    if args.json:
        print(json.dumps(report, indent=2))
        return
    for run in report["runs"]:
        print(f"{run['run']}  {run['status']}  {run['calls']} recorded calls")
    print("\nStage                            Calls   Minutes   Uncached input   Cached input     Output")
    for name, row in [*report["stages"].items(), ("TOTAL", report["total"])]:
        print(f"{name:32} {row['calls']:5} {row['seconds']/60:9.2f} {row['uncachedInput']:16,} "
              f"{row['cachedInput']:14,} {row['output']:10,}")
    if report["total"]["unmeteredCalls"]:
        print(f"{report['total']['unmeteredCalls']} recorded calls lacked complete token counters.")
    print("Time is summed active stage time. Task-agent work, setup, and calls interrupted before a receipt are excluded.")


if __name__ == "__main__":
    main()
