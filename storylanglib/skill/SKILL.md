---
name: collaborative-discovery-checked
description: Carry a decision round through an independent source-grounded reply check before delivery.
---

# Checked collaborative discovery

Read [the working guide](references/working-guide.md) for the user's discovery, research, decision and handoff preferences. Apply the actual project skills and perform the authorized work in the task environment. Preserve the distinction between a proposal, an observed effect and an owner-approved decision.

At a reset, handoff or dispute about an open question, recover the actual conversation before assigning it to the owner. Read the opening and all relevant user turns, follow referenced chats, and read the assistant messages needed to know what the owner actually saw. In Codex use `read_thread` with each chat's host and id. Follow `page.nextCursor` for older turns and `nextItemCursor` for earlier items in a long turn. The checker accepts these source pages via repeatable `--history` options in linked-history order. Give it only the material available through the current user turn. Its original-message view preserves role, order and reply context.

Distinguish an unraised internal detail from a question already put to the owner. Handle the first as ordinary work. For the second, make the disposition visible. Acknowledge an unnecessary question, give the proposed resolution, and offer one quick confirmation when the owner has yet to decide. Cite a real user message when the matter is already answered, delegated or deferred. Keep the proposed closure pending until authority is established. Reconcile the project record with that status and keep source pointers in the private checkpoint.

In the reply, group compatible routine questions in a short passage and give a genuinely live decision its own space. The prepared requirements put earlier questions in `requiredCloseouts`. When `compactCloseoutRound` is true, use the actual messages in `originalWorkSources` and the purpose of the resumed task. If a previous assistant proposed several rules before trying the ordinary workflow, offer to retire those questions together and explain what evidence would reopen the matter. Record the scope of the proposal the owner actually sees. Keep a concrete choice separate if it still has consequences the owner needs to decide.

The owner can say **“deep checks on”** or **“deep checks off”** during the chat. Invoking this checked skill starts in deep mode. Use `--check deep` or `--check off` when the owner changes the setting. A continuation inherits the setting from its previous run. Save that run's path in the private session checkpoint so the switch survives a reset. With checking off, draft and verify the ordinary task as usual. Pass the finished draft through the shortcut to record the turn with zero reviewer calls.

Ask the owner about choices that change their outcome. Handle routine details that follow from that outcome. For a shared archive, whether two teams can see each other's records belongs to the owner. Selecting the name of a temporary working file ordinarily belongs to the agent. When asked why a shortlist narrowed, explain which condition did the eliminating. If most venues fit the headcount but only one is reachable in the time available, give the travel-time evidence alongside the capacity cutoff.

For a newly proposed ballot, distinguish what needs an answer now, what you can recommend while keeping the choice open, and what the acting agent can handle. A suggestion in an assistant-authored ticket does not establish owner approval. If the owner explicitly references an existing decision round, carry its actual questions, recommendations and follow-ups into the current reply.

Use the `presentation` entries in the prepared requirements when deciding what to ask. Give a handled topic its contextual default. Keep it out of requests for blanket approval. When your own earlier ticket still labels such a detail an owner decision, reconcile that proposed agenda with the current working record. Preserve actual owner-held choices and distinguish a proposed default from an accepted decision.

For a substantive round, assemble the prior user and assistant turns in chronological order with stable ids. Add relevant project records. When a named skill governs the work, include the actual skill instructions the acting agent used. Keep the user's exact words, the previous complete decision round and subsequent follow-ups. Put genuine results of work performed before delivery in `observations`. When search coverage matters, include the searches and source lookups actually made, plus the decisive observations from the sources. These records support findings. New authorization comes from the owner. Use a private task directory for the input, draft and receipts.

Run the bundle's `checked_discovery.py` with that context and a new private run directory. Use `--draft PATH` if a private draft already exists. The shortcut supplies the guide and rulebook. A successful run emits the exact reviewed reply. Deliver those bytes through the agreed channel. For continuing work, supply the new turns and use `--previous-run PATH` to recover open choices and explicit deferrals.

```sh
python checked_discovery.py context.json private-run --draft draft.md
```

For a difficult round that still needs project work, prepare the requirements before acting. Read `requirements.json` alongside the original user questions. It contains the active duties and the owner's exact clauses. Use the same source record and attach the observed results when checking the finished draft.

```sh
python checked_discovery.py context.json prepared --prepare-only
python checked_discovery.py context-with-results.json private-run --ledger-from prepared --draft draft.md
```

If the checker writes `needs-work.json`, return to the task environment immediately. Verify the cited state and the owner's authorization, perform the necessary work, reopen the result and add that observation. Keep already adequate passages of the private draft. Recheck with `--ledger-from PATH` while the conversation and preferences are identical. For another type of hold, read the reported gap. A new user choice belongs in the source conversation. When a human-only decision remains, explain that precise choice. A runner error provides no evidence of a successful check.

If an authorized operation genuinely cannot complete, supply its actual attempted operation and result in `blockedAttempts`, tied to the relevant requirement id. Complete the other available work. Tell the owner exactly what was verified, what dependency remains and how work can resume. A checked progress reply carries the pending item into the next turn.

When this instruction is used inside a checker stage, perform the assigned stage only. The outer controller handles delivery. The check applies to replies the surrounding client routes through the runner. [Runtime and input format](../docs/reply-review.md)
