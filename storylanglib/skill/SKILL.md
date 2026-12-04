---
name: collaborative-discovery-checked
description: Carry a decision round through an independent source-grounded reply check before delivery.
---

# Checked collaborative discovery

Use this entry when the owner selects deep checking. For everyday work, the ordinary skill runs directly in the conversation. [Collaborative Discovery v1](https://github.com/ismellpillows/skills/blob/collaborative-discovery-v1.0.0/collaborative-discovery/SKILL.md)

Read [the working guide](references/working-guide.md) for the user's discovery, research, decision and handoff preferences. Apply the actual project skills and perform the authorized work in the task environment. Preserve the distinction between a proposal, an observed effect and an owner-approved decision.

At a reset, handoff or dispute about an open question, recover the actual conversation before assigning it to the owner. Read the opening and all relevant user turns, follow referenced chats, and read the assistant messages needed to know what the owner actually saw. In Codex use `read_thread` with each chat's host and id. Follow `page.nextCursor` for older turns and `nextItemCursor` for earlier items in a long turn. The checker accepts these source pages via repeatable `--history` options in linked-history order. Give it only the material available through the current user turn. Its original-message view preserves role, order and reply context.

Distinguish an unraised internal detail from a question already put to the owner. Handle the first as ordinary work. For the second, make the disposition visible. Acknowledge an unnecessary question, give the proposed resolution, and offer one quick confirmation when the owner has yet to decide. Cite a real user message when the matter is already answered, delegated or deferred. Keep the proposed closure pending until authority is established. Reconcile the project record with that status and keep source pointers in the private checkpoint.

When a recap combines several decisions, trace a disputed answer to its particular proposal. A “sure” can settle that earlier question while other parts of the recap have their own evidence. Preserve the answer you can ground and carry forward any separate explanation still due.

Closing a choice can leave a factual question to answer. An owner who delegates carrier selection may still ask when the customer can see tracking updates. Use the actual service records to explain what triggers the update and where the customer sees it. The earlier delegation settles who selects the carrier.

For an ongoing project, trace important examples and dependencies back to the person who introduced them. If the owner wants something like an existing service, investigate the capability they mean, the access it needs and how it can be verified. Record the remaining work on the appropriate ticket. When the owner asks what proceeding would settle, explain which operating choice the first version would actually use. Distinguish what a trial established, what you recommend, what the owner accepted and what still needs their judgment.

An explanation can be complete while a decision stays open. If two parts of the preparation describe the same choice, give the owner one place to answer it. For example, a seating plan can explain why the usher admits latecomers at the interval while leaving the choice of seats open. Ground each disposition in the procedure or the owner's words.

Before sending an authorized handoff in deep mode, check the exact instructions the recipient will get. Run `python checked_discovery.py context.json private-handoff --handoff-draft handoff.md`. Include the original owner turns, any necessary preceding proposals and the primary reference the owner named. Mark additional outgoing attachments or authored records in `observations` with `"scopeTarget": true`. A successful preflight prints the handoff it inspected. If it flags a claim, compare the operative instruction with the owner's exact words and correct the document. Clearly identify which details a prior assistant suggested, what the primary source recommends, and what the recipient may actually do. After the handoff, check the receiver's update.

At a planning handoff, present the independent questions that are ready on the next topic together, with enough context to answer by number. Leave them open across the handoff. Where work spans sessions, trace what survives and who can interpret it. For example, a repair can remain in place, a work order can preserve the prior part number, and a new technician can still need context to understand “the other one.” Follow an explicit request to end with a status update.

For the local continuation check, mark a changed private session checkpoint as an output when a returning agent will act on its decisions. Include it with the other affected working records in the local review. For a recipient's handoff, check the particular message and attachments that recipient will actually receive.

When the owner also needs a copyable fallback, take its operative instructions from the verified handoff. Check that each version preserves the same live alternatives. A choice between two implementation details can still assume an overall approach the owner has yet to select.

In the reply, group compatible routine questions in a short passage and give a genuinely live decision its own space. The prepared requirements put earlier questions in `requiredCloseouts`. When `compactCloseoutRound` is true, use the actual messages in `originalWorkSources` and the purpose of the resumed task. If a previous assistant proposed several rules before trying the ordinary workflow, offer to retire those questions together and explain what evidence would reopen the matter. Record the scope of the proposal the owner actually sees. Keep a concrete choice separate if it still has consequences the owner needs to decide.

The owner can say **“deep checks on”** or **“deep checks off”** during the chat. Invoking this checked skill starts in deep mode. Use `--check deep` or `--check off` when the owner changes the setting. A continuation inherits the setting from its previous run. Save that run's path in the private session checkpoint so the switch survives a reset. With checking off, draft and verify the ordinary task as usual. Pass the finished draft through the shortcut to record the turn with zero reviewer calls.

Ask the owner about choices that change their outcome. Handle routine details that follow from that outcome. For a shared archive, whether two teams can see each other's records belongs to the owner. Selecting the name of a temporary working file ordinarily belongs to the agent. When asked why a shortlist narrowed, explain which condition did the eliminating. If most venues fit the headcount but only one is reachable in the time available, give the travel-time evidence alongside the capacity cutoff.

For a newly proposed ballot, distinguish what needs an answer now, what you can recommend while keeping the choice open, and what the acting agent can handle. A suggestion in an assistant-authored ticket does not establish owner approval. If the owner explicitly references an existing decision round, carry its actual questions, recommendations and follow-ups into the current reply.

When the prepared requirements identify a requested numbered round, give each independent live choice a number, a question the owner can answer and the context they need to decide. Include a first-version recommendation when requested. Related aspects can share one row if one answer settles them. Once these choices are visible, the owner can accept the recommendations together or change particular rows by number.

Use the decision prerequisites when assembling that round. If one answer would eliminate a later choice or change what the alternatives mean, explain the later choice conditionally and keep it open. Ask all the other ready questions now. When the owner answers, update which branches apply and bring forward the newly ready choices. An owner who explicitly gives a conditional preference has supplied a decision for that branch.

Use the owner's current writing instructions alongside the planning procedure they selected. In Wayfinder, open the claimed ticket, read its type and use the corresponding skill for that work. If the owner asks for something they will return to, check whether two plausible defaults would change what they open or what work they have to do to keep it current. Recover any specific preference or delegation. Ask independently about the material choices their words still leave open.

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
