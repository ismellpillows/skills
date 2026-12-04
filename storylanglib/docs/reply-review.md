# Check a reply before delivery

Use this workflow when a reply needs to carry several decisions and their follow-ups forward. The result is the text printed on standard output. The run directory contains the private drafts, model-call measurements and review receipts.

## Run it

### Check outbound instructions

For a handoff, run the scope check on the message or document before transmitting it. The model compares its operative instructions with the original user messages, the proposals they answered and the relevant project evidence. Lean checks the source roles, the cited passages and the exact document bytes. The preflight has its own receipt in `handoff-checked.json`.

```sh
python checked_discovery.py context.json handoff-review --handoff-draft handoff.md
```

The receipt binds the set of marked outputs as well as their contents. A scope finding based on a short owner answer also cites the original assistant proposal it answered. A private checkpoint can be a marked output in a local continuation review. References remain available as evidence without becoming instructions for the recipient.

For additional records the recipient will act on, provide their actual contents in `observations` with `"scopeTarget": true`. A finding identifies the outgoing passage, the narrower owner instruction and the proposed correction. The caller handles the authorized transfer and checks the receiving side. The final project reply can also return a correction to the acting agent when an authored record broadens the owner's instructions.

### Choose the checking mode

The opt-in skill's `checked_discovery.py` starts in deep mode. The owner can change modes during a chat. The switch is stored in the run directory and restored by `--previous-run`.

```sh
python checked_discovery.py context.json quick-turn --check off --draft draft.md
python checked_discovery.py next.json checked-turn --previous-run quick-turn --check deep
```

An off turn with a supplied draft prints those exact bytes and makes zero model calls. With no draft, it uses one writer. Its `unreviewed.json` records the delivered bytes and context hash. On the next deep turn, prior unchecked text returns as conversation history. Open choices and deferrals from an earlier checked turn still need to be accounted for. The standalone `reply-release` command and the strict `tools/reply_gate.py` entry point always require review.

### Run the strict checker

Use the Lean toolchain pinned in `lean-toolchain`, then build the library with Lake. The controller uses Python 3.11 or later and a signed-in Codex CLI with app-server support. It starts an isolated model session for each stage. The supplied records are the only documents those sessions can open. The default is GPT-6.2 Sol, high reasoning, normal service tier. The CLI checks the effective settings. Model calls use the configured account.

```sh
lake build langlib
python tools/reply_gate.py examples/reply-review/context.json my-private-run --draft examples/reply-review/draft.md
```

Choose a new private directory for each run. Omit `--draft` to generate the first draft after freezing the register. Supply `--guide path/to/SKILL.md` to apply working preferences. `--max-repairs 0` inspects a single draft. The default permits two revisions. The controller writes only an accepted reply to stdout. Exit 1 means substantive gaps remain. Exit 2 means the input, annotation or runtime could not be verified. Look in `held.json` or stderr for the reason.

For recurring collaboration preferences, add `--rules examples/reply-review/discovery-rules.json` or an equivalent rulebook of your own. Each rule names its trigger and exact review duties. The source reader must record whether every rule applies, with source quotations when it does. Lean inserts the applicable duties into the required set unchanged. A working preference cannot supply user authorization. The rulebook travels with a checked continuation.

A rule citation may quote the supplied working guide alongside the conversation or project record that triggers it. The receipt binds the guide text. Evidence for a factual claim still comes from the task records, and approval comes from the owner's words.

For a fresh session continuing the same work, supply just the new messages and the path to the previous release.

```sh
python tools/reply_gate.py examples/reply-review/next.json next-private-run --previous-run my-private-run
```

The controller rechecks the old receipt, joins the actual released reply to its source conversation, and restores the working guide and outstanding decisions. An explicit deferral stays parked until the owner reopens it in a later turn. Each new message needs an id distinct from the old ones. For independent comparisons of drafts on identical inputs, `--ledger-from prior-run` reuses the verified source-only register with the same guide.

## What enters the check

### Original chat history

The acting agent can recover original Codex chats with `read_thread`. Save the response pages privately. Supply one export per chat, with linked predecessor chats first, and put genuinely later turns and project records in the normal context file. Use a `record` for a handoff summary. The import reads the original message types, keeps the owner's words separate from assistant proposals, and associates submitted form answers with their questions. A menu of options supplies no owner assent.

A host with the Codex chat connector can use the supplied collector. It follows both kinds of cursor, keeps delivered conversation items, and removes later visible messages when a cutoff is supplied. The isolated model workers have access only to the resulting task context. [Host-side page collector](../tools/collect_thread_pages.mjs)

```js
const pages = await collectThreadPages(readThread, {hostId, threadId, through: currentUserMessageId});
```

```sh
python checked_discovery.py context.json checked-run --history previous-chat.json --history current-chat.json --draft draft.md
```

To inspect the opening owner ids, coverage and remaining cursors without a model call, run `python tools/reply_history.py previous-chat.json current-chat.json`.

Each export is an object containing `threadId`, `hostId` and `pages`. A page has its requested `cursor` (null on the first turn page) or `itemCursor`, and its `response` from `read_thread`. Supply `through` with the original message id when rebuilding a historical cutoff. The importer discards later messages. If that id is absent it reports the missing cutoff. When older pages are available, deep mode returns their cursors to the acting agent in `needs-history.json` before spending a model call. If an attempted lookup fails, the export can include an `unavailable` entry with the corresponding `kind`, `cursor` and actual `result`. The available evidence remains usable and its coverage is marked partial.

Explicit Codex chat references in an imported user request are carried into the coverage record. If a referenced predecessor chat is missing, the same recovery file gives its host and chat id. The acting agent can fetch it with the existing connector. A genuine connector failure can be recorded in the context's `historyLookupFailures` with the `thread` and actual `result`.

An earlier question and the answer to it have separate sources. A historical closeout needs a quotation from a delivered assistant message. Settling or deferring it needs the owner's applicable words. A bare assent must answer the relevant earlier question or a recorded closeout invitation. The checked reply must visibly acknowledge the question and give its disposition. A proposed closeout also needs a short confirmation passage. A later checked turn restores pending closeouts and their source records.

The prepared plan presents active decisions and quick closeouts separately. Subsidiary details can share a visible closure, while an independently held choice or conditional approval retains its own requirement. Repeating the old alternatives after a closing sentence can hold the draft. A repair may explicitly remove obsolete paragraphs, and the reviewer checks the complete revised text.

The input object contains a `messages` array. Each entry has a stable `id`, a `role` and its exact `text`. Keep user and assistant messages in chronological order. Use the `record` role for relevant project evidence available at the time of the reply. The model can request a record by id. Use the `user` role only for the owner's actual words. Include any earlier numbered decision round that the user is continuing. Leave future corrections and test expectations with the evaluator.

When work has already happened, attach its receipts or changed artifacts in an optional `observations` array. Each entry has a unique id, role `observation` and text. The source reader cannot open these. The writer and reviewer can check claims against them, and the final receipt binds them. On a continuation, old observations become historical records. Reusing a verified register with different observations requires a fresh review of the reply.

1. The source reader identifies what the reply owes the user. Each item has an id, a `question` or `decision` kind, a concrete requirement and one or more source quotations. It also partitions the latest user message into verbatim passages linked to those items. Lean tokenizes the passages and checks that they render back to the owner's full turn in order. The reviewer sees the owner's actual clauses next to each paraphrase. An open item inherited from the previous reply must retain its identity and wording. Use `--prepare-only` to freeze this register before a draft exists.

   When two or more items each have named alternatives, a second source-only reader checks for bundled independent choices or lost hard requirements. It can add a grounded obligation or extend one with alternatives and prerequisites. Lean validates the result before the first writer or draft reviewer sees it.

   The same reader checks who must decide. It can reframe a newly inferred owner choice as work for the agent when an owner quotation supports that interpretation. It retains the question id and the owner's named alternatives. Carried choices, deferrals and conditional approvals are protected from this reassignment. The audit records the reason.

   For a new ballot with several unprotected decisions, an economical source-only reader tries ordinary context-aware defaults. If ownership still needs resolving, the main reader compares those defaults with the proposed ballot. It distinguishes asking for a decision, making a proposal that stays open and handling an incidental detail. A referenced ongoing round retains its registered choices. Both stages work before seeing a draft or its work receipts. A matching verified register can be reused across repairs without repeating this reading.

   After the substantive review of a newly allocated ballot passes, a separate reader examines the actual outgoing questions. It labels each question mark in the exact draft as an owner question, quoted example, explanatory heading or syntax, and identifies explicit invitations to approve several topics together. Lean verifies every ordinal and rejects a question or group approval that puts an agent-handled topic back to the owner. The reader still supplies the interpretation of each passage.

   A recommendation assigned `propose` stays open without a request for approval on this turn. Only an `ask` belongs on the immediate ballot. If a newly written tracker also presents an incidental detail for owner approval, the checker can return the task agent to that record with the matching quotation.
2. A separate reader checks the draft against every item. Each finding supplies its id, status, reason and literal evidence from the draft. An answered factual question can close. A decision may remain open with enough context for the owner to choose. Closing or deferring on the owner's behalf needs a quotation from a user message. A newly discovered obligation holds the draft, extends the register and requires a new review.

   A comparison item also records its materially distinct, source-grounded alternatives. For each one, the reader must cite its positive case and its cost, or cite the explicit reason it is ineligible, equivalent or uncertain. Later reviewers receive the actual objections that prompted the edits, alongside the original requirements.

   Firm eligibility requirements and conditional approvals have explicit prerequisites. StoryLangLib combines their evidence using its three-valued world logic. A confirmed option needs a supported yes on every applicable requirement. Unknowns remain unverified. If no option qualifies, the reply must say so. A conditional decision can close when all conditions are established or when the owner explicitly waives them in a later turn. The quotation giving conditional assent cannot double as evidence that the condition came true.

   A shortlist of options the owner can actually use also needs an access condition. For example, support for a file format can establish technical fit, while availability in the owner's environment establishes whether they can use that implementation.

   Evidence tables are sparse. An omitted condition is unknown. One verified failure excludes an option, and qualification or conditional consent still needs positive evidence for every required condition. The reader can omit rows that would only repeat “unknown.”

   The source reader records an option the owner explicitly removes in `excludedByOwner`, with the affected comparisons and the owner's words. When the owner answers a proposal by reference, the record links to the proposal they actually answered. A reply can report the option as `removed` with its `removalId`. A later request to restore the option changes the scope for that turn. An unsuccessful availability check leaves the option unverified.

   A condition limited to a named route has its source recorded in `onlyFor`. For another route, the reader may mark the condition `inapplicable` with evidence identifying that route. Shared requirements still apply, and every option presented as usable needs affirmative evidence for an applicable access route.

   The source register also records whether this turn asks for a qualifying set. A broad exploration can identify an unverified lead or discuss constraints on a future design. A claim that a candidate actually qualifies still requires evidence. A request for confirmed options additionally requires a clear conclusion when none is verified.

   For a decision round, `decisionPrerequisites` records pairs of choices whose order changes the decision itself. Each entry cites the branching relationship and the open prerequisite. The kernel checks that the graph is acyclic. The numbered round includes the ready choices. A later choice can be explained and carried open while its prerequisite awaits an answer. The checked reading of the next turn determines which choices have become ready.

   The source preparation uses the type of a claimed ticket when the owner has selected Wayfinder and the corresponding procedure is supplied. A current writing instruction can apply alongside it. When Grilling's decision frontier is missing or a reusable deliverable's owner choices were converted to defaults, a focused source reader checks the original task for distinct outcomes and prerequisites. Its judgment is frozen with the source register and reused after task work on the same conversation.
3. StoryLangLib accepts quotations only at matching token boundaries in the actual source or draft. It checks references, rejects duplicate or missing findings, and checks the sequence of review events against its world-state rules. The release event is valid only after all required items are accounted for. An approved deferral is retained across a handoff without requiring a repeated question every turn.
4. On a material gap the writer receives that gap, the current register and the numbered draft blocks. It can replace a block or add text after it. The controller preserves the rest of the draft verbatim. Each revision is read independently. The last step compares the actual bytes with the reviewed draft and emits them only on acceptance.

When a single finding has an invalid citation on an otherwise accounted-for draft, the main reviewer can correct just the affected findings. The controller preserves the other readings on that exact draft and passes the complete receipt back through Lean. A changed draft receives a new review.

The checked skill uses GPT-6 Luna at low effort for a first local text edit affecting one or two ordinary questions or working preferences. Choices, comparisons, verification conditions and mixed structural errors stay with the main model. If a local issue comes back, the main model handles the next repair. The main reviewer checks the whole resulting draft before release. All stages use the normal service tier. Each run's `calls.json` records the model, effort, duration and token counts for each completed stage. Use `--helper-model main` to keep all stages on the primary model.

A reader can also identify a missing action in the actual task environment. StoryLangLib requires a corresponding open gap and a verifiable quotation from the task or its observed state. The controller holds the reply and returns `needs-work.json` to the acting agent at once. That agent checks authority and performs the work in its own environment. The request itself grants no permission. After collecting the result, resubmit with updated observations and reuse the frozen source reading.

If the caller resubmits the identical held draft, conversation, observations, register and review policy, the compiled checker revalidates the existing work request. This repeat uses zero model calls. A change to the supplied reply or evidence starts a fresh review.

For a verified external blocker, supply `blockedAttempts` alongside the observations. Each entry has an `id`, the affected requirement's `item` id, the actual `operation` attempted and the observed `result`. The source reader cannot see them. To release a progress reply on that basis, the reviewer must cite the result for that specific item and the draft's passages explaining the limit and resumption condition. Other work must still pass review. The release record lists the item in `pendingWork` and the checkpoint carries it forward. A claimed success still requires its own evidence.

For a phrase the owner refers back to, `search_records` locates it across the supplied records and returns short excerpts with their original ids and offsets. A worker can limit the search to known owner-message ids, page through results, or use `read_record` to open the surrounding passage. A read by id alone still returns the complete document. Call receipts record the searches and how much source text the worker received.

At the repair limit, a fresh adjudicator can examine up to three remaining semantic objections when all structural checks pass. To overturn the hold it must account for every objection, identify its source anchors and cite the passages already satisfying the request. Lean checks the amended reading again. The original objections and the adjudication stay in the run directory. With `--max-repairs 0` this can review a disputed answer without rewriting it.

The language model supplies the interpretation. Lean establishes the structural facts about that interpretation. A reviewer can still overlook a requirement or mistakenly conclude that a real passage answers it. A receipt binds the exact supplied materials. It assumes the controller and the private run directory are trusted. External facts and claims of completed work need evidence from the caller's task environment. The gate controls replies delivered through this command. Running it requires no changes to global Codex settings.

## Direct use of the library

The deterministic commands work independently of a model account.

```sh
langlib reply-ledger context.json ledger-0.json
langlib reply-check context.json ledger-0.json attempt-0/draft.md attempt-0/receipt.json
langlib reply-release context.json ledger-0.json attempt-0/draft.md attempt-0/receipt.json
```

`reply-check` returns JSON containing `ok`, structured issues, open carry items and parked deferrals. `reply-release` returns the draft bytes on success and writes failure details to stderr otherwise. A receipt contains the exact `context`, `ledger`, `draft` and independent `review`. Any change to the first three invalidates the old reading. A receipt is a local record and has no cryptographic author signature.

The module is `LangLib.Reply`. Its `publish_after_iff` theorem relates a valid sequence ending in publication to a valid review history and an empty pending register. Run `python tools/test_reply_gate.py` after building to exercise the actual CLI and continuation checks.

## See the cost of a run

Run `python tools/review_usage.py PRIVATE_RUN` locally. For a two-phase review, pass both the preparation and reply directories. Include each later checked return if the acting agent had to do more work. Add `--json` for machine-readable totals. The report shows time and model-reported tokens by stage, including held runs. Cached input is a portion of total input. Reasoning tokens are already part of output. The report measures the checker; research by the acting agent and independent development graders have their own receipts.
