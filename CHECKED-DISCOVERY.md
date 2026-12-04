# Collaborative Discovery v1

Use the [everyday skill](collaborative-discovery/SKILL.md) for ordinary chats. It helps the agent investigate before recommending, ask about real choices, remember what you authorized, and verify the result where you will use it. Normal mode needs only the Markdown.

## Start or resume

Paste this into a new chat and replace the last sentence with your task.

> Read this skill in full and follow it throughout our chat, including after a reset. https://github.com/ismellpillows/skills/blob/collaborative-discovery-v1.0.0/collaborative-discovery/SKILL.md
>
> My task is …

For a continuation, add the earlier chat or checkpoint and say where you want to pick up. The agent should recover the original instructions and current state. Carry your working preferences between projects and keep each project's specific design decisions with its records.

Say **“deep checks on for this handoff”** when a mistake about scope, an approval, or an unresolved choice would be expensive. Say **“deep checks on for this chat”** for an extended decision round. **“Deep checks off”** returns to normal. Give the agent the task in either mode. It handles the setup for the checked path.

## What the extra review costs

| Use | Observed extra time | Observed extra tokens |
| --- | ---: | ---: |
| Normal guide, first read on a simple task | Median **2.8 seconds** across 5 matched pairs, range 2.1–5.8 s | Median **12.9k** total, range 12.9k–24.3k. The median differences were 1.7k uncached input, 11.1k cached input, and 57 output tokens. |
| Deep checker, one privacy decision in the v1 Windows package | **1.7 minutes**, 4 model calls | **162k** total, comprising 79.4k uncached input, 78.6k cached input, and 4.2k output. It repaired a draft that had selected a setting the owner wanted to choose. |
| Deep checker, one successful multi-source comparison | **24.6 minutes**, 9 model calls | **2.16M** total, comprising 527k uncached input, 1.56M cached input, and 69k output. The agent's initial research and drafting took a separate 7.4 minutes. |

The normal-mode comparison used fresh, isolated Sol high chats at the default service tier. Each pair got the same arithmetic, workspace and tools. One chat in each pair was asked to read the guide. All ten answers were correct. The guide itself is approximately 1,424 tokens using the public `o200k_base` encoding. Opening a file adds a tool round trip and can replay earlier context. Subsequent turns can use the guide already in context. Fetch time, chat length, caching and the task's own research will change your numbers.

The next invocation of the v1 package resumed the privacy decision after the owner chose a setting. Drafting and checking that follow-up used three calls, 75 seconds and 122k tokens in the same test.

Across **nine completed** original-history replays on a preceding checker build, the median was **11 checker calls, 24.6 minutes, and 3.63M model-counted tokens**. The observed ranges were 2–26 calls, 1.1–68.3 minutes, and 92k–16.58M tokens. Five replies were released and four were held. A tenth run ended at an account usage limit and was excluded from the timing sample. Including extra task-agent time after a hold brought the upper end to 70.6 minutes. These deliberately difficult cases describe what a long decision round can cost.

About one third of checker model time in that sample went to reading the original request and preparing the decisions. The other two thirds went to reviewing sources and drafts, checking authority, and making repairs. About 83% of input was served from cache. Independent development grading and the initial task work are outside those checker totals. Normal mode launches zero separate checker roles.

## Run the optional checker

The agent needs Python 3.11 or later and a signed-in Codex CLI for deep review. On Windows x64 the release ZIP contains the matching executable, source and licenses. Extract it to a short, task-private path and open the `StoryLangLib` directory. For a source build on another platform, use the pinned Lean toolchain in `storylanglib/lean-toolchain` and run `lake build langlib`. [Windows package](https://github.com/ismellpillows/skills/releases/download/collaborative-discovery-v1.0.0/StoryLangLib-reply-checker.zip) · [Checked skill](storylanglib/skill/SKILL.md)

The caller provides the applicable conversation, actual task records and a private draft. These commands exercise the public interface and show where a run spent its tokens.

```sh
python tools/test_reply_gate.py
python checked_discovery.py examples/reply-review/context.json private-run --draft examples/reply-review/draft.md
python tools/review_usage.py private-run
```

For a two-phase check, pass the preparation and reply directories to the usage tool. Add any later checked returns. It reads local receipts and reports uncached input, cached input and output separately. The provider's pricing or plan determines the charge. [Input format, continuation and limits](storylanglib/docs/reply-review.md)

Deep checking applies to replies routed through the runner. Models interpret the owner's meaning. The compiled checker verifies recorded evidence and the bytes it releases. Development trials found both incomplete answers that passed and usable answers that were held. The acting agent still owns the answer and should report a missing source, usage limit or hold clearly.

The optional engine extends StoryLangLib. The Windows build receipt identifies the modified source as `4ad8430d2c9852a8a93fa4ae3059438d8ead50cb`. The release includes the source, upstream license and a patch against the pinned upstream revision. [Original StoryLangLib](https://github.com/kiranandcode/StoryLangLib/tree/47f83439620bb26a1a3cc2b4856161e9207d15c9) · [Source patch](https://github.com/ismellpillows/skills/releases/download/collaborative-discovery-v1.0.0/StoryLangLib-reply-checker.patch)
