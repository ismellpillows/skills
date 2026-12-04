# Checked collaborative discovery

Use the [working guide](storylanglib/skill/references/working-guide.md) throughout the chat. It describes how to investigate a request, use Matt Pocock's skills, present decisions, and recover the owner's instructions after a reset. Follow the [checked skill](storylanglib/skill/SKILL.md) to verify a substantive reply before delivering it.

## Starting a chat

Give the agent a link to this page along with your task, for example, “Read this working guide in full and follow it throughout our chat. I want to compare two approaches to our next project.” For a continuing task, include the earlier chat or handoff. The same guide applies across domains.

Deep checking is on when the checked skill is invoked. You can say “deep checks off” or “deep checks on” during the chat. The agent records the setting and carries it into the next turn.

## Running the check

The acting agent handles setup. If starting from a GitHub link, check out this page's revision of the skills repository in a task-private directory. On Windows, use a short checkout path. The Lean compiler can report a missing example when a deeply nested checkout makes its relative include path exceed the Windows path limit. Open the linked guide, checked skill and applicable project skills. Keep a pointer to them in the session checkpoint.

The checker uses Python 3.11 or later. For deep checking, use the Lean toolchain in `storylanglib/lean-toolchain` and a signed-in Codex CLI for the model calls. From the `storylanglib` directory, build the executable and run the local regression suite. A new off-mode turn with a supplied draft uses Python alone.

On Windows x64, the preview ZIP contains the built executable and matching source. Extract it in a task-private directory and follow `StoryLangLib/START-HERE.md`. This skips the Lean installation and build. [Download the tested Windows package](https://github.com/ismellpillows/skills/releases/download/storylanglib-checked-preview-v1/StoryLangLib-reply-checker.zip)

```sh
lake build langlib
python tools/test_reply_gate.py
```

Use the original user and assistant messages and the actual results of the task to prepare the input. The skill explains when to read earlier chats, how to handle a held reply, and how to resume a checked conversation. [Input format and commands](storylanglib/docs/reply-review.md)

## Validation status

This is a development preview. The compiled checker verifies source quotations, decision authority and the text it releases. Language models interpret what the owner meant and whether a reply answers the question. The complete historical behavior test is still open.

The runtime source is derived from StoryLangLib at `47f83439620bb26a1a3cc2b4856161e9207d15c9`. This checkout includes the modified library, the source and examples needed to build its commands, and the checked skill. [Upstream source](https://github.com/kiranandcode/StoryLangLib/tree/47f83439620bb26a1a3cc2b4856161e9207d15c9) · [License](storylanglib/LICENSE)
