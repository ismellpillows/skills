"""One fresh Codex reader or writer with read-only access to the supplied records."""
import json
import ctypes
import os
from pathlib import Path
import queue
import re
import shutil
import subprocess
import tempfile
import threading
import time
import tomllib


def awake_time():
    """Keep a portable-workstation sleep out of the model-call deadline."""
    if os.name == "nt":
        ticks = ctypes.c_ulonglong()
        if ctypes.windll.kernel32.QueryUnbiasedInterruptTime(ctypes.byref(ticks)):
            return ticks.value / 10_000_000
    return time.monotonic()


def record_excerpt(body, arguments):
    """Keep id-only reads intact and preserve original character offsets in excerpts."""
    if not any(key in arguments for key in ("find", "offset", "length")):
        return body, len(body), False
    offset = arguments.get("offset", 0)
    length = arguments.get("length", 2000)
    if type(offset) is not int or not 0 <= offset <= len(body) or type(length) is not int or not 1 <= length <= 8000:
        raise ValueError("Use a source character offset between zero and its length, and request 1–8000 characters.")
    start = offset
    if "find" in arguments:
        needle = arguments["find"]
        if not isinstance(needle, str) or not needle or len(needle) > length:
            raise ValueError("Supply a nonempty literal that fits in the requested excerpt.")
        at = body.find(needle, offset)
        if at < 0:
            raise ValueError("No literal match after that offset. Try another spelling, an offset, or the full id-only read.")
        before_match = min(length // 4, length - len(needle))
        start = max(offset, at - before_match)
    end = min(len(body), start + length)
    excerpt = body[start:end]
    message = {"offset": start, "end": end, "totalCharacters": len(body), "text": excerpt}
    return json.dumps(message, ensure_ascii=False), len(excerpt), True


def search_records(records, arguments):
    """Locate a literal in the caller's record set, retaining original character offsets."""
    query = arguments.get("query")
    if not isinstance(query, str) or not query.strip() or len(query) > 240:
        raise ValueError("Supply a nonempty literal of at most 240 characters.")
    start = arguments.get("start", 0)
    limit = arguments.get("limit", 6)
    if type(start) is not int or start < 0 or type(limit) is not int or not 1 <= limit <= 10:
        raise ValueError("Use a nonnegative result offset and a limit from 1 to 10.")
    ids = arguments.get("ids")
    if ids is not None:
        if not isinstance(ids, list) or any(not isinstance(key, str) or key not in records for key in ids):
            raise ValueError("Search only record ids supplied by the caller.")
        keys = dict.fromkeys(ids)
    else:
        keys = records
    literal = re.compile(re.escape(query), re.IGNORECASE)
    matches = []
    total = 0
    for key in keys:
        body = records[key]
        match = literal.search(body)
        if match is None:
            continue
        if start <= total < start + limit:
            begin = max(0, match.start() - 90)
            end = min(len(body), match.end() + 150)
            matches.append({"id":key,"matchOffset":match.start(),"offset":begin,"end":end,
                            "totalCharacters":len(body),"text":body[begin:end]})
        total += 1
    return {"matchingRecords":total, "matches":matches,
            "nextStart":start + limit if start + limit < total else None}


def record_result(tool, arguments, records, meta):
    usage = meta["recordUsage"]
    try:
        if tool == "search_records":
            results = search_records(records, arguments)
            size = sum(len(row["text"]) for row in results["matches"])
            usage["searchCharacters"] += size
            usage["returnedCharacters"] += size
            meta["recordSearches"].append({"query":arguments["query"], "matchingRecords":results["matchingRecords"],
                                          "returned":[row["id"] for row in results["matches"]]})
            return True, json.dumps(results, ensure_ascii=False)
        if tool != "read_record":
            raise RuntimeError("Unexpected source tool: " + str(tool))
        key = arguments.get("id")
        meta["recordReads"].append(key)
        if not isinstance(key, str) or key not in records:
            return False, "Unknown record id."
        content, size, scoped = record_excerpt(records[key], arguments)
        usage["excerptReads" if scoped else "fullReads"] += 1
        usage["sourceCharacters"] += len(records[key])
        usage["returnedCharacters"] += size
        return True, content
    except ValueError as error:
        return False, str(error)


class SealedDiscoveryAttempt(RuntimeError):
    def __init__(self, tool, thread):
        super().__init__("Discarded an out-of-scope discovery attempt: " + tool)
        self.tool = tool
        self.thread = thread


def ask(instructions, payload, records, schema, model, effort, timeout):
    boundary = ("The calling agent already supplied the allowed task material. When a phrase or subject needs "
                "locating, search_records finds it across those records and returns exact source ids and short excerpts. "
                "Use read_record for further context at a matching offset. Resource discovery, host files, other chats and accounts are outside "
                "this worker. Report a missing source to the caller.")
    try:
        return _ask_once(instructions+"\n"+boundary,payload,records,schema,model,effort,timeout)
    except SealedDiscoveryAttempt as error:
        if not records:
            raise
        # The unsuccessful worker and its output are discarded. The retry is a
        # new sealed session with no dynamic tools, given only the caller's data.
        new_payload=dict(payload,inlineTaskSources=records)
        prompt=instructions+"\nAll authorized source texts are inline in inlineTaskSources. Use their exact keys for citations. This worker has no task tools."
        result,meta=_ask_once(prompt,new_payload,{},schema,model,effort,timeout)
        meta["discardedDiscovery"]={"tool":error.tool,"thread":error.thread,"retry":"new session without dynamic tools"}
        return result,meta


def _ask_once(instructions, payload, records, schema, model, effort, timeout):
    cli = shutil.which("codex.exe" if os.name == "nt" else "codex")
    if not cli:
        raise RuntimeError("Codex CLI is required for the model stages.")
    # Only registration names are needed to switch off inherited integrations.
    home = Path(os.environ.get("CODEX_HOME", Path.home() / ".codex"))
    config = home / "config.toml"
    settings = tomllib.loads(config.read_text(encoding="utf-8")) if config.is_file() else {}
    args = [cli, "app-server", "--stdio", "--enable", "skip_host_skill_discovery"]
    for feature in ("shell_tool unified_exec view_image code_mode computer_use browser_use "
                    "browser_use_external apps memories multi_agent multi_agent_v2 hooks "
                    "plugins remote_plugin skill_search image_generation").split():
        args.extend(["--disable", feature])
    servers = sorted(set(settings.get("mcp_servers", {})) | {"codex_app", "cua_repl"})
    disabled = ",".join(json.dumps(k) + '={enabled=false,command="disabled-reply-tool"}' for k in servers)
    for value in ('permissions.reply.filesystem={":root"="deny"}', 'permissions.reply.network.enabled=false',
                  'default_permissions="reply"', 'agents.enabled=false', 'web_search="disabled"',
                  'project_doc_max_bytes=0', 'mcp_servers={' + disabled + '}'):
        args.extend(["-c", value])
    lookup = {"type": "function", "name": "read_record",
              "description": "Read an exact source record. For a specific fact in a long record, use find with a literal phrase or use a character offset and length. Id alone returns the whole record.",
              "inputSchema": {"type": "object", "properties": {"id": {"type": "string"},
                              "find":{"type":"string"},"offset":{"type":"integer","minimum":0},
                              "length":{"type":"integer","minimum":1,"maximum":8000}},
                              "required": ["id"], "additionalProperties": False}}
    search = {"type":"function","name":"search_records",
              "description":"Find a literal phrase across the supplied records, ignoring case. Each hit gives an original id, offset and short exact excerpt. Use ids to restrict the search to known owner messages or relevant records. Page with nextStart or open a matching source with read_record.",
              "inputSchema":{"type":"object","properties":{"query":{"type":"string","maxLength":240},
                          "ids":{"type":"array","items":{"type":"string"}},
                          "start":{"type":"integer","minimum":0},
                          "limit":{"type":"integer","minimum":1,"maximum":10}},
                          "required":["query"],"additionalProperties":False}}
    large = {key: len(body) for key, body in records.items() if len(body) > 8000}
    if large:
        payload = dict(payload, largeRecordLengths=large)
    with tempfile.TemporaryDirectory(prefix="storylang-reply-") as empty:
        proc = subprocess.Popen(args, cwd=empty, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL, text=True, encoding="utf-8",
                                creationflags=subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0)
        events = queue.Queue()
        def receive():
            try:
                for line in proc.stdout:
                    try:
                        events.put(json.loads(line))
                    except ValueError:
                        continue
            finally:
                events.put(None)
        reader = threading.Thread(target=receive, daemon=True)
        reader.start()
        deadline = awake_time() + timeout
        request_id = 0
        final = None
        meta = {"model": model, "effort": effort, "tier": "default", "recordReads": [], "recordSearches":[],
                "recordUsage":{"fullReads":0,"excerptReads":0,"sourceCharacters":0,"returnedCharacters":0,
                               "searchCharacters":0}}

        def send(message):
            proc.stdin.write(json.dumps(message) + "\n")
            proc.stdin.flush()

        def wait(predicate):
            nonlocal final
            while True:
                try:
                    message = events.get_nowait()
                except queue.Empty:
                    remaining = deadline - awake_time()
                    if remaining <= 0:
                        raise TimeoutError("Codex stage timed out.")
                    try:
                        message = events.get(timeout=min(5, remaining))
                    except queue.Empty:
                        continue
                if message is None:
                    raise RuntimeError("Codex app-server closed its output.")
                method = message.get("method")
                params = message.get("params", {})
                if method and "id" in message:
                    tool = params.get("tool")
                    if method != "item/tool/call" or not records or tool not in ("read_record", "search_records"):
                        raise RuntimeError("Unexpected capability request: " + method)
                    found, content = record_result(tool, params.get("arguments", {}), records, meta)
                    send({"id": message["id"], "result": {"success": found, "contentItems": [
                        {"type": "inputText", "text": content}]}})
                if method in ("item/started", "item/completed"):
                    item = params.get("item", {})
                    if item.get("type") in ("commandExecution", "fileChange", "imageView", "mcpToolCall",
                                            "collabAgentToolCall", "subAgentActivity", "webSearch"):
                        label = item.get("tool") or item.get("name") or ""
                        if item["type"]=="mcpToolCall" and label in ("list_mcp_resources","list_mcp_resource_templates"):
                            raise SealedDiscoveryAttempt(str(label),meta.get("thread",""))
                        raise RuntimeError("Unexpected execution surface: " + item["type"] + (" ("+str(label)+")" if label else ""))
                    if method == "item/completed" and item.get("type") == "agentMessage" and item.get("phase") == "final_answer":
                        final = item.get("text")
                if method == "thread/tokenUsage/updated":
                    meta["tokens"] = params.get("tokenUsage", {}).get("total", {})
                if method == "turn/completed" and params["turn"]["status"] != "completed":
                    raise RuntimeError(str(params["turn"].get("error") or params["turn"]["status"]))
                if predicate(message):
                    return message

        def rpc(method, params):
            nonlocal request_id
            request_id += 1
            send({"id": request_id, "method": method, "params": params})
            response = wait(lambda m: m.get("id") == request_id and "method" not in m)
            if "error" in response:
                raise RuntimeError(f"{method}: {response['error']}")
            return response["result"]

        try:
            rpc("initialize", {"clientInfo": {"name": "storylang_reply", "version": "1"},
                               "capabilities": {"experimentalApi": True}})
            send({"method": "initialized", "params": {}})
            tx = rpc("thread/start", {"cwd": empty, "runtimeWorkspaceRoots": [], "environments": [],
                     "permissions": "reply", "approvalPolicy": "never", "ephemeral": True, "model": model,
                     "serviceTier": "default", "allowProviderModelFallback": False,
                     "config": {"model_reasoning_effort": effort}, "selectedCapabilityRoots": [],
                     "dynamicTools": [lookup, search] if records else [], "developerInstructions": instructions})
            tid = tx["thread"]["id"]
            meta["thread"] = tid
            if (tx["model"] != model or tx.get("reasoningEffort") != effort or tx.get("serviceTier") != "default"
                    or tx["thread"].get("environments") != [] or tx.get("runtimeWorkspaceRoots")
                    or tx.get("instructionSources") or (tx.get("activePermissionProfile") or {}).get("id") != "reply"):
                raise RuntimeError("Unable to verify the requested model and isolated environment.")
            inventory = rpc("mcpServerStatus/list", {"threadId": tid, "limit": 100})
            if inventory.get("nextCursor") or any(server.get(k) for server in inventory["data"]
                                                  for k in ("tools","resources","resourceTemplates")):
                raise RuntimeError("Unexpected inherited MCP capability.")
            turn = rpc("turn/start", {"threadId": tid, "environments": [], "model": model,
                       "effort": effort, "serviceTierForTurn": "default", "outputSchema": schema,
                       "input": [{"type": "text", "text": json.dumps(payload, ensure_ascii=False),
                                  "text_elements": []}]})["turn"]["id"]
            wait(lambda m: m.get("method") == "turn/completed" and m["params"].get("threadId") == tid
                 and m["params"]["turn"]["id"] == turn)
            if final is None:
                raise RuntimeError("Model returned no final structured response.")
            return json.loads(final), meta
        finally:
            proc.stdin.close()
            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
            reader.join(timeout=2)
            proc.stdout.close()
