/** Collect original, delivered messages through an authorized read_thread callback. */
export async function collectThreadPages(readThread, {threadId, hostId, through = "", turnIds}) {
  const exportData = {threadId, hostId, through, pages: [], unavailable: [], redactions: 0};
  const selected = turnIds ? new Set(turnIds) : null;
  const newestFirst = [];
  const decoded = (result) => {
    if (result?.isError) throw new Error(result.content?.[0]?.text || "Chat lookup failed");
    return result?.content ? JSON.parse(result.content[0].text) : result;
  };
  const cleanText = (text) => {
    let value = String(text ?? "");
    const replace = (pattern, replacement) => {
      value = value.replace(pattern, () => { exportData.redactions++; return replacement; });
    };
    replace(/\b(?:sk-proj-[A-Za-z0-9_-]{16,}|gh[op]_[A-Za-z0-9]{16,})\b/g, "[redacted credential]");
    if (/device|sign.in|authori[sz]ation code/i.test(value)) {
      replace(/\b[A-Z0-9]{4,6}-[A-Z0-9]{4,6}\b/g, "[redacted device code]");
    }
    return value;
  };
  const visible = (items) => items.flatMap((item) => {
    if (item.type === "userMessage") return [{type:item.type,id:item.id,
      content:(item.content ?? []).filter(c => c.type === "text").map(c => ({type:"text",text:cleanText(c.text)}))}];
    if (item.type === "agentMessage" && (!item.phase || ["commentary","final_answer"].includes(item.phase))) {
      return [{type:item.type,id:item.id,phase:item.phase,text:cleanText(item.text)}];
    }
    if (["mcpToolCall","dynamicToolCall","requestUserInput"].includes(item.type) &&
        (["request_user_input","request_user_input_async"].includes(item.tool ?? item.name) || item.type === "requestUserInput")) {
      return [{type:item.type,id:item.id,tool:item.tool ?? item.name,status:item.status,
               arguments:item.arguments ?? item.params ?? {questions:item.questions ?? []}}];
    }
    return [];
  });
  const identity = {hostId,threadId,maxOutputCharsPerItem:20000};
  let cursor = null;
  const visitedTurns = new Set();
  do {
    if (visitedTurns.has(cursor)) throw new Error("Cyclic turn cursor");
    visitedTurns.add(cursor);
    let page;
    try {
      page = decoded(await readThread({...identity,...(cursor ? {cursor} : {}),turnLimit:10,itemLimit:24}));
    } catch (error) {
      if (cursor === null) throw error;
      exportData.unavailable.push({kind:"turns",cursor,result:cleanText(error.message)});
      break;
    }
    if (page.thread.id !== threadId) throw new Error("Wrong chat returned");
    const safePage = {thread:{id:threadId,hostId:page.thread.hostId ?? hostId},
                      page:{nextCursor:page.page.nextCursor ?? null},turns:[]};
    exportData.pages.push({cursor,response:safePage});
    for (const turn of page.turns) {
      if (selected && !selected.has(turn.id)) continue;
      const safe = {id:turn.id,items:visible(turn.items ?? []),nextItemCursor:turn.nextItemCursor ?? null};
      safePage.turns.push(safe);
      const chunks = [safe];
      let itemCursor = safe.nextItemCursor;
      const seenItems = new Set();
      while (itemCursor) {
        if (seenItems.has(itemCursor)) throw new Error("Cyclic item cursor");
        seenItems.add(itemCursor);
        let older;
        try {
          older = decoded(await readThread({...identity,itemCursor,itemLimit:100}));
        } catch (error) {
          exportData.unavailable.push({kind:"items",cursor:itemCursor,turn:turn.id,result:cleanText(error.message)});
          break;
        }
        if (older.threadId !== threadId || older.turnId !== turn.id) throw new Error("Wrong chat item page returned");
        const chunk = {threadId,turnId:turn.id,items:visible(older.items ?? []),nextItemCursor:older.nextItemCursor ?? null};
        exportData.pages.push({itemCursor,response:chunk});
        chunks.push(chunk);
        itemCursor = chunk.nextItemCursor;
      }
      newestFirst.push(chunks);
    }
    cursor = safePage.page.nextCursor;
  } while (cursor);
  if (through) {
    let found = false;
    for (const chunks of newestFirst.reverse()) {
      for (const chunk of chunks.reverse()) {
        chunk.items = chunk.items.filter(item => {
          if (found) return false;
          if (item.id === through) found = true;
          return true;
        });
      }
    }
    if (!found) throw new Error("The requested cutoff was not recovered");
  }
  return exportData;
}
