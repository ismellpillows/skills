import Lean.Data.Json
import LangLib.Token
import LangLib.Diff
import LangLib.World.Domain

/-! A source-grounded reading of a reply. A reader identifies obligations in the
prior conversation. A separate reader interprets the draft. The kernel checks
their anchors and permits release only after every obligation is discharged. -/

namespace LangLib.Reply
open Lean LangLib.World

private def optionalList {α : Type} [FromJson α] (j : Json) (key : String) : Except String (List α) :=
  match j.getObjVal? key with
  | .error _ => pure []
  | .ok value => fromJson? value

structure Message where
  id : String
  role : String
  text : String
  scopeTarget : Bool := false
  deriving BEq

instance : FromJson Message where
  fromJson? j := do
    let marked ← match j.getObjVal? "scopeTarget" with
      | .ok v => fromJson? (α := Bool) v
      | .error _ => pure false
    return ⟨← j.getObjValAs? String "id", ← j.getObjValAs? String "role", ← j.getObjValAs? String "text", marked⟩

instance : ToJson Message where
  toJson m := Json.mkObj ([("id",toJson m.id),("role",toJson m.role),("text",toJson m.text)] ++
    if m.scopeTarget then [("scopeTarget",toJson true)] else [])

structure Anchor where
  source : String
  quote : String
  deriving BEq, FromJson, ToJson

structure Alternative where
  id : String
  name : String
  source : Anchor
  deriving BEq, FromJson, ToJson

/-- A firm prerequisite for qualification, or a condition on the owner's assent. -/
structure Guard where
  id : String
  purpose : String
  test : String
  source : Anchor
  onlyFor : List Anchor := []
  deriving BEq

instance : FromJson Guard where
  fromJson? j := do
    return ⟨← j.getObjValAs? String "id", ← j.getObjValAs? String "purpose", ← j.getObjValAs? String "test",
      ← j.getObjValAs? Anchor "source", ← optionalList j "onlyFor"⟩

instance : ToJson Guard where
  toJson g := Json.mkObj ([("id",toJson g.id),("purpose",toJson g.purpose),("test",toJson g.test),
    ("source",toJson g.source)] ++ if g.onlyFor.isEmpty then [] else [("onlyFor",toJson g.onlyFor)])

/-- An option the owner explicitly removed from the current comparison. -/
structure OwnerExclusion where
  id : String
  items : List String
  subject : String
  owner : Anchor
  referent : List Anchor
  deriving BEq, FromJson, ToJson

structure Need where
  id : String
  kind : String
  need : String
  sources : List Anchor
  alternatives : List Alternative := []
  guards : List Guard := []
  usable : Bool := false
  qualifyingSet : Option Bool := none
  deriving BEq

instance : ToJson Need where
  toJson n := Json.mkObj ([("id",toJson n.id),("kind",toJson n.kind),("need",toJson n.need),
    ("sources",toJson n.sources),("alternatives",toJson n.alternatives),("guards",toJson n.guards),
    ("usable",toJson n.usable)] ++ match n.qualifyingSet with
      | some q => [("qualifyingSet",toJson q)]
      | none => [])

instance : FromJson Need where
  fromJson? j := do
    let usable ← match j.getObjVal? "usable" with
      | .ok value => fromJson? (α := Bool) value
      | .error _ => pure false
    let qualifyingSet ← match j.getObjVal? "qualifyingSet" with
      | .ok value => fromJson? (α := Option Bool) value
      | .error _ => pure none
    return ⟨← j.getObjValAs? String "id", ← j.getObjValAs? String "kind", ← j.getObjValAs? String "need",
      ← j.getObjValAs? (List Anchor) "sources", ← optionalList j "alternatives", ← optionalList j "guards", usable, qualifyingSet⟩

structure Deferral where
  item : Need
  authority : List Anchor
  deriving BEq, FromJson, ToJson

structure Duty where
  id : String
  requirement : String
  deriving BEq, FromJson, ToJson

structure WorkingRule where
  id : String
  trigger : String
  duties : List Duty
  deriving BEq, FromJson, ToJson

/-- An actual attempted task operation and the caller-observed reason it could not complete. -/
structure BlockedAttempt where
  id : String
  item : String
  operation : String
  result : String
  deriving BEq, FromJson, ToJson

structure HistoryOrigin where
  id : String
  thread : String
  turn : String
  item : String
  role : String
  replyTo : String
  deriving BEq, FromJson, ToJson

structure HistoryLookup where
  thread : String
  kind : String
  locator : String
  result : String
  deriving BEq, FromJson, ToJson

structure ChatReference where
  thread : String
  host : String
  deriving BEq, FromJson, ToJson

structure HistoryCoverage where
  thread : String
  host : String
  through : String
  fromBeginning : Bool
  openingOwner : String
  ownerCount : Nat
  references : List ChatReference := []
  deriving BEq, ToJson

instance : FromJson HistoryCoverage where
  fromJson? j := do
    return ⟨← j.getObjValAs? String "thread", ← j.getObjValAs? String "host", ← j.getObjValAs? String "through",
      ← j.getObjValAs? Bool "fromBeginning", ← j.getObjValAs? String "openingOwner", ← j.getObjValAs? Nat "ownerCount",
      ← optionalList j "references"⟩

/-- An earlier question that actually reached the owner, and its proposed or verified disposition. -/
structure Closeout where
  id : String
  raised : Anchor
  resolution : String
  state : String
  owner : List Anchor
  covers : List String := []
  deriving BEq

instance : ToJson Closeout where
  toJson c := Json.mkObj ([("id",toJson c.id),("raised",toJson c.raised),("resolution",toJson c.resolution),
    ("state",toJson c.state),("owner",toJson c.owner)] ++ if c.covers.isEmpty then [] else [("covers",toJson c.covers)])

instance : FromJson Closeout where
  fromJson? j := do
    return ⟨← j.getObjValAs? String "id", ← j.getObjValAs? Anchor "raised", ← j.getObjValAs? String "resolution",
      ← j.getObjValAs? String "state", ← j.getObjValAs? (List Anchor) "owner", ← optionalList j "covers"⟩

structure CloseoutPrompt where
  id : String
  invitation : Anchor
  deriving BEq, FromJson, ToJson

structure Context where
  messages : List Message
  carry : List Need := []
  deferred : List Deferral := []
  observations : List Message := []
  rules : List WorkingRule := []
  workingGuide : String := ""
  blockedAttempts : List BlockedAttempt := []
  historyOrigins : List HistoryOrigin := []
  historyCoverage : List HistoryCoverage := []
  previousCloseouts : List Closeout := []
  closeoutPrompts : List CloseoutPrompt := []
  historyLookupResults : List HistoryLookup := []
  deriving BEq, ToJson

instance : FromJson Context where
  fromJson? j := do
    let guide ← match j.getObjVal? "workingGuide" with
      | .ok value => fromJson? (α := String) value
      | .error _ => pure ""
    return ⟨← j.getObjValAs? (List Message) "messages", ← optionalList j "carry",
      ← optionalList j "deferred", ← optionalList j "observations", ← optionalList j "rules", guide,
      ← optionalList j "blockedAttempts", ← optionalList j "historyOrigins", ← optionalList j "historyCoverage",
      ← optionalList j "previousCloseouts", ← optionalList j "closeoutPrompts", ← optionalList j "historyLookupResults"⟩

/-- A source reader partitions the latest user turn. The original owner wording
remains attached to the obligations even when the paraphrase is incomplete. -/
structure RequestPart where
  text : String
  items : List String
  deriving BEq, FromJson, ToJson

structure Application where
  rule : String
  applies : Bool
  sources : List Anchor
  reason : String
  deriving BEq, FromJson, ToJson

structure Presentation where
  id : String
  mode : String
  basis : Anchor
  deriving BEq, FromJson, ToJson

structure OwnerDirection where
  item : String
  owner : Anchor
  deriving BEq, FromJson, ToJson

/-- A later decision changes meaning or disappears under different answers to an earlier one. -/
structure DecisionPrerequisite where
  dependent : String
  prerequisite : String
  firstBranch : String
  otherBranch : String
  relationship : Anchor
  stillOpen : Anchor
  deriving BEq, FromJson, ToJson

structure Ledger where
  items : List Need
  lastTurn : List RequestPart := []
  applications : List Application := []
  presentation : List Presentation := []
  closeouts : List Closeout := []
  ownerDirections : List OwnerDirection := []
  currentExplanations : List String := []
  ownerRound : Option Anchor := none
  excludedByOwner : List OwnerExclusion := []
  decisionPrerequisites : List DecisionPrerequisite := []
  deriving BEq, ToJson

instance : FromJson Ledger where
  fromJson? j := do
    let round ← match j.getObjVal? "ownerRound" with
      | .ok v => fromJson? (α := Option Anchor) v
      | .error _ => pure none
    return ⟨← j.getObjValAs? (List Need) "items", ← optionalList j "lastTurn",
      ← optionalList j "applications", ← optionalList j "presentation", ← optionalList j "closeouts",
      ← optionalList j "ownerDirections", ← optionalList j "currentExplanations", round, ← optionalList j "excludedByOwner",
      ← optionalList j "decisionPrerequisites"⟩

structure OptionReading where
  id : String
  status : String
  gain : String
  cost : String
  qualification : String
  deriving FromJson, ToJson

structure FactReading where
  id : String
  truth : String
  support : List Anchor
  deriving FromJson, ToJson

structure CandidateReading where
  name : String
  status : String
  passage : String
  checks : List FactReading
  removalId : String := ""
  deriving ToJson

instance : FromJson CandidateReading where
  fromJson? j := do
    let id ← match j.getObjVal? "removalId" with
      | .ok value => fromJson? (α := String) value
      | .error _ => pure ""
    return ⟨← j.getObjValAs? String "name", ← j.getObjValAs? String "status",
      ← j.getObjValAs? String "passage", ← j.getObjValAs? (List FactReading) "checks", id⟩

structure Finding where
  id : String
  status : String
  quotes : List String
  authority : List Anchor
  reason : String
  tradeoffs : List OptionReading := []
  conditions : List FactReading := []
  candidates : List CandidateReading := []
  noneVerified : Option String := none
  deriving ToJson

instance : FromJson Finding where
  fromJson? j := do
    let noneVerified ← match j.getObjVal? "noneVerified" with
      | .ok value => fromJson? (α := Option String) value
      | .error _ => pure none
    return ⟨← j.getObjValAs? String "id", ← j.getObjValAs? String "status", ← j.getObjValAs? (List String) "quotes",
      ← j.getObjValAs? (List Anchor) "authority", ← j.getObjValAs? String "reason", ← optionalList j "tradeoffs",
      ← optionalList j "conditions", ← optionalList j "candidates", noneVerified⟩

structure WorkRequest where
  item : String
  action : String
  evidence : Anchor
  deriving FromJson, ToJson

structure BlockedReading where
  item : String
  attempt : Anchor
  limitPassage : String
  resumePassage : String
  deriving FromJson, ToJson

/-- An independent reading of the addressee and subject of one question mark in a reply. -/
structure OutgoingQuestion where
  number : Nat
  audience : String
  topics : List String
  reason : String
  deriving FromJson, ToJson

structure GroupApproval where
  passage : String
  topics : List String
  questionNumbers : List Nat := []
  deriving ToJson

instance : FromJson GroupApproval where
  fromJson? j := do
    return ⟨← j.getObjValAs? String "passage", ← optionalList j "topics", ← optionalList j "questionNumbers"⟩

structure CloseoutPassage where
  id : String
  acknowledgement : String
  disposition : String
  confirmation : String
  restaged : List String := []
  deriving ToJson

instance : FromJson CloseoutPassage where
  fromJson? j := do
    return ⟨← j.getObjValAs? String "id", ← j.getObjValAs? String "acknowledgement", ← j.getObjValAs? String "disposition",
      ← j.getObjValAs? String "confirmation", ← optionalList j "restaged"⟩

structure RoundPrompt where
  label : String
  passage : String
  topics : List String
  deriving FromJson, ToJson

structure Reading where
  findings : List Finding
  unlisted : List Need
  work : List WorkRequest := []
  blockers : List BlockedReading := []
  questions : List OutgoingQuestion := []
  groupApprovals : List GroupApproval := []
  ballotInspected : Bool := false
  closeoutPassages : List CloseoutPassage := []
  roundPrompts : List RoundPrompt := []
  deriving ToJson

instance : FromJson Reading where
  fromJson? j := do
    let scanned ← match j.getObjVal? "ballotInspected" with
      | .ok value => fromJson? (α := Bool) value
      | .error _ => pure false
    return ⟨← j.getObjValAs? (List Finding) "findings", ← j.getObjValAs? (List Need) "unlisted",
      ← optionalList j "work", ← optionalList j "blockers", ← optionalList j "questions",
      ← optionalList j "groupApprovals", scanned, ← optionalList j "closeoutPassages", ← optionalList j "roundPrompts"⟩

/-- The controller seals exactly what the independent reader saw. Exact equality
also catches a changed draft with all of the old quoted passages still intact. -/
structure Receipt where
  context : Context
  ledger : Ledger
  draft : String
  review : Reading
  deriving FromJson, ToJson

structure Issue where
  code : String
  item : String
  detail : String
  deriving ToJson

structure State where
  pending : List String
  deriving DecidableEq, Repr

inductive Event where
  | account (id : String)
  | publish
  deriving DecidableEq, Repr

instance : Domain State Event where
  ok w
    | .account id => w.pending.contains id
    | .publish => w.pending.isEmpty
  step w
    | .account id => ⟨w.pending.erase id⟩
    | .publish => w
  why w
    | .account id => s!"unexpected second or unknown finding for {id}"
    | .publish => "still open: " ++ ", ".intercalate w.pending

instance : Perceive State Event := Perceive.none

/-- Releasing at a given state requires an empty pending register. -/
theorem publish_iff_empty (w : State) :
    Valid w [Event.publish] ↔ w.pending = [] := by
  rw [← validB_iff]
  simp [validB, Domain.ok, Invariant.holds]

theorem publish_after_iff (w : State) (events : List Event) :
    Valid w (events ++ [Event.publish]) ↔ Valid w events ∧ (run w events).pending = [] := by
  rw [valid_append, publish_iff_empty]

private def present (s : String) := !s.trimAscii.isEmpty

private def anchored (ctx : Context) (a : Anchor) (ownerOnly := false) :=
  ctx.messages.any fun m => m.id == a.source && (!ownerOnly || m.role == "user") && containsTokenQuote m.text a.quote

private def fromGuide (ctx : Context) (a : Anchor) :=
  a.source == "workingGuide" && !(ctx.messages.any (·.id == a.source)) && containsTokenQuote ctx.workingGuide a.quote

private def fromAssistant (ctx : Context) (a : Anchor) :=
  ctx.messages.any fun m => m.id == a.source && m.role == "assistant" && containsTokenQuote m.text a.quote

private def isBareAssent (s : String) : Bool :=
  let compact := String.ofList (s.toLower.toList.filter Char.isAlpha)
  ["ok","okay","yes","yep","sure","agreed","approved","goahead","thatworks","soundsgood","yestoall"].contains compact

private def precedingAssistantId (ctx : Context) (ownerId : String) : Option String := Id.run do
  let origin := ctx.historyOrigins.find? (·.id == ownerId)
  let prior := (ctx.messages.takeWhile (·.id != ownerId)).reverse.find? (fun m => m.role == "assistant" &&
    origin.all (fun o => ctx.historyOrigins.any (fun older => older.id == m.id && older.thread == o.thread)))
  if let some o := origin then
    if !o.replyTo.isEmpty then return some o.replyTo
  return prior.map (·.id)

private def supportedOwnerAnswer (ctx : Context) (c : Closeout) (a : Anchor) : Bool := Id.run do
  if !anchored ctx a true then return false
  let some msg := ctx.messages.find? (·.id == a.source) | return false
  if !isBareAssent msg.text && !isBareAssent a.quote then return true
  let target := precedingAssistantId ctx a.source
  return target == some c.raised.source ||
    ctx.closeoutPrompts.any (fun p => p.id == c.id && fromAssistant ctx p.invitation &&
      (target == some p.invitation.source || (ctx.messages.find? (fun m => some m.id == target)).any (fun preceding =>
        preceding.role == "assistant" && ctx.messages.any (fun sent => sent.id == p.invitation.source && sent.text == preceding.text))))

private def duplicates (ids : List String) : List String :=
  (ids.filter fun id => ids.count id > 1).eraseDups

private def supportedExclusion (ctx : Context) (x : OwnerExclusion) : Bool :=
  anchored ctx x.owner true && present x.subject && match x.referent with
    | [] => containsTokenQuote x.owner.quote x.subject
    | [earlier] => fromAssistant ctx earlier && precedingAssistantId ctx x.owner.source == some earlier.source &&
        ctx.messages.findIdx (·.id == earlier.source) < ctx.messages.findIdx (·.id == x.owner.source) &&
        containsTokenQuote earlier.quote x.subject
    | _ => false

private def sameRegisteredNeed (a b : Need) : Bool :=
  let effective := fun (n : Need) =>
    if n.guards.any (fun g => g.purpose == "eligibility" || g.purpose == "access")
    then n.qualifyingSet.getD true else false
  { a with qualifyingSet := some (effective a) } == { b with qualifyingSet := some (effective b) }

private def needIssues (ctx : Context) (n : Need) : List Issue := Id.run do
  let mut out := []
  let inOwnerScope := n.sources.any (anchored ctx · true)
  -- Task work can reveal a factual option or prerequisite under an existing
  -- user request. A new project note cannot give itself decision authority.
  let factual := fun a : Anchor => anchored ctx a || (inOwnerScope && ctx.observations.any (fun m =>
    m.role == "observation" && m.id == a.source && containsTokenQuote m.text a.quote))
  if !present n.id || n.id.startsWith "@rule/" || !present n.need || !(["question", "decision"].contains n.kind) then
    out := [⟨"invalid-item", n.id, "supply an id, a requirement and a question/decision kind"⟩]
  if !(n.sources.any (anchored ctx ·)) then
    out := out ++ [⟨"missing-source", n.id, "ground this requirement in the current conversation or project record"⟩]
  for a in n.sources do
    if !factual a && !fromGuide ctx a then
      out := out ++ [⟨"source-quote", n.id, s!"unmatched quote in {a.source}: {a.quote}"⟩]
  for id in duplicates (n.alternatives.map (·.id)) do
    out := out ++ [⟨"duplicate-option", n.id, id⟩]
  for alt in n.alternatives do
    if !present alt.id || !present alt.name || !factual alt.source then
      out := out ++ [⟨"invalid-option", n.id, s!"name and ground alternative {alt.id} in the prior record"⟩]
  for id in duplicates (n.guards.map (·.id)) do out := out ++ [⟨"duplicate-guard", n.id, id⟩]
  for g in n.guards do
    if !g.onlyFor.isEmpty && (g.purpose == "authorization" || !(g.onlyFor.all (fun a =>
        (ctx.messages ++ ctx.observations).any (fun m => m.id == a.source && m.role != "assistant" &&
          containsTokenQuote m.text a.quote)))) then
      out := out ++ [⟨"invalid-guard-scope",n.id,s!"ground the limited applicability of {g.id} in an independent source"⟩]
    if !present g.id || !present g.test || !(["eligibility","access","authorization"].contains g.purpose) ||
        (g.purpose == "authorization" && n.kind != "decision") ||
        !(if g.purpose == "authorization" then anchored ctx g.source true else factual g.source) then
      out := out ++ [⟨"invalid-guard", n.id, s!"ground prerequisite {g.id} in its source"⟩]
  if n.usable && !(n.guards.any (·.purpose == "access")) then
    out := out ++ [⟨"missing-access", n.id, "a usable option needs a path to obtain or exercise it in the owner's setting"⟩]
  if n.usable && n.qualifyingSet == some false then
    out := out ++ [⟨"qualifying-set",n.id,"a request for confirmed usable options needs a verified-set conclusion"⟩]
  return out

/-- The same three truth values as the upstream story domains. -/
def requiredState : List Tri → Tri
  | [] => .yes
  | h :: t => h.and (requiredState t)

theorem confirmed_iff_all_yes (xs : List Tri) : requiredState xs = .yes ↔ ∀ x ∈ xs, x = .yes := by
  induction xs with
  | nil => simp [requiredState]
  | cons h t ih =>
    have both (a b : Tri) : a.and b = .yes ↔ a = .yes ∧ b = .yes := by
      cases a <;> cases b <;> decide
    simp [requiredState, both, ih]

private def facts (ctx : Context) (n : Need) (required : List Guard) (readings : List FactReading) (perCandidate := false) :
    Tri × List Issue := Id.run do
  let mut values := []
  let mut issues := []
  for r in readings do
    if !(required.any (·.id == r.id)) then issues := issues ++ [⟨"unknown-guard", n.id, r.id⟩]
  for g in required do
    match readings.filter (·.id == g.id) with
    | [r] =>
      let backed := !r.support.isEmpty && r.support.all (fun a =>
        (ctx.messages ++ ctx.observations).any fun m => m.id == a.source && m.role != "assistant" &&
          (if g.purpose == "authorization" && a.source == g.source.source then
            (m.text.splitOn g.source.quote).any (containsTokenQuote · a.quote)
           else containsTokenQuote m.text a.quote))
      match r.truth with
      | "yes" | "no" =>
        if !backed then issues := issues ++ [⟨"fact-source", n.id, s!"cite independent evidence for {g.id}, or mark it unknown"⟩]
        values := (if r.truth == "yes" then Tri.yes else .no) :: values
      | "unknown" =>
        if !r.support.isEmpty && !backed then issues := issues ++ [⟨"fact-source", n.id, g.id⟩]
        values := Tri.unknown :: values
      | "inapplicable" =>
        if !perCandidate || g.onlyFor.isEmpty || g.purpose == "authorization" || !backed ||
            !(r.support.any (fun a => !g.onlyFor.contains a)) then
          issues := issues ++ [⟨"guard-applicability", n.id, s!"show why this candidate is outside the registered scope of {g.id}"⟩]
          values := Tri.unknown :: values
      | "waived" =>
        let original := ctx.messages.findIdx (·.id == g.source.source)
        if g.purpose != "authorization" || r.support.isEmpty ||
            !(r.support.all fun a => anchored ctx a true && original < ctx.messages.findIdx (·.id == a.source)) then
          issues := issues ++ [⟨"waiver-source", n.id, s!"cite later owner authorization for waiving {g.id}"⟩]
      | _ => issues := issues ++ [⟨"invalid-fact", n.id, g.id⟩]
    | [] => values := Tri.unknown :: values
    | _ =>
      values := Tri.unknown :: values
      issues := issues ++ [⟨"guard-finding", n.id, s!"supply at most one evidence state for {g.id}"⟩]
  return (requiredState values,issues)

private def guardIssues (ctx : Context) (draft : String) (n : Need) (f : Finding)
    (exclusions : List OwnerExclusion) : List Issue := Id.run do
  if f.status == "gap" || f.status == "blocked" then return []
  let auth := n.guards.filter (·.purpose == "authorization")
  let filters := n.guards.filter (fun g => g.purpose == "eligibility" || g.purpose == "access")
  -- A factual constraint can describe the design being explained without
  -- qualifying a purchase candidate or satisfying an owner's condition.
  let isDesignFact := fun a : FactReading => n.qualifyingSet == some false && !n.usable && filters.any (·.id == a.id)
  let (approved, errs) := facts ctx n auth (f.conditions.filter (fun a => !isDesignFact a))
  let (_, designErrors) := facts ctx n filters (f.conditions.filter isDesignFact)
  let mut issues := errs ++ designErrors
  if f.status == "closed" && approved != .yes then
    issues := issues ++ [⟨"gap", n.id, "the draft closes a choice with an unmet or unverified owner condition"⟩]
  if f.status == "deferred" then return issues
  if filters.isEmpty && exclusions.isEmpty && !(f.candidates.any (fun c => c.status == "removed" || present c.removalId)) then
    return issues
  for id in duplicates (f.candidates.map (·.name)) do issues := issues ++ [⟨"duplicate-candidate",n.id,id⟩]
  for c in f.candidates do
    if !present c.name || !containsTokenQuote draft c.passage then
      issues := issues ++ [⟨"candidate-passage", n.id, "cite the draft's actual disposition for each candidate"⟩]
    let (verified, errors) := facts ctx n filters c.checks true
    issues := issues ++ errors
    let hasAccess := filters.any (fun g => g.purpose == "access" && c.checks.any (fun r => r.id == g.id && r.truth == "yes"))
    let state := if n.usable && verified == .yes && !hasAccess then Tri.unknown else verified
    let warranted := match state with | .yes => "qualifies" | .no => "excluded" | .unknown => "unverified"
    if c.status == "removed" || present c.removalId then
      let source := exclusions.find? (·.id == c.removalId)
      if c.status != "removed" || !(source.any (fun x => containsTokenQuote c.passage.toLower x.subject.toLower ||
          c.name.toLower == x.subject.toLower)) then
        issues := issues ++ [⟨"candidate-scope", n.id, s!"Ground the removal of {c.name} in the owner's instruction about that option."⟩]
    else if c.status == "qualifies" && exclusions.any (fun x => x.subject.toLower == c.name.toLower) then
      issues := issues ++ [⟨"gap", n.id, s!"{c.name} was removed from this comparison by the owner."⟩]
    else if !filters.isEmpty && c.status != warranted then
      issues := issues ++ [⟨"gap", n.id, s!"{c.name} is presented as {c.status} but the evidence supports {warranted}"⟩]
  if !filters.isEmpty && n.qualifyingSet.getD true && !(f.candidates.any (·.status == "qualifies")) && !containsTokenQuote draft (f.noneVerified.getD "") then
    issues := issues ++ [⟨"gap", n.id, "state explicitly whether this set has any verified matches; distinguish examples from qualifying options"⟩]
  return issues

/-- The source reading selects applicable rules; their obligations are taken
verbatim from the caller's rulebook. Rules have no authority to speak for a user. -/
def ruleItems (ctx : Context) (ledger : Ledger) : List Need :=
  ctx.rules.flatMap fun rule =>
    match ledger.applications.find? (·.rule == rule.id) with
    | some a => if a.applies then rule.duties.map fun d =>
        { id := "@rule/" ++ rule.id ++ "/" ++ d.id, kind := "rule", need := d.requirement, sources := a.sources }
      else []
    | none => []

private def ruleIssues (ctx : Context) (ledger : Ledger) : List Issue := Id.run do
  let mut issues := []
  for id in duplicates (ctx.rules.map (·.id)) do issues := issues ++ [⟨"duplicate-rule", id, id⟩]
  for rule in ctx.rules do
    if !present rule.id || rule.id.contains '/' || !present rule.trigger || rule.duties.isEmpty ||
        !(duplicates (rule.duties.map (·.id))).isEmpty ||
        rule.duties.any (fun d => !present d.id || d.id.contains '/' || !present d.requirement) then
      issues := issues ++ [⟨"invalid-rule", rule.id, "each rule needs a trigger and distinct named duties"⟩]
    if (ledger.applications.filter (·.rule == rule.id)).length != 1 then
      issues := issues ++ [⟨"rule-reading", rule.id, "assess each working rule once before reading the draft"⟩]
  for a in ledger.applications do
    if !(ctx.rules.any (·.id == a.rule)) || !present a.reason ||
        (a.applies && !(a.sources.any (anchored ctx ·))) then
      issues := issues ++ [⟨"invalid-trigger", a.rule, "explain the trigger and cite the prior record when it applies"⟩]
    for s in a.sources do
      if !anchored ctx s && !fromGuide ctx s then
        issues := issues ++ [⟨"invalid-trigger", a.rule, s!"unmatched rule citation in {s.source}: {s.quote}"⟩]
  return issues

private def optionIssues (draft : String) (n : Need) (f : Finding) : List Issue := Id.run do
  if ["gap","closed","deferred","blocked"].contains f.status then return []
  let mut out := []
  let ids := f.tradeoffs.map (·.id)
  for alt in n.alternatives do
    if !(ids.count alt.id == 1) then
      out := out ++ [⟨"option-finding", n.id, s!"supply one reading for {alt.name}"⟩]
  for o in f.tradeoffs do
    if !(n.alternatives.any (·.id == o.id)) then
      out := out ++ [⟨"unknown-option", n.id, o.id⟩]
    else if o.status == "tradeoff" then
      if o.gain == o.cost || !containsTokenQuote draft o.gain || !containsTokenQuote draft o.cost then
        out := out ++ [⟨"option-evidence", n.id, s!"cite distinct benefit and cost passages for {o.id}"⟩]
    else if o.status == "qualified" then
      if !containsTokenQuote draft o.qualification then
        out := out ++ [⟨"option-evidence", n.id, s!"cite the explicit exclusion, equivalence or unknown for {o.id}"⟩]
    else if o.status == "gap" then
      out := out ++ [⟨"gap", n.id, s!"{o.id}: {o.qualification}"⟩]
    else out := out ++ [⟨"option-status", n.id, o.status⟩]
  return out

private def acyclicDecisions : Nat → List DecisionPrerequisite → Bool
  | 0, links => links.isEmpty
  | fuel + 1, links =>
    if links.isEmpty then true else
      let remaining := links.filter (fun link => links.any (·.dependent == link.prerequisite))
      remaining.length < links.length && acyclicDecisions fuel remaining

def ledgerIssues (ctx : Context) (ledger : Ledger) : List Issue := Id.run do
  let mut out := []
  if !(ctx.messages.any fun m => m.role == "user") then
    out := [⟨"no-user", "", "supply a user request"⟩]
  let pairs := ledger.decisionPrerequisites.map (fun e => (e.dependent, e.prerequisite))
  if pairs.eraseDups.length != pairs.length || !acyclicDecisions ledger.decisionPrerequisites.length ledger.decisionPrerequisites then
    out := out ++ [⟨"decision-order","","use distinct, acyclic prerequisite relationships"⟩]
  for e in ledger.decisionPrerequisites do
    if !(ledger.items.any (·.id == e.dependent)) || !(ledger.items.any (·.id == e.prerequisite)) ||
        !present e.firstBranch || !present e.otherBranch || e.firstBranch == e.otherBranch ||
        !anchored ctx e.relationship || !anchored ctx e.stillOpen then
      out := out ++ [⟨"decision-order",e.dependent,"identify the two registered items, the different branch consequences and the original sources"⟩]
  for m in ctx.messages do
    if !present m.id || !present m.text || !(["user", "assistant", "record"].contains m.role) then
      out := out ++ [⟨"invalid-source", m.id, "invalid role, empty id or empty source text"⟩]
  for m in ctx.observations do
    if !present m.id || !present m.text || m.role != "observation" then
      out := out ++ [⟨"invalid-observation", m.id, "expected an identified, nonempty observation"⟩]
  for a in ctx.blockedAttempts do
    if !(present a.id && present a.item && present a.operation && present a.result) then
      out := out ++ [⟨"invalid-attempt", a.id, "supply the item, attempted operation and observed result"⟩]
  for id in duplicates (((ctx.messages ++ ctx.observations).map (·.id)) ++ ctx.blockedAttempts.map (·.id)) do
    out := out ++ [⟨"duplicate-source", id, "source ids must be unique"⟩]
  if ledger.items.isEmpty then out := out ++ [⟨"empty-ledger", "", "identify what this reply owes the user"⟩]
  if let some owner := ctx.messages.reverse.find? (·.role == "user") then
    let original := (tokenize owner.text).toArray
    let readBack := (ledger.lastTurn.flatMap (fun p => tokenize p.text)).toArray
    if original != readBack then
      let edits := (tokenDiff original readBack).take 6
      out := out ++ [⟨"request-coverage", owner.id, String.intercalate "; " (edits.map (Edit.describe original))⟩]
    for part in ledger.lastTurn do
      if !containsTokenQuote owner.text part.text || part.items.isEmpty ||
          !(part.items.all fun id => ledger.items.any (·.id == id)) then
        out := out ++ [⟨"request-link", owner.id, s!"link this exact passage to known item ids: {part.text}"⟩]
  for id in duplicates (ledger.items.map (·.id)) ++ duplicates (ctx.carry.map (·.id)) do
    out := out ++ [⟨"duplicate-item", id, "obligation ids must be unique"⟩]
  for id in duplicates (ledger.presentation.map (·.id)) do
    out := out ++ [⟨"duplicate-presentation", id, "assign the topic once"⟩]
  for id in duplicates (ctx.historyOrigins.map (·.id)) do out := out ++ [⟨"duplicate-origin",id,"one original role per turn item"⟩]
  for origin in ctx.historyOrigins do
    if !(ctx.messages.any (fun m => m.id == origin.id && m.role == origin.role && ["user","assistant"].contains m.role)) ||
        !(present origin.thread && present origin.turn && present origin.item) then
      out := out ++ [⟨"history-origin",origin.id,"retain the actual message role, chat, turn and item"⟩]
  for id in duplicates (ledger.closeouts.map (·.id)) do out := out ++ [⟨"duplicate-closeout",id,"account for the earlier question once"⟩]
  if let some a := ledger.ownerRound then
    if !anchored ctx a true then out := out ++ [⟨"round-authority","","trace the requested reply round to the owner"⟩]
  for id in ledger.currentExplanations do
    if !(ledger.items.any (fun n => n.id == id && n.kind == "question")) ||
        !(ledger.closeouts.any (fun c => c.id == id || c.covers.contains id)) then
      out := out ++ [⟨"explanation-scope",id,"link the existing factual requirement with the earlier question being closed"⟩]
  for d in ledger.ownerDirections do
    if !(ledger.items.any (·.id == d.item)) || !anchored ctx d.owner true then
      out := out ++ [⟨"owner-direction",d.item,"a direct owner instruction needs the corresponding original user passage"⟩]
  for c in ctx.previousCloseouts ++ ledger.closeouts do
    if !present c.id || !present c.resolution || !fromAssistant ctx c.raised ||
        !(["confirm","settled","deferred"].contains c.state) || !(c.owner.all (anchored ctx · true)) ||
        (c.state != "confirm" && (c.owner.isEmpty || !(c.owner.all (supportedOwnerAnswer ctx c ·)))) then
      out := out ++ [⟨"closeout-authority",c.id,"trace the actual earlier assistant question and any settlement to the owner's own applicable words"⟩]
  for c in ledger.closeouts do
    for id in c.covers do
      let protectedChoice := ctx.carry.any (·.id == id) || ctx.deferred.any (·.item.id == id) ||
        ledger.presentation.any (fun p => p.id == id && p.mode == "ask") ||
        ledger.items.any (fun n => n.id == id && n.guards.any (·.purpose == "authorization"))
      if protectedChoice || !(ledger.items.any (·.id == id)) then
        out := out ++ [⟨"closeout-scope",id,"keep the distinct or protected decision in the live round"⟩]
    if let some old := ctx.previousCloseouts.find? (·.id == c.id) then
      if old.raised != c.raised then out := out ++ [⟨"changed-closeout",c.id,"preserve which visible question is being closed"⟩]
      if old.state != "confirm" && old != c then
        let lastPos := (old.owner.map (fun a => ctx.messages.findIdx (·.id == a.source))).foldl max 0
        if !(c.owner.any (fun a => lastPos < ctx.messages.findIdx (·.id == a.source))) then
          out := out ++ [⟨"reopened-closeout",c.id,"cite a later owner turn changing the prior disposition"⟩]
  for id in duplicates (ledger.excludedByOwner.map (·.id)) do
    out := out ++ [⟨"owner-exclusion",id,"use one identifier per owner exclusion"⟩]
  for x in ledger.excludedByOwner do
    if !present x.id || x.items.isEmpty || !(x.items.all (fun id => ledger.items.any (·.id == id))) ||
        !supportedExclusion ctx x then
      out := out ++ [⟨"owner-exclusion",x.id,"ground the excluded option in its owner's words and identify the affected comparison"⟩]
  for p in ledger.presentation do
    let kind := if p.mode == "handle" then "question" else "decision"
    if !(["ask","propose","handle"].contains p.mode) || !anchored ctx p.basis true ||
        !(ledger.items.any (fun n => n.id == p.id && n.kind == kind)) then
      out := out ++ [⟨"presentation-source",p.id,"bind the topic and its presentation to the owner's actual words"⟩]
  for old in ctx.carry do
    if !(ledger.items.any (sameRegisteredNeed old ·)) then
      out := out ++ [⟨"lost-carry", old.id, "restore the original obligation and account for it in the review"⟩]
  for id in duplicates (ctx.carry.map (·.id) ++ ctx.deferred.map (·.item.id)) do
    out := out ++ [⟨"duplicate-state", id, "a prior item may have only one state"⟩]
  for parked in ctx.deferred do
    out := out ++ needIssues ctx parked.item
    if parked.authority.isEmpty || !(parked.authority.all (anchored ctx · true)) then
      out := out ++ [⟨"invalid-deferral", parked.item.id, "the saved deferral requires the owner's words"⟩]
    if ledger.items.any (fun n => n.id == parked.item.id && !sameRegisteredNeed n parked.item) then
      out := out ++ [⟨"changed-deferral", parked.item.id, "preserve the source-grounded original item"⟩]
  return out ++ ledger.items.flatMap (needIssues ctx) ++ ruleIssues ctx ledger

private def findingIssues (ctx : Context) (draft : String) (n : Need) (f : Finding)
    (retiring : Bool) (exclusions : List OwnerExclusion) : List Issue := Id.run do
  let mut out := []
  if !present f.reason then out := [⟨"no-reason", f.id, "the reader must explain its judgment"⟩]
  if n.kind == "rule" && !(["answered","gap"].contains f.status) then
    out := out ++ [⟨"rule-status", n.id, "check the duty in the reply; working rules cannot approve or defer owner decisions"⟩]
  if f.status == "gap" then out := out ++ [⟨"gap", f.id, f.reason⟩]
  else if !(["answered", "open", "deferred", "closed", "blocked"].contains f.status) then
    out := out ++ [⟨"unknown-status", f.id, f.status⟩]
  else
    if f.quotes.isEmpty then out := out ++ [⟨"missing-evidence", f.id, "quote the actual reply"⟩]
    if n.kind == "decision" && f.status == "answered" then
      out := out ++ [⟨"decision-status", f.id, "mark an owner decision open or supply authority to close it"⟩]
    let wasDeferred := ctx.deferred.any (·.item.id == f.id)
    if (f.status == "closed" || f.status == "deferred" || wasDeferred) && f.authority.isEmpty then
      out := out ++ [⟨"missing-authority", f.id, "cite the user's acceptance, deferral, reopening or explicit delegation"⟩]
    if let some parked := ctx.deferred.find? (·.item.id == f.id) then
      if f.status != "deferred" then
        let pos := fun (a : Anchor) => ctx.messages.findIdx (·.id == a.source)
        let lastDeferral := (parked.authority.map pos).foldl max 0
        if !(f.authority.any fun a => anchored ctx a true && lastDeferral < pos a) then
          out := out ++ [⟨"deferred-scope", f.id, "cite a later user turn reopening the deferred item"⟩]
  for q in f.quotes do
    if !containsTokenQuote draft q then out := out ++ [⟨"draft-quote", f.id, s!"unmatched draft quote: {q}"⟩]
  for a in f.authority do
    if !anchored ctx a true then out := out ++ [⟨"owner-quote", f.id, s!"unmatched user quote in {a.source}: {a.quote}"⟩]
  return out ++ (if retiring then [] else optionIssues draft n f) ++ guardIssues ctx draft n f exclusions

structure Report where
  ok : Bool
  issues : List Issue
  carry : List Need
  deferred : List Deferral := []
  work : List WorkRequest := []
  pendingWork : List String := []
  closeouts : List Closeout := []
  deriving ToJson

private def coversMark (draft excerpt : String) (ordinal : Nat) : Bool := Id.run do
  if !containsTokenQuote draft excerpt then return false
  let marks := fun (s : String) => (s.toList.filter (fun c => c == '?' || c == '？')).length
  let parts := draft.splitOn excerpt
  let mut before := 0
  for preceding in parts.take (parts.length - 1) do
    before := before + marks preceding
    if before < ordinal && ordinal ≤ before + marks excerpt then return true
    before := before + marks excerpt
  return false

private def closeoutIssues (ledger : Ledger) (draft : String) (r : Reading) : List Issue := Id.run do
  let mut issues := []
  for c in ledger.closeouts do
    match r.closeoutPassages.filter (·.id == c.id) with
    | [p] =>
      if !containsTokenQuote draft p.acknowledgement || !containsTokenQuote draft p.disposition ||
          (if c.state == "confirm" then !containsTokenQuote draft p.confirmation else present p.confirmation) then
        issues := issues ++ [⟨"gap",c.id,"visibly account for the earlier question and its disposition; invite quick confirmation only for a pending closeout"⟩]
      for fragment in p.restaged do
        if containsTokenQuote draft fragment then
          issues := issues ++ [⟨"gap",c.id,s!"This passage stages the retired alternatives as an additional design decision. Keep the visible disposition and condense the repeated debate: {fragment}"⟩]
        else issues := issues ++ [⟨"closeout-quote",c.id,"cite the actual passage that repeats the retired decision"⟩]
    | _ => issues := issues ++ [⟨"gap",c.id,"acknowledge the earlier question, give its proposed or owner-authorized disposition and make the closure visible"⟩]
  for p in r.closeoutPassages do
    if !(ledger.closeouts.any (·.id == p.id)) then issues := issues ++ [⟨"unknown-closeout",p.id,"outside this turn's closeouts"⟩]
  return issues

private def waitingFor (ledger : Ledger) (r : Reading) (id : String) : Option DecisionPrerequisite :=
  ledger.decisionPrerequisites.find? (fun e => e.dependent == id &&
    !(r.findings.any (fun f => f.id == e.prerequisite && (f.status == "closed" || f.status == "answered"))))

private def waitingIssue (e : DecisionPrerequisite) : Issue :=
  ⟨"gap",e.dependent,s!"Explain this choice conditionally. The answer to {e.prerequisite} changes what could be chosen here. Ask for the binding decision after that prerequisite is settled."⟩

private def outgoingIssues (ledger : Ledger) (draft : String) (r : Reading) : List Issue := Id.run do
  if ledger.presentation.isEmpty && ledger.closeouts.isEmpty && ledger.ownerRound.isNone && ledger.decisionPrerequisites.isEmpty then return []
  let count := (draft.toList.filter (fun c => c == '?' || c == '？')).length
  let expected := (List.range count).map (· + 1)
  let received := r.questions.map (·.number)
  if !r.ballotInspected || received.length != expected.length || !(expected.all (fun i => received.count i == 1)) then
    return [⟨"question-coverage","",s!"identify the addressee and subject of all {count} question marks"⟩]
  let mut out := []
  for q in r.questions do
    if !present q.reason || !(["owner","example","exposition","syntax"].contains q.audience) then
      out := out ++ [⟨"question-reading","",s!"explain the addressee of question {q.number}"⟩]
    if q.audience == "owner" then
      let primary := q.topics.head?.getD "@owner-input"
      let mode := (ledger.presentation.find? (·.id == primary)).map (·.mode)
      let closure := ledger.closeouts.find? (fun c => c.id == primary || c.covers.contains primary)
      let confirmation := closure.any (fun c => c.state == "confirm" && r.closeoutPassages.any
        (fun p => p.id == c.id && coversMark draft p.confirmation q.number))
      -- One brief confirmation can cover several earlier questions. Every
      -- member has its own verified, still-pending disposition at this mark.
      let unnamed := q.topics.all (fun id => !(ledger.items.any (·.id == id)) &&
        !(ledger.closeouts.any (fun c => c.id == id || c.covers.contains id)))
      let groupConfirmation := unnamed && r.groupApprovals.any (fun invite =>
        invite.questionNumbers == [q.number] && invite.topics.eraseDups.length >= 2 &&
        coversMark draft invite.passage q.number &&
        invite.topics.all (fun id => ledger.closeouts.any (fun c =>
          (c.id == id || c.covers.contains id) && c.state == "confirm" &&
          r.closeoutPassages.any (fun p => p.id == c.id && coversMark draft p.confirmation q.number &&
            containsTokenQuote invite.passage p.confirmation))))
      let inRequestedRound := ledger.ownerRound.isSome && r.roundPrompts.any (fun p =>
        p.topics.contains primary && coversMark draft p.passage q.number)
      let allowed := r.findings.any (fun f => f.id == primary && (f.status == "blocked" ||
        (f.status == "open" && (inRequestedRound || ledger.items.any (fun n => n.id == primary && n.kind == "decision")))))
      if confirmation || groupConfirmation then pure ()
      else if let some dependency := waitingFor ledger r primary then
        out := out ++ [waitingIssue dependency]
      else if closure.any (·.state != "confirm") then
        out := out ++ [⟨"gap",primary,"the owner has already disposed of this question; report their decision without reopening it"⟩]
      else if mode == some "handle" then
        out := out ++ [⟨"gap",primary,s!"Outgoing question {q.number} asks the owner to approve an agent-handled topic. Give the contextual default and remove it from approval invitations. {q.reason}"⟩]
      else if mode == some "propose" then
        out := out ++ [⟨"gap",primary,s!"Outgoing question {q.number} turns an open recommendation into a request for approval. Explain the recommended outcome and its basis without making the owner vote on it. {q.reason}"⟩]
      else if !allowed then
        out := out ++ [⟨"gap",primary,s!"Outgoing question {q.number} needs a live owner decision or a verified dependency. {q.reason}"⟩]
  for invite in r.groupApprovals do
    let marks := invite.questionNumbers.filterMap (fun i => r.questions.find? (fun q => q.number == i && q.audience == "owner"))
    let ids := (invite.topics ++ marks.filterMap (fun q => q.topics.head?)).eraseDups
    if !containsTokenQuote draft invite.passage || ids.length < 2 || marks.length != invite.questionNumbers.length then
      out := out ++ [⟨"question-reading","","quote the actual invitation and identify its distinct subjects"⟩]
    else
      for id in invite.topics do
        if ledger.closeouts.any (fun c => (c.id == id || c.covers.contains id) && c.state != "confirm") then
          out := out ++ [⟨"gap",id,"the collective approval invitation includes a question the owner has already disposed of"⟩]
        if let some dependency := waitingFor ledger r id then
          let retiring := ledger.closeouts.any (fun c => (c.id == id || c.covers.contains id) &&
            c.state == "confirm" && r.closeoutPassages.any (fun p => p.id == c.id &&
              containsTokenQuote invite.passage p.confirmation))
          if !retiring then out := out ++ [waitingIssue dependency]
      for p in ledger.presentation do
        let closing := ledger.closeouts.any (fun c => (c.id == p.id || c.covers.contains p.id) && c.state == "confirm" &&
          r.closeoutPassages.any (fun proof => proof.id == c.id && containsTokenQuote invite.passage proof.confirmation))
        if p.mode != "ask" && ids.contains p.id && !closing then
          out := out ++ [⟨"gap",p.id,s!"The collective approval invitation includes a topic outside the active ballot: {invite.passage}"⟩]
  if ledger.ownerRound.isSome then
    let live := r.findings.filter (fun f => f.status == "open" && ledger.items.any (·.id == f.id) &&
      (waitingFor ledger r f.id).isNone &&
      !(ledger.presentation.any (fun p => p.id == f.id && p.mode != "ask")) &&
      !(ledger.closeouts.any (fun c => (c.id == f.id || c.covers.contains f.id) && !ledger.currentExplanations.contains f.id)))
    for row in r.roundPrompts do
      for id in row.topics do
        if let some dependency := waitingFor ledger r id then out := out ++ [waitingIssue dependency]
    if live.length >= 2 then
      if !(duplicates (r.roundPrompts.map (·.label))).isEmpty then
        out := out ++ [⟨"question-reading","","use each displayed decision number once"⟩]
      for row in r.roundPrompts do
        let first := (row.passage.splitOn "\n").headD ""
        if row.topics.isEmpty || !containsTokenQuote draft row.passage || !(row.label.toList.any Char.isDigit) ||
            !containsTokenQuote first row.label then
          out := out ++ [⟨"question-reading","","identify the actual numbered, individually answerable question"⟩]
      for f in live do
        if (r.roundPrompts.filter (fun row => row.topics.contains f.id)).length != 1 then
          out := out ++ [⟨"gap",f.id,"The owner requested a decision round. Put this choice in a numbered individually answerable question, with the deciding context and the requested recommendation."⟩]
  return out

def inspect (ctx : Context) (ledger : Ledger) (draft : String) (r : Receipt) : Report := Id.run do
  if r.context != ctx || r.ledger != ledger || r.draft != draft then
    return ⟨false, [⟨"stale-review", "", "review this exact conversation, ledger and draft"⟩], [], [], [], [], []⟩
  let mut issues := ledgerIssues ctx ledger ++ closeoutIssues ledger draft r.review ++ outgoingIssues ledger draft r.review
  if !present draft then issues := issues ++ [⟨"empty-draft", "", "the reply is empty"⟩]
  let mut events := []
  let mut carry := []
  let mut deferred := ctx.deferred
  let ids := r.review.findings.map (·.id)
  let required := ledger.items ++ ruleItems ctx ledger
  for c in ledger.closeouts do
    if c.state == "settled" && ledger.items.any (fun n => n.id == c.id && n.guards.any (·.purpose == "authorization")) &&
        !(r.review.findings.any (fun f => f.id == c.id && f.status == "closed")) then
      issues := issues ++ [⟨"closeout-condition",c.id,"the underlying conditional decision must pass its own authorization check"⟩]
  for id in duplicates ids do
    issues := issues ++ [⟨"duplicate-finding", id, "supply one finding for this obligation"⟩]
  for n in required do
    if !ids.contains n.id then issues := issues ++ [⟨"missing-finding", n.id, n.need⟩]
  for f in r.review.findings do
    match required.find? (·.id == f.id) with
    | none => issues := issues ++ [⟨"unknown-finding", f.id, "outside the frozen ledger"⟩]
    | some n =>
      let protectedChoice := ctx.carry.any (·.id == n.id) || n.guards.any (·.purpose == "authorization") ||
        ledger.presentation.any (fun p => p.id == n.id && p.mode == "ask")
      let retiring := !protectedChoice && !ledger.currentExplanations.contains n.id &&
        ledger.closeouts.any (fun c => c.id == n.id || c.covers.contains n.id)
      let errs := findingIssues ctx draft n f retiring (ledger.excludedByOwner.filter (fun x => x.items.contains n.id))
      issues := issues ++ errs
      if errs.isEmpty then
        events := .account f.id :: events
        deferred := deferred.filter (·.item.id != n.id)
        if f.status == "open" || f.status == "blocked" then carry := n :: carry
        if f.status == "deferred" then deferred := deferred ++ [⟨n, f.authority⟩]
  for id in duplicates (r.review.unlisted.map (·.id)) do
    issues := issues ++ [⟨"duplicate-new-item", id, "use separate ids for new obligations"⟩]
  for n in r.review.unlisted do
    if !(n.sources.any (anchored ctx · true)) then
      issues := issues ++ [⟨"unlisted-scope", n.id, "ground new work in the owner's request or reference to an active round"⟩]
    if ledger.items.any (·.id == n.id) then
      issues := issues ++ [⟨"reused-id", n.id, "use the existing finding or a fresh id for a distinct follow-up"⟩]
    issues := issues ++ needIssues ctx n ++ [⟨"unlisted", n.id, n.need⟩]
  let mut work := []
  let pending := (r.review.findings.filter (·.status == "blocked")).map (·.id)
  for id in pending do
    if !(r.review.blockers.any (·.item == id)) then
      issues := issues ++ [⟨"blocker-proof", id, "identify at least one actual attempt, its visible limit and the resumption condition"⟩]
  for b in r.review.blockers do
    let attempted := ctx.blockedAttempts.any fun a => a.item == b.item && a.id == b.attempt.source &&
      containsTokenQuote a.result b.attempt.quote
    if !pending.contains b.item || !attempted || b.limitPassage == b.resumePassage ||
        !containsTokenQuote draft b.limitPassage || !containsTokenQuote draft b.resumePassage then
      issues := issues ++ [⟨"blocker-proof", b.item, "ground the precise limitation in an actual attempt on this item and cite how work can resume"⟩]
  for w in r.review.work do
    let grounded := (ctx.messages ++ ctx.observations).any fun m =>
      m.role != "assistant" && m.id == w.evidence.source && containsTokenQuote m.text w.evidence.quote
    if present w.action && grounded && required.any (·.id == w.item) && issues.any (fun i => i.code == "gap" && i.item == w.item) then
      work := work ++ [w]
    else issues := issues ++ [⟨"work-source", w.item, "link the required task work to a real gap and its task evidence"⟩]
  let start : State := ⟨required.map (·.id)⟩
  let trace := events.reverse ++ [Event.publish]
  let valid := validB start trace
  let ok := issues.isEmpty && valid
  -- Carry the proposal as the owner saw it. An earlier private recommendation
  -- can be narrower or more detailed than the disposition actually delivered.
  let currentCloseouts := ledger.closeouts.map fun c => Id.run do
    if c.state == "confirm" then
      if let some passage := r.review.closeoutPassages.find? (·.id == c.id) then
        return { c with resolution := passage.disposition }
    if c.state == "settled" && !c.owner.isEmpty && c.owner.all (fun a =>
        (ctx.messages.find? (·.id == a.source)).any (fun m => isBareAssent m.text)) then
      if let some previous := ctx.previousCloseouts.find? (fun p => p.id == c.id && p.state == "confirm") then
        return { c with resolution := previous.resolution }
    return c
  let closeouts := ctx.previousCloseouts.filter (fun c => !(ledger.closeouts.any (·.id == c.id))) ++ currentCloseouts
  return ⟨ok, issues, if ok then carry.reverse else [], if ok then deferred else [], work, if ok then pending else [],
    if ok then closeouts else []⟩

private def readAs (α : Type) [FromJson α] (path : String) : IO α := do
  let raw ← IO.FS.readFile path
  match Json.parse raw >>= fromJson? (α := α) with
  | .ok value => return value
  | .error e => throw (IO.userError s!"{path}: {e}")

structure ScopeFinding where
  target : Anchor
  owner : Anchor
  supported : String
  overreach : String
  correction : String
  affectedRecord : Anchor
  reference : List Anchor
  deriving FromJson

structure ScopeReceipt where
  context : Context
  draft : String
  findings : List ScopeFinding
  deriving FromJson

private def scopeIssues (ctx : Context) (draft : String) (r : ScopeReceipt) : List Issue := Id.run do
  if r.context != ctx || r.draft != draft then
    return [⟨"stale-review","","inspect this exact source and proposed document"⟩]
  if !present draft || !(ctx.messages.any (·.role == "user")) then
    return [⟨"scope-input","","supply the owner's messages and the proposed document"⟩]
  if (ctx.messages ++ ctx.observations).any (·.id == "@scope/draft") then
    return [⟨"scope-input","","reserve the proposed document's source id"⟩]
  let observed := fun (a : Anchor) (marked : Bool) => ctx.observations.any (fun m =>
    m.id == a.source && m.role == "observation" && (!marked || m.scopeTarget) && containsTokenQuote m.text a.quote)
  let target := fun a : Anchor => (a.source == "@scope/draft" && containsTokenQuote draft a.quote) || observed a true
  let mut issues := []
  for f in r.findings do
    let brief := isBareAssent f.owner.quote || (ctx.messages.find? (·.id == f.owner.source)).any (fun m => isBareAssent m.text)
    let paired := !brief || f.reference.any (fun a => fromAssistant ctx a &&
      precedingAssistantId ctx f.owner.source == some a.source)
    let exact := target f.target && anchored ctx f.owner true && paired && present f.supported && present f.overreach &&
      present f.correction && f.reference.all (fun a => anchored ctx a || target a || observed a false) &&
      ((!present f.affectedRecord.source && !present f.affectedRecord.quote) || observed f.affectedRecord true)
    if exact then issues := issues ++ [⟨"scope-gap",f.target.source,f.overreach ++ " " ++ f.correction⟩]
    else issues := issues ++ [⟨"scope-reading",f.target.source,"cite the actual outgoing passage, original owner words and any affected record"⟩]
  return issues

def command (args : List String) : IO UInt32 := do
  try
    match args with
    | [cmd, context, path, receipt] =>
      if cmd != "reply-scope-check" && cmd != "reply-scope-release" then return 64
      let bytes ← IO.FS.readBinFile path
      let some draft := String.fromUTF8? bytes | throw (IO.userError "draft must be UTF-8")
      let issues := scopeIssues (← readAs Context context) draft (← readAs ScopeReceipt receipt)
      let report := Json.mkObj [("ok",toJson issues.isEmpty),("issues",toJson issues)]
      if cmd == "reply-scope-check" then IO.println report.compress
      else if issues.isEmpty then (← IO.getStdout).write bytes else IO.eprintln report.compress
      return if issues.isEmpty then 0 else 1
    | ["reply-ledger", context, register] =>
      let ctx ← readAs Context context
      let ledger ← readAs Ledger register
      let issues := ledgerIssues ctx ledger
      IO.println (Json.mkObj [("ok", toJson issues.isEmpty), ("issues", toJson issues),
                              ("ruleItems", toJson (ruleItems ctx ledger))]).compress
      return if issues.isEmpty then 0 else 1
    | [cmd, context, register, path, receipt] =>
      let bytes ← IO.FS.readBinFile path
      let some draft := String.fromUTF8? bytes | throw (IO.userError "draft must be UTF-8")
      let report := inspect (← readAs Context context) (← readAs Ledger register) draft (← readAs Receipt receipt)
      if cmd == "reply-check" then IO.println (toJson report).compress
      else if cmd == "reply-release" then
        if report.ok then (← IO.getStdout).write bytes
        else IO.eprintln (toJson report).compress
      else return 64
      return if report.ok then 0 else 1
    | _ => IO.eprintln "reply-ledger CONTEXT LEDGER | reply-check / reply-release CONTEXT LEDGER DRAFT RECEIPT"; return 64
  catch e =>
    IO.eprintln (Json.mkObj [("error", toJson (toString e))]).compress
    return 2

end LangLib.Reply
