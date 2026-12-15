import Hub.Member
import Hub.Modules
import Hub.Sqlite
import Hub.Time
import Link.Model

/-!
The anchors of a pass. One walk (D33): from a member's events to their processes, from its
processes to the first non-replay anchor (or a `replay:<run>` anchor only when every event and
process resolves to that same run). `resolve` runs it asking the sniffer, holding the store a
statement at a time; `link` runs it on what the store has. One predicate says who needs it.
-/

namespace Hub.Anchors

open Hub.Sqlite Hub.Time

def hops : Nat := 16
/-- A process or event the sniffer did not know is asked about again after 5 minutes. -/
def retry : Int := 5 * 60

structure Launch where
  uid : String
  pid : Option Int
  parent : Option String
  name : Option String
  agent : Bool
  session : Option String
  boot : Option String
  /-- The run, when the process's launch events match the replay's fetch (root row 67, row 167):
  the answer of `Replay.fetchLaunch?` (single non-agent allowed shell, untruncated absolute path,
  exact replay command line in window); the command line itself is not kept. -/
  replay : Option String := none
deriving Inhabited

structure Sniffer where
  launch : String → IO (Option Launch)
  eventProcess : String → IO (Option String)

/-- A process name as an incident shows it, in its title and as its process's label: at most 32
bytes of `A-Z`, `a-z`, `0-9`, `.`, `_`, `+` and `-`, else none. The name comes from the sniffer
unchecked, and the MCP reads serve the title and the label to models (root row 99). -/
def shown (name : String) : Option String :=
  if !name.isEmpty && name.utf8ByteSize ≤ 32 &&
      name.all (fun (c : Char) => c.isAlphanum || "._+-".contains c)
  then some name else none

#guard ["zsh", "g++", "kworker_u8-1", "Az09._+-Az09._+-Az09._+-Az09._+-"].all (fun s => shown s == some s)
  && ["", "".pushn 'a' 33, "two words", "a/b", "line\nbreak", "café"].all fun s => (shown s).isNone

/-- A process uid as the hub takes it from the sniffer and serves it as an entity's id: the text of
core's `process_uid`, 36 bytes of `0-9` and `a-f` in groups of 8, 4, 4, 4 and 12 with `-` between,
else none. Like the name, it comes from the sniffer unchecked (root row 107). -/
def processUid (uid : String) : Option String :=
  let bytes := uid.toUTF8
  let fits (i : Nat) : Bool :=
    let b := bytes.get! i
    if i == 8 || i == 13 || i == 18 || i == 23 then b == 45
    else (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)
  if bytes.size == 36 && (List.range 36).all fits then some uid else none

/-- A kernel session's id, the same way: 1 to 10 digits, a pid, else none. -/
def sessionId (id : String) : Option String :=
  if 1 ≤ id.utf8ByteSize && id.utf8ByteSize ≤ 10 && id.all Char.isDigit then some id else none

-- Core's cases (`contract/ids/process-uid.json`).
#guard ["909c47d9-22eb-5de0-a2a3-00ae4cf030b0", "d7aeb3cd-09ca-5a9a-a19f-bd79501c6709"].all (fun uid => processUid uid == some uid)
  && ["", "909c47d9-22eb-5de0-a2a3-00ae4cf030b", "909c47d9-22eb-5de0-a2a3-00ae4cf030b00",
    "909C47D9-22EB-5DE0-A2A3-00AE4CF030B0", "909c47d922eb5de0a2a300ae4cf030b0",
    "909c47d9-22eb-5de0-a2a3_00ae4cf030b0", "909c47d9-22eb-5de0-a2a3-00ae4cf030bg",
    "909c47d9-22eb-5de0-a2a3-00ae4cf030b0\n", "909c47d9-22eb-5de0-a2a3-00ae4cf030bé",
    "------------------------------------"].all fun uid => (processUid uid).isNone
#guard ["0", "4100", "4294967295"].all (fun id => sessionId id == some id)
  && ["", "12345678901", "12a", "-1", " 1", "1\n", "4100; run this", "１"].all fun id => (sessionId id).isNone

/-- The kind of the anchor an agent's processes share, its top process: no other anchor has it. -/
def agentKind : String := "process"

structure Anchor where
  key : String
  kind : String
  id : String
  name : Option String
  process : Option String
  covers : Array String

private partial def climbAgent (s : Sniffer) (top : Launch) (covers : Array String) (left : Nat) :
    IO (Launch × Array String) := do
  if left == 0 then return (top, covers)
  let some parent := top.parent | return (top, covers)
  match ← s.launch parent with
  | some up =>
    if up.agent then climbAgent s up (covers.push up.uid) (left - 1)
    else return (top, covers)
  | none => return (top, covers)

private def leads (session : String) (l : Launch) : Bool :=
  l.pid.any (toString · == session)

private partial def climbSession (s : Sniffer) (session : String) (boot : Option String)
    (top : Launch) (covers : Array String) (left : Nat) : IO (Launch × Array String) := do
  if left == 0 || leads session top then return (top, covers)
  let some parent := top.parent | return (top, covers)
  match ← s.launch parent with
  | some up =>
    if up.session == some session && up.boot == boot then
      -- The replay's launch keeps its own answer: a child's walk does not cover it (root row 67).
      climbSession s session boot up
        (if up.agent || up.replay.isSome then covers else covers.push up.uid) (left - 1)
    else return (top, covers)
  | none => return (top, covers)

def anchor (s : Sniffer) (process : String) : IO (Option Anchor) := do
  let some start ← s.launch process | return none
  -- The replay's fetch is no incident's anchor: the linking marks the alert on it (root row 67).
  if let some run := start.replay then
    return some {
      key := Replay.anchorKey run, kind := Replay.kind, id := run, name := none, process := none,
      covers := #[start.uid] }
  if start.agent then
    let (top, covers) ← climbAgent s start #[start.uid] hops
    return some {
      key := s!"process:{top.uid}", kind := agentKind, id := top.uid, name := top.name,
      process := some top.uid, covers }
  let some session := start.session | return none
  let (top, covers) ← climbSession s session start.boot start #[start.uid] hops
  let leader := if leads session top then some top else none
  return some {
    key := s!"kernel_session:{start.boot.getD ""}:{session}", kind := "kernel_session",
    id := session, name := leader.bind (·.name), process := leader.map (·.uid), covers }

structure Pending where
  module : String
  uid : String
  entities : Array Entity

private def stringList (text : String) : Array String :=
  match Json.parse? text with
  | some (.arr items) => (items.mapM Json.asStr?).getD #[]
  | _ => #[]

/-- The processes to walk and the events to read them from. A sniffer's alert names its processes
in `alert_processes` when its attention read did; its events are read only when that names none. -/
def Pending.sources (m : Pending) (db : Db) : IO (Array String × Array String) := do
  let sniffer := m.module == Module.sniffer
  let named ←
    if sniffer then do
      let text ← row? db "SELECT processes FROM alert_processes WHERE uid = ?1" #[.text m.uid]
        (·.text 0)
      pure ((text.map stringList).getD #[])
    else pure #[]
  let events :=
    if named.isEmpty && sniffer then Entity.ids m.entities "event" else #[]
  return (Entity.ids m.entities "process" ++ named, events)

/-- Who holds the store, for each `k`: `link` holds it already; `resolve` takes it, a statement at
a time, so the API answers while the sniffer is asked. -/
abbrev Holding := ∀ (α : Type), (Db → IO α) → IO α

structure Asking where
  sniffer : Sniffer
  now : Ts

/-- A stored answer still good: a found value always, an empty one for `retry`. -/
private def Asking.fresh (a : Asking) (row : Option (Option String × Option String)) :
    Option (Option String) := do
  let (value, checked) ← row
  if value.isSome then return value
  let at' ← checked.bind Ts.parse?
  if a.now.nanos - at'.nanos < retry * 1000000000 then return none else failure

private def lookup (hold : Holding) (sql key : String) :
    IO (Option (Option String × Option String)) :=
  hold _ fun db => row? db sql #[.text key] fun st => do return (← st.text? 0, ← st.text? 1)

private def eventSql : String :=
  "SELECT process, checked_at FROM event_processes WHERE event = ?1"
private def processSql : String :=
  "SELECT anchor, checked_at FROM process_anchors WHERE process = ?1"

private def keepProcessAnchor (hold : Holding) (now : Ts) (process : String)
    (anchorKey : Option String) : IO Unit :=
  hold _ fun db => execute db
    "INSERT OR REPLACE INTO process_anchors (process, anchor, checked_at) VALUES (?1, ?2, ?3)"
    #[.text process, .text? anchorKey, .text now.show]

/-- The sniffer's answer for a process, kept. -/
private def learn (hold : Holding) (a : Asking) (process : String) : IO (Option String) := do
  match ← anchor a.sniffer process with
  | none =>
    keepProcessAnchor hold a.now process none
    return none
  | some found =>
    hold _ fun db => execute db
      "INSERT OR REPLACE INTO anchors (key, kind, id, name, process) VALUES (?1, ?2, ?3, ?4, ?5)"
      #[.text found.key, .text found.kind, .text found.id, .text? found.name,
        .text? found.process]
    for covered in found.covers do
      keepProcessAnchor hold a.now covered (some found.key)
    return some found.key

/-- Reduces a member's resolved process anchors into one anchor result.
Returns a `replay:<run>` anchor only when every event resolved to a process, at least one process
was checked, and every process resolved to that same `replay:<run>`. Any non-replay anchor wins
immediately; mismatched replay runs or unknown/unanswered processes treat the member as non-replay
(row 167). -/
def chooseAnchor (eventsAnswered allEventsResolved : Bool)
    (resolved : Array (Option (Option String))) : Option String × Bool := Id.run do
  let mut answered := eventsAnswered
  let mut replayKey : Option String := none
  let mut allReplay := allEventsResolved && !resolved.isEmpty
  for value in resolved do
    match value with
    | none =>
      answered := false
      allReplay := false
    | some none =>
      allReplay := false
    | some (some key) =>
      if (Replay.anchorRun? key).isSome then
        match replayKey with
        | none => replayKey := some key
        | some prev => if prev != key then allReplay := false
      else
        return (some key, true)
  if allReplay then
    return (replayKey, true)
  return (none, answered)

#guard chooseAnchor true true #[some (some "replay:20261125T160000Z")] == (some "replay:20261125T160000Z", true)
  && chooseAnchor true true #[some (some "replay:20261125T160000Z"), some (some "replay:20261125T160000Z")]
    == (some "replay:20261125T160000Z", true)
  && chooseAnchor true true #[some (some "replay:20261125T160000Z"), some (some "kernel_session:b:4001")]
    == (some "kernel_session:b:4001", true)
  && chooseAnchor true true #[some (some "kernel_session:b:4001"), some (some "replay:20261125T160000Z")]
    == (some "kernel_session:b:4001", true)
  && chooseAnchor true true #[some (some "replay:20261125T160000Z"), some (some "replay:20261125T170000Z")]
    == (none, true)
  && chooseAnchor true true #[some (some "replay:20261125T160000Z"), some none] == (none, true)
  && chooseAnchor true true #[some (some "replay:20261125T160000Z"), none] == (none, false)
  && chooseAnchor true false #[some (some "replay:20261125T160000Z")] == (none, true)
  && chooseAnchor false false #[some (some "replay:20261125T160000Z")] == (none, false)
  && chooseAnchor true true #[] == (none, true)

/-- The walk. Without `ask`, what the store has: the anchor, and whether the sniffer has answered
for every event and process it needed. With `ask`, the sniffer is asked for what the store has not
or no longer knows, and its answers are kept. A `replay:*` anchor is returned only when every event
and process entity resolves to that same `replay:<run>` (row 167). -/
def walk (hold : Holding) (ask : Option Asking) (m : Pending) : IO (Option String × Bool) := do
  let (named, events) ← hold _ m.sources
  let mut processes := named
  let mut eventsAnswered := true
  let mut allEventsResolved := true
  for event in events do
    let row ← lookup hold eventSql event
    let value ←
      match ask with
      | none => pure (row.map (·.1))
      | some a =>
        match a.fresh row with
        | some held => pure (some held)
        | none =>
          let process ← a.sniffer.eventProcess event
          hold _ fun db => execute db
            "INSERT OR REPLACE INTO event_processes (event, process, checked_at)
             VALUES (?1, ?2, ?3)"
            #[.text event, .text? process, .text a.now.show]
          pure (some process)
    eventsAnswered := eventsAnswered && value.isSome
    match value with
    | some (some process) => processes := processes.push process
    | _ => allEventsResolved := false
  let mut resolved : Array (Option (Option String)) := #[]
  for process in processes do
    let row ← lookup hold processSql process
    let value ←
      match ask with
      | none => pure (row.map (·.1))
      | some a =>
        match a.fresh row with
        | some held => pure (some held)
        | none => pure (some (← learn hold a process))
    resolved := resolved.push value
    if let some (some key) := value then
      if (Replay.anchorRun? key).isNone then
        return (some key, true)
  return chooseAnchor eventsAnswered allEventsResolved resolved

/-- What holds a member now. -/
inductive Holder where
  | noIncident
  /-- A Resolved incident, with its `changed_at` and the member's `last_seen`. -/
  | resolved (changedAt last : Int)
  | opened
  | other

/-- The one predicate: who needs an anchor, for `resolve` and for `link`. A member in an open
incident until it has one; one that may link, not Low and not closed by its owner, and in a
Resolved incident only if it was seen after. -/
def needsAnchor (active : Bool) (severity : Option Int) (anchored : Bool) : Holder → Bool
  | .opened => !anchored
  | .noIncident => active && Link.Severity.ofId severity != .low
  | .resolved changedAt last =>
    active && Link.Severity.ofId severity != .low && changedAt < last
  | .other => false

/-- A stored time as `resolve` reads it: one that does not parse is 1970. -/
private def nanosOrEpoch (text : Option String) : Int :=
  match text.bind Ts.parse? with
  | some t => t.nanos
  | none => 0

/-- The sniffer asked for every member that needs an anchor, a marked one never (root row 67); the
first error is kept and the others still asked. Each member's reads hold the store only for that read. -/
def resolve (hold : Holding) (sniffer : Sniffer) (now : Ts) : IO (Option String) := do
  let read ← EIO.toBaseIO (ε := IO.Error) (hold _ fun db => rows db
    s!"SELECT m.module, m.uid, m.entities, m.last_seen, m.status_id, m.severity_id, l.anchor,
            l.incident, i.status_id, i.changed_at
     FROM members m
     LEFT JOIN links l ON l.module = m.module AND l.uid = m.uid
     LEFT JOIN incidents i ON i.uid = l.incident
     WHERE ((i.status_id IN {Ocsf.openStatuses} AND l.anchor IS NULL)
            OR ((l.incident IS NULL OR i.status_id = {Ocsf.statusResolved})
                AND m.status_id IN {Ocsf.openStatuses}
                AND (m.severity_id IS NULL OR m.severity_id = {Ocsf.severityNone}
                     OR m.severity_id >= {Ocsf.severityMedium})))
       AND NOT ({Replay.markedSql "m.entities"})"
    #[] fun st => do
      let holder : Holder ←
        match ← st.text? 7, ← st.int? 8 with
        | none, _ => pure .noIncident
        | some _, some s =>
          if Ocsf.isOpen s then pure .opened
          else if s == Ocsf.statusResolved then
            pure (.resolved (nanosOrEpoch (← st.text? 9)) (nanosOrEpoch (← st.text? 3)))
          else pure .other
        | some _, none => pure .other
      let needs := needsAnchor (Ocsf.isOpen (← st.int 4)) (← st.int? 5) (← st.text? 6).isSome holder
      if !needs then return none
      return some ({ module := ← st.text 0, uid := ← st.text 1,
                     entities := Entity.parseAll (← st.text 2) } : Pending))
  match read with
  | .error e => return some (toString e)
  | .ok found =>
    let mut first : Option String := none
    for m in found.filterMap id do
      try
        discard <| walk hold (some { sniffer, now }) m
      catch e =>
        first := first.orElse fun _ => some (toString e)
    return first

end Hub.Anchors
