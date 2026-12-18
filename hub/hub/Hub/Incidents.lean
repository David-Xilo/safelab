import Hub.Anchors
import Hub.Evaluate
import Hub.Events
import Hub.Store
import Link.Model

/-!
The store reads a pass's rows, `Link.link` decides, the store writes what comes
back and its 2005 events. The Lean function is called directly here, a Lake dependency, with no C
name between.
-/

namespace Hub.Incidents

open Hub.Anchors Hub.Sqlite Hub.Time

def left : String := "module left"

structure Change where
  incident : String
  kind : String
  member : Option String := none
  reason : Option String := none

structure Linking where
  opened : Nat := 0
  joined : Nat := 0
  moved : Nat := 0
  resolved : Nat := 0
deriving BEq

/-- `links.reason`'s five words, from the model's reasons. -/
private def reasonText : Link.Reason → String
  | .opened => "opened"
  | .process => "process"
  | .session => "session"
  | .event => "event"
  | .time => "time"

def finding (module uid : String) : String := s!"{module}/{uid}"

private def activityOf (kind : String) : Int :=
  if kind == "opened" then Ocsf.activityCreate
  else if kind == "resolved" then Ocsf.activityClose
  else Ocsf.activityUpdate

/-- The changes' events. Nothing here writes an incident or a link, so one incident's changes
share one snapshot, and all of them one reading of this machine. -/
private def record (db : Db) (changes : Array Change) (now : Ts) : IO Unit := do
  if changes.isEmpty then return
  let device ← Events.device
  let mut snapshots : Std.HashMap String Events.Snapshot := {}
  for change in changes do
    let snapshot ← match snapshots[change.incident]? with
      | some held => pure held
      | none =>
        let read ← Events.Snapshot.load db change.incident
        snapshots := snapshots.insert change.incident read
        pure read
    let (event, uid) ← Events.incident (activityOf change.kind) snapshot change.kind change.member
      change.reason now device
    execute db
      "INSERT INTO events (uid, incident, time, kind, member, reason, event)
       VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)"
      #[.text uid, .text change.incident, .text now.show, .text change.kind,
        .text? change.member, .text? change.reason, .text event.render]

/-! ## The pass's rows -/

private def timeAt (st : Stmt) (i : UInt32) (column : String) : IO Ts := do
  match Ts.parse? (← st.text i) with
  | some t => return t
  | none => throw (.userError s!"{column} does not read")

private def timeAt? (st : Stmt) (i : UInt32) (column : String) : IO (Option Ts) := do
  match ← st.text? i with
  | none => return none
  | some text =>
    match Ts.parse? text with
    | some t => return some t
    | none => throw (.userError s!"{column} does not read")

private def reasonOf (text : String) : Option Link.Reason :=
  match text with
  | "opened" => some .opened
  | "process" => some .process
  | "session" => some .session
  | "event" => some .event
  | "time" => some .time
  | _ => none

/-- A member as the store holds it, beside the plain value `Link.link` reads. -/
private structure Linked where
  module : String
  uid : String
  /-- Its open incident, `none` for a candidate. -/
  incident : Option String
  anchor : Option String
  /-- As stored; the function and the summary read 0 and 99 as no severity (plan D30). -/
  severity : Option Int
  first : Ts
  last : Ts
  entities : Array Entity
deriving Inhabited

private def Linked.finding (l : Linked) : String := Incidents.finding l.module l.uid

private def Linked.pending (l : Linked) : Pending :=
  { module := l.module, uid := l.uid, entities := l.entities }

/-- Numbers a pass's strings for the function, and back. -/
private structure Names where
  ids : Std.HashMap String Nat := {}
  names : Array String := #[]

private def Names.id (n : Names) (name : String) : Names × Nat :=
  match n.ids[name]? with
  | some id => (n, id)
  | none =>
    let id := n.names.size
    ({ ids := n.ids.insert name id, names := n.names.push name }, id)

private def Names.ids' (n : Names) (all : Array String) : Names × List Nat :=
  let (n, out) := all.foldl (init := (n, #[])) fun (n, out) name =>
    let (n, id) := n.id name
    (n, out.push id)
  (n, out.toList)

private structure Tables where
  anchors : Names := {}
  sessions : Names := {}
  events : Names := {}

private def plain (t : Tables) (l : Linked) (active alone : Bool) (place : Link.Place)
    (answered : Bool) (since : Option Ts) (id : Nat) : Tables × Link.Member :=
  let (anchors, anchor) :=
    match l.anchor with
    | some key =>
      let (n, id) := t.anchors.id key
      (n, some id)
    | none => (t.anchors, none)
  let (sessions, sessionIds) := t.sessions.ids' (Entity.ids l.entities "session")
  let (events, eventIds) := t.events.ids' (Entity.ids l.entities "event")
  ({ anchors, sessions, events }, {
    id
    sniffer := l.module == Module.sniffer
    first := l.first.nanos
    last := l.last.nanos
    severity := Link.Severity.ofId l.severity
    active
    anchor
    sessions := sessionIds
    events := eventIds
    alone
    place
    answered
    since := since.map (·.nanos) })

private def codes (modules : Array String) : Array String :=
  modules.foldl (init := #[]) fun out m =>
    let c := Module.codeOf m
    if out.contains c then out else out.push c

private def mainAnchor (members : Array Linked) : Option String :=
  let counts : Array (String × Nat) := members.foldl (init := #[]) fun counts m =>
    match m.anchor with
    | none => counts
    | some key =>
      match counts.findIdx? (·.1 == key) with
      | some i => counts.modify i fun (k, n) => (k, n + 1)
      | none => counts.push (key, 1)
  let most := counts.foldl (init := 0) fun most (_, n) => max most n
  (counts.find? (·.2 == most)).map (·.1)

private def summarize (db : Db) (uid : String) (members : Array Linked) : IO Bool := do
  if members.isEmpty then return false
  let severity := members.foldl (init := (0 : Int)) fun top m =>
    match m.severity with
    | some s => if s == Ocsf.severityNone || s == Ocsf.severityOther then top else max top s
    | none => top
  let first := members.foldl (init := members[0]!.first) fun t m =>
    if m.first.nanos < t.nanos then m.first else t
  let last := members.foldl (init := members[0]!.last) fun t m =>
    if t.nanos < m.last.nanos then m.last else t
  let n := members.size
  let mut title :=
    s!"{n} {if n == 1 then "finding" else "findings"}, " ++
      " ".intercalate (codes (members.map (·.module))).toList
  if let some key := mainAnchor members then
    let name ← row? db "SELECT name FROM anchors WHERE key = ?1" #[.text key] (·.text? 0)
    if let some name := name.bind (·.bind Anchors.shown) then
      title := title ++ s!", under {name}"
  execute db
    "UPDATE incidents SET severity_id = ?1, first_seen = ?2, last_seen = ?3, count = ?4,
     title = ?5
     WHERE uid = ?6 AND (severity_id, first_seen, last_seen, count, title)
           IS NOT (?1, ?2, ?3, ?4, ?5)"
    #[.ofInt severity, .text first.show, .text last.show, .ofNat n, .text title, .text uid]
  return (← changes db) > 0

private instance : Inhabited Link.Incident := ⟨⟨0, 0, none⟩⟩

private structure FreeRow where
  linked : Linked
  rule : Option String
  resolved : Option Ts
  since : Option Ts

/-- One pass of the linking, in one Immediate transaction. -/
def link (db : Db) (now : Ts) : IO Linking :=
  db.transaction (immediate := true) do
    -- The open incidents, oldest first; the function's incident id is the position plus one.
    let openRows ← rows db
      s!"SELECT uid, opened_at, quiet_since FROM incidents
         WHERE status_id IN {Ocsf.openStatuses} ORDER BY rowid"
      #[] fun st => do
        return (← st.text 0, ← timeAt st 1 "incidents.opened_at",
          ← timeAt? st 2 "incidents.quiet_since")
    let mut opened : Array (String × Link.Incident) := openRows.mapIdx fun i (uid, at', quiet) =>
      (uid, { id := i + 1, openedAt := at'.nanos, quietSince := quiet.map (·.nanos) })
    let incidentId : Std.HashMap String Nat :=
      opened.foldl (init := {}) fun all (uid, i) => all.insert uid i.id
    let hold : Holding := fun _ k => k db
    let mut lines : Array Linked := #[]
    let mut members : Array Link.Member := #[]
    let mut tables : Tables := {}
    -- The members of open incidents, in link order.
    let linkedRows ← rows db
      s!"SELECT m.module, m.uid, l.incident, l.reason, l.anchor, m.severity_id, m.status_id,
                m.first_seen, m.last_seen, m.entities, m.rule
         FROM links l JOIN members m ON m.module = l.module AND m.uid = l.uid
         WHERE l.incident IN (SELECT uid FROM incidents WHERE status_id IN {Ocsf.openStatuses})
         ORDER BY l.rowid"
      #[] fun st => do
        let linked : Linked := {
          module := ← st.text 0
          uid := ← st.text 1
          incident := some (← st.text 2)
          anchor := ← st.text? 4
          severity := ← st.int? 5
          first := ← timeAt st 7 "members.first_seen"
          last := ← timeAt st 8 "members.last_seen"
          entities := Entity.parseAll (← st.text 9) }
        let some reason := reasonOf (← st.text 3)
          | throw (.userError "links.reason does not read")
        return (linked, reason, ← st.int 6, ← st.text? 10)
    -- The others that may link: not closed, not Low, in no open incident, without the replay's
    -- mark (root row 67); first seen first.
    let freeRows ← rows db
      s!"SELECT m.module, m.uid, m.severity_id, m.first_seen, m.last_seen, m.entities,
                m.rule, i.changed_at, w.since
         FROM members m LEFT JOIN links l ON l.module = m.module AND l.uid = m.uid
         LEFT JOIN incidents i ON i.uid = l.incident
         LEFT JOIN waits w ON w.module = m.module AND w.uid = m.uid
         WHERE (l.incident IS NULL OR i.status_id = {Ocsf.statusResolved})
           AND m.status_id IN {Ocsf.openStatuses}
           AND (m.severity_id IS NULL OR m.severity_id = {Ocsf.severityNone}
                OR m.severity_id >= {Ocsf.severityMedium})
           AND NOT ({Replay.markedSql "m.entities"})"
      #[] fun st => do
        let linked : Linked := {
          module := ← st.text 0
          uid := ← st.text 1
          incident := none
          anchor := none
          severity := ← st.int? 2
          first := ← timeAt st 3 "members.first_seen"
          last := ← timeAt st 4 "members.last_seen"
          entities := Entity.parseAll (← st.text 5) }
        return ({ linked, rule := ← st.text? 6, resolved := ← timeAt? st 7 "incidents.changed_at",
                  since := ← timeAt? st 8 "waits.since" } : FreeRow)
    -- Only query the 30-day label window when a Medium candidate with a rule could open alone.
    let needsLabels := freeRows.any fun f =>
      Link.Severity.ofId f.linked.severity == .medium && f.rule.isSome
    let labels ← if needsLabels then Evaluate.labels db now.day else pure {}
    let alone (module : String) (rule : Option String) : Bool :=
      let (real, benign) := (rule.bind fun r => labels[(module, r)]?).getD (0, 0)
      Evaluate.opensAlone real benign
    for (row, reason, status, rule) in linkedRows do
      let mut l := row
      if needsAnchor (Ocsf.isOpen status) l.severity l.anchor.isSome .opened
          && (Replay.held? l.entities).isNone then
        let found := (← walk hold none l.pending).1
        match found.bind Replay.anchorRun? with
        | some run =>
          -- Linked before the sniffer knew its launch: it keeps its incident and gets its mark,
          -- while its times are that run's.
          if l.module == Module.sniffer && Replay.isFetchRule rule && Replay.keepsAt run l.first l.last then
            Replay.mark db l.module l.uid l.entities run .fetch
        | none =>
          l := { l with anchor := found }
          if l.anchor.isSome then
            execute db "UPDATE links SET anchor = ?1 WHERE module = ?2 AND uid = ?3"
              #[.text? l.anchor, .text l.module, .text l.uid]
      let incident := incidentId[l.incident.getD ""]!
      let (t, plainMember) := plain tables l (Ocsf.isOpen status) (alone l.module rule)
        (.linked incident reason) true none members.size
      tables := t
      members := members.push plainMember
      lines := lines.push l
    let sorted := freeRows.qsort fun a b =>
      let (x, y) := (a.linked, b.linked)
      x.first.nanos < y.first.nanos || (x.first.nanos == y.first.nanos &&
        (x.module < y.module || (x.module == y.module && x.uid < y.uid)))
    for free in sorted do
      let l := free.linked
      let holder : Holder :=
        match free.resolved with
        | some changedAt => .resolved changedAt.nanos l.last.nanos
        | none => .noIncident
      let (anchor, answered) ←
        if needsAnchor true l.severity false holder then walk hold none l.pending
        else pure (none, true)
      -- The replay's fetch anchors nothing: the sniffer's alert on it, seen in that run's window
      -- only, is marked and links nowhere. Any other member there links with no anchor.
      let replay := anchor.bind Replay.anchorRun?
      if let some run := replay then
        if l.module == Module.sniffer && Replay.isFetchRule free.rule && Replay.keepsAt run l.first l.last then
          Replay.mark db l.module l.uid l.entities run .fetch
          continue
      let l := { l with anchor := if replay.isSome then none else anchor }
      let place : Link.Place :=
        match free.resolved with
        | some changedAt => .resolved changedAt.nanos
        | none => .free
      let (t, plainMember) := plain tables l true (alone l.module free.rule) place answered
        free.since members.size
      tables := t
      members := members.push plainMember
      lines := lines.push l
    -- An incident's members in link order, as the summary and the function read them.
    let mut order : Array Nat := (Array.range lines.size).filter fun m => lines[m]!.incident.isSome
    let output := Link.link
      { now := now.nanos, incidents := (opened.map (·.2)).toList, members := members.toList }
    let stamp := now.show
    let shared (via : Link.Via) (from' : Array Linked) : IO (String × String) := do
      match via with
      | .process key =>
        let some found ← row? db "SELECT kind, id FROM anchors WHERE key = ?1"
            #[.text (tables.anchors.names[key]!)] (fun st => do return (← st.text 0, ← st.text 1))
          | throw (.userError "an anchor the pass read is gone")
        return found
      | .session id => return ("session", tables.sessions.names[id]!)
      | .event id => return ("event", tables.events.names[id]!)
      | .time opener => return ("finding", from'[opener]!.finding)
    let mut quiet : Array Nat := #[]
    let mut loud : Array Nat := #[]
    for mark in output.marks do
      match mark with
      | .wait m =>
        let l := lines[m]!
        execute db "INSERT OR IGNORE INTO waits (module, uid, since) VALUES (?1, ?2, ?3)"
          #[.text l.module, .text l.uid, .text stamp]
      | .quiet i => quiet := quiet.push i
      | .loud i => loud := loud.push i
    let mut linking : Linking := {}
    let mut changed : Array Change := #[]
    let mut resolved : Array Nat := #[]
    for change in output.changes do
      let step : Option (Nat × Nat × Option Link.Via × String) ←
        match change with
        | .opened member incident =>
          let uid ← Events.newIncidentUid now
          execute db
            s!"INSERT INTO incidents (uid, status_id, severity_id, title, first_seen,
               last_seen, count, opened_at, changed_at)
               VALUES (?1, {Ocsf.statusNew}, {Ocsf.severityNone}, '', ?2, ?2, 0, ?2, ?2)"
            #[.text uid, .text stamp]
          opened := opened.push (uid, { id := incident, openedAt := now.nanos, quietSince := none })
          linking := { linking with opened := linking.opened + 1 }
          pure (some (member, incident, (none : Option Link.Via), "opened"))
        | .joined member incident via =>
          linking := { linking with joined := linking.joined + 1 }
          pure (some (member, incident, some via, "joined"))
        | .linked member incident via =>
          pure (some (member, incident, some via, "linked"))
        | .moved member from' to via =>
          linking := { linking with moved := linking.moved + 1 }
          changed := changed.push {
            incident := opened[from' - 1]!.1, kind := "left",
            member := some lines[member]!.finding }
          pure (some (member, to, some via, "moved"))
        | .resolved incident =>
          resolved := resolved.push incident
          pure none
      let some (m, incident, via, kind) := step | continue
      let uid := opened[incident - 1]!.1
      let reason := (via.map Link.Via.reason).getD .opened
      let sharedId ← via.mapM (shared · lines)
      let l := lines[m]!
      if kind == "opened" || kind == "joined" then
        execute db
          "INSERT OR REPLACE INTO links (module, uid, incident, reason, kind, id, anchor)
           VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)"
          #[.text l.module, .text l.uid, .text uid, .text (reasonText reason),
            .text? (sharedId.map (·.1)), .text? (sharedId.map (·.2)), .text? l.anchor]
        execute db "DELETE FROM waits WHERE module = ?1 AND uid = ?2"
          #[.text l.module, .text l.uid]
        order := order.push m
      else
        execute db
          "UPDATE links SET incident = ?1, reason = ?2, kind = ?3, id = ?4
           WHERE module = ?5 AND uid = ?6"
          #[.text uid, .text (reasonText reason), .text? (sharedId.map (·.1)),
            .text? (sharedId.map (·.2)), .text l.module, .text l.uid]
      changed := changed.push {
        incident := uid, kind := if kind == "moved" then "joined" else kind,
        member := some l.finding, reason := some (reasonText reason) }
      lines := lines.modify m fun l => { l with incident := some uid }
    let mut byIncident : Std.HashMap String (Array Linked) := {}
    for idx in order do
      let l := lines[idx]!
      if let some inc := l.incident then
        byIncident := byIncident.insert inc ((byIncident[inc]?.getD #[]).push l)
    let changedSet : Std.HashSet String :=
      changed.foldl (init := {}) fun acc c => acc.insert c.incident
    let loudSet : Std.HashSet Nat := loud.foldl (init := {}) fun acc i => acc.insert i
    let quietSet : Std.HashSet Nat := quiet.foldl (init := {}) fun acc i => acc.insert i
    let resolvedSet : Std.HashSet Nat := resolved.foldl (init := {}) fun acc i => acc.insert i
    for (uid, i) in opened do
      let holding := byIncident[uid]?.getD #[]
      let summary ← summarize db uid holding
      if summary || changedSet.contains uid then
        execute db "UPDATE incidents SET changed_at = ?1 WHERE uid = ?2" #[.text stamp, .text uid]
      if loudSet.contains i.id then
        execute db "UPDATE incidents SET quiet_since = NULL WHERE uid = ?1" #[.text uid]
      else if quietSet.contains i.id then
        execute db "UPDATE incidents SET quiet_since = ?1 WHERE uid = ?2" #[.text stamp, .text uid]
      else if resolvedSet.contains i.id then
        execute db
          s!"UPDATE incidents SET status_id = {Ocsf.statusResolved}, quiet_since = NULL,
             changed_at = ?1 WHERE uid = ?2"
          #[.text stamp, .text uid]
        linking := { linking with resolved := linking.resolved + 1 }
        changed := changed.push { incident := uid, kind := "resolved" }
    record db changed now
    return linking

private def departingPrefix : String := "departing/"

/-- Members and stored `recall/<module>` rows of a module the registry no longer lists are cleared
only after two consecutive passes without it and only when every `/overview` entry comes from a
valid manifest (`Link.departStep`, proved by `Link.close_after_two_passes`). Tracking stored recall
modules alongside open members ensures a module that departs with zero open findings still has its
stale `recall/<module>` row deleted. Pending departures persist in `cursors` under
`departing/<module>` so restarts and one-shot `ingest` runs keep the count without a schema
migration. -/
def closeDeparted (db : Db) (entries : List Link.RegistryEntry) (now : Ts) :
    IO (Nat × Array String) := do
  if !Link.registryValid entries then return (0, #[])
  db.transaction (immediate := true) do
    let stamp := now.show
    let pendingKeys ← rows db "SELECT module FROM cursors WHERE module LIKE 'departing/%'" #[] (·.text 0)
    let pending : List String := pendingKeys.toList.map fun key =>
      (key.drop departingPrefix.length).toString
    let openModules ← rows db
      s!"SELECT DISTINCT module FROM members WHERE status_id IN {Ocsf.openStatuses} ORDER BY module"
      #[] (·.text 0)
    let recallModules ← Store.recallModules db
    let tracked : List String :=
      ((openModules ++ recallModules).foldl (init := #[]) fun acc m =>
        if acc.contains m then acc else acc.push m).toList
    let decision := Link.departStep entries pending tracked
    for key in pendingKeys do
      let mod := (key.drop departingPrefix.length).toString
      if !decision.nextPending.contains mod then
        execute db "DELETE FROM cursors WHERE module = ?1" #[.text key]
    for mod in decision.nextPending do
      execute db
        "INSERT OR REPLACE INTO cursors (module, status, read_at, complete) VALUES (?1, '1', ?2, 0)"
        #[.text (departingPrefix ++ mod), .text stamp]
    let mut changed : Array Change := #[]
    let mut closed := 0
    let mut modules : Array String := #[]
    for module in decision.close do
      let held ← rows db
        s!"SELECT m.uid, i.uid
           FROM members m LEFT JOIN links l ON l.module = m.module AND l.uid = m.uid
           LEFT JOIN incidents i ON i.uid = l.incident AND i.status_id IN {Ocsf.openStatuses}
           WHERE m.module = ?1 AND m.status_id IN {Ocsf.openStatuses}
           ORDER BY m.uid"
        #[.text module] fun st => do return (← st.text 0, ← st.text? 1)
      for (uid, incident) in held do
        Store.closeMember db module uid stamp
        closed := closed + 1
        if let some incident := incident then
          execute db "UPDATE incidents SET changed_at = ?1 WHERE uid = ?2"
            #[.text stamp, .text incident]
          changed := changed.push {
            incident, kind := "closed", member := some (finding module uid), reason := some left }
      Store.deleteRecall db module
      if !held.isEmpty then
        modules := modules.push module
    record db changed now
    return (closed, modules)

/-! ## Incident decisions -/

inductive Decision where
  | ack
  | resolve (reason : String)
  | reopen

inductive Refused where
  | notFound
  | conflict (why : String)

/-- The status after the decision, or why not. A decision that changes nothing writes nothing. -/
def decide (db : Db) (journal : Store.Journal) (uid : String) (decision : Decision) (now : Ts) :
    IO (Except Refused Int) := do
  let outcome : Except Refused Int ← db.transaction (immediate := true) do
    let some status ← row? db "SELECT status_id FROM incidents WHERE uid = ?1" #[.text uid]
        (·.int 0)
      | return .error .notFound
    let same : Except Refused Int := .ok status
    let (to, kind, reason) ←
      match decision with
      | .ack =>
        if status == Ocsf.statusNew then pure (Ocsf.statusInProgress, "acknowledged", none)
        else if status == Ocsf.statusInProgress then return same
        else return .error (.conflict "the incident is resolved")
      | .resolve reason =>
        if status == Ocsf.statusResolved then return same
        else pure (Ocsf.statusResolved, "resolved", some reason)
      | .reopen =>
        if Ocsf.isOpen status then return same
        else
          let linked ← (row? db "SELECT count(*) FROM links WHERE incident = ?1" #[.text uid]
            (·.int 0))
          if linked.getD 0 == 0 then
            return .error (.conflict "the incident has no members")
          pure (Ocsf.statusNew, "reopened", (none : Option String))
    execute db "UPDATE incidents SET status_id = ?1, quiet_since = NULL, changed_at = ?2 WHERE uid = ?3"
      #[.ofInt to, .text now.show, .text uid]
    record db #[{ incident := uid, kind, reason }] now
    return .ok to
  if outcome matches .ok _ then
    try journal.append db
    catch e => IO.eprintln s!"safehouse-hub: {e}"
  return outcome

end Hub.Incidents
