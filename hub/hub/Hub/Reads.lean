import Hub.Anchors
import Hub.Evaluate
import Hub.Modules
import Hub.Ocsf
import Std.Data.HashMap
import Std.Data.HashSet

/-!
The incident and attention reads. Fields go in the order the Rust's structs
declare them, what `serde` writes. A refused parameter is an `Except.error` with the Rust's words;
a store error is an `IO` error.
-/

namespace Hub.Reads

open Hub.Sqlite Hub.Time

def defaultLimit : Nat := 100
def maxLimit : Nat := 500

private def module' : String := "safehouse-hub"

private structure IncidentRow where
  uid : String
  title : String
  severityId : Int
  statusId : Int
  firstSeen : String
  lastSeen : String
  count : Int
  openedAt : String
  changedAt : String

private structure Summary extends IncidentRow where
  modules : Array String

private def columns : String :=
  "uid, title, severity_id, status_id, first_seen, last_seen, count, opened_at, changed_at"

private def readIncidentRow (st : Stmt) : IO IncidentRow := do
  return { uid := ← st.text 0, title := ← st.text 1, severityId := ← st.int 2,
           statusId := ← st.int 3, firstSeen := ← st.text 4, lastSeen := ← st.text 5,
           count := ← st.int 6, openedAt := ← st.text 7, changedAt := ← st.text 8 }

private def Summary.json (s : Summary) : Json :=
  .obj #[
    ("uid", .str s.uid), ("title", .str s.title), ("severity_id", .int s.severityId),
    ("status_id", .int s.statusId), ("first_seen", .str s.firstSeen),
    ("last_seen", .str s.lastSeen), ("count", .int s.count),
    ("modules", .arr (s.modules.map .str)), ("opened_at", .str s.openedAt),
    ("changed_at", .str s.changedAt)]

private def whole (text : String) : Except String String :=
  match Ts.parse? text with
  | none => .error "since is not an RFC 3339 time"
  | some t =>
    match t.ceil? with
    | some up => .ok up.show
    | none => .error "since is not an RFC 3339 time"

private def checkLimit (limit : Option Nat) : Except String Nat :=
  let n := limit.getD defaultLimit
  if 1 ≤ n && n ≤ maxLimit then .ok n else .error "limit is not between 1 and 500"

private def isHex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def cursor (text : Option String) : Except String (Option (String × String)) :=
  match text with
  | none => .ok none
  | some text =>
    let bad := Except.error "not a cursor this API gave"
    match text.splitOn "_" with
    | at' :: first :: rest =>
      let uid := String.intercalate "_" (first :: rest)
      let validAt := (Ts.parse? at').any (·.show == at')
      let hex := (uid.drop 4).toString
      if validAt && uid.startsWith "inc-" && hex.utf8ByteSize == 16 && hex.all isHex then
        .ok (some (at', uid))
      else bad
    | _ => bad

private def pageRows (db : Db) (openOnly : Bool) (since : Option String)
    (after : Option (String × String)) (limit : Nat) : IO (Array IncidentRow × Option String) := do
  let param : Option String → Param
    | some s => .text s
    | none => .null
  let items ← rows db
    s!"SELECT {columns} FROM incidents
       WHERE (?1 = 0 OR status_id IN {Ocsf.openStatuses})
         AND (?2 IS NULL OR changed_at >= ?2)
         AND (?3 IS NULL OR (changed_at, uid) < (?3, ?4))
       ORDER BY changed_at DESC, uid DESC LIMIT ?5"
    #[.int (if openOnly then 1 else 0), param since, param (after.map (·.1)),
      param (after.map (·.2)), .int (limit + 1).toInt64]
    readIncidentRow
  if items.size > limit then
    let kept := items.extract 0 limit
    return (kept, kept.back?.map fun i => s!"{i.changedAt}_{i.uid}")
  return (items, none)

private def uidsJson (items : Array IncidentRow) : String :=
  (Json.arr (items.map fun i => .str i.uid)).render

private def modulesByIncident (db : Db) (items : Array IncidentRow) :
    IO (Std.HashMap String (Array String)) := do
  if items.isEmpty then return {}
  let pairs ← rows db
    "SELECT incident, module FROM links
     WHERE incident IN (SELECT value FROM json_each(?1))
     ORDER BY rowid"
    #[.text (uidsJson items)] fun st => do return (← st.text 0, ← st.text 1)
  let mut byInc : Std.HashMap String (Array String) := {}
  for (inc, mod) in pairs do
    let cur := byInc[inc]?.getD #[]
    if !cur.contains mod then
      byInc := byInc.insert inc (cur.push mod)
  return byInc

structure ListQuery where
  all : Bool := false
  since : Option String := none
  cursor : Option String := none
  limit : Option Nat := none

structure PageQuery where
  cursor : Option String := none
  limit : Option Nat := none

def incidents (db : Db) (q : ListQuery) : IO (Except String Json) := do
  match whole <$> q.since with
  | some (.error why) => return .error why
  | since =>
    let since := since.bind fun | .ok s => some s | .error _ => none
    match cursor q.cursor with
    | .error why => return .error why
    | .ok after =>
      match checkLimit q.limit with
      | .error why => return .error why
      | .ok limit =>
        let (items, next) ← pageRows db (!q.all) since after limit
        let mods ← modulesByIncident db items
        let summaries := items.map fun r =>
          ({ toIncidentRow := r, modules := mods[r.uid]?.getD #[] } : Summary)
        return .ok (.obj #[
          ("items", .arr (summaries.map Summary.json)), ("next_cursor", .strOrNull next)])

private def kindOf (module : String) (code : Option String) : Kind := Kind.of module code

private def lead (db : Db) (incident : String) : IO Kind := do
  let top ← row? db
    "SELECT m.module, m.kind FROM links l
     JOIN members m ON m.module = l.module AND m.uid = l.uid
     WHERE l.incident = ?1
     ORDER BY nullif(nullif(m.severity_id, 0), 99) DESC, m.first_seen, l.rowid LIMIT 1"
    #[.text incident] fun st => do return (← st.text 0, ← st.text? 1)
  return match top with
    | some (module, code) => kindOf module code
    | none => Kind.general ""

/-- A shared id as it is served: an anchor's only in its shape (root row 107), any other as held. -/
private def anchorId (kind : Option String) (id : String) : Option String :=
  if kind == some Anchors.agentKind then Anchors.processUid id
  else if kind == some "kernel_session" then Anchors.sessionId id
  else some id

def incident (db : Db) (uid : String) : IO (Option Json) := do
  let some s ← row? db s!"SELECT {columns} FROM incidents WHERE uid = ?1" #[.text uid] readIncidentRow
    | return none
  let members ← rows db
    "SELECT m.module, m.uid, m.severity_id, m.status_id, m.first_seen, m.last_seen,
            l.reason, l.kind, l.id, m.kind
     FROM links l JOIN members m ON m.module = l.module AND m.uid = l.uid
     WHERE l.incident = ?1 ORDER BY l.rowid"
    #[.text uid] fun st => do
      let module ← st.text 0
      let k := kindOf module (← st.text? 9)
      let shared : Json :=
        match ← st.text? 7, (← st.text? 8).bind (anchorId (← st.text? 7)) with
        | some kind, some id => .obj #[("kind", .str kind), ("id", .str id)]
        | _, _ => .null
      return Json.obj #[
        ("module", .str module), ("uid", .str (← st.text 1)),
        ("severity_id", .intOrNull (← st.int? 2)), ("status_id", .int (← st.int 3)),
        ("first_seen", .str (← st.text 4)), ("last_seen", .str (← st.text 5)),
        ("reason", .str (← st.text 6)), ("shared", shared),
        ("kind", .obj #[
          ("code", .str k.code), ("headline", .str k.headline), ("meaning", .str k.why)]),
        ("next_step", .str k.todo), ("action", .strOrNull k.action)]
  let timeline ← rows db
    "SELECT time, kind, member, reason FROM events WHERE incident = ?1 ORDER BY seq"
    #[.text uid] fun st => do
      let optional (key : String) : Option String → Array (String × Json)
        | some v => #[(key, .str v)]
        | none => #[]
      return Json.obj (#[("time", .str (← st.text 0)), ("kind", .str (← st.text 1))]
        ++ optional "member" (← st.text? 2) ++ optional "reason" (← st.text? 3))
  return some (.obj #[
    ("uid", .str s.uid), ("title", .str s.title), ("severity_id", .int s.severityId),
    ("status_id", .int s.statusId), ("first_seen", .str s.firstSeen),
    ("last_seen", .str s.lastSeen), ("count", .int s.count), ("opened_at", .str s.openedAt),
    ("changed_at", .str s.changedAt), ("next_step", .str (← lead db uid).todo),
    ("members", .arr members), ("timeline", .arr timeline)])

private structure Entity where
  kind : String
  id : String
  label : Option String := none

private def Entity.json (e : Entity) : Json :=
  .obj (#[("kind", .str e.kind), ("id", .str e.id)]
    ++ (match e.label with | some l => #[("label", .str l)] | none => #[]))

/-- Stored member entities, decoded all-or-nothing. -/
private def held (text : String) : Array Entity :=
  (Hub.Entity.parseAll text).map fun e => { kind := e.kind, id := e.id }

private structure LeadPick where
  rank : Option Int
  firstSeen : String
  module : String
  code : Option String

private def rankOf : Option Int → Option Int
  | none => none
  | some 0 => none
  | some 99 => none
  | some s => some s

private def betterLead (candRank : Option Int) (candFirst : String) (best : LeadPick) : Bool :=
  match candRank, best.rank with
  | some c, some b => c > b || (c == b && candFirst < best.firstSeen)
  | some _, none => true
  | none, some _ => false
  | none, none => candFirst < best.firstSeen

private structure AttentionAcc where
  findings : Array Entity := #[]
  anchors : Array Entity := #[]
  sessions : Array Entity := #[]
  lead : Option LeadPick := none

private def AttentionAcc.entities (a : AttentionAcc) : Array Entity := Id.run do
  let mut out : Array Entity := Array.mkEmpty (a.findings.size + a.anchors.size + a.sessions.size)
  let mut seen : Std.HashSet (String × String) := {}
  let add (e : Entity) (acc : Array Entity × Std.HashSet (String × String)) :=
    let key := (e.kind, e.id)
    if acc.2.contains key then acc else (acc.1.push e, acc.2.insert key)
  let mut state := (out, seen)
  for e in a.findings do state := add e state
  for e in a.anchors do state := add e state
  for e in a.sessions do state := add e state
  return state.1

private def AttentionAcc.leadKind (a : AttentionAcc) : Kind :=
  match a.lead with
  | some p => kindOf p.module p.code
  | none => Kind.general ""

private def loadAttentionDetails (db : Db) (items : Array IncidentRow) :
    IO (Std.HashMap String AttentionAcc) := do
  if items.isEmpty then return {}
  let mut acc : Std.HashMap String AttentionAcc := {}
  let detailRows ← rows db
    "SELECT l.incident, l.module, l.uid,
            a.kind, a.id, a.name, a.process,
            m.entities, m.kind, m.severity_id, m.first_seen
     FROM links l
     LEFT JOIN anchors a ON a.key = l.anchor
     LEFT JOIN members m ON m.module = l.module AND m.uid = l.uid
     WHERE l.incident IN (SELECT value FROM json_each(?1))
     ORDER BY l.rowid"
    #[.text (uidsJson items)] fun st => do
      return (← st.text 0, ← st.text 1, ← st.text 2,
        ← st.text? 3, ← st.text? 4, (← st.text? 5).bind Anchors.shown, ← st.text? 6,
        ← st.text? 7, ← st.text? 8, ← st.int? 9, ← st.text? 10)
  for (inc, mod, uid, aKind, aId, aName, aProc, mEnts, mKind, mSev, mFirst) in detailRows do
    let mut cur := acc[inc]?.getD {}
    cur := { cur with findings := cur.findings.push { kind := "finding", id := s!"{mod}/{uid}" } }
    if let (some kind, some id) := (aKind, aId) then
      let mut anch := cur.anchors
      if kind == "kernel_session" then
        if let some process := aProc.bind Anchors.processUid then
          anch := anch.push { kind := "process", id := process, label := aName }
        if let some id := Anchors.sessionId id then
          anch := anch.push { kind := "kernel_session", id }
      else if let some id := Anchors.processUid id then
        anch := anch.push { kind := "process", id, label := aName }
      cur := { cur with anchors := anch }
    if let some text := mEnts then
      let mut sess := cur.sessions
      for e in held text do
        if e.kind == "session" then
          sess := sess.push { kind := "session", id := e.id }
      cur := { cur with sessions := sess }
    if let some firstSeen := mFirst then
      let rank := rankOf mSev
      let take := match cur.lead with
        | none => true
        | some best => betterLead rank firstSeen best
      if take then
        cur := { cur with lead := some { rank, firstSeen, module := mod, code := mKind } }
    acc := acc.insert inc cur
  return acc

private def overBudget (db : Db) : IO (Array Json) := do
  let some doc ← Evaluate.latest db | return #[]
  let kept := Documents.KeptEvaluation.read doc
  let some firstSeen := kept.day.bind Day.parse? |>.map (·.start.show) | return #[]
  let some lastSeen := kept.generatedAt | return #[]
  return kept.over.map fun r =>
    let id := s!"{r.module}/{r.rule}"
    .obj #[
      ("uid", .str s!"rule-{Evaluate.hashed id}"),
      ("title", .str s!"Alert rule over its daily budget: {r.rule}"),
      ("module", .str module'), ("severity_id", .int Ocsf.severityLow), ("status_id", .int Ocsf.statusNew),
      ("first_seen", .str firstSeen), ("last_seen", .str lastSeen),
      ("count", .int r.raised.toUInt64.toInt64.toInt), ("next_step", .str overBudgetStep),
      ("entities", .arr #[Entity.json { kind := "rule", id, label := some r.module }])]

/-- `failures`, what the last pass found (`Hub/Health.lean`), lead the first page. -/
def attention (db : Db) (failures : Array Json) (q : PageQuery) : IO (Except String Json) := do
  match cursor q.cursor with
  | .error why => return .error why
  | .ok after =>
    let leading ← if after.isNone then (failures ++ ·) <$> overBudget db else pure #[]
    match checkLimit q.limit with
    | .error why => return .error why
    | .ok limit =>
      let (incidents, next) ← pageRows db true none after limit
      let details ← loadAttentionDetails db incidents
      let items := incidents.map fun s =>
        let det := details[s.uid]?.getD {}
        let ents := det.entities
        let k := det.leadKind
        Json.obj #[
          ("uid", .str s.uid), ("title", .str s.title), ("module", .str module'),
          ("severity_id", .int s.severityId), ("status_id", .int s.statusId),
          ("first_seen", .str s.firstSeen), ("last_seen", .str s.lastSeen),
          ("count", .int s.count), ("next_step", .str k.todo),
          ("entities", .arr (ents.map Entity.json))]
      return .ok (.obj #[("items", .arr (leading ++ items)), ("next_cursor", .strOrNull next)])

end Hub.Reads
