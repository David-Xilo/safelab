import Hub.Evaluate
import Hub.Ingest

/-!
The week's digest, written at the first pass after Monday 08:00 local time whose
gateway answers, and a stored digest as read, without its private `lifelog` part. The digest takes
the pass's `/overview` (D33), where the Rust asks the gateway for it again.
-/

namespace Hub.Digest

open Hub.Documents Hub.Sqlite Hub.Time

private def gatewaySubject : String := "gateway"
private def dueHour : Nat := 8
private def keepDays : Int := 365
private def downGap : Int := 10 * 60
private def grace : Int := 10 * 60

/-- What a reader gets of a stored digest. -/
private def served (doc : String) : Option Json :=
  (Json.parse? doc).map fun j =>
    match j with
    | .obj kvs => (Json.obj (kvs.filter (·.1 != "lifelog"))).sorted
    | other => other.sorted

def get (db : Db) (id : String) : IO (Option Json) := do
  let doc ← row? db "SELECT doc FROM digests WHERE id = ?1" #[.text id] (·.text 0)
  return doc.bind served

def latest (db : Db) : IO (Option Json) := do
  let doc ← row? db "SELECT doc FROM digests ORDER BY week_start DESC LIMIT 1" #[] (·.text 0)
  return doc.bind served

/-- The item of one digest, `none` where a field is missing or of the wrong type. -/
private def ref? (doc : String) : Option Json := do
  let d ← Json.parse? doc
  let text (j : Json) (key : String) : Option String := (j.one? key).bind Json.asStr?
  let week ← d.one? "week"
  let id ← text d "id"
  let start ← text week "start"
  let end' ← text week "end"
  let offset ← text week "utc_offset"
  let at' ← text d "generated_at"
  return .obj #[
    ("id", .str id),
    ("week", .obj #[("start", .str start), ("end", .str end'), ("utc_offset", .str offset)]),
    ("generated_at", .str at')]

def list (db : Db) : IO Json := do
  let docs ← rows db "SELECT doc FROM digests ORDER BY week_start DESC" #[] (·.text 0)
  return .obj #[("items", .arr (docs.filterMap ref?))]

/-! ## The week -/

structure Week where
  start : Day
  from' : Ts
  to : Ts
  offset : String

private def days (d : Day) (n : Int) : IO Day :=
  match d.add n with
  | some moved => return moved
  | none => throw (.userError "the date is out of range")

private def pad2 (n : Nat) : String :=
  let s := toString n
  if s.length < 2 then "0" ++ s else s

private def offsetText (seconds : Int) : String :=
  let s := seconds.natAbs
  s!"{if seconds < 0 then "-" else "+"}{pad2 (s / 3600)}:{pad2 (s / 60 % 60)}"

private def Week.of (start : Day) (z : Zone) : IO Week := do
  let from' := start.atHour z 0
  return { start, from', to := (← days start 7).atHour z 0,
           offset := offsetText (offsetAt z from'.sec) }

private def Week.holds (w : Week) (text : Option String) : Bool :=
  (text.bind Ts.parse?).any fun t => w.from'.nanos ≤ t.nanos && t.nanos < w.to.nanos

/-- The week whose digest is due at `now`: the one before the latest Monday 08:00 local. -/
def due (now : Ts) (z : Zone) : IO Week := do
  let today := now.localDay z
  let monday ← days today (-(today.sinceMonday : Int))
  let latest ← if now.nanos < (monday.atHour z dueHour).nanos then days monday (-7) else pure monday
  Week.of (← days latest (-7)) z

/-! ## Time down -/

private def span (db : Db) (subject : String) (down : Bool) (now : Ts) : IO Unit := do
  let held ← row? db "SELECT seq, until FROM downtime WHERE subject = ?1 AND open = 1"
    #[.text subject] fun st => do return (← st.int 0, ← st.text 1)
  let stamp := now.show
  let fresh (until' : String) : Bool :=
    (Ts.parse? until').any fun t => now.nanos - t.nanos < downGap * 1000000000
  if let some (seq, until') := held then
    if down && fresh until' then
      execute db "UPDATE downtime SET until = ?1 WHERE seq = ?2" #[.text stamp, .ofInt seq]
      return
    execute db "UPDATE downtime SET open = 0 WHERE seq = ?1" #[.ofInt seq]
  if down then
    execute db "INSERT INTO downtime (subject, since, until, open) VALUES (?1, ?2, ?2, 1)"
      #[.text subject, .text stamp]

private def recordDowntime (db : Db) (report : Ingest.Report) (now : Ts) : IO Unit :=
  db.transaction (immediate := true) do
    span db gatewaySubject report.gateway.isSome now
    if report.gateway.isNone then
      for (module, down) in report.modules do
        span db module down now

private def downSeconds (db : Db) (subject : String) (w : Week) : IO Int := do
  let spans ← rows db
    "SELECT since, until FROM downtime WHERE subject = ?1 AND until > ?2 AND since < ?3"
    #[.text subject, .text w.from'.show, .text w.to.show]
    fun st => do return (← st.text 0, ← st.text 1)
  return spans.foldl (init := 0) fun total (since, until') =>
    match Ts.parse? since, Ts.parse? until' with
    | some since, some until' =>
      let first := max since.nanos w.from'.nanos
      let last := min until'.nanos w.to.nanos
      total + max (Int.tdiv (last - first) 1000000000) 0
    | _, _ => total

/-! ## The counts -/

private structure Listed where
  name : String
  code : String
  findings : Bool
  failedRuns : Option (Option Int)

private def failedRuns (doc : Json) (w : Week) : Option Int := do
  let runs ← (doc.field "runs").asArr?
  return (runs.filter fun r =>
    (r.field "outcome").asStr? == some "failed" && w.holds (r.field "finished").asStr?).size

/-- Each module the pass's `/overview` lists, and its `runs` read if it declares one. -/
private def listed (g : Gateway) (overview : Json) (w : Week) : IO (Array Listed) := do
  let mut out := #[]
  for module in ((overview.field "modules").asArr?).getD #[] do
    let some name := (module.field "name").asStr? | continue
    let runs : Option (Option Int) ←
      if Ingest.declares module "runs" then
        try
          pure (some (failedRuns (← g.get s!"/m/{name}/read/runs") w))
        catch _ => pure (some none)
      else pure none
    out := out.push { name, code := Ingest.code name module,
                      findings := Ingest.readsFindings name module, failedRuns := runs }
  return out

/-- `none` unless the store holds a full read of the module made after the week ended. -/
private def moduleFindings (db : Db) (module : String) (w : Week) : IO (Option Findings) := do
  let counted := (← Store.cursor db module).any fun c =>
    c.complete && (Ts.parse? c.readAt).any (w.to.nanos ≤ ·.nanos)
  if !counted then return none
  let members ← rows db
    "SELECT severity_id, coalesce(read_at, first_seen), closed_at FROM members WHERE module = ?1"
    #[.text module] fun st => do return (← st.int? 0, ← st.text 1, ← st.text? 2)
  return some <| members.foldl (init := {}) fun (out : Findings) (severity, read, closed) =>
    let out := if w.holds (some read) then { out with new := out.new.add severity } else out
    if w.holds closed then { out with closed := out.closed.add severity } else out

private def total (xs : Array (Option Int)) : Option Int :=
  xs.foldl (init := some 0) fun sum x => do return (← sum) + (← x)

private def rulesOverBudget (db : Db) (w : Week) : IO (Array RuleWeek) := do
  let end' ← days w.start 6
  let kept ← Evaluate.keptBetween db w.start.show end'.show
  let mut out : Array RuleWeek := #[]
  for doc in kept do
    for o in doc.over do
      let i := (out.findIdx? fun r => r.module == o.module && r.rule == o.rule).getD out.size
      if i == out.size then
        out := out.push { module := o.module, rule := o.rule }
      out := out.modify i fun r =>
        { r with
          days := r.days + 1
          budgets := o.budgets.foldl (init := r.budgets) fun bs b =>
            if bs.contains b then bs else bs.push b }
  return out.qsort fun a b => a.module < b.module || (a.module == b.module && a.rule < b.rule)

private def compose (db : Db) (w : Week) (reads : Array Listed) (now : Ts) : IO Digest := do
  let from' := w.from'.show
  let to := w.to.show
  let count (sql : String) (args : Array Param) : IO Int := do
    return (← row? db sql args (·.int 0)).getD 0
  let incidents : IncidentCounts := {
    opened := ← count "SELECT count(*) FROM incidents WHERE opened_at >= ?1 AND opened_at < ?2"
      #[.text from', .text to]
    resolved := ← count
      "SELECT count(DISTINCT incident) FROM events
       WHERE kind = 'resolved' AND time >= ?1 AND time < ?2"
      #[.text from', .text to]
    openHigh := ← count
      s!"SELECT count(*) FROM incidents WHERE status_id IN {Ocsf.openStatuses}
         AND severity_id BETWEEN {Ocsf.severityHigh} AND {Ocsf.severityFatal}"
      #[] }
  let mut modules : Array ModuleWeek := #[]
  let mut unread : Array String := #[]
  for l in reads do
    let findings ← if l.findings then some <$> moduleFindings db l.name w else pure none
    if findings.any (·.isNone) || l.failedRuns.any (·.isNone) then
      unread := unread.push l.name
    modules := modules.push {
      module := l.name, code := l.code, findings, failedRuns := l.failedRuns,
      downSeconds := ← downSeconds db l.name w }
  let counted := modules.filterMap (·.findings)
  let findings : Totals := {
    new := total (counted.map (·.map (·.new.total)))
    closed := total (counted.map (·.map (·.closed.total))) }
  let before ← days w.start (-7)
  let end' ← days w.start 6
  let id := w.start.show
  return {
    id
    week := { start := id, end' := end'.show, utcOffset := w.offset }
    generatedAt := now.show
    incidents, findings
    failedRuns := total (modules.filterMap (·.failedRuns))
    gatewayDownSeconds := ← downSeconds db gatewaySubject w
    modules
    changes := (← get db before.show).map fun doc =>
      Changes.against (KeptCounts.read doc) incidents findings
    unread
    rulesOverBudget := ← rulesOverBudget db w
    writesRefused := ← count
      "SELECT COALESCE(SUM(count), 0) FROM refused_writes WHERE minute >= ?1 AND minute < ?2"
      #[.text from', .text to] }

private def keep (db : Db) (d : Digest) (w : Week) : IO Unit := do
  let oldest ← days w.start (-keepDays)
  db.transaction (immediate := true) do
    execute db "INSERT INTO digests (id, week_start, generated_at, doc) VALUES (?1, ?2, ?3, ?4)"
      #[.text d.id, .text d.id, .text d.generatedAt, .text d.json.render]
    execute db "DELETE FROM digests WHERE week_start < ?1" #[.text oldest.show]
    execute db "DELETE FROM downtime WHERE open = 0 AND until < ?1" #[.text w.from'.show]

/-! ## The pass -/

structure Digests where
  gateway : Gateway
  store : Std.Mutex Db
  zone : Zone
  firstTry : IO.Ref (Option (String × Ts))

/-- A digest with a count missing waits 10 minutes from its first try for a pass that has it. -/
private def Digests.waits (d : Digests) (id : String) (missing : Bool) (now : Ts) : IO Bool := do
  if !missing then return false
  let since ← d.firstTry.modifyGet fun held =>
    match held with
    | some (tried, since) =>
      if tried == id then (since, held) else (now, some (id, now))
    | none => (now, some (id, now))
  return now.nanos - since.nanos < grace * 1000000000

private def naming {α} (what : String) (k : IO α) : IO α :=
  try k catch e => throw (.userError s!"{what}: {e}")

/-- The time down of this pass; the week's digest if one is due. Its id, if it was written. -/
def Digests.pass (d : Digests) (report : Ingest.Report) (now : Ts) : IO (Option String) := do
  naming "record the down time" <| d.store.atomically do
    recordDowntime (← MonadState.get) report now
  let some overview := report.overview | return none
  let week ← due now d.zone
  let id := week.start.show
  let written ← naming "read the digests" <| d.store.atomically do
    row? (← MonadState.get) "SELECT 1 FROM digests WHERE id = ?1" #[.text id] (·.int 0)
  if written.isSome then return none
  let reads ← listed d.gateway overview week
  d.store.atomically do
    let db ← MonadState.get
    let digest ← naming "count the digest" <| compose db week reads now
    if ← d.waits id (!digest.unread.isEmpty) now then return none
    naming "write the digest" <| keep db digest week
    return some id

end Hub.Digest
