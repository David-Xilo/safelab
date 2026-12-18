import Hub.Documents
import Hub.Ocsf
import Hub.Recall
import Hub.Sqlite
import Hub.Store
import Hub.Time
import Std.Data.HashMap

/-!
A kept day as stored, an unkept one computed when asked, as
`serde_json::to_value` serves it (keys sorted), and the pass keeping the day that just closed.
-/

namespace Hub.Evaluate

open Hub.Documents Hub.Sqlite Hub.Time

private def keepAfter : Int := 10 * 60
private def keepDays : Int := 365

private def memberTime : String := "coalesce(read_at, substr(first_seen, 1, 19) || 'Z')"

/-- FNV-1a, as the Rust's. -/
def fnv (text : String) : UInt64 :=
  text.toUTF8.foldl (init := 0xcbf29ce484222325) fun h b =>
    (h ^^^ b.toUInt64) * 0x100000001b3

/-- `fnv` as 16 hex digits, the id of an Attention item that is no incident. -/
def hashed (text : String) : String :=
  let hash := String.ofList (Nat.toDigits 16 (fnv text).toNat)
  "".pushn '0' (16 - hash.length) ++ hash

def opensAlone (real benign : Nat) : Bool :=
  ({} : Budgets).alone real benign

private def nat (st : Stmt) (i : UInt32) : IO Nat := do
  return (← st.int i).toNat

private def upsert (rules : Array RuleDay) (module rule : String) (f : RuleDay → RuleDay) :
    Array RuleDay :=
  match rules.findIdx? (fun r => r.module == module && r.rule == rule) with
  | some i => rules.modify i f
  | none => rules.push (f { module, rule })

private def splitOnce (s : String) (c : Char) : Option (String × String) :=
  match s.splitOn (String.singleton c) with
  | a :: b :: rest => some (a, String.intercalate (String.singleton c) (b :: rest))
  | _ => none

private def memberRule (db : Db) (member : String) : IO (Option (String × String)) := do
  let some (module, uid) := splitOnce member '/' | return none
  let rule ← row? db "SELECT rule FROM members WHERE module = ?1 AND uid = ?2"
    #[.text module, .text uid] (·.text? 0)
  return (rule.join).map (module, ·)

/-- A rule's labels in the 30 days through `day`, what `opensAlone` reads. -/
def labels (db : Db) (day : Day) : IO (Std.HashMap (String × String) (Nat × Nat)) := do
  let some next := day.add 1 | throw (.userError "the day after is out of range")
  let some since := day.add (-29) | throw (.userError "the label window is out of range")
  let found ← rows db
    s!"SELECT module, rule, sum(label = 'real'), sum(label = 'benign') FROM members
       WHERE rule IS NOT NULL AND label IN ('real', 'benign')
         AND {memberTime} >= ?1 AND {memberTime} < ?2
       GROUP BY module, rule"
    #[.text since.start.show, .text next.start.show] fun st => do
      return (← st.text 0, ← st.text 1, ← nat st 2, ← nat st 3)
  return found.foldl (init := {}) fun all (module, rule, real, benign) =>
    all.insert (module, rule) (real, benign)

/-- The evaluation of `day` now. A finding with the replay's mark counts as one labelled `test`: it is
no day's High or Medium and nothing to label (root row 67). -/
def evaluate (db : Db) (day : Day) (budgets : Budgets) (now : Ts) : IO Evaluation := do
  let some next := day.add 1 | throw (.userError "the day after is out of range")
  let some since := day.add (-29) | throw (.userError "the label window is out of range")
  let from' := day.start.show
  let to := next.start.show
  let mut rules : Array RuleDay := #[]
  let raised ← rows db
    s!"SELECT module, rule, count(*),
              sum(label IS 'routine'), sum(label IS 'test' OR replay),
              sum(ifnull(severity_id BETWEEN {Ocsf.severityHigh} AND {Ocsf.severityFatal} AND inbox, 0)),
              sum(ifnull(severity_id = {Ocsf.severityMedium} AND inbox, 0)),
              sum(ifnull(severity_id IN {Ocsf.infoOrLow} AND inbox
                         AND status_id IN {Ocsf.openStatuses}, 0))
       FROM (SELECT *, {Replay.markedSql "entities"} AS replay,
                    coalesce(label, '') NOT IN ('routine', 'test')
                      AND NOT ({Replay.markedSql "entities"}) AS inbox
             FROM members
             WHERE {memberTime} >= ?1
               AND {memberTime} < ?2 AND rule IS NOT NULL)
       GROUP BY module, rule"
    #[.text from', .text to] fun st => do
      return ({ module := ← st.text 0, rule := ← st.text 1, raised := ← nat st 2,
                routine := ← nat st 3, test := ← nat st 4, high := ← nat st 5,
                medium := ← nat st 6, lowOpen := ← nat st 7 } : RuleDay)
  rules := rules ++ raised
  let unrated ← row? db
    s!"SELECT count(*) FROM members
       WHERE {memberTime} >= ?1
         AND {memberTime} < ?2 AND rule IS NULL"
    #[.text from', .text to] (nat · 0)
  let opened ← rows db
    "SELECT member FROM events WHERE kind = 'opened' AND member IS NOT NULL
       AND time >= ?1 AND time < ?2"
    #[.text from', .text to] (·.text 0)
  for member in opened do
    if let some (module, rule) ← memberRule db member then
      rules := upsert rules module rule fun r =>
        { r with incidentsOpened := r.incidentsOpened + 1 }
  let labelled ← rows db
    s!"SELECT module, rule, sum(label = 'real'), sum(label = 'benign') FROM members
       WHERE rule IS NOT NULL AND label IN ('real', 'benign')
         AND {memberTime} >= ?1 AND {memberTime} < ?2
       GROUP BY module, rule"
    #[.text since.start.show, .text to] fun st => do
      return (← st.text 0, ← st.text 1, ← nat st 2, ← nat st 3)
  let recalls := Recall.ratioMap (← Store.recalls db)
  let inOrder := rules.qsort fun a b =>
    a.module < b.module || (a.module == b.module && a.rule < b.rule)
  let mut done : Array RuleDay := #[]
  let mut labelThese : Array ToLabel := #[]
  let mut overBudget := 0
  for r in inOrder do
    let (real, benign) :=
      match labelled.find? (fun l => l.1 == r.module && l.2.1 == r.rule) with
      | some l => l.2.2
      | none => (0, 0)
    let over :=
      (if r.high > budgets.highADay then #[Budget.high] else #[])
      ++ (if r.medium > budgets.mediumADay then #[Budget.medium] else #[])
      ++ (if r.lowOpen > budgets.lowOpen then #[Budget.lowOpen] else #[])
    if !over.isEmpty then overBudget := overBudget + 1
    let labels := real + benign
    done := done.push { r with
      real, benign, over, opensAlone := budgets.alone real benign
      precision := if labels > 0 then some (Float.ofNat real / Float.ofNat labels) else none
      fixtureRecall := recalls[(r.module, r.rule)]? }
    let unlabelled ← rows db
      s!"SELECT uid FROM members WHERE module = ?1 AND rule = ?2
           AND {memberTime} >= ?3
           AND {memberTime} < ?4
           AND severity_id BETWEEN {Ocsf.severityMedium} AND {Ocsf.severityFatal} AND label IS NULL
           AND NOT ({Replay.markedSql "entities"})"
      #[.text r.module, .text r.rule, .text from', .text to] (·.text 0)
    let keyed := unlabelled.mapIdx fun i uid => (fnv s!"{day.show}/{r.module}/{uid}", i, uid)
    let picked := keyed.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
    for p in picked.toSubarray 0 3 do
      labelThese := labelThese.push
        { module := r.module, rule := r.rule, finding := s!"{r.module}/{p.2.2}" }
  -- The replay's count as the day ended, or now for a day still open (plan D45).
  let ended := now.sec ≥ next.start.sec
  let replay := Replay.standing (← Replay.marks db) day.start
    (if ended then next.start else now) ended
  return { day := day.show, generatedAt := now.show, budgets, rules := done, overBudget,
           unrated := unrated.getD 0, labelThese, replay }

/-- A stored document as a `Value`; one that does not parse counts as none. -/
private def stored (doc : Option String) : Option Json :=
  doc.bind Json.parse? |>.map Json.sorted

def get (db : Db) (day : String) : IO (Option Json) := do
  return stored (← row? db "SELECT doc FROM evaluations WHERE day = ?1" #[.text day] (·.text 0))

def latest (db : Db) : IO (Option Json) := do
  return stored (← row? db "SELECT doc FROM evaluations ORDER BY day DESC LIMIT 1" #[] (·.text 0))

/-- The weekly replay's count in the newest kept evaluation, none when it has none (plan D45). -/
def latestReplay (db : Db) : IO (Option Replay.Standing) := do
  return ((← latest db).bind (·.get? "replay")).bind Replay.Standing.read?

def list (db : Db) : IO Json := do
  let docs ← rows db "SELECT doc FROM evaluations ORDER BY day DESC" #[] (·.text 0)
  let items := docs.filterMap Json.parse? |>.map fun d =>
    let kept := KeptEvaluation.read d
    Json.obj #[
      ("day", .str (kept.day.getD "")), ("generated_at", .str (kept.generatedAt.getD "")),
      ("over_budget", .int kept.overBudget)]
  return .obj #[("items", .arr items)]

/-- `GET /evaluations/{day}`'s document; `none`, a day still to come. -/
def day (db : Db) (d : Day) : IO (Option Json) := do
  if let some doc ← get db d.show then
    return some doc
  let now ← wholeNow
  if d.days > now.day.days then
    return none
  return some (← evaluate db d {} now).json.sorted

/-- The kept documents from `first` to `last`, in order; one that does not parse counts as none. -/
def keptBetween (db : Db) (first last : String) : IO (Array KeptEvaluation) := do
  let docs ← rows db "SELECT doc FROM evaluations WHERE day >= ?1 AND day <= ?2 ORDER BY day"
    #[.text first, .text last] (·.text 0)
  return docs.filterMap Json.parse? |>.map KeptEvaluation.read

/-- The day a pass at `now` keeps: the last UTC day closed over 10 minutes ago. -/
private def dueDay (now : Ts) : IO Day := do
  let some d := (now.addSeconds (-keepAfter)).day.add (-1)
    | throw (.userError "the day before is out of range")
  return d

/-- One day's record, `kept: true`, and what the year's limit lets go. Inside a transaction. -/
private def keep (db : Db) (day : Day) (now : Ts) : IO Unit := do
  let evaluation ← evaluate db day {} now
  let some oldest := day.add (-keepDays) | throw (.userError "the year before is out of range")
  execute db "INSERT INTO evaluations (day, generated_at, doc) VALUES (?1, ?2, ?3)"
    #[.text evaluation.day, .text evaluation.generatedAt,
      .text { evaluation with kept := true }.json.render]
  execute db "DELETE FROM evaluations WHERE day < ?1" #[.text oldest.show]

/-- The pass's record of the day that closed, once every read of the pass succeeded (plan D39): a
failed read leaves the day open for a later pass, and a day still open when the next one is due stays
missed, as the Rust's. A row whose document does not parse counts as none and its key refuses the
write. -/
def pass (db : Db) (everyRead : Bool) (now : Ts) : IO (Option String) := do
  let day ← dueDay now
  if !everyRead || (← get db day.show).isSome then
    return none
  db.transaction (immediate := true) (keep db day now)
  return some day.show

/-- The last day the previous daemon kept before the Lean daemon took its place. -/
private def beforeTheSwap : Day := { year := 2026, month := 11, day := 4 }

/-- The days between the Lean daemon cutover and this binary's install, once: while the newest record is still
the Rust daemon's last, each day since it, through the one due, is kept in one transaction,
computed now from the store as `GET /evaluations/{day}` does (plan D37). After that first pass
the newest record is later, and a store that never held that day gets none, as the Rust's. -/
def fillSinceTheSwap (db : Db) (everyRead : Bool) (now : Ts) : IO (Array String) := do
  if !everyRead then return #[]
  let newest ← row? db "SELECT max(day) FROM evaluations" #[] (·.text? 0)
  if newest.join != some beforeTheSwap.show then return #[]
  let due ← dueDay now
  let count := (due.days - beforeTheSwap.days).toNat
  let days := (Array.range count).filterMap fun (i : Nat) => beforeTheSwap.add (Int.ofNat i + 1)
  if days.isEmpty then return #[]
  db.transaction (immediate := true) do
    for d in days do
      keep db d now
  return days.map (·.show)

/-- The lines `check` prints for the weekly replay's count: the newest run, then each other run
judged in the day. -/
def replayLines (s : Replay.Standing) : Array String :=
  let cases (all : Array Replay.Case) : String :=
    if all.isEmpty then "none" else " ".intercalate (all.map (·.id)).toList
  #[s!"weekly test {s.run.getD "not seen for a week"}: fired {cases s.fired}; missed {cases s.missed}"]
    ++ s.others.map fun o =>
      s!"weekly test {o.run}, judged the same day: fired {cases o.fired}; missed {cases o.missed}"

/-- The line `check` prints for a rule over budget. -/
def line (r : RuleDay) (b : Budgets) : String :=
  let part : Budget → String
    | .high => s!"{r.high} High (budget {b.highADay})"
    | .medium => s!"{r.medium} Medium in the inbox (budget {b.mediumADay})"
    | .lowOpen => s!"{r.lowOpen} Low or Info open (budget {b.lowOpen})"
  s!"{r.module} {r.rule}: {", ".intercalate (r.over.map part).toList}"

end Hub.Evaluate
