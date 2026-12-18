import Std.Data.HashMap
import Std.Data.HashSet
import Safehouse.LogCap
import PkgGuard.Audit

/-!
# The event logs

`events.jsonl` holds the shims' findings and `audit-events.jsonl` the audit's: one OCSF
Detection Finding event a line, appended. Both are read the same way:

- **The fold.** Each finding uid's record: the attempts (Create events) count, the latest
  attempt gives the tool, command, severity and title, and an Update (`accept`, `reopen`) sets
  the status only when it was made from that latest attempt, so a new attempt opens an accepted
  finding again. A Close resolves it. A line that does not parse is counted, not read.
- **Rotation.** A log over the core's `log_cap_bytes` moves to `.1` (and `.1`
  to `.2`, up to `log_keep_files`), and the new live file starts with the lines that keep every
  finding that is not resolved: its first event, its latest attempt and the event that set its
  status. Readers read the rotated files oldest first, then the live one, each line once, so the
  folds give the same findings before and after a rotation.
-/

namespace PkgGuard

open Lean (Json ToJson toJson)

/-- A match kind's single wire spelling: only this encoder and its decoder name it. -/
def MatchKind.toWire : MatchKind → String
  | .miss => "miss"
  | .all => "all"
  | .version => "version"
  | .unpinned => "unpinned"

def MatchKind.ofWire? : String → Option MatchKind
  | "miss" => some .miss
  | "all" => some .all
  | "version" => some .version
  | "unpinned" => some .unpinned
  | _ => none

theorem MatchKind.ofWire_toWire (k : MatchKind) : ofWire? k.toWire = some k := by cases k <;> rfl

end PkgGuard

namespace PkgGuard.Events

open Lean (Json ToJson toJson)
open System (FilePath)
open Std (HashMap HashSet)
open Safehouse.Ocsf (Severity Status)

def eventsPath (dir : FilePath) : FilePath := dir / "events.jsonl"

/-! ## Reading a line, as leniently as the Go structs did -/

def field (j : Json) (path : List String) : Json := path.foldl (fun j k => j.getObjValD k) j

def str (j : Json) (path : List String) : String :=
  match field j path with
  | .str s => s
  | _ => ""

def nat (j : Json) (path : List String) : Nat :=
  match (field j path).getNat? with
  | .ok n => n
  | .error _ => 0

def int (j : Json) (path : List String) : Int :=
  match (field j path).getInt? with
  | .ok n => n
  | .error _ => 0

def strs (j : Json) (path : List String) : List String :=
  match field j path with
  | .arr a => a.toList.filterMap fun | .str s => some s | _ => none
  | _ => []

def activityCreate : Nat := 1
def activityUpdate : Nat := 2
def activityClose : Nat := 3

/-- Fallback rule key for a legacy event with no `analytic`: derived from its types. -/
def ruleOfTypes (types : List String) : String :=
  if types.contains "malicious-package" then Audit.ruleMalicious else Audit.ruleVulnerable

/-- The four labels a finding may carry. -/
def labels : List String :=
  [Safehouse.Ocsf.Label.benign, Safehouse.Ocsf.Label.real, Safehouse.Ocsf.Label.routine, Safehouse.Ocsf.Label.test]

/-- An event's label: its one label when it is one of the four, else none (`""`). -/
def labelOf (j : Json) : String :=
  match strs j ["metadata", "labels"] with
  | [l] => if labels.contains l then l else ""
  | _ => ""

/-! ## The fold -/

/-- One finding as its events leave it: the Go `ListRecord` and what `status` counts. -/
structure Record where
  uid : String
  status : Nat := 1
  comment : String := ""
  severity : Nat := 0
  title : String := ""
  ecosystem : String := ""
  name : String := ""
  requested : String := ""
  matchKind : MatchKind := .miss
  malIds : List String := []
  tool : String := ""
  command : String := ""
  action : String := ""
  processUid : String := ""
  count : Nat := 0
  firstSeen : String := ""
  lastSeen : String := ""
  /-- When the finding last reached 3 Suppressed or 4 Resolved; empty while open. -/
  closedAt : String := ""
  /-- The first event was a Create: `status --json` counts only those. -/
  createdFirst : Bool := false
  rule : String := ""
  firstMillis : Int := 0
  firstSeverity : Nat := 0
  label : String := ""
  /-- The first event, the latest attempt (Create or Close) and the event that set the status,
  with their places in the log: what a rotation keeps. -/
  firstLine : Nat × String := (0, "")
  lastLine : Nat × String := (0, "")
  statusLine : Nat × String := (0, "")
  deriving Inhabited

def Record.isOpen (r : Record) : Bool :=
  r.status != Status.suppressed.id && r.status != Status.resolved.id

structure Fold where
  records : HashMap String Record := {}
  /-- Uids in the order their first event came. -/
  order : Array String := #[]
  skipped : Nat := 0

/-- One parsed event line, at place `i`. -/
def Fold.stepJson (f : Fold) (i : Nat) (line : String) (j : Json) : Fold :=
  match j with
  | .obj _ =>
    let uid := str j ["finding_info", "uid"]
    if nat j ["class_uid"] != Safehouse.Ocsf.detectionFinding || uid.isEmpty then f
    else
      let activity := nat j ["activity_id"]
      let timeDt := str j ["time_dt"]
      let label := labelOf j
      match f.records.get? uid with
      | some r =>
        if activity == activityUpdate then
          -- An update made from an earlier attempt changes nothing, including label.
          let r := if timeDt == r.lastSeen then
              let st := nat j ["status_id"]
              let closedAt :=
                if st == Status.suppressed.id || st == Status.resolved.id then
                  let m := str j ["finding_info", "modified_time_dt"]
                  if m.isEmpty then timeDt else m
                else ""
              { r with status := st, comment := str j ["comment"], label, closedAt,
                       statusLine := (i, line) }
            else r
          { f with records := f.records.insert uid r }
        else { f with records := f.records.insert uid (attempt r j activity timeDt label i line) }
      | none =>
        if activity == activityUpdate then f
        else
          let r : Record := {
            uid, firstSeen := timeDt, firstLine := (i, line),
            ecosystem := str j ["unmapped", "pkg", "ecosystem"],
            name := str j ["unmapped", "pkg", "name"],
            requested := str j ["unmapped", "pkg", "requested"],
            matchKind := (MatchKind.ofWire? (str j ["unmapped", "pkg", "match"])).getD .miss,
            malIds := strs j ["unmapped", "pkg", "mal_ids"],
            action := str j ["unmapped", "pkg", "action"],
            processUid := str j ["actor", "process", "uid"],
            createdFirst := activity == activityCreate,
            rule := (let a := str j ["finding_info", "analytic", "uid"]
                     if a.isEmpty then ruleOfTypes (strs j ["finding_info", "types"]) else a),
            firstMillis := int j ["time"], firstSeverity := nat j ["severity_id"] }
          { f with records := f.records.insert uid (attempt r j activity timeDt label i line),
                   order := f.order.push uid }
  | _ => { f with skipped := f.skipped + 1 }
where
  /-- A Create (an attempt) or a Close. Carried Create events preserve `count` across rotations. -/
  attempt (r : Record) (j : Json) (activity : Nat) (timeDt label : String) (i : Nat)
      (line : String) : Record :=
    let st := nat j ["status_id"]
    let eventCount := nat j ["count"]
    let nextCount :=
      if activity == activityCreate then
        if 0 < eventCount then max r.count eventCount else r.count + 1
      else r.count
    let closedAt :=
      if st == Status.suppressed.id || st == Status.resolved.id then timeDt else ""
    { r with
      count := nextCount,
      status := st, comment := "", closedAt, statusLine := (i, line), lastLine := (i, line),
      tool := str j ["unmapped", "pkg", "tool"], command := str j ["unmapped", "pkg", "command"],
      lastSeen := timeDt, severity := nat j ["severity_id"], title := str j ["finding_info", "title"],
      label }

/-- One line, at place `i`. -/
def Fold.step (f : Fold) (i : Nat) (line : String) : Fold :=
  match Json.parse line with
  | .error _ => { f with skipped := f.skipped + 1 }
  | .ok j => f.stepJson i line j

def fold (lines : Array String) : Fold :=
  (lines.foldl (fun (acc : Fold × Nat) l => (acc.1.step acc.2 l, acc.2 + 1)) ({}, 0)).1

def Fold.get? (f : Fold) (uid : String) : Option Record := f.records.get? uid

def Fold.list (f : Fold) : List Record := f.order.toList.filterMap f.records.get?

/-- Whether the finding has been accepted: its status is Suppressed. -/
def Fold.accepted (f : Fold) (uid : String) : Bool :=
  (f.get? uid).any (·.status == Status.suppressed.id)

/-! ## Fold acceptance, idempotence, and reopen theorems -/

private theorem foldl_step_index (lines : Array String) (init : Fold × Nat) :
    (lines.foldl (fun (acc : Fold × Nat) l => (acc.1.step acc.2 l, acc.2 + 1)) init).2 =
      init.2 + lines.size := by
  rcases lines with ⟨xs⟩
  simp only [List.foldl_toArray', List.size_toArray]
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    omega

/-- Appending one line to an event log steps the folded state once at `lines.size`. -/
theorem fold_push (lines : Array String) (line : String) :
    fold (lines.push line) = (fold lines).step lines.size line := by
  unfold fold
  rw [Array.foldl_push]
  have hidx := foldl_step_index lines ({}, 0)
  simp only [Nat.zero_add] at hidx
  rw [hidx]

/-- An Update event matching `r.lastSeen` with status `Suppressed` marks the finding accepted
and not open in `Events.Fold`. -/
theorem stepJson_accept (f : Fold) (i : Nat) (line : String) (j : Json) (uid : String) (r : Record)
    (hget : f.get? uid = some r)
    (hobj : ∃ kv, j = .obj kv)
    (hcls : nat j ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (huid : str j ["finding_info", "uid"] = uid)
    (hne : uid ≠ "")
    (hact : nat j ["activity_id"] = activityUpdate)
    (htime : str j ["time_dt"] = r.lastSeen)
    (hst : nat j ["status_id"] = Status.suppressed.id) :
    (f.stepJson i line j).accepted uid = true ∧
      ((f.stepJson i line j).get? uid).any Record.isOpen = false := by
  obtain ⟨kv, rfl⟩ := hobj
  have hne' : uid.isEmpty = false := by simp [String.isEmpty, hne]
  simp only [Fold.get?, Std.HashMap.get?_eq_getElem?] at hget
  simp only [Fold.stepJson, Fold.accepted, Fold.get?]
  simp [hcls, huid, hne', hget, hact, htime, hst, Record.isOpen]

/-- Acceptance is idempotent: accepting an already-accepted finding keeps it accepted and closed. -/
theorem stepJson_accept_idempotent (f : Fold) (i₁ i₂ : Nat) (l₁ l₂ : String) (j₁ j₂ : Json)
    (uid : String) (r : Record)
    (hget : f.get? uid = some r)
    (hobj₁ : ∃ kv, j₁ = .obj kv) (hobj₂ : ∃ kv, j₂ = .obj kv)
    (hcls₁ : nat j₁ ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (hcls₂ : nat j₂ ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (huid₁ : str j₁ ["finding_info", "uid"] = uid)
    (huid₂ : str j₂ ["finding_info", "uid"] = uid)
    (hne : uid ≠ "")
    (hact₁ : nat j₁ ["activity_id"] = activityUpdate)
    (hact₂ : nat j₂ ["activity_id"] = activityUpdate)
    (htime₁ : str j₁ ["time_dt"] = r.lastSeen)
    (htime₂ : str j₂ ["time_dt"] = r.lastSeen)
    (hst₁ : nat j₁ ["status_id"] = Status.suppressed.id)
    (hst₂ : nat j₂ ["status_id"] = Status.suppressed.id) :
    ((f.stepJson i₁ l₁ j₁).stepJson i₂ l₂ j₂).accepted uid = true ∧
      (((f.stepJson i₁ l₁ j₁).stepJson i₂ l₂ j₂).get? uid).any Record.isOpen = false := by
  obtain ⟨kv₁, rfl⟩ := hobj₁
  have hne' : uid.isEmpty = false := by simp [String.isEmpty, hne]
  simp only [Fold.get?, Std.HashMap.get?_eq_getElem?] at hget
  have hget₁ : ∃ r₁, (f.stepJson i₁ l₁ (.obj kv₁)).get? uid = some r₁ ∧ r₁.lastSeen = r.lastSeen := by
    simp only [Fold.stepJson, Fold.get?]
    simp [hcls₁, huid₁, hne', hget, hact₁, htime₁]
  obtain ⟨r₁, hr₁, hlast⟩ := hget₁
  exact stepJson_accept (f.stepJson i₁ l₁ (.obj kv₁)) i₂ l₂ j₂ uid r₁ hr₁ hobj₂ hcls₂ huid₂ hne
    hact₂ (htime₂.trans hlast.symm) hst₂

/-- A stale Update whose `time_dt` differs from `r.lastSeen` leaves the finding
(status, label, comment, accepted) completely unchanged. -/
theorem stepJson_stale_update (f : Fold) (i : Nat) (line : String) (j : Json) (uid : String)
    (r : Record)
    (hget : f.get? uid = some r)
    (hobj : ∃ kv, j = .obj kv)
    (hcls : nat j ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (huid : str j ["finding_info", "uid"] = uid)
    (hne : uid ≠ "")
    (hact : nat j ["activity_id"] = activityUpdate)
    (hstale : str j ["time_dt"] ≠ r.lastSeen) :
    (f.stepJson i line j).get? uid = some r ∧ (f.stepJson i line j).accepted uid = f.accepted uid := by
  obtain ⟨kv, rfl⟩ := hobj
  have hne' : uid.isEmpty = false := by simp [String.isEmpty, hne]
  simp only [Fold.get?, Std.HashMap.get?_eq_getElem?] at hget
  simp only [Fold.stepJson, Fold.accepted, Fold.get?]
  simp [hcls, huid, hne', hget, hact, hstale]

/-- Reopening via an Update with status `New` (1) clears acceptance and marks the finding open. -/
theorem stepJson_reopen (f : Fold) (i : Nat) (line : String) (j : Json) (uid : String) (r : Record)
    (hget : f.get? uid = some r)
    (hobj : ∃ kv, j = .obj kv)
    (hcls : nat j ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (huid : str j ["finding_info", "uid"] = uid)
    (hne : uid ≠ "")
    (hact : nat j ["activity_id"] = activityUpdate)
    (htime : str j ["time_dt"] = r.lastSeen)
    (hst : nat j ["status_id"] = Status.new.id) :
    (f.stepJson i line j).accepted uid = false ∧
      ((f.stepJson i line j).get? uid).any Record.isOpen = true := by
  obtain ⟨kv, rfl⟩ := hobj
  have hne' : uid.isEmpty = false := by simp [String.isEmpty, hne]
  simp only [Fold.get?, Std.HashMap.get?_eq_getElem?] at hget
  simp only [Fold.stepJson, Fold.accepted, Fold.get?]
  simp [hcls, huid, hne', hget, hact, htime, hst, Record.isOpen]
  decide

/-- A new Create attempt (`activity_id = 1`, `status_id = 1`) on an existing (possibly
accepted) finding reopens it. -/
theorem stepJson_create_reopens (f : Fold) (i : Nat) (line : String) (j : Json) (uid : String)
    (r : Record)
    (hget : f.get? uid = some r)
    (hobj : ∃ kv, j = .obj kv)
    (hcls : nat j ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (huid : str j ["finding_info", "uid"] = uid)
    (hne : uid ≠ "")
    (hact : nat j ["activity_id"] = activityCreate)
    (hst : nat j ["status_id"] = Status.new.id) :
    (f.stepJson i line j).accepted uid = false ∧
      ((f.stepJson i line j).get? uid).any Record.isOpen = true := by
  obtain ⟨kv, rfl⟩ := hobj
  have hne' : uid.isEmpty = false := by simp [String.isEmpty, hne]
  have hneAct : (activityCreate == activityUpdate) = false := by decide
  simp only [Fold.get?, Std.HashMap.get?_eq_getElem?] at hget
  simp only [Fold.stepJson, Fold.stepJson.attempt, Fold.accepted, Fold.get?]
  simp [hcls, huid, hne', hget, hact, hneAct, hst, Record.isOpen]
  decide

/-- Stepping an event for `uid` never alters any other finding `uid' ≠ uid`. -/
theorem stepJson_other_unchanged (f : Fold) (i : Nat) (line : String) (j : Json)
    (uid uid' : String) (hdiff : uid ≠ uid')
    (huid : str j ["finding_info", "uid"] = uid) :
    (f.stepJson i line j).get? uid' = f.get? uid' ∧
      (f.stepJson i line j).accepted uid' = f.accepted uid' := by
  have hget : (f.stepJson i line j).get? uid' = f.get? uid' := by
    cases j with
    | obj kv =>
      simp only [Fold.stepJson, Fold.get?]
      rw [huid]
      split
      · rfl
      · split
        · split <;> simp [Std.HashMap.getElem?_insert, hdiff]
        · split
          · rfl
          · simp [Std.HashMap.getElem?_insert, hdiff]
    | _ => simp [Fold.stepJson, Fold.get?]
  exact ⟨hget, by simp [Fold.accepted, hget]⟩

/-- Appending an accept Update line to an event log marks the finding accepted in `Events.fold`. -/
theorem fold_push_accept (lines : Array String) (line : String) (j : Json) (uid : String)
    (r : Record)
    (hparse : Json.parse line = .ok j)
    (hget : (fold lines).get? uid = some r)
    (hobj : ∃ kv, j = .obj kv)
    (hcls : nat j ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (huid : str j ["finding_info", "uid"] = uid)
    (hne : uid ≠ "")
    (hact : nat j ["activity_id"] = activityUpdate)
    (htime : str j ["time_dt"] = r.lastSeen)
    (hst : nat j ["status_id"] = Status.suppressed.id) :
    (fold (lines.push line)).accepted uid = true ∧
      ((fold (lines.push line)).get? uid).any Record.isOpen = false := by
  rw [fold_push]
  simp only [Fold.step, hparse]
  exact stepJson_accept (fold lines) lines.size line j uid r hget hobj hcls huid hne hact htime hst

/-- Appending a reopen Update line to an event log clears acceptance and reopens the finding. -/
theorem fold_push_reopen (lines : Array String) (line : String) (j : Json) (uid : String)
    (r : Record)
    (hparse : Json.parse line = .ok j)
    (hget : (fold lines).get? uid = some r)
    (hobj : ∃ kv, j = .obj kv)
    (hcls : nat j ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (huid : str j ["finding_info", "uid"] = uid)
    (hne : uid ≠ "")
    (hact : nat j ["activity_id"] = activityUpdate)
    (htime : str j ["time_dt"] = r.lastSeen)
    (hst : nat j ["status_id"] = Status.new.id) :
    (fold (lines.push line)).accepted uid = false ∧
      ((fold (lines.push line)).get? uid).any Record.isOpen = true := by
  rw [fold_push]
  simp only [Fold.step, hparse]
  exact stepJson_reopen (fold lines) lines.size line j uid r hget hobj hcls huid hne hact htime hst

/-! ## Reading and writing a log -/

def lockPath (path : FilePath) : FilePath := FilePath.mk (path.toString ++ ".lock")

private def hasAnyLog (path : FilePath) : IO Bool := do
  for n in List.range (Safehouse.logKeepFiles + 1) do
    if ← (Safehouse.LogCap.rotated path n).pathExists then return true
  return false

def withLock {α : Type} (path : FilePath) (exclusive : Bool) (act : IO α) : IO α := do
  let lock ← Net.lockOpen (lockPath path).toString exclusive
  try act finally Net.lockClose lock

private def lineDedupKey (line : String) (j? : Option Json) : String :=
  match j? with
  | some j =>
    let mu := str j ["metadata", "uid"]
    if mu.isEmpty then "r:" ++ line else "u:" ++ mu
  | none => "r:" ++ line

/-- Streams every file of the log (oldest rotated first, then live) directly into a `Fold` without
materializing all lines in memory. Caller holds `LOCK_SH` or `LOCK_EX`. -/
partial def foldLogUnlocked (path : FilePath) : IO Fold := do
  let mut seen : HashSet String := {}
  let mut acc : Fold := {}
  let mut idx : Nat := 0
  for n in (List.range (Safehouse.logKeepFiles + 1)).reverse do
    let p := Safehouse.LogCap.rotated path n
    unless ← p.pathExists do continue
    let h ← IO.FS.Handle.mk p .read
    repeat do
      let raw ← h.getLine
      if raw.isEmpty then break
      let line := raw.trimAscii.toString
      if line.isEmpty then continue
      match Json.parse line with
      | .error _ =>
        let k := lineDedupKey line none
        if seen.contains k then continue
        seen := seen.insert k
        acc := { acc with skipped := acc.skipped + 1 }
        idx := idx + 1
      | .ok j =>
        let k := lineDedupKey line (some j)
        if seen.contains k then continue
        seen := seen.insert k
        acc := acc.stepJson idx line j
        idx := idx + 1
  return acc

/-- Streams and folds the log under `LOCK_SH`. A missing log is an empty fold. -/
def foldLog (path : FilePath) : IO Fold := do
  unless ← hasAnyLog path do return {}
  withLock path false (foldLogUnlocked path)

/-- The lines of a log: the rotated files oldest first, then the live one, streamed under
`LOCK_SH`; a line a rotation carried into a newer file is read once, where it first came. -/
partial def readLogUnlocked (path : FilePath) : IO (Array String) := do
  let mut seen : HashSet String := {}
  let mut out : Array String := #[]
  for n in (List.range (Safehouse.logKeepFiles + 1)).reverse do
    let p := Safehouse.LogCap.rotated path n
    unless ← p.pathExists do continue
    let h ← IO.FS.Handle.mk p .read
    repeat do
      let raw ← h.getLine
      if raw.isEmpty then break
      let line := raw.trimAscii.toString
      if line.isEmpty then continue
      let k := lineDedupKey line (Json.parse line).toOption
      if seen.contains k then continue
      seen := seen.insert k
      out := out.push line
  return out

def readLog (path : FilePath) : IO (Array String) := do
  unless ← hasAnyLog path do return #[]
  withLock path false (readLogUnlocked path)

/-- Annotates a carried Create line with the finding's total `count` so rotation never loses
attempts once older rotated files age out. Keeps the same `metadata.uid` so deduplication skips
it while the original file still exists. -/
def withCount (line : String) (n : Nat) : String :=
  if n ≤ 1 then line
  else match Json.parse line with
    | .ok (.obj kv) =>
      let j := Json.obj kv
      if nat j ["activity_id"] != activityCreate || (str j ["metadata", "uid"]).isEmpty then line
      else
        let fs := kv.toList.filter (·.1 != "count") ++ [("count", toJson n)]
        (Json.mkObj fs).compress
    | _ => line

/-- What a rotation keeps: every original line that holds a finding that is not resolved, in log
order (for compaction verification). -/
def kept (f : Fold) : List String :=
  let places := f.list.filter (·.status != Status.resolved.id) |>.flatMap fun r =>
    [r.firstLine, r.lastLine, r.statusLine]
  let sorted := places.toArray.qsort (fun a b => a.1 < b.1) |>.toList
  (sorted.map (·.2)).eraseDups

private def recordCarried (r : Record) : List (Nat × String) :=
  let last := (r.lastLine.1, withCount r.lastLine.2 r.count)
  let xs := (if r.firstLine.1 != r.lastLine.1 then [r.firstLine] else [])
    ++ [last]
    ++ (if r.statusLine.1 != r.lastLine.1 && r.statusLine.1 != r.firstLine.1 then [r.statusLine] else [])
  (xs.toArray.qsort (fun a b => a.1 < b.1)).toList

private def carriedBytes (xs : List (Nat × String)) : Nat :=
  xs.foldl (fun n (_, l) => n + l.utf8ByteSize + 1) 0

/-- Priority for trimming carried findings when they would exceed `cap` (preventing spin-rotate):
open findings before accepted, newest `lastSeen` first, then by uid. -/
private def carryPriority (a b : Record) : Bool :=
  if a.isOpen != b.isOpen then a.isOpen
  else match Time.parse? a.lastSeen, Time.parse? b.lastSeen with
    | some x, some y => Time.after x y || (!Time.after y x && a.uid < b.uid)
    | some _, none => true
    | none, some _ => false
    | none, none => a.uid < b.uid

/-- The carried lines for a rotation, preserving `count` and bounded so the live file never
spin-rotates when open findings exceed `cap`. -/
def carried (f : Fold) (cap dataBytes : Nat) : List String :=
  let live := f.list.filter (·.status != Status.resolved.id)
  let all := live.flatMap recordCarried
  let selected :=
    if carriedBytes all + dataBytes ≤ cap then all
    else
      let budget := if dataBytes < cap then min (cap - dataBytes) (cap / 2) else 0
      let ordered := (live.toArray.qsort carryPriority).toList
      (ordered.foldl (init := (#[], 0)) fun (acc, used) r =>
        let rc := recordCarried r
        let sz := carriedBytes rc
        if used + sz ≤ budget then (acc ++ rc.toArray, used + sz) else (acc, used)).1.toList
  let sorted := (selected.toArray.qsort (fun a b => a.1 < b.1)).toList
  (sorted.map (·.2)).eraseDups

/-- Moves the live log to `.1`, each rotated file one further, drops the one past
`log_keep_files`, and starts the live file with the carried lines. Caller holds `LOCK_EX`. -/
def rotate (path : FilePath) (cap : Nat := Safehouse.logCapBytes) (dataBytes : Nat := 0) :
    IO Unit := do
  let keep := carried (← foldLogUnlocked path) cap dataBytes
  let last := Safehouse.LogCap.rotated path Safehouse.logKeepFiles
  if ← last.pathExists then IO.FS.removeFile last
  for n in (List.range Safehouse.logKeepFiles).reverse do
    let src := Safehouse.LogCap.rotated path n
    if ← src.pathExists then
      IO.FS.rename src (Safehouse.LogCap.rotated path (n + 1))
  Net.writeAtomic path.toString (String.join (keep.map (· ++ "\n"))).toUTF8

/-- Appends events in one write, under the log's 0600 `LOCK_EX`, rotating first when they would
take it over `cap` (the core's `log_cap_bytes`; a test passes a small one). -/
def append (path : FilePath) (events : List Json) (cap : Nat := Safehouse.logCapBytes) :
    IO Unit := do
  if events.isEmpty then return
  let data := String.join (events.map (·.compress ++ "\n"))
  withLock path true do
    let size ← if ← path.pathExists then pure (← path.metadata).byteSize.toNat else pure 0
    if 0 < size && cap < size + data.utf8ByteSize then rotate path cap data.utf8ByteSize
    Net.appendSync path.toString data.toUTF8

/-- Atomically checks under `LOCK_EX` whether `uid` is already present in the folded log and,
only if absent, rotates if needed and appends `event`. Returns `true` when appended and `false`
when deduplicated. -/
def appendIfAbsent (path : FilePath) (uid : String) (event : Json)
    (cap : Nat := Safehouse.logCapBytes) : IO Bool := do
  let data := event.compress ++ "\n"
  withLock path true do
    let folded ← foldLogUnlocked path
    if (folded.get? uid).isSome then return false
    let size ← if ← path.pathExists then pure (← path.metadata).byteSize.toNat else pure 0
    if 0 < size && cap < size + data.utf8ByteSize then rotate path cap data.utf8ByteSize
    Net.appendSync path.toString data.toUTF8
    return true

/-! ## `accept` and `reopen` -/

/-- An Update event from the event that set the finding's status: the same event with
activity 2, the new status, the modified time, new metadata (the `test` label kept, `benign` on
an accept, none on a reopen) and the reason as `comment`. -/
def statusUpdate (latest : String) (status : Status) (reason uuid : String) (now : Time) :
    Except String Json := do
  let .obj kv ← Json.parse latest | throw "the finding is not an object"
  let fs := kv.toList
  let some (.obj info) := fs.lookup "finding_info" | throw "the finding has no finding_info"
  let info := info.toList.filter (fun p => p.1 != "modified_time" && p.1 != "modified_time_dt")
    ++ [("modified_time", toJson (Audit.millis now)), ("modified_time_dt", Json.str now.format)]
  let wasTest := strs (Json.mkObj fs) ["metadata", "labels"] == [Safehouse.Ocsf.Label.test]
  let labels := if wasTest then some #[Safehouse.Ocsf.Label.test]
    else if status == .suppressed then some #[Safehouse.Ocsf.Label.benign] else none
  let drop := ["activity_id", "type_uid", "status_id", "finding_info", "metadata", "comment"]
  return Json.mkObj <| fs.filter (fun p => !drop.contains p.1) ++
    [ ("activity_id", toJson activityUpdate),
      ("type_uid", toJson (Safehouse.Ocsf.typeUid Safehouse.Ocsf.detectionFinding activityUpdate)),
      ("status_id", toJson status.id), ("finding_info", Json.mkObj info),
      ("metadata", toJson (Audit.metadata uuid now labels)) ]
    ++ (if reason.isEmpty then [] else [("comment", Json.str reason)])

/-- A finding uid as `accept` and `reopen` take it: `pkg-` and 32 lower-case hex digits. -/
def validUid (s : String) : Bool :=
  s.startsWith "pkg-" && s.length == 36 &&
    (s.drop 4).all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

def maxReason : Nat := 200

/-- One line of at most 200 characters, with no control, line or paragraph separator or
bidirectional formatting character. -/
def validReason (s : String) : Bool :=
  s.length ≤ maxReason && cleanText s && !s.any fun c => c == ' ' || c == ' '

#guard validUid "pkg-0123456789abcdef0123456789abcdef" &&
  !validUid "pkg-0123456789ABCDEF0123456789abcdef" &&
  !validUid "pkg-0123456789abcdef0123456789abcde"
#guard validReason (String.ofList (List.replicate maxReason 'a')) &&
  !validReason (String.ofList (List.replicate (maxReason + 1) 'a')) &&
  !validReason "x\u202ey" && !validReason "x\u2028y"

end PkgGuard.Events
