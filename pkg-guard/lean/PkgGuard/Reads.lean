import PkgGuard.Shim
import PkgGuard.AuditRun
import PkgGuard.Observe
import PkgGuard.Recall
import Safehouse.Attention

/-!
# The reads and the commands on findings

`list`, `attention`, `status`, `advisories` and `lookup` read the data directory; `accept` and
`reopen` add one Update event to the log that holds the finding. Text output escapes every
control and bidirectional character a name, a title or a reason may hold; JSON
output is JSON-escaped. Attention output holds no local path: `audit.json` keeps the projects,
and `advisories` prints them locally to the user's terminal.
-/

namespace PkgGuard.Reads

open Lean (Json ToJson toJson fromJson? JsonNumber)
open System (FilePath)
open Std (HashMap)
open Safehouse.Attention (Item Entity Page ItemStatus EntityKind)
open Safehouse.Ocsf (Severity)
open Shim (escape)

def moduleName : String := Audit.moduleName
def version : String := Audit.version

def printJson (j : Json) : IO Unit := IO.println j.compress

/-! ## `list` -/

/-- Newest attempt first; a time that does not parse after the rest; then by uid. -/
def before (a b : Events.Record) : Bool :=
  match Time.parse? a.lastSeen, Time.parse? b.lastSeen with
  | some x, some y => Time.after x y || (!Time.after y x && a.uid < b.uid)
  | some _, none => true
  | none, some _ => false
  | none, none => a.uid < b.uid

def installs (f : Events.Fold) : List Events.Record :=
  (f.list.toArray.qsort before).toList

def Record.listJson (r : Events.Record) : Json :=
  Json.mkObj <|
    [("uid", Json.str r.uid), ("status_id", toJson r.status)]
    ++ (if r.comment.isEmpty then [] else [("comment", Json.str r.comment)])
    ++ (if !r.rule.isEmpty && Safehouse.Attention.validCursor r.rule then [("rule", Json.str r.rule)] else [])
    ++ (if r.label.isEmpty then [] else [("label", Json.str r.label)])
    ++ [ ("severity_id", toJson r.severity), ("title", Json.str r.title),
         ("ecosystem", Json.str r.ecosystem), ("name", Json.str r.name),
         ("requested", Json.str r.requested), ("match", Json.str r.matchKind.toWire),
         ("mal_ids", Json.arr (r.malIds.map Json.str).toArray), ("tool", Json.str r.tool),
         ("command", Json.str r.command), ("action", Json.str r.action) ]
    ++ (if r.processUid.isEmpty then [] else [("process_uid", Json.str r.processUid)])
    ++ [ ("count", toJson r.count), ("first_seen", Json.str r.firstSeen),
         ("last_seen", Json.str r.lastSeen) ]

def listJson (f : Events.Fold) : Json :=
  Json.mkObj <|
    [ ("contract_version", Json.str Safehouse.contractVersion), ("module", Json.str moduleName),
      ("version", Json.str version),
      ("findings", Json.arr ((installs f).map Record.listJson).toArray) ]
    ++ (if f.skipped == 0 then [] else [("skipped_lines", toJson f.skipped)])

def listLine (r : Events.Record) : String :=
  let pkg := r.ecosystem ++ "/" ++ r.name ++ (if r.requested.isEmpty then "" else " " ++ r.requested)
  let state := if r.isOpen then "" else " (accepted)"
  escape s!"{r.lastSeen}  {r.uid}  {r.action} {r.tool} {pkg}: {r.matchKind.toWire} ({", ".intercalate r.malIds}) x{r.count}{state}"

def warnSkipped (f : Events.Fold) : IO Unit := do
  if 0 < f.skipped then
    IO.eprintln s!"pkg-guard: skipped {f.skipped} corrupt lines in events.jsonl"

def readFold (path : FilePath) : IO Events.Fold := Events.foldLog path

def list (dir : FilePath) (asJson : Bool) : IO Unit := do
  let f ← readFold (Events.eventsPath dir)
  warnSkipped f
  if asJson then printJson (listJson f)
  else
    if (installs f).isEmpty then IO.println "no blocked installs"
    for r in installs f do IO.println (listLine r)

/-! ## `attention` -/

/-- A time the contract's schema takes: UTC, with `Z`. -/
def contractTime? (s : String) : Option String :=
  if (Time.parse? s).isSome && s.endsWith "Z" then some s else none

def package (eco name : String) : Option String :=
  (Ecosystem.ofKey? eco).map (·.key name)

/-- A contract-valid `fact_key` (1..200 printable ASCII chars without spaces, quotes or
backslashes): the package identity itself when it fits, else its stable hash. -/
def factKeyOf (raw : String) : String :=
  if Safehouse.Attention.validCursor raw then raw else uidOf ["fact", raw]

/-- The hub/contract family for an install finding. -/
def installKind (r : Events.Record) : String :=
  if r.action == "observed" then "pkg.installed"
  else if r.matchKind == .unpinned then "pkg.unpinned"
  else "pkg.blocked"

/-- An install the shims blocked (or an observed install). The package entity carries
the version whenever the requested version matched; the process entity is the shim's process. -/
def installItem (r : Events.Record) : Option Item := do
  let title := if r.title.isEmpty && !r.name.isEmpty
    then s!"Known-malicious {r.ecosystem} package: {r.name}" else r.title
  if r.uid.isEmpty || title.isEmpty then none
  let pkg := (package r.ecosystem r.name).map fun k =>
    if r.matchKind == .version && !r.requested.isEmpty then k ++ "@" ++ r.requested else k
  let entities := (pkg.map fun id => ({ kind := .package, id } : Entity)).toList
    ++ (if r.processUid.isEmpty then [] else [{ kind := .process, id := r.processUid }])
  return {
    uid := r.uid, title, module_ := moduleName,
    rule := if r.rule.isEmpty then none else some r.rule,
    kind := some (installKind r),
    factKey := pkg.map factKeyOf,
    severity := (Severity.ofId? r.severity).map some,
    status := ItemStatus.ofId? r.status,
    labels := if r.label.isEmpty then none else some #[r.label],
    firstSeen := contractTime? r.firstSeen, lastSeen := contractTime? r.lastSeen,
    closedAt := if r.isOpen then none else contractTime? r.closedAt,
    count := some r.count,
    nextStep := some (if r.action == "observed" then Observe.nextStep r.matchKind else Shim.nextStep r.matchKind),
    entities := if entities.isEmpty then none else some entities.toArray }

/-- The hub/contract family for an audit finding. -/
def auditKind (f : Audit.Finding) : String :=
  if !f.malIds.isEmpty then
    if f.title.startsWith "Known-malicious package on the host:" then "pkg.installed"
    else "pkg.lockfile"
  else if !f.kev.isEmpty then "pkg.exploited"
  else "pkg.vulnerable"

/-- A High finding of the last audit, keyed by the package version and not the project
or the severity, so a KEV upgrade keeps the same fact key. -/
def auditItem (f : Audit.Finding) : Item :=
  let pkg := f.eco.key f.name ++ "@" ++ f.version
  { uid := f.uid, title := f.title, module_ := moduleName, rule := some f.rule.1,
    kind := some (auditKind f),
    factKey := some (factKeyOf pkg), severity := some (some f.severity), status := some .new,
    firstSeen := contractTime? f.firstSeen, lastSeen := contractTime? f.lastSeen,
    count := some 1, nextStep := some Audit.nextStep,
    entities := some #[{ kind := .package, id := pkg }] }

/-- The audit's items: its High findings that have not been accepted. -/
def auditItems (accepted : String → Bool) (fs : List Audit.Finding) : List Item :=
  ((Audit.attention fs).filter fun f => !accepted f.uid).map auditItem

/-- An accepted audit finding is not an item. -/
theorem accepted_not_item (accepted : String → Bool) (fs : List Audit.Finding)
    (f : Audit.Finding) (h : accepted f.uid = true) :
    f.uid ∉ (auditItems accepted fs).map (·.uid) := by
  intro hm
  simp only [auditItems, List.map_map, List.mem_map, List.mem_filter, Function.comp_def,
    auditItem] at hm
  obtain ⟨g, ⟨_, hg⟩, heq⟩ := hm
  rw [heq] at hg
  simp [h] at hg

/-- Appending an accept Update for `f.uid` to the audit event log removes `f.uid` from
`auditItems`. -/
theorem folded_accept_not_audit_item (lines : Array String) (line : String) (j : Json)
    (fs : List Audit.Finding) (f : Audit.Finding) (r : Events.Record)
    (hparse : Json.parse line = .ok j)
    (hget : (Events.fold lines).get? f.uid = some r)
    (hobj : ∃ kv, j = .obj kv)
    (hcls : Events.nat j ["class_uid"] = Safehouse.Ocsf.detectionFinding)
    (huid : Events.str j ["finding_info", "uid"] = f.uid)
    (hne : f.uid ≠ "")
    (hact : Events.nat j ["activity_id"] = Events.activityUpdate)
    (htime : Events.str j ["time_dt"] = r.lastSeen)
    (hst : Events.nat j ["status_id"] = Safehouse.Ocsf.Status.suppressed.id) :
    f.uid ∉ (auditItems (Events.fold (lines.push line)).accepted fs).map (·.uid) :=
  accepted_not_item _ fs f (Events.fold_push_accept lines line j f.uid r
    hparse hget hobj hcls huid hne hact htime hst).1

/-- An audit item's `fact_key` holds neither the project path nor the severity: two findings
for the same package version produce the exact same `fact_key`. -/
theorem fact_key_stable (f₁ f₂ : Audit.Finding)
    (heco : f₁.eco = f₂.eco) (hname : f₁.name = f₂.name) (hver : f₁.version = f₂.version) :
    (auditItem f₁).factKey = (auditItem f₂).factKey := by
  simp only [auditItem, heco, hname, hver]

/-- Changing an audit finding's project path or severity leaves its `fact_key` unchanged. -/
theorem fact_key_independent_of_project_and_severity (f : Audit.Finding)
    (project : String) (severity : Severity) :
    (auditItem { f with project, severity }).factKey = (auditItem f).factKey :=
  fact_key_stable _ _ rfl rfl rfl

/-- Wired into `Audit.derive`: deriving the same pinned package at different places (project paths)
or with different advisory/KEV inputs (severities) produces the exact same `fact_key`. -/
theorem derive_fact_key_stable (p : Pinned) (place₁ place₂ : Audit.Place)
    (mal₁ mal₂ adv₁ adv₂ : List Entry) (kev₁ kev₂ : String → Bool) (t₁ t₂ : String)
    (f₁ f₂ : Audit.Finding)
    (h₁ : Audit.derive p place₁ mal₁ adv₁ kev₁ t₁ = some f₁)
    (h₂ : Audit.derive p place₂ mal₂ adv₂ kev₂ t₂ = some f₂) :
    (auditItem f₁).factKey = (auditItem f₂).factKey := by
  have heq : ∀ place mal adv kev t f, Audit.derive p place mal adv kev t = some f →
      f.eco = p.eco ∧ f.name = p.name ∧ f.version = p.version := by
    intro place mal adv kev t f hd
    unfold Audit.derive at hd
    cases hs : findingSeverity (Audit.request p) mal adv kev with
    | none => simp [hs] at hd
    | some sev =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at hd
      rw [← hd]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e₁, n₁, v₁⟩ := heq place₁ mal₁ adv₁ kev₁ t₁ f₁ h₁
  obtain ⟨e₂, n₂, v₂⟩ := heq place₂ mal₂ adv₂ kev₂ t₂ f₂ h₂
  exact fact_key_stable f₁ f₂ (e₁.trans e₂.symm) (n₁.trans n₂.symm) (v₁.trans v₂.symm)

/-- When `Events.fold` accepts an install finding `r`, its `installItem` has status `suppressed`
(never `new`). -/
theorem installItem_suppressed_of_accept (r : Events.Record) (item : Item)
    (hst : r.status = Safehouse.Ocsf.Status.suppressed.id)
    (hitem : installItem r = some item) :
    item.status = some .suppressed := by
  unfold installItem at hitem
  generalize (if r.title.isEmpty && !r.name.isEmpty
    then s!"Known-malicious {r.ecosystem} package: {r.name}" else r.title) = title at hitem
  dsimp only at hitem
  split at hitem
  · simp at hitem
  · simp only [pure, Option.some.injEq] at hitem
    rw [← hitem]
    simp [hst, Safehouse.Ocsf.Status.id, ItemStatus.ofId?]

/-- Every audit item is a High finding of the file. -/
theorem audit_item_high (accepted : String → Bool) (fs : List Audit.Finding) (x : Item)
    (h : x ∈ auditItems accepted fs) : ∃ f ∈ fs, f.severity = .high ∧ x.uid = f.uid := by
  simp only [auditItems, List.mem_map, List.mem_filter] at h
  obtain ⟨f, ⟨hf, _⟩, rfl⟩ := h
  have := (Audit.attention_iff ⟨fs, [], []⟩ f).1 hf
  exact ⟨f, this.1, this.2.1, rfl⟩

def staleSecs : Int := Shim.staleSecs

def ruleIndexStale : String := "pkg.index_stale"
def ruleUnreadLockfiles : String := "pkg.unread_lockfiles"

/-- The index older than 7 days: the shims and the audit match against stale
records. One uid for the condition, so the hub keeps one item. -/
def staleItem (updated now : Time) : Option Item :=
  if staleSecs < now.secs - updated.secs then
    some {
      uid := uidOf [ruleIndexStale], title := "The malicious-package index is older than 7 days",
      module_ := moduleName, rule := some ruleIndexStale, kind := some ruleIndexStale,
      factKey := some ruleIndexStale,
      severity := some (some .medium), status := some .new,
      firstSeen := some ({ updated with secs := updated.secs + staleSecs, offset := 0 } : Time).format,
      lastSeen := some ({ now with offset := 0 } : Time).format, count := some 1,
      nextStep := some "Run pkg-guard update; pkg-guard status shows the last update" }
  else none

/-- Lockfiles the last audit could not read: `unread` of them, `unsupported` of
those in a format pkg-guard does not read or with no exact pin. The counts only, never a path. -/
def unreadItem (unread unsupported : Nat) (at_ : String) : Option Item :=
  if unread == 0 then none
  else some {
    uid := uidOf [ruleUnreadLockfiles],
    title := s!"The last audit could not read {unread} lockfiles ({unsupported} of a format pkg-guard does not read)",
    module_ := moduleName, rule := some ruleUnreadLockfiles, kind := some ruleUnreadLockfiles,
    factKey := some ruleUnreadLockfiles,
    severity := some (some .low), status := some .new, lastSeen := contractTime? at_,
    count := some 1,
    nextStep := some "Run pkg-guard audit by hand; its summary counts the lockfiles it could not read" }

/-! ## Run records -/

/-- The run records, newest first, with their kind. -/
def runs (dir : FilePath) : IO (List (String × Json)) := do
  let d := dir / "runs"
  unless ← d.isDir do return []
  let names := (← d.readDir).filterMap fun e =>
    if e.fileName.endsWith ".json" then some e.fileName else none
  let names := (names.qsort (· > ·)).toList
  names.filterMapM fun (n : String) => do
    try
      match Json.parse (← IO.FS.readFile (d / n)) with
      | .ok j => return some (n, j)
      | .error _ => return none
    catch _ => return none

def kindOf (name : String) (j : Json) : String :=
  match j.getObjValAs? String "kind" with
  | .ok k => k
  | .error _ => if name.endsWith "-audit.json" then "audit" else
      if name.endsWith "-watch.json" then "watch" else "update"

/-- A run still `running` two hours after it started died without writing its end. -/
def staleRunSecs : Int := 2 * 3600

def outcomeOf (j : Json) (now : Time) : Safehouse.Status.Outcome :=
  match j.getObjValAs? Safehouse.Status.Outcome "outcome" with
  | .ok .running =>
    match (j.getObjValAs? String "started").toOption.bind Time.parse? with
    | some t => if staleRunSecs < now.secs - t.secs then .failed else .running
    | none => .running
  | .ok o => o
  | .error _ => .failed

def modeNat (j : Json) (k : String) : Option Nat :=
  (j.getObjValD "mode" |>.getObjValAs? String k).toOption.bind String.toNat?

/-- The last audit that read lockfiles: those it could not read, in a format it reads. -/
def unreadable (j : Json) : Option Nat := do
  let unread ← modeNat j "unread"
  let unsupported ← modeNat j "unsupported"
  return unread - unsupported

def pruneKeep : Nat := 100

/-- Keeps the newest `pruneKeep` records of each kind. -/
def pruneRuns (dir : FilePath) : IO Unit := do
  let mut seen : HashMap String Nat := {}
  for (n, j) in ← runs dir do
    let k := kindOf n j
    let c := seen.getD k 0
    seen := seen.insert k (c + 1)
    if pruneKeep ≤ c then
      try IO.FS.removeFile (dir / "runs" / n) catch _ => pure ()

/-! ## `status` -/

/-- The core's per-rule counts: findings by rule, UTC day of the first event, severity and
label, for the 30 UTC days up to today. -/
def ruleCounts (folds : List Events.Fold) (now : Time) : Array Safehouse.Status.RuleCount :=
  let day (secs : Int) : String := (({ secs, offset := 0 } : Time).format.take 10).toString
  let today := day now.secs
  let first := day (now.secs - 29 * 86400)
  let tally := folds.foldl (init := ({} : HashMap (String × String × Nat × String) Nat)) fun t f =>
    f.list.foldl (init := t) fun t r =>
      if !r.createdFirst then t
      else
        let d := day (r.firstMillis / 1000)
        if d < first || today < d then t
        else
          let label := if r.label.isEmpty then Safehouse.Status.labelNone else r.label
          let k := (r.rule, d, r.firstSeverity, label)
          t.insert k (t.getD k 0 + 1)
  let rows := tally.toArray.filterMap fun ((rule, d, sev, label), count) =>
    (Severity.ofId? sev).map fun severity => (({ rule, day := d, severity, label, count } :
      Safehouse.Status.RuleCount), sev)
  let lt (a b : Safehouse.Status.RuleCount × Nat) : Bool :=
    if a.1.day != b.1.day then a.1.day < b.1.day
    else if a.1.rule != b.1.rule then a.1.rule < b.1.rule
    else if a.2 != b.2 then a.2 < b.2
    else a.1.label < b.1.label
  (rows.qsort lt).map (·.1)

def waitingWhy (kind : String) : Option String :=
  if kind == "audit" then some "pkg-guard audit cannot check the projects' lockfiles" else none

structure Seen where
  index : Option Store.Meta
  runs : List (String × Json)
  now : Time
  /-- Where the run records were read: `last_run.record` names the file read, not the path
  written inside it, as the Go `status` did. -/
  runsDir : FilePath := "runs"

def Seen.last (s : Seen) (kind : String) : Option Json :=
  (s.runs.find? fun (n, j) => kindOf n j == kind).map (·.2)

def Seen.lastAuditRead (s : Seen) : Option Json :=
  (s.runs.find? fun (n, j) => kindOf n j == "audit" && (unreadable j).isSome).map (·.2)

def jsonNat (n : Nat) : JsonNumber := JsonNumber.fromNat n

def status (s : Seen) (folds : List Events.Fold) : Safehouse.Status.Batch :=
  let indexWait : List Safehouse.Status.Waiting :=
    match s.index with
    | none => [{ what := "no malicious-package index", why := "run pkg-guard update" }]
    | some m =>
      if staleSecs < s.now.secs - m.updated.secs then
        [{ what := "malicious-package index older than 7 days",
           why := s!"last updated {({ m.updated with offset := 0 } : Time).format}; run pkg-guard update" }]
      else []
  let kinds := ["update", "audit"]
  let failed := kinds.any fun k => (s.last k).any fun j => outcomeOf j s.now == .failed
  let runWait : List Safehouse.Status.Waiting := kinds.filterMap fun k => do
    let j ← s.last k
    let why ← waitingWhy k
    if outcomeOf j s.now == .waiting then
      let rawWhat := ((j.getObjValAs? String "error").toOption.getD "").trimAscii.toString
      let what := if rawWhat.isEmpty then s!"{k} waiting" else rawWhat
      some { what, why }
    else none
  let unsupported := (s.last "audit").bind (modeNat · "unsupported") |>.getD 0
  let formatWait : List Safehouse.Status.Waiting :=
    if unsupported == 0 then []
    else [{ what := "lockfiles of a format pkg-guard does not read, or with no exact pin",
            why := "pkg-guard audit derives no finding from them", count := some (some unsupported) }]
  let lastRun : Option Safehouse.Status.LastRun := s.runs.head?.bind fun (name, j) =>
    match fromJson? (α := Safehouse.Status.LastRun) j with
    | .ok lr => some { lr with outcome := outcomeOf j s.now, extra := [], record := (s.runsDir / name).toString }
    | .error _ => none
  let own : Safehouse.Status.BatchOwn :=
    if lastRun.any (·.outcome == .running) then .running
    else if failed then .failed
    else if !(indexWait ++ runWait).isEmpty then .waiting
    else .idle
  let age : Option JsonNumber := s.index.map fun m => jsonNat (s.now.secs - m.updated.secs).toNat
  { module := moduleName, version, own, lastRun,
    waiting := (indexWait ++ runWait ++ formatWait).toArray,
    ruleCounts := some (ruleCounts folds s.now),
    coverage := some #[
      { name := "index_age", value := age, limit := jsonNat staleSecs.toNat, unit := .seconds },
      { name := "unreadable_lockfiles", value := s.lastAuditRead.bind unreadable |>.map jsonNat,
        limit := jsonNat 0, unit := .count }],
    fixtureRecall := some (Recall.fixtureRecall s.now) }

def seen (dir : FilePath) : IO Seen := do
  let index ← if ← (Store.metaPath dir).pathExists then pure (← Store.loadMeta dir).toOption else pure none
  return { index, runs := ← runs dir, now := ← Time.now, runsDir := dir / "runs" }

def statusCmd (dir : FilePath) (asJson : Bool) : IO Unit := do
  let s ← seen dir
  let folds := [← readFold (Events.eventsPath dir), ← readFold (Store.auditEventsPath dir)]
  let b := status s folds
  if asJson then printJson (toJson b)
  else
    IO.println s!"{b.module} {b.version}: {b.state.toWire}"
    if let some lr := b.lastRun then IO.println s!"last update {lr.id}: {lr.outcome}"
    for w in b.waiting do
      IO.println (escape s!"waiting: {w.what} ({w.why})")

/-! ## `attention` -/

def loadAudit (dir : FilePath) : IO Audit.File := do
  let path := Store.auditPath dir
  let empty : Audit.File := { checked := "", lockfiles := 0, unread := 0, packages := 0, findings := [] }
  unless ← path.pathExists do return empty
  let j ← IO.ofExcept ((Json.parse (← IO.FS.readFile path)).mapError (s!"audit.json: {·}"))
  let n (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
  let fs ← IO.ofExcept ((Audit.previous j).mapError (s!"audit.json: {·}"))
  return { checked := (j.getObjValAs? String "checked").toOption.getD "", lockfiles := n "lockfiles",
           unread := n "unread", packages := n "packages", findings := fs }

/-- One attention row with its total order key: group (0 install, 1 audit, 2 health),
nanoseconds of `last_seen` descending (0 for audit/health), then uid ascending. -/
structure Row where
  group : Nat
  seen : Int
  item : Item

instance : Inhabited Row := ⟨{ group := 0, seen := 0, item := { uid := "", title := "", module_ := "" } }⟩

def Row.cursor (r : Row) : String := s!"{r.group}_{r.seen}_{r.item.uid}"

def rowBefore (a b : Row) : Bool :=
  a.group < b.group ||
    (a.group == b.group && (a.seen > b.seen || (a.seen == b.seen && a.item.uid < b.item.uid)))

private def nanosOf (s : String) : Int :=
  match Time.parse? s with
  | some t => t.secs * 1000000000 + t.nanos
  | none => 0

def attentionRows (s : Seen) (installs auditLog : Events.Fold) (a : Audit.File) : List Row :=
  let g0 : List Row := (Reads.installs installs).filterMap fun r =>
    (installItem r).map fun item => { group := 0, seen := nanosOf r.lastSeen, item }
  let g1 : List Row := (auditItems auditLog.accepted a.findings).map fun item =>
    { group := 1, seen := 0, item }
  let g2 : List Row :=
    ((s.index.bind fun m => staleItem m.updated s.now).toList
      ++ (s.lastAuditRead.bind fun j => do
            unreadItem (← modeNat j "unread") ((modeNat j "unsupported").getD 0)
              ((j.getObjValAs? String "started").toOption.getD "")).toList).map
      fun item => { group := 2, seen := 0, item }
  let all := (g0 ++ g1 ++ g2).filter fun r => !r.item.expired (Audit.millis s.now)
  (all.toArray.qsort rowBefore).toList

def items (s : Seen) (installs auditLog : Events.Fold) (a : Audit.File) : List Item :=
  (attentionRows s installs auditLog a).map (·.item)

/-- The rows strictly after `cursor`. Refuses a malformed cursor or one not in this module's
format. -/
def afterCursor (cursor : String) (all : List Row) : Except String (List Row) := do
  unless Safehouse.Attention.validCursor cursor do
    throw "cursor: not the contract's shape"
  match cursor.splitOn "_" with
  | [gStr, sStr, uid] =>
    let some g := gStr.toNat? | throw "cursor: not this module's"
    if g > 2 then throw "cursor: not this module's"
    let some seen := sStr.toInt? | throw "cursor: not this module's"
    unless Events.validUid uid do throw "cursor: not this module's"
    let pivot : Row := { group := g, seen, item := { uid, title := "", module_ := "" } }
    return all.filter (rowBefore pivot ·)
  | _ => throw "cursor: not this module's"

/-- One attention page, respecting `SAFEHOUSE_READ_CURSOR`, `SAFEHOUSE_READ_LIMIT` and the
contract's 1 MiB page bound. -/
def attentionPage (s : Seen) (installs auditLog : Events.Fold) (a : Audit.File)
    (cursor limit : Option String) : Except String Page := do
  let all := attentionRows s installs auditLog a
  let n ← match limit with
    | none => pure (all.length + 1)
    | some l =>
      match l.toNat? with
      | some v => if v == 0 then throw "limit: not a positive number" else pure v
      | none => throw "limit: not a positive number"
  let start ← match cursor with
    | none => pure all
    | some c => afterCursor c all
  let fit := start.filter (·.item.fits)
  let r := Safehouse.Attention.cut (Safehouse.Attention.itemBytes ·.item)
    Safehouse.Attention.itemBudget n fit
  return { items := (r.1.map (·.item)).toArray,
           nextCursor := Safehouse.Attention.nextCursor Row.cursor r }

def idText (id : Option Nat) : String := (id.map toString).getD "-"

def attention (dir : FilePath) (asJson : Bool) : IO Unit := do
  let installs ← readFold (Events.eventsPath dir)
  warnSkipped installs
  let s ← seen dir
  let auditLog ← readFold (Store.auditEventsPath dir)
  let audit ← loadAudit dir
  if asJson then
    let cursor := (← IO.getEnv "SAFEHOUSE_READ_CURSOR").filter (· != "")
    let limit := (← IO.getEnv "SAFEHOUSE_READ_LIMIT").filter (· != "")
    let page ← IO.ofExcept ((attentionPage s installs auditLog audit cursor limit).mapError IO.userError)
    printJson (toJson page)
  else
    let xs := items s installs auditLog audit
    if xs.isEmpty then IO.println "nothing to look at"
    for x in xs do
      IO.println (escape s!"{x.lastSeen.getD ""}  {x.uid}  severity {idText (x.severity.join.map (·.id))}  status {idText (x.status.map (·.id))}  {x.title}")

/-! ## `advisories` -/

def advisories (dir : FilePath) (asJson : Bool) : IO Unit := do
  let a ← loadAudit dir
  if asJson then printJson a.toJson
  else if a.checked.isEmpty then IO.println "no audit yet; run pkg-guard audit"
  else
    IO.println s!"checked {escape a.checked}: {a.lockfiles} lockfiles ({a.unread} unread), {a.packages} package versions, {a.findings.length} findings"
    for f in a.findings do
      let ids := f.malIds ++ f.kev ++ f.advisoryIds
      IO.println (escape s!"severity {f.severity.id}  {f.eco.key f.name}@{f.version}  {(f.project : FilePath) / f.lockfile}  {",".intercalate ids}  {f.uid}")

/-! ## `lookup` -/

def lookupEcosystems : List Ecosystem := [.npm, .pypi, .cratesIo, .go]

/-- Parses a lookup line's JSON spec only when within `Lockfile.maxDepth`; deep or invalid specs
become `Json.null` without recursing in `Lean.Json.parse`. -/
def parseLookupSpec (spec : String) : Json :=
  match Lockfile.shallow spec with
  | .ok () => (Json.parse spec).toOption.getD Json.null
  | .error _ => Json.null

theorem parseLookupSpec_deep (spec : String) (h : Lockfile.maxDepth < Lockfile.nesting spec) :
    parseLookupSpec spec = Json.null := by
  have hle : ¬ (Lockfile.nesting spec ≤ Lockfile.maxDepth) := Nat.not_le.mpr h
  simp [parseLookupSpec, Lockfile.shallow, hle]

/-- The index lines of one package, via binary search on the sorted TSV index. -/
def lookupJson (index : FilePath) (eco name : String) : IO (Except String Json) := do
  let some e := lookupEcosystems.find? (·.keyPrefix == eco.toLower)
    | return .error s!"unknown ecosystem \"{escape eco}\""
  let key := e.key name
  let matched ← Net.tsvLookup index.toString key
  let mut found : Array Json := #[]
  for line in matched do
    match line.splitOn "\t" with
    | [_, id, spec] =>
      found := found.push (Json.mkObj [("id", Json.str id), ("spec", parseLookupSpec spec)])
    | _ => continue
  return .ok (Json.mkObj [("key", Json.str key), ("matches", Json.arr found)])

/-! ## `accept` and `reopen` -/

inductive SetStatus where
  | accept
  | reopen
  deriving DecidableEq

def SetStatus.name : SetStatus → String
  | .accept => "accept"
  | .reopen => "reopen"

/-- Accept or reopen one finding, an install's in `events.jsonl` or an audit's in
`audit-events.jsonl`: one Update event in that log. A finding already so is an error, so the
console offers no Undo for a call that changed nothing. -/
def setStatus (dir : FilePath) (op : SetStatus) (uid reason : String) : IO Unit := do
  let logs := [Events.eventsPath dir, Store.auditEventsPath dir]
  let mut found : Option (FilePath × Events.Record) := none
  for log in logs do
    if found.isSome then break
    if let some r := (← readFold log).get? uid then found := some (log, r)
  let some (log, r) := found | throw (IO.userError s!"no finding {uid}")
  let (status, ok, done, refused) := match op with
    | .accept => (Safehouse.Ocsf.Status.suppressed, r.isOpen, "accepted", s!"{uid} is already accepted")
    | .reopen => (Safehouse.Ocsf.Status.new, r.status == Safehouse.Ocsf.Status.suppressed.id,
        "reopened", s!"{uid} is not accepted")
  unless ok do throw (IO.userError refused)
  let now ← Time.now
  let e ← IO.ofExcept ((Events.statusUpdate r.statusLine.2 status reason
    (← Audit.uuid7 (Audit.millis now)) now).mapError IO.userError)
  Events.append log [e]
  IO.println s!"{done} {uid}"

/-! ## `shims install` -/

def defaultShimDir : IO (Except String FilePath) := do
  match ← IO.getEnv "HOME" with
  | some h => if (h : FilePath).isAbsolute then return .ok ((h : FilePath) / ".local" / "lib" / "pkg-guard" / "bin")
              else return .error "$HOME is not an absolute path"
  | none => return .error "$HOME is not defined"

def installShims (dir : FilePath) : IO Unit := do
  let self ← IO.FS.realPath (← IO.appPath)
  IO.FS.createDirAll dir
  for tool in Shim.tools do
    let link := dir / tool
    if ← Net.lexists link.toString then
      unless (← Net.isSymlink link.toString) && (← Shim.isPkgGuard link) do
        throw (IO.userError s!"{escape link.toString} exists and is not a pkg-guard shim; not replaced")
      IO.FS.removeFile link
    Net.symlink self.toString link.toString
  IO.println (escape s!"shims {", ".intercalate Shim.tools} in {dir} -> {self}")
  IO.println "Add this line to your shell rc, after the lines that set up nvm, pyenv and cargo, then open a new shell:"
  IO.println (escape s!"export PATH=\"{dir}:$PATH\"")

end PkgGuard.Reads
