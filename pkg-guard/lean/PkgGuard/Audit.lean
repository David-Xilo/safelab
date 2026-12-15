import Std.Data.HashMap
import Std.Data.HashSet
import Lean.Data.Json.FromToJson.Basic
import Safehouse.Contract
import Safehouse.Ocsf
import PkgGuard.Hit
import PkgGuard.Lockfile
import PkgGuard.Store

/-!
# The audit, its pure part

What `audit` decides, over values: the finding a pinned version makes (`derive`), how a
run's findings meet the previous run's (`diff`), the attention items, and the JSON of
`audit.json` and of an `audit-events.jsonl` line.

- A finding is High for a MAL record or a CVE on the KEV list, Medium for a high or critical
  advisory, else Low (`findingSeverity`); its uid is `pkg-` and 32 hex digits of SHA-256
  over project, package and severity (`findingUid`). Its records are those of `hit`: a
  definite hit keeps no incomparable rider.
- A previous finding the run does not find again closes only when its lockfile was read or is
  gone; one in a project with an unread lockfile, or whose lockfile or host source was not
  reached, stays open as it was: `resolved_iff`, `kept_of_not_closes`, `unread_stays`.
- The attention items are the open High findings, and only those (`attention_iff`).
-/

namespace PkgGuard.Audit

open Lean (Json ToJson toJson)
open Safehouse.Ocsf (Severity)

/-- One finding as `audit.json` keeps it: the Go `AuditFinding`. -/
structure Finding where
  uid : String
  severity : Severity
  title : String
  eco : Ecosystem
  name : String
  version : String
  /-- The lockfile's directory, `host`, or a Go binary's directory. -/
  project : String
  /-- The lockfile's name, the host source, or the Go binary's name. -/
  lockfile : String
  malIds : List String := []
  advisoryIds : List String := []
  cves : List String := []
  kev : List String := []
  /-- The highest GitHub severity among the advisories, as written. -/
  advSeverity : String := ""
  firstSeen : String := ""
  lastSeen : String := ""
  deriving Repr

/-- Where a pinned version was found. -/
structure Place where
  project : String
  lockfile : String
  /-- A host source rather than a project's lockfile; only the MAL title says so. -/
  host : Bool := false
  deriving DecidableEq, Repr

/-! ## One finding -/

def sortedSet (xs : List String) : List String :=
  (xs.mergeSort (· ≤ ·)).eraseDups

/-- The highest-ranked severity text, the first of equal rank, as the Go `check` keeps it. -/
def maxSeverity (entries : List Entry) : String :=
  entries.foldl (init := "") fun best e =>
    match e.spec.advisory with
    | some a => if severityRank a.severity > severityRank best then a.severity else best
    | none => best

def request (p : Pinned) : Request :=
  { eco := p.eco.keyPrefix, name := p.name, version := p.version, exact := !p.version.isEmpty }

def title (place : Place) (pkg : String) (mal kev : Bool) : String :=
  if mal then
    (if place.host then "Known-malicious package on the host: "
     else "Known-malicious package in a lockfile: ") ++ pkg
  else if kev then "Known-exploited vulnerability: " ++ pkg
  else "Vulnerable package: " ++ pkg

/-- The finding of a pinned version, `none` when no record covers it. `mal` and `advisories`
are the entries of its key in each index, in index order. -/
def derive (p : Pinned) (place : Place) (mal advisories : List Entry) (kev : String → Bool)
    (at_ : String) : Option Finding := do
  let r := request p
  let sev ← findingSeverity r mal advisories kev
  let malIds := ((definiteHit r mal).map (·.entries.map (·.id))).getD [] |>.mergeSort (· ≤ ·)
  let advEntries := ((definiteHit r advisories).map (·.entries)).getD []
  let cves := sortedSet (advEntries.flatMap (·.cves))
  let kevIds := cves.filter kev
  let pkg := p.eco.key p.name ++ "@" ++ p.version
  return {
    uid := findingUid place.project p.eco p.name p.version sev, severity := sev,
    title := title place pkg (!malIds.isEmpty) (!kevIds.isEmpty), eco := p.eco, name := p.name,
    version := p.version, project := place.project, lockfile := place.lockfile, malIds,
    advisoryIds := sortedSet (advEntries.map (·.id)), cves, kev := kevIds,
    advSeverity := maxSeverity advEntries, firstSeen := at_, lastSeen := at_ }

/-! ## The diff -/

/-- What this run saw of a previous finding's place. -/
inductive Seen where
  /-- The lockfile or host source was read. -/
  | read
  /-- The lockfile or binary is no longer there. -/
  | gone
  /-- The project has a lockfile that could not be read. -/
  | unread
  /-- Neither read nor gone: outside the roots, past the depth, or a skipped host source. -/
  | unreached
  deriving DecidableEq, Repr

/-- Only a read or a gone place closes a finding. -/
def Seen.closes : Seen → Bool
  | .read | .gone => true
  | .unread | .unreached => false

/-- As the Go `reconcile` asks it: an unread lockfile in the project outranks the rest. -/
def seenOf (unreadProject read gone : Bool) : Seen :=
  if unreadProject then .unread else if read then .read else if gone then .gone else .unreached

theorem seenOf_unread (read gone : Bool) : seenOf true read gone = .unread := rfl

structure Diff where
  /-- `audit.json`'s findings: this run's, each keeping the first sighting of the same uid,
  and the previous ones kept open, by severity, highest first, stably. -/
  findings : List Finding
  opened : List Finding
  resolved : List Finding

def bySeverity (fs : List Finding) : List Finding :=
  fs.mergeSort fun a b => b.severity.id ≤ a.severity.id

def uids (fs : List Finding) : List String := fs.map (·.uid)

/-- This run's findings `cur` against the previous run's `prev`, with what the run saw of each
previous finding's place. -/
def diff (cur prev : List Finding) (seen : Finding → Seen) : Diff :=
  let prevFirst : Std.HashMap String String :=
    prev.foldl (fun m f => if m.contains f.uid then m else m.insert f.uid f.firstSeen) {}
  let curSet : Std.HashSet String := Std.HashSet.ofList (uids cur)
  let prevSet : Std.HashSet String := Std.HashSet.ofList (uids prev)
  let carried := cur.map fun f =>
    match prevFirst.get? f.uid with
    | some firstSeen => { f with firstSeen }
    | none => f
  let missing := prev.filter fun f => !curSet.contains f.uid
  { findings := bySeverity (carried ++ missing.filter fun f => !(seen f).closes)
    opened := cur.filter fun f => !prevSet.contains f.uid
    resolved := missing.filter fun f => (seen f).closes }

theorem mem_bySeverity {f : Finding} {fs : List Finding} : f ∈ bySeverity fs ↔ f ∈ fs :=
  List.mem_mergeSort

/-- A previous finding resolves exactly when the run did not find it again and read or
missed its place. -/
theorem resolved_iff (cur prev : List Finding) (seen : Finding → Seen) (f : Finding) :
    f ∈ (diff cur prev seen).resolved ↔
      f ∈ prev ∧ f.uid ∉ uids cur ∧ (seen f).closes = true := by
  simp [diff, List.mem_filter]
  exact fun _ => and_comm

/-- One whose place was not read and is not gone stays open, unchanged. -/
theorem kept_of_not_closes (cur prev : List Finding) (seen : Finding → Seen) (f : Finding)
    (h : f ∈ prev) (hn : f.uid ∉ uids cur) (hc : (seen f).closes = false) :
    f ∈ (diff cur prev seen).findings := by
  simp only [diff, mem_bySeverity, List.mem_append, List.mem_filter]
  exact .inr ⟨⟨h, by simp [hn]⟩, by simp [hc]⟩

/-- A finding in a project with an unread lockfile never closes. -/
theorem unread_stays (cur prev : List Finding) (seen : Finding → Seen) (f : Finding)
    (hu : seen f = .unread) : f ∉ (diff cur prev seen).resolved := by
  simp [resolved_iff, hu, Seen.closes]

/-- No finding is lost: each previous one resolves, is found again, or stays open. -/
theorem accounted (cur prev : List Finding) (seen : Finding → Seen) (f : Finding)
    (h : f ∈ prev) :
    f ∈ (diff cur prev seen).resolved ∨ f.uid ∈ uids cur ∨ f ∈ (diff cur prev seen).findings := by
  by_cases hn : f.uid ∈ uids cur
  · exact .inr (.inl hn)
  · cases hc : (seen f).closes
    · exact .inr (.inr (kept_of_not_closes cur prev seen f h hn hc))
    · exact .inl ((resolved_iff cur prev seen f).2 ⟨h, hn, hc⟩)

/-- A new finding is one this run found that the previous run did not have. -/
theorem opened_iff (cur prev : List Finding) (seen : Finding → Seen) (f : Finding) :
    f ∈ (diff cur prev seen).opened ↔ f ∈ cur ∧ f.uid ∉ uids prev := by
  simp [diff, List.mem_filter]

/-! ## The attention items -/

/-- Attention selection: High and with a uid. -/
def attention (fs : List Finding) : List Finding :=
  fs.filter fun f => f.severity == .high && !f.uid.isEmpty

/-- The attention items are the High findings `audit.json` keeps open, and no other. -/
theorem attention_iff (d : Diff) (f : Finding) :
    f ∈ attention d.findings ↔ f ∈ d.findings ∧ f.severity = .high ∧ f.uid ≠ "" := by
  simp [attention, List.mem_filter]

/-- A Medium or Low finding is never an item, whatever its records. -/
theorem attention_high (fs : List Finding) (f : Finding) (h : f ∈ attention fs) :
    f.severity = .high := by
  simp [attention, List.mem_filter] at h
  exact h.2.1

/-- High is a MAL record or a CVE on the KEV list, nothing else. -/
theorem severity_high_iff (r : Request) (mal adv : List Entry) (kev : String → Bool) :
    findingSeverity r mal adv kev = some .high ↔
      (definiteHit r mal).isSome ∨
        ∃ h, definiteHit r mal = none ∧ definiteHit r adv = some h ∧
          h.entries.any (fun e => e.cves.any kev) = true := by
  unfold findingSeverity
  split
  · next hm ha => simp [hm, ha]
  · next m _ hm => simp [hm]
  · next h hm ha =>
    simp only [hm, ha, Option.isSome_none, Bool.false_eq_true, false_or, Option.some.injEq,
      exists_eq_left', true_and]
    split
    · next hk => simp [hk]
    · next hk =>
      simp only [Bool.not_eq_true] at hk
      simp only [hk, Bool.false_eq_true, iff_false]
      split <;> simp

/-! ## JSON, in the Go shapes -/

def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray

/-- The Go `ocsf.Audited` fields, the empty lists and severity left out. -/
def Finding.auditedFields (f : Finding) : List (String × Json) :=
  [ ("ecosystem", Json.str f.eco.keyPrefix), ("name", Json.str f.name),
    ("version", Json.str f.version), ("project", Json.str f.project),
    ("lockfile", Json.str f.lockfile) ]
  ++ (if f.malIds.isEmpty then [] else [("mal_ids", strs f.malIds)])
  ++ (if f.advisoryIds.isEmpty then [] else [("advisory_ids", strs f.advisoryIds)])
  ++ (if f.cves.isEmpty then [] else [("cves", strs f.cves)])
  ++ (if f.kev.isEmpty then [] else [("kev", strs f.kev)])
  ++ (if f.advSeverity.isEmpty then [] else [("severity", Json.str f.advSeverity)])

def Finding.toJson (f : Finding) : Json :=
  Json.mkObj <|
    [ ("uid", Json.str f.uid), ("severity_id", Lean.toJson f.severity.id), ("title", Json.str f.title) ]
    ++ f.auditedFields
    ++ [ ("first_seen", Json.str f.firstSeen), ("last_seen", Json.str f.lastSeen) ]

def strList (j : Json) (k : String) : Store.Read (List String) :=
  match j.getObjValD k with
  | .null => .ok []
  | .arr a => a.toList.mapM fun
    | .str s => .ok s
    | _ => .error s!"{k}: not a list of strings"
  | _ => .error s!"{k}: not a list"

def Finding.ofJson (j : Json) : Store.Read Finding := do
  let id ← Store.nat j "severity_id"
  let some severity := Severity.ofId? id | throw "severity_id: not a severity"
  let some eco := Ecosystem.ofKey? (← Store.str j "ecosystem") | throw "ecosystem: unknown"
  return {
    uid := ← Store.str j "uid", severity, title := ← Store.str j "title", eco,
    name := ← Store.str j "name", version := ← Store.str j "version",
    project := ← Store.str j "project", lockfile := ← Store.str j "lockfile",
    malIds := ← strList j "mal_ids", advisoryIds := ← strList j "advisory_ids",
    cves := ← strList j "cves", kev := ← strList j "kev",
    advSeverity := ← Store.str j "severity", firstSeen := ← Store.str j "first_seen",
    lastSeen := ← Store.str j "last_seen" }

/-- `audit.json`: the Go `Audit`. -/
structure File where
  checked : String
  lockfiles : Nat
  unread : Nat
  packages : Nat
  findings : List Finding

def moduleName : String := "pkg-guard"
def version : String := Store.version

def File.toJson (a : File) : Json :=
  Json.mkObj
    [ ("contract_version", Json.str Safehouse.contractVersion), ("module", Json.str moduleName),
      ("version", Json.str version), ("checked", Json.str a.checked),
      ("lockfiles", Lean.toJson a.lockfiles), ("unread", Lean.toJson a.unread),
      ("packages", Lean.toJson a.packages), ("findings", Json.arr (a.findings.map (·.toJson)).toArray) ]

/-- The previous findings; a file with none, or `null`, has none. -/
def previous (j : Json) : Store.Read (List Finding) :=
  match j.getObjValD "findings" with
  | .null => .ok []
  | .arr a => a.toList.mapM Finding.ofJson
  | _ => .error "findings: not a list"

/-! ## An `audit-events.jsonl` line -/

def ruleMalicious : String := "pkg.malicious_package"
def ruleVulnerable : String := "pkg.vulnerable_package"

/-- The event's rule key and its name, by the finding's records. -/
def Finding.rule (f : Finding) : String × String × String :=
  if f.malIds.isEmpty then (ruleVulnerable, "Package with a known vulnerability", "vulnerable-package")
  else (ruleMalicious, "Known-malicious package", "malicious-package")

def millis (t : Time) : Int := t.secs * 1000 + (t.nanos / 1000000 : Nat)

/-- `metadata` of an event pkg-guard writes at `now`; `labels` only when it has one. -/
def metadata (uid : String) (now : Time) (labels : Option (Array String) := none) :
    Safehouse.Ocsf.Metadata :=
  { uid, version := Safehouse.Ocsf.version,
    product := { name := moduleName, vendorName := "safehouse", version },
    profiles := some #["datetime", "host"], labels,
    extra := [("processed_time", toJson (millis now)), ("processed_time_dt", Json.str now.format)] }

/-- An open audit finding's next step: fixed words, with no package, path or uid, so
attention items carry no local path or identifier. -/
def nextStep : String := "Upgrade or remove the package; pkg-guard advisories lists its records"

/-- What every event of a run shares. -/
structure Env where
  hostname : String
  now : Time

/-- A Create event for a new finding, or a Close event for a resolved one. `metadataUid` is the
event's own UUIDv7. A Create carries the fixed next step. -/
def event (env : Env) (metadataUid : String) (f : Finding) (close : Bool) : Json :=
  let (rule, ruleName, type) := f.rule
  let activity := if close then 3 else 1
  let x : Safehouse.Ocsf.Finding := {
    header := {
      metadata := metadata metadataUid env.now
      activityId := some activity, categoryUid := some 2,
      typeUid := some (Safehouse.Ocsf.typeUid Safehouse.Ocsf.detectionFinding activity),
      severity := some f.severity, time := some (millis env.now), timeDt := some env.now.format,
      message := some (f.title ++ " (" ++ f.lockfile ++ " in " ++ f.project ++ ")"),
      device := some { typeId := 2, hostname := some env.hostname } }
    info := {
      analytic := { typeId := 1, uid := rule, name := some ruleName },
      uid := some f.uid, title := some f.title, types := some #[type] }
    status := some (if close then .resolved else .new)
    isAlert := if !close && f.severity == .high then some true else none
    remediation := if close then none else some { desc := some nextStep }
    extra :=
      (if f.malIds.isEmpty then [] else
        [("malware", Json.arr (f.malIds.map fun id => Json.mkObj
          [ ("uid", Json.str id), ("name", Json.str (f.eco.keyPrefix ++ "/" ++ f.name)),
            ("classification_ids", Json.arr #[toJson (0 : Nat)]),
            ("provider", Json.str "OSV (ossf/malicious-packages)") ]).toArray)])
      ++ [("unmapped", Json.mkObj [("pkg", Json.mkObj f.auditedFields)])] }
  toJson x

/-! ## What every event needs -/

def hex (b : UInt8) : String :=
  String.ofList [Safehouse.Id.hexDigit (b.toNat / 16), Safehouse.Id.hexDigit (b.toNat % 16)]

/-- A UUIDv7 for `metadata.uid`: 48 bits of milliseconds, the version, the variant, and random
bits, as the Go `uuid.NewV7`. -/
def uuid7 (ms : Int) : IO String := do
  let r ← IO.getRandomBytes 10
  let m := ms.toNat
  let time := (List.range 6).reverse.map fun i => (m >>> (8 * i) % 256).toUInt8
  let bytes := time ++ [(0x70 : UInt8) ||| (r[0]! &&& 0x0f), r[1]!, (0x80 : UInt8) ||| (r[2]! &&& 0x3f)] ++
    (List.range 7).map fun i => r[3 + i]!
  let h := bytes.map hex
  return String.join (h.take 4) ++ "-" ++ String.join ((h.drop 4).take 2) ++ "-" ++
    String.join ((h.drop 6).take 2) ++ "-" ++ String.join ((h.drop 8).take 2) ++ "-" ++
    String.join (h.drop 10)

def hostname : IO String := do
  try return Lockfile.trim (← IO.FS.readFile "/proc/sys/kernel/hostname") catch _ => return ""

end PkgGuard.Audit
