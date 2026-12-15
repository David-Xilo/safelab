import Hub.Kinds
import Hub.Member
import Hub.Ocsf
import Hub.Replay
import Hub.Time

/-!
Module dispatch table: code, general kind, title classifier, findings mapper, UID pointer,
findings kind and rated-field extractors. Unknown modules fall back to general kind `other`.
-/

namespace Hub

open Time

def utc (v : Json) : Option String :=
  (v.asStr?.bind Ts.parse?).map (·.show)

private def pushEntity (all : Array Entity) (kind : String) (id : Option String) : Array Entity :=
  match id with
  | some id => all.push { kind, id }
  | none => all

/-- `persist-watch` OCSF Detection Finding (2004). -/
private def persistWatch (f : Json) : Option Member := do
  let time ← utc (f.field "time_dt")
  let related ← ((f.field "finding_info").field "related_events").asArr?
  let events ← related.mapM fun e => do
    return ({ kind := "event", id := ← e.text? "/uid" } : Entity)
  return {
    uid := ← f.text? "/finding_info/uid"
    severity := some (← f.int? "/severity_id")
    status := (f.int? "/status_id").getD Ocsf.statusNew
    firstSeen := some time
    lastSeen := some time
    entities := pushEntity #[] "process" (f.text? "/actor/process/uid") ++ events }

private def pkgGuard (f : Json) : Option Member := do
  let ecosystem ← f.text? "/ecosystem"
  let name ← f.text? "/name"
  let package := s!"{ecosystem}/{name}"
  let package :=
    match f.text? "/requested" with
    | some version => s!"{package}@{version}"
    | none => package
  let first ← utc (f.field "first_seen")
  let last ← utc (f.field "last_seen")
  -- The replay's `install`: blocked npm flatmap-stream at the marker's version, seen in that run's
  -- window only (root row 67, row 167). pkg-guard counts a later install of it on the same record.
  let mark :=
    if f.text? "/action" == some "blocked" && ecosystem == "npm" && name == "flatmap-stream" then
      (((f.text? "/requested").bind Replay.install?).filter
        (Replay.keeps · (some first) (some last))).map (Replay.entity · .install)
    else
      none
  return {
    uid := ← f.text? "/uid"
    severity := some (← f.int? "/severity_id")
    status := ← f.int? "/status_id"
    firstSeen := some first
    lastSeen := some last
    count := some (← f.int? "/count")
    entities := ((pushEntity #[] "process" (f.text? "/process_uid")).push
      { kind := "package", id := package }) ++ mark.toArray }

private def secretStatus (f : Json) : Option Int := do
  match ← f.text? "/status" with
  | "open" => some Ocsf.statusNew
  | "suppressed" => some Ocsf.statusSuppressed
  | _ => none

private def secretHygiene (f : Json) : Option Member := do
  let status ← secretStatus f
  let seen ← utc (f.field "first_seen")
  return {
    uid := ← f.text? "/fingerprint"
    severity := none
    status
    firstSeen := some seen
    lastSeen := some seen }

structure Module where
  name : String
  /-- What an incident's title calls it. -/
  code : String
  /-- What a failure's title calls it (D17's plain names). -/
  plain : String
  /-- The kind's code when a member's own code names none. -/
  general : String
  /-- A title's kind. -/
  fromTitle : String → Option String := fun _ => none
  /-- The findings read's mapper and where an item's uid is, if the hub reads its findings. -/
  mapper : Option ((Json → Option Member) × String) := none
  /-- A kind the findings read names some other way than by title. -/
  findingKind : Option (Json → Option String) := none
  /-- The status a rating reads. -/
  ratedStatus : Json → Option Int := (·.int? "/status_id")
  /-- A finding's own `label` field comes before its metadata's. -/
  labelField : Bool := false

def Module.sniffer : String := "traffic-sniffer"

/-- The hub's own row in `/overview`: its state says what it found, so it never counts as a failure
of what it found. -/
def Module.hub : String := "safehouse-hub"

def modules : Array Module := #[
  { name := "pkg-guard", code := "pkg", plain := "Package guard", general := "pkg.other", fromTitle := pkgKind,
    mapper := some (pkgGuard, "/uid"), labelField := true },
  { name := "persist-watch", code := "per", plain := "Startup-file watcher", general := "persist.other", fromTitle := persistKind,
    mapper := some (persistWatch, "/finding_info/uid") },
  { name := "secret-hygiene", code := "sec", plain := "Secret scanner", general := "secret.other", fromTitle := secretKind,
    mapper := some (secretHygiene, "/fingerprint"),
    findingKind := some fun f =>
      some (if f.text? "/source" == some "git" then "secret.git" else "secret.file"),
    ratedStatus := fun f => (secretStatus f).orElse fun _ => some Ocsf.statusNew,
    labelField := true },
  { name := Module.sniffer, code := "sniff", plain := "Network and process monitor", general := "sniff.other" }
]

def Module.byName? (name : String) : Option Module :=
  modules.find? (·.name == name)

-- Each of the replay's cases is a module of the table's, and every general/fallback kind exists.
#guard (Replay.Case.all.all fun c => (Module.byName? c.module).isSome)
  && Replay.Case.fetch.module == Module.sniffer
  && (Kind.byCode? "other").isSome
  && modules.all fun m => (Kind.byCode? m.general).isSome

/-- What an incident's title calls a module; one the table does not hold, by its own name. -/
def Module.codeOf (name : String) : String :=
  match Module.byName? name with
  | some m => m.code
  | none => name

/-- What a failure's title calls a module; one the table does not hold has no plain name. -/
def Module.plainOf (name : String) : String :=
  match Module.byName? name with
  | some m => m.plain
  | none => "A module"

def Module.titleKind (name title : String) : Option String :=
  (Module.byName? name).bind (·.fromTitle title)

/-- The general kind of a module the member's code does not name. -/
def Kind.general (module : String) : Kind :=
  let code :=
    match Module.byName? module with
    | some m => m.general
    | none => "other"
  (Kind.byCode? code).get!

def Kind.of (module : String) (code : Option String) : Kind :=
  (code.bind Kind.byCode?).getD (Kind.general module)

-- Historical rows from dropped or unknown modules fall back cleanly without crashing.
#guard (Module.byName? "dropped-module").isNone
  && Module.codeOf "dropped-module" == "dropped-module"
  && Module.plainOf "dropped-module" == "A module"
  && (Kind.of "dropped-module" (some "dropped.kind")).code == "other"
  && (Kind.of "dropped-module" (some "dropped.kind")).action.isNone

private def pkgRecord0 (action : Option String := some "blocked") (ecosystem : String := "npm")
    (name : String := "flatmap-stream") (requested : String := "0.0.0-safehouse-test-replay-20261125T160000Z")
    (seen : String := "2026-11-25T16:00:05Z") : Json :=
  let act := match action with | some a => #[("action", .str a)] | none => #[]
  .obj (#[
    ("uid", .str "pkg-1"), ("severity_id", .int 4), ("status_id", .int 1), ("count", .int 1),
    ("ecosystem", .str ecosystem), ("name", .str name), ("requested", .str requested),
    ("first_seen", .str seen), ("last_seen", .str seen)] ++ act)

#guard ((pkgGuard pkgRecord0).bind fun m => Replay.held? m.entities) == some ("20261125T160000Z", .install)
  && [pkgRecord0 (action := some "allowed"), pkgRecord0 (action := some "warned"),
    pkgRecord0 (action := none), pkgRecord0 (ecosystem := "pypi"),
    pkgRecord0 (name := "example-pkg"), pkgRecord0 (name := "event-stream"),
    pkgRecord0 (seen := "2026-11-25T16:35:01Z")].all fun r =>
      ((pkgGuard r).map fun m => (Replay.held? m.entities).isNone) == some true

end Hub
