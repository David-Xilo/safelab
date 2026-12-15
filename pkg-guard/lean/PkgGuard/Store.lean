import Lean.Data.Json.Basic
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Safehouse.Status
import PkgGuard.Net
import PkgGuard.Time

/-!
# The data directory

`index.meta.json` and the run records, encoded through `Lean.Json`.
-/

namespace PkgGuard.Store

open Lean (Json ToJson toJson)

def formatVersion : Nat := 2
def release : String := "0.4.0"
def version : String := s!"{release}+{Net.buildCommit ()}"

/-- Reads a regular binary file up to `limit` bytes (`O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `fstat`
regular check), failing without loading the whole file if larger. -/
def readBinFileCapped (path : System.FilePath) (limit : Nat) : IO ByteArray := do
  let file ← Net.openRegular path.toString
  if limit < UInt64.size then
    let probe ← Net.readAt file limit.toUInt64 1
    if !probe.isEmpty then
      throw (IO.userError s!"larger than {limit} bytes")
  let chunkSize : Nat := 4 * 1024 * 1024
  let mut out := ByteArray.empty
  repeat do
    if out.size ≥ UInt64.size then
      throw (IO.userError s!"larger than {limit} bytes")
    let remaining := limit + 1 - out.size
    let want := min chunkSize remaining
    let chunk ← Net.readAt file out.size.toUInt64 want.toUSize
    if chunk.isEmpty then break
    if out.size + chunk.size > limit then
      throw (IO.userError s!"larger than {limit} bytes")
    out := out.append chunk
  return out

structure Validators where
  etag : String := ""
  lastModified : String := ""
  deriving Inhabited, BEq

/-- The provenance of one ecosystem's part of the index. -/
structure Source where
  url : String := ""
  zip : Validators := {}
  changes : Validators := {}
  fetched : Time := Time.zero
  /-- The newest record `modified` applied. -/
  cursor : Time := Time.zero
  records : Nat := 0
  advisoryEntries : Nat := 0
  licence : String := ""
  fullAt : Time := Time.zero
  deltasAt : Time := Time.zero
  deriving Inhabited

structure Counts where
  entries : Nat := 0
  records : Nat := 0
  keys : Nat := 0
  deriving Inhabited

structure KevSource where
  url : String := ""
  file : Validators := {}
  fetched : Time := Time.zero
  cves : Nat := 0
  deriving Inhabited

structure Meta where
  format : Nat := 0
  updated : Time := Time.zero
  index : Counts := {}
  withdrawn : Nat := 0
  sources : List (String × Source) := []
  advisories : Counts := {}
  kev : Option KevSource := none
  /-- The host's Ubuntu release the `ubuntu/` lines hold; `none` on a meta the Go code wrote. -/
  ubuntuRelease : Option String := none
  deriving Inhabited

/-! ## Writing -/

def Validators.toJson (v : Validators) : Json :=
  Json.mkObj <|
    (if v.etag.isEmpty then [] else [("etag", Json.str v.etag)])
    ++ (if v.lastModified.isEmpty then [] else [("last_modified", Json.str v.lastModified)])

def timeJson (t : Time) : Json := Json.str t.format

def Source.toJson (s : Source) : Json :=
  Json.mkObj <|
    [ ("url", Json.str s.url), ("zip", s.zip.toJson), ("changes", s.changes.toJson),
      ("fetched", timeJson s.fetched), ("cursor", timeJson s.cursor),
      ("records", ToJson.toJson s.records), ("licence", Json.str s.licence),
      ("full_at", timeJson s.fullAt) ]
    ++ (if s.advisoryEntries == 0 then [] else [("advisory_entries", ToJson.toJson s.advisoryEntries)])
    ++ (if s.deltasAt.isZero then [] else [("deltas_at", timeJson s.deltasAt)])

def Counts.fields (c : Counts) : List (String × Json) :=
  [ ("entries", ToJson.toJson c.entries), ("records", ToJson.toJson c.records),
    ("keys", ToJson.toJson c.keys) ]

def KevSource.toJson (k : KevSource) : Json :=
  Json.mkObj
    [ ("url", Json.str k.url), ("file", k.file.toJson), ("fetched", timeJson k.fetched),
      ("cves", ToJson.toJson k.cves) ]

def Meta.toJson (m : Meta) : Json :=
  Json.mkObj <|
    [ ("format", ToJson.toJson m.format), ("updated", timeJson m.updated) ]
    ++ m.index.fields
    ++ [ ("withdrawn_skipped", ToJson.toJson m.withdrawn),
         ("sources", Json.mkObj (m.sources.map fun (k, s) => (k, s.toJson))),
         ("advisories", Json.mkObj m.advisories.fields) ]
    ++ (match m.kev with
        | some k => [("kev", k.toJson)]
        | none => [])
    ++ (match m.ubuntuRelease with
        | some r => [("ubuntu_release", Json.str r)]
        | none => [])

/-! ## Reading, as `json.Unmarshal` reads: what is missing or `null` is the zero value -/

abbrev Read := Except String

def str (j : Json) (k : String) : Read String :=
  match j.getObjValD k with
  | .null => .ok ""
  | .str s => .ok s
  | _ => .error s!"{k}: not a string"

def nat (j : Json) (k : String) : Read Nat :=
  match j.getObjValD k with
  | .null => .ok 0
  | v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error s!"{k}: not a number"

def time (j : Json) (k : String) : Read Time :=
  match j.getObjValD k with
  | .null => .ok Time.zero
  | .str s => match Time.parse? s with
    | some t => .ok t
    | none => .error s!"{k}: not a time"
  | _ => .error s!"{k}: not a string"

def validators (j : Json) : Read Validators := do
  return { etag := ← str j "etag", lastModified := ← str j "last_modified" }

def source (j : Json) : Read Source := do
  return {
    url := ← str j "url", zip := ← validators (j.getObjValD "zip"),
    changes := ← validators (j.getObjValD "changes"), fetched := ← time j "fetched",
    cursor := ← time j "cursor", records := ← nat j "records",
    advisoryEntries := ← nat j "advisory_entries", licence := ← str j "licence",
    fullAt := ← time j "full_at", deltasAt := ← time j "deltas_at" }

def counts (j : Json) : Read Counts := do
  return { entries := ← nat j "entries", records := ← nat j "records", keys := ← nat j "keys" }

def Meta.ofJson (j : Json) : Read Meta := do
  let sources ← match j.getObjValD "sources" with
    | .null => pure []
    | .obj fields =>
      (fields.toArray.toList).mapM fun (k, v) => do
        return (k, ← source v)
    | _ => throw "sources: not an object"
  let kev ← match j.getObjValD "kev" with
    | .null => pure none
    | v => do
      pure (some {
        url := ← str v "url", file := ← validators (v.getObjValD "file"),
        fetched := ← time v "fetched", cves := ← nat v "cves" : KevSource })
  let ubuntuRelease ← match j.getObjValD "ubuntu_release" with
    | .null => pure none
    | .str s => pure (some s)
    | _ => throw "ubuntu_release: not a string"
  return {
    format := ← nat j "format", updated := ← time j "updated", index := ← counts j,
    withdrawn := ← nat j "withdrawn_skipped", sources,
    advisories := ← counts (j.getObjValD "advisories"), kev, ubuntuRelease }

/-! ## The run record -/

/-- A run's outcome is the core's `Safehouse.Status.Outcome`: no outcome string is
spelled directly in this tree. -/
abbrev Outcome := Safehouse.Status.Outcome

/-- What a run did, the one spelling in the Lean tree. An audit's ID ends in `-audit`, as the
Go `status` tells the kinds apart by the record's name. -/
inductive RunKind where
  | update
  | audit
  deriving DecidableEq, Repr

def RunKind.toWire : RunKind → String
  | .update => "update"
  | .audit => "audit"

def RunKind.idSuffix : RunKind → String
  | .update => ""
  | .audit => "-" ++ RunKind.audit.toWire

/-- The record of one run, in the Go `store.Run` shape. An update's ID has no suffix; the kind is
also in the record. -/
structure Run where
  id : String
  started : Time
  kind : RunKind := .update
  finished : Option Time := none
  outcome : Outcome := .running
  mode : List (String × String) := []
  changed : Nat := 0
  /-- audit: the new findings, the lockfiles and the package versions; left out when 0. -/
  findings : Nat := 0
  lockfiles : Nat := 0
  packages : Nat := 0
  error : String := ""
  deriving Inhabited

def Run.start (kind : RunKind) (started : Time) : Run :=
  { id := started.runId ++ kind.idSuffix, started, kind }

def Run.setMode (r : Run) (k v : String) : Run :=
  { r with mode := (k, v) :: r.mode.filter (·.1 != k) }

/-! ## Files -/

def recordPath (dir : System.FilePath) (id : String) : System.FilePath :=
  dir / "runs" / (id ++ ".json")

def count (k : String) (n : Nat) : List (String × Json) :=
  if n == 0 then [] else [(k, ToJson.toJson n)]

def Run.toJson (dir : System.FilePath) (r : Run) : Json :=
  ToJson.toJson ({
    id := r.id, started := r.started.format, finished := r.finished.map Time.format,
    outcome := r.outcome, costUsd := none, record := (recordPath dir r.id).toString,
    extra :=
      [ ("kind", Json.str r.kind.toWire) ]
      ++ (if r.mode.isEmpty && r.kind != .update then []
          else [("mode", Json.mkObj (r.mode.map fun (k, v) => (k, Json.str v)))])
      ++ [ ("changed_records", ToJson.toJson r.changed) ]
      ++ count "findings" r.findings ++ count "lockfiles" r.lockfiles
      ++ count "packages" r.packages
      ++ (if r.error.isEmpty then [] else [("error", Json.str r.error)]) :
    Safehouse.Status.LastRun })

def writeJson (path : System.FilePath) (j : Json) : IO Unit :=
  Net.writeAtomic path.toString (j.pretty ++ "\n").toUTF8

def saveRun (dir : System.FilePath) (r : Run) : IO Unit :=
  writeJson (recordPath dir r.id) (r.toJson dir)

def metaPath (dir : System.FilePath) : System.FilePath := dir / "index.meta.json"
def indexPath (dir : System.FilePath) : System.FilePath := dir / "index.tsv"
def advisoriesPath (dir : System.FilePath) : System.FilePath := dir / "advisories.tsv"
def kevPath (dir : System.FilePath) : System.FilePath := dir / "kev.txt"
def auditPath (dir : System.FilePath) : System.FilePath := dir / "audit.json"
def auditEventsPath (dir : System.FilePath) : System.FilePath := dir / "audit-events.jsonl"

def saveMeta (dir : System.FilePath) (m : Meta) : IO Unit := writeJson (metaPath dir) m.toJson

/-- Marker file written by `update` and `audit` before writing store files. -/
def markerPath (dir : System.FilePath) : System.FilePath := dir / "writer"

/-- Leaves the marker; `writeAtomic` makes it 0600 and keeps no half-written file. -/
def markLean (dir : System.FilePath) : IO Unit :=
  Net.writeAtomic (markerPath dir).toString "lean\n".toUTF8

/-- The meta, or why it cannot be used: both mean a full rebuild. -/
def loadMeta (dir : System.FilePath) : IO (Read Meta) := do
  try
    let text ← IO.FS.readFile (metaPath dir)
    return (Json.parse text) >>= Meta.ofJson
  catch e =>
    return .error (toString e)

/-- `$XDG_DATA_HOME/pkg-guard`, else `~/.local/share/pkg-guard`. A relative one is an error: the
data would land in the working directory. -/
def defaultDir : IO (Read System.FilePath) := do
  let absolute (name value : String) (ok : System.FilePath → System.FilePath) :
      Read System.FilePath :=
    if (value : System.FilePath).isAbsolute then .ok (ok value)
    else .error s!"{name} is not an absolute path"
  match ← IO.getEnv "XDG_DATA_HOME" with
  | some d =>
    if !d.isEmpty then return absolute "XDG_DATA_HOME" d (· / "pkg-guard")
    homeDir absolute
  | none => homeDir absolute
where
  homeDir (absolute : String → String → (System.FilePath → System.FilePath) → Read System.FilePath) :
      IO (Read System.FilePath) := do
    match ← IO.getEnv "HOME" with
    | some h =>
      if h.isEmpty then return .error "$HOME is not defined"
      return absolute "HOME" h (· / ".local" / "share" / "pkg-guard")
    | none => return .error "$HOME is not defined"

/-- A directory and its missing parents, each mode 0700. -/
partial def makeDirs (p : System.FilePath) : IO Unit := do
  if ← p.pathExists then return
  if let some parent := p.parent then makeDirs parent
  IO.FS.createDir p
  IO.setAccessRights p
    { user := { read := true, write := true, execution := true } }

end PkgGuard.Store
