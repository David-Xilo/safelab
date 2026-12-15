import PkgGuard.Audit
import PkgGuard.Events
import PkgGuard.Host
import PkgGuard.Lookup

/-!
# `pkg-guard audit`, the run

The walk over the audit roots, the host sources, the index lookups and the files: `audit.json`,
`audit-events.jsonl` and the run record, as the Go `audit` writes them. What a finding is and
when one closes is `PkgGuard.Audit`'s.

The walk is the Go code's `filepath.WalkDir`: names in byte order, no symlink followed, a hidden
directory and `node_modules`, `target`, `vendor`, `venv` and `__pycache__` skipped, at most 8
levels below the root; a root that cannot be read fails the run, a directory below it that
cannot be read is skipped. A lockfile that cannot be read or parsed is counted unread, and its
project keeps its findings. A lockfile of a format no reader takes, or a requirements file
that pins no exact version, is counted unread and unsupported: it derives no finding, so it holds
none of its project's open, and a finding it held before stays open as not reached.

No message names a path but the roots file's, as the Go one: findings name projects, and they
stay in the data directory.
-/

namespace PkgGuard.AuditRun

open System (FilePath)
open Std (HashMap HashSet)
open Audit

def maxDepth : Nat := 8

def skipDirs : List String := ["node_modules", "target", "vendor", "venv", "__pycache__"]

/-! ## Paths, as Go's `path/filepath` -/

/-- `filepath.Clean`. -/
def clean (p : String) : String :=
  let abs := p.startsWith "/"
  let parts := (p.splitOn "/").foldl (init := (#[] : Array String)) fun acc c =>
    if c.isEmpty || c == "." then acc
    else if c == ".." then
      match acc.back? with
      | some x => if x == ".." then acc.push c else acc.pop
      | none => if abs then acc else acc.push c
    else acc.push c
  let body := "/".intercalate parts.toList
  if abs then "/" ++ body else if body.isEmpty then "." else body

def join (dir name : String) : String := if dir == "/" then "/" ++ name else dir ++ "/" ++ name

def separators (p : String) : Nat := p.foldl (fun n c => if c == '/' then n + 1 else n) 0

/-- An error's kind, without the path the runtime puts in its text. -/
def errText : IO.Error → String
  | .noFileOrDirectory .. => "no such file or directory"
  | .permissionDenied .. => "permission denied"
  | .inappropriateType .. => "not a directory"
  | _ => "cannot be read"

/-! ## The roots -/

/-- `$XDG_CONFIG_HOME/pkg-guard/audit-roots` when that is absolute, else under `~/.config`. -/
def rootsFile : IO String := do
  if let some d ← IO.getEnv "XDG_CONFIG_HOME" then
    if !d.isEmpty && (d : FilePath).isAbsolute then return clean (d ++ "/pkg-guard/audit-roots")
  let home := (← IO.getEnv "HOME").getD ""
  if home.isEmpty then throw (IO.userError "$HOME is not defined")
  return clean (home ++ "/.config/pkg-guard/audit-roots")

/-- One root a line, blank lines and `#` comments skipped, `~/` the home directory. -/
def readRoots (path : String) : IO (List String) := do
  unless ← (path : FilePath).pathExists do return []
  let text ← IO.FS.readFile path
  let home := (← IO.getEnv "HOME").getD ""
  return (Lockfile.scanLines text).filterMap fun raw =>
    let line := Lockfile.trim raw
    if line.isEmpty || line.startsWith "#" then none
    else if line.startsWith "~/" && !home.isEmpty then some (clean (home ++ "/" ++ (line.drop 2).toString))
    else some line

/-! ## The walk -/

structure Scan where
  lockfiles : Nat := 0
  unread : Nat := 0
  /-- Of `unread`, the lockfiles of a format no reader takes or with no exact pin. -/
  unsupported : Nat := 0
  /-- By project, key and version; the first place in walk order keeps it. -/
  pkgs : HashMap String (Pinned × Place) := {}
  /-- The lockfiles read, as project and name. -/
  read : HashSet (String × String) := {}
  /-- The projects with a lockfile that could not be read. -/
  unreadDirs : HashSet String := {}

def Scan.add (sc : Scan) (place : Place) (p : Pinned) : Scan :=
  let k := place.project ++ "\x00" ++ p.eco.key p.name ++ "\x00" ++ p.version
  if sc.pkgs.contains k then sc else { sc with pkgs := sc.pkgs.insert k (p, place) }

/-- A lockfile's packages, and whether it pins nothing it could check (`Lockfile.unpinnedOnly`). -/
def readLockfile (kind : Lockfile.Kind) (path : String) :
    IO (Except String (List Pinned × Bool)) := do
  try
    -- The bound before and during the read, so a huge file never reaches memory.
    match String.fromUTF8? (← Store.readBinFileCapped path Lockfile.maxBytes) with
    | some text =>
      return (← Lockfile.parse kind text).map fun pkgs => (pkgs, Lockfile.unpinnedOnly kind text pkgs)
    | none => return .error "not UTF-8"
  catch e => return .error (errText e)

/-- A lockfile counted but not read: neither `read` nor holding its project (`unreadDirs`). -/
def Scan.unsupportedFile (sc : Scan) : Scan :=
  { sc with lockfiles := sc.lockfiles + 1, unread := sc.unread + 1, unsupported := sc.unsupported + 1 }

def lockfile (sc : Scan) (dir name : String) (kind : Lockfile.Kind) : IO Scan := do
  match ← readLockfile kind (join dir name) with
  | .error _ =>
    return { sc with
      lockfiles := sc.lockfiles + 1, unread := sc.unread + 1, unreadDirs := sc.unreadDirs.insert dir }
  | .ok (_, true) => return sc.unsupportedFile
  | .ok (pkgs, false) =>
    let sc := { sc with lockfiles := sc.lockfiles + 1 }
    let sc := { sc with read := sc.read.insert (dir, name) }
    return pkgs.foldl (fun sc p => sc.add { project := dir, lockfile := name } p) sc

/-- The names in a directory, in byte order. -/
def names (dir : String) : IO (Array String) := do
  let entries ← (dir : FilePath).readDir
  return (entries.map (·.fileName)).qsort (· < ·)

partial def walkDir (sc : Scan) (rootDepth : Nat) (dir : String) : IO Scan := do
  let some ns ← (try some <$> names dir catch _ => pure none) | return sc
  let mut sc := sc
  for name in ns do
    let p := join dir name
    let some md ← (try some <$> (p : FilePath).symlinkMetadata catch _ => pure none) | continue
    match md.type with
    | .dir =>
      if name.startsWith "." || skipDirs.contains name || separators p - rootDepth > maxDepth then
        continue
      sc ← walkDir sc rootDepth p
    | .file =>
      if let some kind := Lockfile.kind? name then sc ← lockfile sc dir name kind
      else if Lockfile.unsupported name then sc := sc.unsupportedFile
    | _ => pure ()
  return sc

/-- One root; it fails when the root itself cannot be read. -/
def walk (sc : Scan) (i : Nat) (root : String) : IO Scan := do
  let failed (e : IO.Error) : IO.Error := IO.userError s!"audit root {i} cannot be read: {errText e}"
  let md ← try (root : FilePath).symlinkMetadata catch e => throw (failed e)
  match md.type with
  | .dir =>
    try discard (names root) catch e => throw (failed e)
    walkDir sc (separators root) root
  | .file =>
    let name := ((root : FilePath).fileName).getD ""
    match Lockfile.kind? name with
    | some kind => lockfile sc ((((root : FilePath).parent).map (·.toString)).getD "/") name kind
    | none => return if Lockfile.unsupported name then sc.unsupportedFile else sc
  | _ => return sc

/-! ## The host -/

/-- What the host sources gave: each source's count, `none` when skipped. -/
structure HostCounts where
  kernel : Option Nat := none
  dpkg : Option Nat := none
  goBinaries : Option Nat := none
  uv : Option Nat := none
  npm : Option Nat := none

def HostCounts.fields (h : HostCounts) : List (String × Option Nat) :=
  [("kernel", h.kernel), ("dpkg", h.dpkg), ("go_binaries", h.goBinaries), ("uv_tools", h.uv),
   ("npm_global", h.npm)]

def HostCounts.skipped (h : HostCounts) : Nat := (h.fields.filter (·.2.isNone)).length

def HostCounts.line (h : HostCounts) : String :=
  let one (label : String) : Option Nat → String
    | some n => s!"{label} {n}"
    | none => s!"{label} skipped"
  let go := match h.goBinaries with
    | some n => s!"go {n} binaries"
    | none => "go skipped"
  s!"host: {one "kernel" h.kernel}, {one "dpkg" h.dpkg}, {go}, {one "uv" h.uv}, " ++
    s!"{one "npm" h.npm} ({h.skipped} skipped)"

/-- Where the host sources were read: a source's place, or a Go directory. -/
structure HostSeen where
  places : HashSet (String × String) := {}
  goDirs : Array String := #[]

def HostSeen.covers (s : HostSeen) (project lockfile : String) : Bool :=
  s.places.contains (project, lockfile) ||
    s.goDirs.any fun d => project == d || project.startsWith (d ++ "/")

/-- A host source's packages at its place; a source that gives none still counts as read, so
its findings close. -/
def hostSource (src : String) (got : Host.Got) (sc : Scan) (seen : HostSeen) :
    Scan × HostSeen × Option Nat :=
  -- A source with a hostile name or version is not read.
  match got >>= fun pkgs => (Lockfile.checked pkgs).mapError fun _ => Host.Skip.failed with
  | .error _ => (sc, seen, none)
  | .ok pkgs =>
    let place : Place := { project := Host.project, lockfile := src, host := true }
    (pkgs.foldl (fun sc p => sc.add place p) sc,
     { seen with places := seen.places.insert (Host.project, src) }, some pkgs.length)

/-- The Go binaries of the directories read directly via ELF `.go.buildinfo`, each at its own place. -/
def goSource (s : Host.Settings) (sc : Scan) (seen : HostSeen) :
    IO (Scan × HostSeen × Option Nat) := do
  let mut sc := sc
  let mut seen := seen
  let mut binaries : Option Nat := none
  for dir in s.goDirs do
    let .ok bins ← Host.readGoDir dir | continue
    -- A directory with a hostile name or version is not read.
    unless bins.all (fun b => b.pkgs.all fun p => wellFormed p.name p.version) do continue
    seen := { seen with goDirs := seen.goDirs.push (clean dir.toString) }
    binaries := some (binaries.getD 0 + bins.length)
    for b in bins do
      let (project, file) := Host.splitPath b.path
      let place : Place := { project := clean project, lockfile := file, host := true }
      sc := b.pkgs.foldl (fun sc p => sc.add place p) sc
  return (sc, seen, binaries)

/-- The host sources in order, the kernel first: it keeps the kernel's source package at its
own place, ahead of the same version through dpkg. -/
def host (s : Host.Settings) (sc : Scan) : IO (Scan × HostSeen × HostCounts) := do
  let (sc, seen, kernel) := hostSource "kernel" (← Host.readKernel s) sc {}
  let (sc, seen, dpkg) := hostSource "dpkg" (← Host.readDpkg s) sc seen
  let (sc, seen, go) ← goSource s sc seen
  let (sc, seen, uv) := hostSource "uv tools" (← Host.readUv s) sc seen
  let (sc, seen, npm) := hostSource "npm global" (← Host.readNpm s) sc seen
  return (sc, seen, { kernel, dpkg, goBinaries := go, uv, npm })

/-! ## The files -/

/-- A previous finding whose lockfile or binary is no longer there. A host source's place is
no path, and is never gone. -/
def gone (f : Finding) : IO Bool := do
  if !(f.project : FilePath).isAbsolute then return false
  try
    discard (FilePath.symlinkMetadata (join f.project f.lockfile))
    return false
  catch
    | .noFileOrDirectory .. => return true
    | _ => return false

def loadPrevious (dir : FilePath) : IO (List Finding) := do
  let path := Store.auditPath dir
  unless ← path.pathExists do return []
  match Lean.Json.parse (← IO.FS.readFile path) >>= previous with
  | .ok fs => return fs
  | .error e => throw (IO.userError s!"audit.json: {e}")

/-- What a run found and changed. -/
structure Result where
  file : File
  opened : Nat
  resolved : Nat
  /-- Of `file.unread`, the unsupported lockfiles. -/
  unsupported : Nat
  host : HostCounts

/-- Why a run waits instead of failing. -/
inductive Done where
  | done (r : Result)
  | waiting (why : String)

def audit (dir : FilePath) (roots : List String) (hostSettings : Host.Settings) (started : Time) :
    IO Done := do
  unless (← (Store.indexPath dir).pathExists) && (← (Store.advisoriesPath dir).pathExists) do
    return .waiting "no index; run pkg-guard update"
  let kev ← Lookup.readKev (Store.kevPath dir)
  let prev ← loadPrevious dir
  let at_ := started.format
  let mut walked : Scan := {}
  for (root, i) in roots.zipIdx 1 do
    if !(root : FilePath).isAbsolute then
      throw (IO.userError s!"audit root {i} is not an absolute path")
    walked ← walk walked i (clean root)
  let (sc, hostSeen, counts) ← host hostSettings walked
  let pinned := (sc.pkgs.toArray.qsort (·.1 < ·.1)).map (·.2)
  let keys : HashSet String := pinned.foldl (fun s (p, _) => s.insert (p.eco.key p.name)) {}
  let mal ← Lookup.entriesFor (Store.indexPath dir) keys
  let adv ← Lookup.entriesFor (Store.advisoriesPath dir) keys
  let cur := pinned.toList.filterMap fun (p, place) =>
    derive p place (mal.getD (p.eco.key p.name) []) (adv.getD (p.eco.key p.name) []) kev.contains at_
  -- What the run saw of each previous finding's place, asked once a place.
  let mut seen : HashMap (String × String) Seen := {}
  for f in prev do
    let k := (f.project, f.lockfile)
    if seen.contains k then continue
    let unread := sc.unreadDirs.contains f.project
    let read := sc.read.contains k || hostSeen.covers f.project f.lockfile
    let isGone ← if unread || read then pure false else gone f
    let s := seenOf unread read isGone
    seen := seen.insert k s
  let d := diff cur prev fun f => seen.getD (f.project, f.lockfile) .unreached
  let env : Env := { hostname := ← hostname, now := started }
  let mut events : Array Lean.Json := #[]
  for f in d.opened do events := events.push (event env (← uuid7 (millis started)) f false)
  for f in d.resolved do events := events.push (event env (← uuid7 (millis started)) f true)
  Events.append (Store.auditEventsPath dir) events.toList
  let file : File := {
    checked := at_, lockfiles := sc.lockfiles, unread := sc.unread, packages := sc.pkgs.size,
    findings := d.findings }
  Store.writeJson (Store.auditPath dir) file.toJson
  return .done {
    file, opened := d.opened.length, resolved := d.resolved.length, unsupported := sc.unsupported,
    host := counts }

def summary (outcome : Store.Outcome) (r : Result) : String :=
  let n (s : Safehouse.Ocsf.Severity) := (r.file.findings.filter (·.severity == s)).length
  s!"audit {outcome}: {r.file.lockfiles} lockfiles ({r.file.unread} unread, " ++
    s!"{r.unsupported} unsupported), " ++
    s!"{r.file.packages} package versions, {r.file.findings.length} findings " ++
    s!"({n .high} high, {n .medium} medium, {n .low} low), {r.opened} new, {r.resolved} resolved; " ++
    r.host.line

/-- The command: the roots from `--root` or the roots file, a run record, the summary line.
Waiting (no roots, no index) exits 0 with the reason on stderr, as the Go one. -/
def run (dir : FilePath) (flagRoots : List String) (hostSettings : Host.Settings) : IO Unit := do
  let (roots, noRoots) ← if !flagRoots.isEmpty then pure (flagRoots, none) else do
    let file ← rootsFile
    let roots ← readRoots file
    pure (roots, if roots.isEmpty then some s!"no audit roots: give --root, or list directories in {file}" else none)
  Store.makeDirs (dir / "runs")
  Store.markLean dir
  let started ← Time.now
  let first := Store.Run.start .audit started
  Store.saveRun dir first
  let result ← match noRoots with
    | some why => pure (Except.ok (Done.waiting why))
    | none => try .ok <$> audit dir roots hostSettings started catch e => pure (.error e)
  let finished ← Time.now
  let r := { first with finished := some finished }
  match result with
  | .ok (.waiting why) =>
    Store.saveRun dir { r with outcome := .waiting, error := why }
    IO.eprintln s!"pkg-guard: {why}"
  | .error e =>
    try Store.saveRun dir { r with outcome := .failed, error := toString e } catch _ => pure ()
    throw e
  | .ok (.done res) =>
    let mode := [("unread", toString res.file.unread), ("unsupported", toString res.unsupported),
      ("resolved", toString res.resolved)] ++
      res.host.fields.map fun (k, v) => (k, (v.map toString).getD "skipped")
    Store.saveRun dir { r with
      outcome := .succeeded, mode, findings := res.opened, lockfiles := res.file.lockfiles,
      packages := res.file.packages }
    IO.println (summary .succeeded res)

end PkgGuard.AuditRun
