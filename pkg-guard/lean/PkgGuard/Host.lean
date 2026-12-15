import Lean.Data.Json.Parser
import PkgGuard.Lockfile
import PkgGuard.GoBuildInfo

/-!
# The host sources

The software on the host outside project lockfiles, each source read whole or skipped:

- the running kernel: `linux-image-<release>` in dpkg's status file, under its source package;
- every installed dpkg package, under its source package and source version, which is what the
  Ubuntu advisories name;
- the Go binaries in `~/go/bin` and `~/.local/bin`, read directly from each ELF binary's
  `.go.buildinfo` section in Lean (no external `go` subprocess, keeping `NoNewPrivileges=yes`):
  the toolchain's standard library, the main module and each dependency, a replacement in place
  of what it replaces;
- the uv tools, through `uv tool list`;
- the global npm packages, through `npm ls -g --json`.

A source that is absent or cannot be read is skipped, never read as empty, so the audit keeps
its findings open. The remaining external commands (`uv`, `npm`) run in `/` with the variables
that keep them off the network (npm offline without its update check, uv offline). The parsers
spell no ecosystem string.
-/

namespace PkgGuard.Host

open Lean (Json)
open System (FilePath)

/-- Where the sources are; the tests point them at synthetic files and commands. -/
structure Settings where
  dpkgStatus : FilePath := "/var/lib/dpkg/status"
  kernelRelease : FilePath := "/proc/sys/kernel/osrelease"
  goDirs : List FilePath := []
  uv : String := "uv"
  npm : String := "npm"

def Settings.ofEnv : IO Settings := do
  match ← IO.getEnv "HOME" with
  | some h =>
    if h.isEmpty || !(h : FilePath).isAbsolute then return {}
    return { goDirs := [(h : FilePath) / "go" / "bin", (h : FilePath) / ".local" / "bin"] }
  | none => return {}

/-- The place a host package is reported at: `host` and the source, or a Go binary's directory
and file name, as a lockfile's. -/
def project : String := "host"

/-- Why a source gave nothing. -/
inductive Skip where
  /-- No file, no directory, no command. -/
  | absent
  /-- It ran or was read, and failed. -/
  | failed
  deriving DecidableEq, Repr

/-- One source's packages. -/
abbrev Got := Except Skip (List Pinned)

/-! ## dpkg -/

/-- One stanza's fields, a continuation line dropped. -/
def stanzaFields (stanza : String) : List (String × String) :=
  (stanza.splitOn "\n").filterMap fun line =>
    if line.startsWith " " || line.startsWith "\t" then none
    else match line.splitOn ":" with
      | k :: v :: rest => some (k, Lockfile.trim (":".intercalate (v :: rest)))
      | _ => none

def stanzas (text : String) : List (List (String × String)) :=
  ((text.replace "\r\n" "\n").splitOn "\n\n").map stanzaFields |>.filter (!·.isEmpty)

/-- The signed kernel's source package carries no advisories of its own: they are on the
unsigned one, at the same version. -/
def unsigned (source : String) : String :=
  if source.startsWith "linux-signed" then "linux" ++ (source.drop "linux-signed".length).toString
  else source

/-- An installed package's source package and source version, as the Ubuntu advisories name
them: `Source: name` or `Source: name (version)`, else the package itself. -/
def sourceOf (fs : List (String × String)) : Option Pinned := do
  let pkg ← fs.lookup "Package"
  let status := Lockfile.fields ((fs.lookup "Status").getD "")
  guard (status.getLast? == some "installed")
  let version ← fs.lookup "Version"
  let (name, v) := match Lockfile.fields ((fs.lookup "Source").getD "") with
    | [n] => (n, version)
    | [n, paren] =>
      if paren.startsWith "(" && paren.endsWith ")" then (n, ((paren.drop 1).dropEnd 1).toString)
      else (n, version)
    | _ => (pkg, version)
  guard (!name.isEmpty && !v.isEmpty)
  return { eco := .ubuntu, name := unsigned name, version := v }

def dpkg (text : String) : List Pinned := (stanzas text).filterMap sourceOf

def kernel (release : String) (text : String) : Option Pinned :=
  (stanzas text).findSome? fun fs =>
    if fs.lookup "Package" == some ("linux-image-" ++ release) then sourceOf fs else none

/-! ## Go binaries (`go version -m` and ELF `.go.buildinfo`) -/

/-- A Go version as the go.mod reader keeps it. -/
def goVersion := Lockfile.goVersion

/-- The standard library at the toolchain's version, `go1.27.3` as `1.27.3`. -/
def stdlib (toolchain : String) : Option Pinned := do
  guard (toolchain.startsWith "go")
  let v := (toolchain.drop 2).toString
  guard (!v.isEmpty && v.front.isDigit)
  return { eco := .go, name := "stdlib", version := v }

structure Binary where
  path : String
  pkgs : Array Pinned := #[]

/-- Folds one tab-split module line (`mod`, `dep`, `=>`, ...) into a binary's packages.
A `=>` line replaces the preceding `mod`/`dep` line only when that line pushed a pinned module
(a `(devel)` line pushes nothing). -/
def stepModFields (pkgs : Array Pinned) (lastPushed : Bool) (fields : List String) :
    Array Pinned × Bool :=
  match fields with
  | kind :: path :: rest =>
    let pin (v : String) : Option Pinned :=
      if v.isEmpty || v.startsWith "(" then none
      else some { eco := .go, name := path, version := goVersion v }
    if kind == "mod" || kind == "dep" then
      match rest.head?.bind pin with
      | some p => (pkgs.push p, true)
      | none => (pkgs, false)
    else if kind == "=>" then
      let base := if lastPushed then pkgs.pop else pkgs
      let next := match rest.head?.bind pin with
        | some p => base.push p
        | none => base
      (next, false)
    else (pkgs, false)
  | _ => (pkgs, false)

/-- Converts parsed ELF `.go.buildinfo` (`goVersion` and unframed `mod` lines) into the exact
packages `goBinaries` extracts from `go version -m`. Returns `none` if `goVersion` is not a valid
Go toolchain version (e.g. `go1.23.1`). -/
def goBuildInfoPackages (bi : GoBuildInfo.BuildInfo) : Option (Array Pinned) := do
  let first := (Lockfile.fields bi.goVersion).headD ""
  let std ← stdlib first
  let (pkgs, _) := (bi.mod.splitOn "\n").foldl (init := (#[std], false)) fun (acc, pushed) raw =>
    let line := if raw.endsWith "\r" then (raw.dropEnd 1).toString else raw
    stepModFields acc pushed (line.splitOn "\t")
  return pkgs

/-- The binaries and their modules, in output order. A `=>` line replaces the line before it:
by a module at a version, or by a directory, which leaves no module. Only pops when the
preceding `mod`/`dep` line pushed a pinned module (a `(devel)` line pushes nothing). -/
def goBinaries (out : String) : List Binary :=
  let step (state : Array Binary × Bool) (line : String) : Array Binary × Bool :=
    let (acc, lastPushed) := state
    if !line.startsWith "\t" then
      match line.splitOn ": " with
      | [] | [_] => (acc, false)
      | parts =>
        let path := ": ".intercalate parts.dropLast
        let first := (Lockfile.fields parts.getLast!).headD ""
        (acc.push { path, pkgs := (stdlib first).toArray }, false)
    else
      match acc.back? with
      | some b =>
        let (pkgs, pushed) := stepModFields b.pkgs lastPushed ((line.drop 1).toString.splitOn "\t")
        (acc.pop.push { b with pkgs }, pushed)
      | none => (acc, false)
  (((out.splitOn "\n").foldl step (#[], false)).1).toList

/-- The directory and file name of a path. -/
def splitPath (path : String) : String × String :=
  let p : FilePath := path
  ((p.parent.map (·.toString)).getD "", p.fileName.getD path)

/-! ## `uv tool list` and `npm ls -g --json` -/

/-- `name v1.2.3`, an entry point line after it starts with `-`. -/
def uvTools (out : String) : List Pinned :=
  (out.splitOn "\n").filterMap fun line =>
    match Lockfile.fields line with
    | name :: v :: _ =>
      if name.startsWith "-" || !v.startsWith "v" || v.length < 2 then none
      else some { eco := .pypi, name, version := (v.drop 1).toString }
    | _ => none

/-- The top-level global packages; `none` when npm reported an error instead. -/
def npmGlobal (out : String) : Option (List Pinned) := do
  let j ← (Json.parse out).toOption
  let .obj _ := j | none
  guard (j.getObjValD "error" == .null)
  match j.getObjValD "dependencies" with
  | .null => return []
  | .obj kv =>
    return kv.toList.filterMap fun (name, d) =>
      match d.getObjValD "version" with
      | .str v => if v.isEmpty then none else some { eco := .npm, name, version := v }
      | _ => none
  | _ => none

/-! ## Reading them -/

/-- The variables that keep the commands local. -/
def quietEnv : Array (String × Option String) :=
  #[("GOTOOLCHAIN", some "local"), ("GOFLAGS", none), ("NPM_CONFIG_OFFLINE", some "true"),
    ("NPM_CONFIG_UPDATE_NOTIFIER", some "false"), ("UV_OFFLINE", some "1"),
    ("UV_NO_PROGRESS", some "1")]

/-- A command's exit code and output, `none` when it cannot start. -/
def runCommand (cmd : String) (args : Array String) : IO (Option (UInt32 × String)) := do
  try
    let out ← IO.Process.output { cmd, args, cwd := some "/", env := quietEnv }
    return some (out.exitCode, out.stdout)
  catch _ => return none

def readText (p : FilePath) : IO (Except Skip String) := do
  unless ← p.pathExists do return .error .absent
  try return .ok (← IO.FS.readFile p) catch _ => return .error .failed

def readKernel (s : Settings) : IO Got := do
  let release ← match ← readText s.kernelRelease with
    | .ok r => pure (Lockfile.trim r)
    | .error e => return .error e
  match ← readText s.dpkgStatus with
  | .error e => return .error e
  | .ok text =>
    match kernel release text with
    | some p => return .ok [p]
    | none => return .error .absent

def readDpkg (s : Settings) : IO Got := do
  match ← readText s.dpkgStatus with
  | .error e => return .error e
  | .ok text => return .ok (dpkg text)

private partial def walkGoEntries (depth : Nat) (dir : FilePath)
    (entries : Array IO.FS.DirEntry) (acc : Array Binary) : IO (Array Binary) := do
  let names := (entries.map (·.fileName)).qsort (· < ·)
  let mut out := acc
  for name in names do
    let p := dir / name
    let some md ← (try some <$> p.symlinkMetadata catch _ => pure none) | continue
    match md.type with
    | .file =>
      if let some bi ← GoBuildInfo.readFile p then
        if let some pkgs := goBuildInfoPackages bi then
          out := out.push { path := p.toString, pkgs }
    | .dir =>
      if depth < 8 then
        if let some sub ← (try some <$> p.readDir catch _ => pure none) then
          out ← walkGoEntries (depth + 1) p sub out
    | _ => pure ()
  return out

/-- One directory's Go binaries, read directly from each regular ELF binary's `.go.buildinfo`
section (no external `go` subprocess, keeping `NoNewPrivileges=yes`). Non-Go files, symlinks,
and special files are silently skipped and not counted. -/
def readGoDir (dir : FilePath) : IO (Except Skip (List Binary)) := do
  let some md ← (try some <$> dir.symlinkMetadata catch _ => pure none)
    | return .error .absent
  if md.type != .dir then
    -- Follow a top-level symlinked dir only if `dir.isDir`, else absent.
    unless ← dir.isDir do return .error .absent
  let entries ← try dir.readDir catch _ => return .error .failed
  return .ok (← walkGoEntries 0 dir entries #[]).toList

def readUv (s : Settings) : IO Got := do
  match ← runCommand s.uv #["tool", "list"] with
  | none => return .error .absent
  | some (0, out) => return .ok (uvTools out)
  | some _ => return .error .failed

def readNpm (s : Settings) : IO Got := do
  match ← runCommand s.npm #["ls", "-g", "--json"] with
  | none => return .error .absent
  | some (code, out) =>
    match npmGlobal out with
    | some pkgs => return .ok pkgs
    -- npm exits 1 on a problem it also reports in the JSON (a missing peer); an `error` key
    -- or no JSON is a failed read.
    | none => let _ := code; return .error .failed

end PkgGuard.Host
