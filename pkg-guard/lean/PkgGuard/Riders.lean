import Std.Data.HashMap
import Std.Data.HashSet
import PkgGuard.Hit
import PkgGuard.Lookup
import PkgGuard.Store

/-!
# The findings `hit` would change

Over a copy of the data directory it reads the audit's open findings from that run (`last_seen` is its
`checked`; a finding kept for an unread or unreached lockfile is older) and finds each one's
severity under `hit`. A finding whose severity changes changes its uid. It writes those as
`<old uid>\t<new uid>` lines beside the copy, in a file only the user reads, and prints only
counts: uids stand for project and package names, which stay on the host.
-/

namespace PkgGuard.Riders

open Lean (Json)
open Safehouse.Ocsf (Severity)
open Std (HashMap HashSet)

structure Finding where
  uid : String
  severity : Severity
  ecosystem : Ecosystem
  name : String
  version : String
  project : String
  lastSeen : String

def Finding.ofJson (j : Json) : Store.Read Finding := do
  let id ← Store.nat j "severity_id"
  let some severity := Severity.ofId? id | throw "severity_id: not a severity"
  let some ecosystem := Ecosystem.ofKey? (← Store.str j "ecosystem") | throw "ecosystem: unknown"
  return {
    uid := ← Store.str j "uid", severity, ecosystem, name := ← Store.str j "name",
    version := ← Store.str j "version", project := ← Store.str j "project",
    lastSeen := ← Store.str j "last_seen" }

def Finding.key (f : Finding) : String := f.ecosystem.key f.name

def Finding.request (f : Finding) : Request :=
  { eco := f.ecosystem.keyPrefix, name := f.name, version := f.version, exact := true }

/-- The findings of the audit's latest run, and how many it kept from earlier ones. -/
def latest (j : Json) : Store.Read (List Finding × Nat) := do
  let checked ← Store.str j "checked"
  let items ← match j.getObjValD "findings" with
    | .arr a => pure a.toList
    | .null => pure []
    | _ => throw "findings: not a list"
  let all ← items.mapM Finding.ofJson
  let kept := all.filter (·.lastSeen == checked)
  return (kept, all.length - kept.length)

/-- What `hit` does to one finding of the Go audit. -/
inductive Change where
  | same
  | moved (new : Severity)
  /-- No definite hit: never from the rule, which keeps every definite entry. -/
  | gone
  deriving DecidableEq, Repr

def change (old : Severity) : Option Severity → Change
  | none => .gone
  | some s => if s = old then .same else .moved s

/-- The rule only drops entries, so a raise means the Lean version order disagrees with Go's. -/
def lowers (old new : Severity) : Bool :=
  match old.rank?, new.rank? with
  | some a, some b => b < a
  | _, _ => false

structure Counts where
  read : Nat := 0
  kept : Nat := 0
  lowered : Nat := 0
  raised : Nat := 0
  gone : Nat := 0

def Counts.line (c : Counts) : String :=
  s!"riders: {c.read} findings of the latest audit read, {c.kept} older ones left out, " ++
    s!"{c.lowered + c.raised} change severity ({c.lowered} lowered, {c.raised} raised), " ++
    s!"{c.gone} with no definite hit"

/-- The file beside a data directory. -/
def outputPath (dir : System.FilePath) : System.FilePath :=
  (dir.toString ++ ".rider-uids.tsv" : String)

def run (dir : System.FilePath) : IO Counts := do
  let (findings, kept) ← match Json.parse (← IO.FS.readFile (dir / "audit.json")) >>= latest with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"audit.json: {e}")
  let wrong := findings.filter fun f =>
    findingUid f.project f.ecosystem f.name f.version f.severity != f.uid
  unless wrong.isEmpty do
    throw (IO.userError s!"{wrong.length} findings' uids do not follow the formula; nothing written")
  let keys : HashSet String := findings.foldl (fun s f => s.insert f.key) {}
  let mal ← Lookup.entriesFor (Store.indexPath dir) keys
  let advisories ← Lookup.entriesFor (Store.advisoriesPath dir) keys
  let kev ← Lookup.readKev (Store.kevPath dir)
  let mut c : Counts := { read := findings.length, kept }
  let mut rows : Array (String × String) := #[]
  for f in findings do
    let now := findingSeverity f.request (mal.getD f.key []) (advisories.getD f.key []) kev.contains
    match change f.severity now with
    | .same => pure ()
    | .gone => c := { c with gone := c.gone + 1 }
    | .moved s =>
      rows := rows.push (f.uid, findingUid f.project f.ecosystem f.name f.version s)
      if lowers f.severity s then c := { c with lowered := c.lowered + 1 }
      else c := { c with raised := c.raised + 1 }
  let text := String.join ((rows.qsort (·.1 < ·.1)).toList.map fun (old, new) => s!"{old}\t{new}\n")
  Net.writeAtomic (outputPath dir).toString text.toUTF8
  return c

/-- The exit code: 0, 1 on a failed run or a change the rule cannot make, 2 on a bad command line
or the live data directory, which a session never works on. -/
def main (args : List String) (live : IO (Store.Read System.FilePath)) : IO UInt32 := do
  let [arg] := args | do
    IO.eprintln "usage: riders COPY_OF_DATA_DIR"
    return 2
  try
    let dir ← IO.FS.realPath arg
    if let .ok liveDir := ← live then
      if (← liveDir.pathExists) && (← IO.FS.realPath liveDir) == dir then
        IO.eprintln "riders: that is the live data directory: give a copy"
        return 2
    let c ← run dir
    IO.println c.line
    return if c.raised + c.gone == 0 then 0 else 1
  catch err =>
    IO.eprintln s!"riders: {err}"
    return 1

end PkgGuard.Riders
