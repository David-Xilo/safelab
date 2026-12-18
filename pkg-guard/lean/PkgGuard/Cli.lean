import PkgGuard.AuditRun
import PkgGuard.Update
import PkgGuard.Reads
import PkgGuard.Watch

/-!
# The command line

Flags take Go `flag`-style forms (`-name v`, `--name v`, `-name=v`, `--name=v`), and parsing
stops at the first argument that is not a flag.
-/

namespace PkgGuard.Cli



def usageText : String :=
  "usage: pkg-guard update [--full] [--accept-shrink] [--data DIR] | status [--json] [--data DIR] | " ++
  "lookup [--data DIR] ECOSYSTEM NAME | list [--json] [--data DIR] | attention [--json] [--data DIR] | " ++
  "accept [--reason TEXT] [--data DIR] UID | reopen [--data DIR] UID | audit [--root DIR]... [--data DIR] | " ++
  "advisories [--json] [--data DIR] | observe [--data DIR] --process-uid UUID --observed-at TIME " ++
  "--tool TOOL --command CMD --package ECO/NAME --version VER --origin ORIGIN --pid PID | " ++
  "watch [--sniffer-socket PATH] [--gateway-socket PATH] [--token PATH] [--state PATH] [--shim-root DIR] | " ++
  "shims install [--dir DIR] | --version"

def usage : IO UInt32 := do
  IO.eprintln usageText
  return 2

/-- Which command's flags are parsed: `--full` and `--accept-shrink` are `update`'s, `--root` is
`audit`'s. -/
inductive Command where
  | update
  | audit
  deriving DecidableEq

structure Flags where
  full : Bool := false
  /-- `update` writes a build that lost more than a tenth of the last one's entries. -/
  acceptShrink : Bool := false
  data : Option String := none
  /-- `--root`, in the order given; repeatable. -/
  roots : List String := []

/-- A valued flag's value, in the Go `flag` package's forms: `-name v`, `--name v`, `-name=v`,
`--name=v`. `none` when `a` is not that flag. -/
def valued (name : String) (a : String) (rest : List String) :
    Option (Option (String × List String)) :=
  if a == "--" ++ name || a == "-" ++ name then
    some (match rest with
      | v :: rest => some (v, rest)
      | [] => none)
  else if a.startsWith ("--" ++ name ++ "=") then some (some ((a.drop (name.length + 3)).toString, rest))
  else if a.startsWith ("-" ++ name ++ "=") then some (some ((a.drop (name.length + 2)).toString, rest))
  else none

/-- The Go `flag` package's forms of the flags; parsing stops at the first argument that is not
a flag. -/
partial def parseFlags (cmd : Command) : List String → Flags → Option Flags
  | [], f => some f
  | "--" :: _, f => some f
  | a :: rest, f =>
    if cmd == .update && (a == "--full" || a == "-full") then parseFlags cmd rest { f with full := true }
    else if cmd == .update && (a == "--accept-shrink" || a == "-accept-shrink") then
      parseFlags cmd rest { f with acceptShrink := true }
    else match valued "data" a rest with
      | some (some (d, rest)) => parseFlags cmd rest { f with data := some d }
      | some none => none
      | none =>
        match (if cmd == .audit then valued "root" a rest else none) with
        | some (some (r, rest)) => parseFlags cmd rest { f with roots := f.roots ++ [r] }
        | some none => none
        | none => if a.startsWith "-" && a != "-" then none else some f

def dataDir (flag : Option String) : IO System.FilePath := do
  let chosen ← match flag with
    | some d =>
      if d.isEmpty then throw (IO.userError "no data directory: give --data")
      pure (d : System.FilePath)
    | none =>
      match ← Store.defaultDir with
      | .ok d => pure d
      | .error e => throw (IO.userError s!"no data directory ({e}): give --data")
  if chosen.isAbsolute then return chosen.normalize
  return ((← IO.currentDir) / chosen).normalize

/-- The flags of the other commands: booleans, valued ones (the last one given wins), and the
arguments after them. -/
structure Parsed where
  bools : List String := []
  values : List (String × String) := []
  rest : List String := []

def Parsed.has (p : Parsed) (b : String) : Bool := p.bools.contains b

def Parsed.get? (p : Parsed) (k : String) : Option String := p.values.reverse.lookup k

partial def parseArgs (bools valuedNames : List String) : List String → Parsed → Option Parsed
  | [], p => some p
  | "--" :: rest, p => some { p with rest }
  | a :: rest, p =>
    match bools.find? fun b => a == "--" ++ b || a == "-" ++ b with
    | some b => parseArgs bools valuedNames rest { p with bools := b :: p.bools }
    | none =>
      match valuedNames.findSome? fun n => (valued n a rest).map (n, ·) with
      | some (n, some (v, rest)) => parseArgs bools valuedNames rest { p with values := p.values ++ [(n, v)] }
      | some (_, none) => none
      | none => if a.startsWith "-" && a != "-" then none else some { p with rest := a :: rest }

/-- A command that failed: its error on stderr, exit 1. -/
def failing (act : IO Unit) : IO UInt32 := do
  try
    act
    return 0
  catch err =>
    IO.eprintln (Shim.escape s!"pkg-guard: {err}")
    return 1

/-- A read with `--json` and `--data`. -/
def read (rest : List String) (act : System.FilePath → Bool → IO Unit) : IO UInt32 := do
  let some p := parseArgs ["json"] ["data"] rest {} | usage
  unless p.rest.isEmpty do return ← usage
  failing do act (← dataDir (p.get? "data")) (p.has "json")

def setStatus (op : Reads.SetStatus) (rest : List String) : IO UInt32 := do
  let some p := parseArgs [] (if op == .accept then ["reason", "data"] else ["data"]) rest {} | usage
  let reason := (p.get? "reason").getD ""
  failing do
    let [uid] := p.rest
      | throw (IO.userError s!"{op.name} takes one finding uid (pkg-, then 32 hex digits)")
    unless Events.validUid uid do
      throw (IO.userError s!"{op.name} takes one finding uid (pkg-, then 32 hex digits)")
    unless Events.validReason reason do
      throw (IO.userError s!"the reason is one line of at most {Events.maxReason} characters")
    Reads.setStatus (← dataDir (p.get? "data")) op uid reason

def lookup (rest : List String) : IO UInt32 := do
  let some p := parseArgs [] ["data"] rest {} | usage
  let [eco, name] := p.rest | do
    IO.eprintln "usage: pkg-guard lookup [--data DIR] ECOSYSTEM NAME"
    return 2
  try
    let dir ← dataDir (p.get? "data")
    match ← Reads.lookupJson (Store.indexPath dir) eco name with
    | .error e =>
      IO.eprintln s!"pkg-guard: {e}"
      return 2
    | .ok j =>
      IO.println j.compress
      return match j.getObjValD "matches" with
        | .arr a => if a.isEmpty then 0 else 1
        | _ => 0
  catch err =>
    IO.eprintln (Shim.escape s!"pkg-guard: {err}")
    return 2

def shims (rest : List String) : IO UInt32 := do
  let "install" :: rest := rest | usage
  let some p := parseArgs [] ["dir"] rest {} | usage
  unless p.rest.isEmpty do return ← usage
  failing do
    let dir ← match p.get? "dir" with
      | some d =>
        if d.isEmpty then throw (IO.userError "no shim directory: give --dir")
        if (d : System.FilePath).isAbsolute then pure (d : System.FilePath)
        else pure ((← IO.currentDir) / d)
      | none => IO.ofExcept ((← Reads.defaultShimDir).mapError IO.userError)
    Reads.installShims dir.normalize

def observe (rest : List String) : IO UInt32 := do
  let some p := parseArgs []
    ["data", "process-uid", "observed-at", "tool", "command", "package", "version", "origin", "pid"]
    rest {} | usage
  unless p.rest.isEmpty do return ← usage
  let need (k : String) : Except String String :=
    match p.get? k with
    | some v => .ok v
    | none => .error s!"observe requires --{k}"
  let parsed : Except String Observe.Input := do
    Observe.parseInput (← need "process-uid") (← need "observed-at") (← need "tool")
      (← need "command") (← need "package") (← need "version") (← need "origin") (← need "pid")
  match parsed with
  | .error e =>
    IO.eprintln (Shim.escape s!"pkg-guard: {e}")
    return 2
  | .ok inp =>
    failing do
      Observe.run (← dataDir (p.get? "data")) inp

private def parseNatOpt (p : Parsed) (k : String) : Except String (Option Nat) :=
  match p.get? k with
  | none => .ok none
  | some s =>
    if !s.isEmpty && s.all Char.isDigit then
      match s.toNat? with
      | some n => .ok (some n)
      | none => .error s!"--{k} must be a non-negative integer"
    else .error s!"--{k} must be a non-negative integer"

def watch (rest : List String) : IO UInt32 := do
  let some p := parseArgs []
    ["sniffer-socket", "gateway-socket", "token", "state", "shim-root", "peer-uid", "peer-gid",
     "max-pages", "max-lookups", "max-submits", "budget-secs"]
    rest {} | usage
  unless p.rest.isEmpty do return ← usage
  let cfgRes : Except String Watch.Config := do
    let shimRoot ← match p.get? "shim-root" with
      | none => .ok none
      | some r =>
        if Watch.validShimRoot r then .ok (some r)
        else .error "--shim-root must be a normalized absolute directory path"
    return {
      snifferSocket := (p.get? "sniffer-socket").getD Watch.defaultSnifferSocket,
      gatewaySocket := (p.get? "gateway-socket").getD Watch.defaultGatewaySocket,
      tokenPath := (p.get? "token").getD Watch.defaultTokenPath,
      statePath := (p.get? "state").getD Watch.defaultStatePath,
      shimRoot,
      peerUid := ← parseNatOpt p "peer-uid",
      peerGid := ← parseNatOpt p "peer-gid",
      maxPages := (← parseNatOpt p "max-pages").getD Watch.defaultMaxPages,
      maxLookups := (← parseNatOpt p "max-lookups").getD Watch.defaultMaxLookups,
      maxSubmits := (← parseNatOpt p "max-submits").getD Watch.defaultMaxSubmits,
      budgetSecs := (← parseNatOpt p "budget-secs").getD Watch.defaultBudgetSecs }
  match cfgRes with
  | .error e =>
    IO.eprintln (Shim.escape s!"pkg-guard: {e}")
    return 2
  | .ok cfg =>
    failing do
      let summary ← Watch.run cfg
      match summary.partialReason with
      | none =>
        IO.println s!"watch ok: {summary.events} launches, {summary.candidates} unshimmed installs, {summary.submitted} submitted"
      | some reason =>
        IO.println s!"watch partial ({reason}): {summary.events} launches, {summary.candidates} unshimmed installs, {summary.submitted} submitted"

/-- Keeps the run records bounded; a failure to prune does not fail the run. -/
def prune (dir : System.FilePath) : IO Unit := do
  try Reads.pruneRuns dir catch e => IO.eprintln s!"pkg-guard: run records not pruned: {e}"

/-- The exit code: 0 (an audit that waits too), 1 on a failed run or command, 2 on a bad command
line; `lookup` exits 1 on a match. -/
def main (args : List String) (settings : IO Update.Settings) (host : IO Host.Settings) :
    IO UInt32 := do
  match args with
  | "update" :: rest =>
    let some flags := parseFlags .update rest {} | usage
    try
      let dir ← dataDir flags.data
      Update.run (← settings) dir flags.full flags.acceptShrink
      prune dir
      return 0
    catch err =>
      IO.eprintln s!"pkg-guard: {err}"
      return 1
  | "audit" :: rest =>
    let some flags := parseFlags .audit rest {} | usage
    try
      let dir ← dataDir flags.data
      AuditRun.run dir flags.roots (← host)
      prune dir
      return 0
    catch err =>
      IO.eprintln s!"pkg-guard: {err}"
      return 1
  | "status" :: rest => read rest Reads.statusCmd
  | "list" :: rest => read rest Reads.list
  | "attention" :: rest => read rest Reads.attention
  | "advisories" :: rest => read rest Reads.advisories
  | "lookup" :: rest => lookup rest
  | "accept" :: rest => setStatus .accept rest
  | "reopen" :: rest => setStatus .reopen rest
  | "observe" :: rest => observe rest
  | "watch" :: rest => watch rest
  | "shims" :: rest => shims rest
  | ["--version"] =>
    IO.println s!"pkg-guard {Store.version}"
    return 0
  | _ => usage

end PkgGuard.Cli
