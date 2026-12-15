module

public import Safehouse.Contract

/-!
The test helper for the contract's log rule (`contract/README.md`, "Logs"): a module's tests
call it on the log its own rotation left. Each check gives `none` when the log keeps the rule.
Its messages hold counts and file suffixes, never a path or a line, since a log holds captured
data.
-/

@[expose] public section

namespace Safehouse.LogCap

open System (FilePath)

/-- Fails a cap outside the contract's, and a size over the cap. -/
def sizeProblem (capBytes size : Nat) : Option String :=
  if capBytes = 0 ∨ logCapBytes < capBytes then
    some s!"log: the cap of {capBytes} bytes is not within 1 and {logCapBytes}"
  else if capBytes < size then
    some s!"log: {size} bytes, over its cap of {capBytes}"
  else none

/-- **A log over its cap fails.** -/
theorem over_cap_fails (capBytes size : Nat) (h : capBytes < size) :
    (sizeProblem capBytes size).isSome = true := by
  unfold sizeProblem
  split
  · rfl
  · simp

/-- A log at or under a cap the contract allows passes. -/
theorem within_cap_passes (capBytes size : Nat) (hPos : 0 < capBytes)
    (hContract : capBytes ≤ logCapBytes) (h : size ≤ capBytes) :
    sizeProblem capBytes size = none := by
  unfold sizeProblem
  have h1 : ¬(capBytes = 0 ∨ logCapBytes < capBytes) := by omega
  have h2 : ¬capBytes < size := by omega
  simp [h1, h2]

/-- A module cannot pass with a cap over the contract's. -/
theorem cap_over_contract_fails (capBytes size : Nat) (h : logCapBytes < capBytes) :
    (sizeProblem capBytes size).isSome = true := by
  unfold sizeProblem
  simp [h]

/-- `path`'s `n`th rotated file; 0 is the live file. -/
def rotated (path : FilePath) (n : Nat) : FilePath :=
  if n = 0 then path else FilePath.mk s!"{path}.{n}"

/-- Fails a log over its cap: the live file or any rotated file `.1`..`.{logKeepFiles}` holding
more than `capBytes`, or any rotated file past `logKeepFiles` (`.5`, `.6`, ...). No log yet
passes. `capBytes` is the module's own cap, so a test can rotate at a small size; one over
`logCapBytes` fails. -/
def check (path : FilePath) (capBytes : Nat := logCapBytes) : IO (Option String) := do
  if let some problem := sizeProblem capBytes 0 then return some problem
  try
    for n in List.range (logKeepFiles + 1) do
      let file := rotated path n
      if ← file.pathExists then
        let size := (← file.metadata).byteSize.toNat
        if capBytes < size then
          if n = 0 then
            return some s!"log: {size} bytes, over its cap of {capBytes}"
          else
            return some s!"log: file .{n} is {size} bytes, over its cap of {capBytes}"
    let dir := path.parent.getD "."
    let some base := path.fileName | return none
    let prefix_ := base ++ "."
    if ← dir.pathExists then
      for entry in ← dir.readDir do
        let name := entry.fileName
        if name.startsWith prefix_ then
          let suffix := (name.drop prefix_.length).toString
          if !suffix.isEmpty && suffix.all Char.isDigit then
            if let some k := suffix.toNat? then
              if k > logKeepFiles then
                return some s!"log: a file .{k}, past the {logKeepFiles} rotated files kept"
    return none
  catch _ => return some "log: a log file cannot be read"

/-- What one file adds to the kept lines found: the lines it holds, or a file cut in a line. -/
def scan (path : FilePath) (n : Nat) : IO (Except String (List String)) := do
  try
    if !(← path.pathExists) then return .ok []
    let text ← IO.FS.readFile path
    if text.isEmpty then return .ok []
    let lines := text.splitOn "\n"
    if lines.getLast? != some "" then return .error s!"log: file {n} ends inside a line"
    return .ok lines.dropLast
  catch _ => return .error s!"log: file {n} cannot be read"

/-- Checks the log after a compaction: `check` holds, every file ends on a whole line, and each
line of `kept`, as written and without its newline, is in the live file or a rotated one. `kept`
is what the module must not lose: the lines of its open and suppressed findings, or nothing for a
log with no such set (an audit log). -/
def checkCompaction (path : FilePath) (capBytes : Nat) (kept : List String) :
    IO (Option String) := do
  if let some problem ← check path capBytes then return some problem
  let mut missing := kept.eraseDups
  let total := missing.length
  for n in List.range (logKeepFiles + 1) do
    match ← scan (rotated path n) n with
    | .error problem => return some problem
    | .ok lines => missing := missing.filter (!lines.contains ·)
  if missing.isEmpty then return none
  return some s!"log: {missing.length} of {total} kept lines are gone"

end Safehouse.LogCap
