module

import Safehouse.Schema

/-!
CLI for the Lean contract schema generator and verifier:
  lake exe safehouseSchema --check [schemas_dir]
  lake exe safehouseSchema --write [schemas_dir]
-/

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check"] | [] => check (".." / "contract" / "schemas")
  | ["--check", dir] => check dir
  | ["--write"] => write (".." / "contract" / "schemas")
  | ["--write", dir] => write dir
  | _ =>
    IO.eprintln "usage: safehouseSchema [--check [dir] | --write [dir]]"
    return 2
where
  check (dir : System.FilePath) : IO UInt32 := do
    let errs ← Safehouse.Schema.verifyAll dir
    if errs.isEmpty then
      IO.println s!"schemas: {Safehouse.Schema.generated.length + 2} schemas match Lean types"
      return 0
    else
      for e in errs do
        IO.eprintln s!"schema drift: {e}"
      IO.eprintln s!"schemas: {errs.length} mismatch(es)"
      return 1
  write (dir : System.FilePath) : IO UInt32 := do
    Safehouse.Schema.writeAll dir
    IO.println s!"schemas: wrote {Safehouse.Schema.generated.length} Lean-derived schemas"
    return 0
