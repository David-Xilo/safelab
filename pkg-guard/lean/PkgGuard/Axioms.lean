import Lean.Elab.Command
import PkgGuard.Vectors
import PkgGuard.Cli

/-!
The build fails when a theorem of the library, generated ones included, depends on an
axiom beyond `propext`, `Classical.choice` and `Quot.sound`, `sorryAx` among them.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let generated := [`inj, `injEq, `sizeOf_spec, `ofNat_ctorIdx]
  let mut lines := #[]
  let mut bad := #[]
  let names := env.constants.toList.filterMap fun (n, ci) =>
    match ci with
    | .thmInfo _ => if (`PkgGuard).isPrefixOf n && !n.isInternalDetail then some n else none
    | _ => none
  for n in names.toArray.qsort Name.lt do
    let axs ← collectAxioms n
    let last := Name.mkSimple n.getString!
    unless generated.contains last || n.getString!.startsWith "eq_" do
      lines := lines.push s!"'{n}' depends on axioms: {axs.toList}"
    if axs.any (!allowed.contains ·) then bad := bad.push n
  lines := lines.push s!"{names.length} theorems checked"
  logInfo (String.intercalate "\n" lines.toList)
  unless bad.isEmpty do throwError "theorems with other axioms: {bad.toList}"
