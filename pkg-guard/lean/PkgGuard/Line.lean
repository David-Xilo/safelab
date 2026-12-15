import Lean.Data.Json.Basic
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import PkgGuard.Lockfile
import PkgGuard.Match

/-!
# Index and advisory lines

An `index.tsv` line and an `advisories.tsv` line are one format:
`<ecosystem>/<name>`, a tab, the record ID, a tab, the spec as JSON. The spec's fields:

- `all`, `true` when every version is covered;
- `versions`, the listed versions;
- `ranges`, OSV's ranges as written; a non-list value is kept as `ranges = none`;
- `advisory`, on advisory lines only: `aliases` and GitHub's `severity`.

A missing or `null` field takes its zero value, unknown fields are ignored, and a field
of the wrong type rejects the line. Field names match exactly, and an event object with
several keys yields its events in key order.
-/

namespace PkgGuard

open Lean (Json)

structure Entry where
  /-- `<ecosystem>/<name>`, normalized. -/
  key : String
  id : String
  spec : Spec
  deriving DecidableEq, Repr

namespace Line

def field? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

/-- A string, where `null` is `""`, as Go decodes into a `string`. -/
def str? : Json → Option String
  | .null => some ""
  | .str s => some s
  | _ => none

/-- A list, where `null` is `[]`, as Go decodes into a slice. -/
def list? {α : Type} (f : Json → Option α) : Json → Option (List α)
  | .null => some []
  | .arr a => a.toList.mapM f
  | _ => none

def obj? : Json → Option (Option Json)
  | .null => some none
  | j@(.obj _) => some (some j)
  | _ => none

def strField? (j : Json) (k : String) : Option String :=
  match field? j k with
  | none => some ""
  | some v => str? v

def listField? {α : Type} (f : Json → Option α) (j : Json) (k : String) : Option (List α) :=
  match field? j k with
  | none => some []
  | some v => list? f v

/-- One event object: each key is an event kind, each value its version. -/
def events? (j : Json) : Option (List (String × String)) :=
  match j with
  | .null => some []
  | .obj m => m.toList.mapM fun (k, v) => (str? v).map (k, ·)
  | _ => none

def range? (j : Json) : Option Range := do
  match ← obj? j with
  | none => pure { type := .other, events := [] }
  | some o =>
    let type ← strField? o "type"
    let evs ← listField? events? o "events"
    pure { type := RangeType.ofString type, events := evs.flatten }

def advisory? (j : Json) : Option (Option Advisory) := do
  match ← obj? j with
  | none => pure none
  | some o => pure (some { aliases := ← listField? str? o "aliases",
                           severity := ← strField? o "severity" })

def bool? : Json → Option Bool
  | .null => some false
  | .bool b => some b
  | _ => none

/-- The spec of a line, `none` when Go's decoder rejects it. -/
def spec? (j : Json) : Option Spec := do
  match ← obj? j with
  | none => pure {}
  | some o =>
    let all ← (field? o "all").elim (some false) bool?
    let versions ← listField? str? o "versions"
    let advisory ← (field? o "advisory").elim (some none) advisory?
    let ranges := (field? o "ranges").elim (some []) (list? range?)
    pure { all, versions, ranges, advisory }

def splitTab (cs : List Char) : Option (List Char × List Char) :=
  match cs.span (· ≠ '\t') with
  | (a, '\t' :: rest) => some (a, rest)
  | _ => none

/-- Decodes a spec JSON string after checking `Lockfile.shallow`, so deep nesting cannot
overflow `Lean.Json.parse`. -/
def decodeSpec (spec : String) : Except String Spec := do
  Lockfile.shallow spec
  let j ← Json.parse spec
  let some s := spec? j | throw "spec does not decode"
  pure s

theorem decodeSpec_shallow (spec : String) (s : Spec) (h : decodeSpec spec = .ok s) :
    Lockfile.nesting spec ≤ Lockfile.maxDepth := by
  unfold decodeSpec Lockfile.shallow at h
  split at h
  · assumption
  · simp [bind, Except.bind] at h

theorem decodeSpec_rejects_deep (spec : String) (h : Lockfile.maxDepth < Lockfile.nesting spec) :
    (decodeSpec spec).isOk = false := by
  have hle : ¬ (Lockfile.nesting spec ≤ Lockfile.maxDepth) := Nat.not_le.mpr h
  simp [decodeSpec, Lockfile.shallow, hle, bind, Except.bind, Except.isOk, Except.toBool]

/-- Decodes one line, without its newline, as the Go code's `index.parse`. -/
def decode (line : String) : Except String Entry := do
  let some (key, rest) := splitTab line.toList | throw "want 3 tab-separated fields"
  let some (id, spec) := splitTab rest | throw "want 3 tab-separated fields"
  let s ← decodeSpec (String.ofList spec)
  pure { key := String.ofList key, id := String.ofList id, spec := s }

end Line

end PkgGuard
