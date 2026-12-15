module

public import Lean.Data.Json.Basic
public import Lean.Data.Json.FromToJson.Basic
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer

/-!
The record layer every contract type sits on. A record names the keys it knows; its decoder
sees those keys and the rest as a separate list, which it keeps and writes back. So a
reader ignores a key it does not know and passes it on unchanged.
-/

@[expose] public section

namespace Safehouse

open Lean (Json JsonNumber FromJson ToJson fromJson? toJson)

/-- The keys of a JSON object in a list. -/
abbrev Fields := List (String × Json)

/-- The fields a record knows. -/
def pick (known : List String) (fields : Fields) : Fields :=
  fields.filter (fun kv => known.contains kv.1)

/-- The fields a record does not know: its extras. -/
def rest (known : List String) (fields : Fields) : Fields :=
  fields.filter (fun kv => !known.contains kv.1)

/-- How one record reads and writes itself. `extra` is what `read` was given as its second
list: it goes back on the wire, stripped of any key the record knows or forbids, so `extra`
can never smuggle an omitted known field, emit duplicate keys, or smuggle a forbidden key. -/
structure Codec (α : Type) where
  known : List String
  forbidden : List String := []
  read : Fields → Fields → Except String α
  write : α → Fields
  extra : α → Fields

def Codec.decode {α : Type} (c : Codec α) : Json → Except String α
  | .obj kv =>
    let fields := kv.toList
    c.read (pick c.known fields) (rest c.known fields)
  | _ => .error "want an object"

def Codec.encode {α : Type} (c : Codec α) (x : α) : Json :=
  let extras := (c.extra x).filter fun kv => !c.known.contains kv.1 && !c.forbidden.contains kv.1
  Json.mkObj (extras ++ c.write x)

/-- **A reader ignores unknown keys and passes them on unchanged.** A key the record does
not know leaves what its decoder sees of the known keys as it was, and joins the extras
that go back on the wire. It holds for every record, as each decodes through `Codec`. -/
theorem record_ignores_unknown {α : Type} (c : Codec α) (fields : Fields) (key : String)
    (value : Json) (unknown : key ∉ c.known) :
    c.read (pick c.known ((key, value) :: fields)) (rest c.known ((key, value) :: fields))
      = c.read (pick c.known fields) ((key, value) :: rest c.known fields) := by
  simp [pick, rest, unknown]

/-- A required key. -/
def need {α : Type} [FromJson α] (fields : Fields) (key : String) : Except String α :=
  match fields.lookup key with
  | some j => match fromJson? j with
    | .ok x => .ok x
    | .error e => .error s!"{key}: {e}"
  | none => .error s!"missing key {key}"

/-- An optional key. A key that may also be null takes `Option (Option α)`. -/
def may {α : Type} [FromJson α] (fields : Fields) (key : String) : Except String (Option α) :=
  match fields.lookup key with
  | some j => match fromJson? j with
    | .ok x => .ok (some x)
    | .error e => .error s!"{key}: {e}"
  | none => .ok none

/-- A required key on the wire. -/
def put {α : Type} [ToJson α] (key : String) (x : α) : Fields := [(key, toJson x)]

/-- An optional key on the wire: absent when `none`. -/
def putMay {α : Type} [ToJson α] (key : String) : Option α → Fields
  | some x => [(key, toJson x)]
  | none => []

/-- A closed field on the wire: an `inductive` with one name per case. -/
def closedFromJson {α : Type} (what : String) (ofWire? : String → Option α) (j : Json) :
    Except String α :=
  match j.getStr? with
  | .ok s => match ofWire? s with
    | some x => .ok x
    | none => .error s!"unknown {what}"
  | .error _ => .error s!"{what} is not a string"

/-- An object with open string keys. -/
def openMapFromJson {α : Type} [FromJson α] : Json → Except String (List (String × α))
  | .obj kv => kv.toList.mapM fun (k, v) => do
    let x ← match fromJson? v with
      | .ok x => .ok x
      | .error e => .error s!"{k}: {e}"
    return (k, x)
  | _ => .error "want an object"

def openMapToJson {α : Type} [ToJson α] (m : List (String × α)) : Json :=
  Json.mkObj (m.map fun (k, v) => (k, toJson v))

/-- `a ≤ b` for numbers as JSON writes them, by cross-multiplying: no float rounding. -/
def Num.le (a b : JsonNumber) : Prop :=
  a.mantissa * (10 : Int) ^ b.exponent ≤ b.mantissa * (10 : Int) ^ a.exponent

instance (a b : JsonNumber) : Decidable (Num.le a b) := by
  unfold Num.le
  exact inferInstance

/-- The largest exponent a number here may have; a double's range is 324, and the bound
keeps `Num.le`'s powers small. -/
def Num.maxExponent : Nat := 400

end Safehouse
