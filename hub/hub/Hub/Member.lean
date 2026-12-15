import Hub.Json
import Hub.Ocsf

/-!
A member as the hub holds it: ids, times, severity and a kind code, never a title or a path. The
entities' JSON is the store's column, `kind` before `id`.
-/

namespace Hub

structure Entity where
  kind : String
  id : String
deriving BEq

def Entity.json (e : Entity) : Json :=
  .obj #[("kind", .str e.kind), ("id", .str e.id)]

/-- Decodes the stored `entities` JSON array, returning empty on malformed data. -/
def Entity.parseAll (text : String) : Array Entity :=
  match Json.parse? text with
  | some (.arr items) =>
    let read (item : Json) : Option Entity := do
      let kind ← (item.one? "kind").bind Json.asStr?
      let id ← (item.one? "id").bind Json.asStr?
      return { kind, id }
    match items.mapM read with
    | some all => all
    | none => #[]
  | _ => #[]

def Entity.ids (all : Array Entity) (kind : String) : Array String :=
  (all.filter (·.kind == kind)).map (·.id)

structure Rated where
  rule : Option String := none
  label : Option String := none

structure Member where
  module : String := ""
  uid : String
  severity : Option Int := none
  status : Int
  firstSeen : Option String := none
  lastSeen : Option String := none
  count : Option Int := none
  entities : Array Entity := #[]
  kind : Option String := none
  rated : Option Rated := none

/-- `label::of`: the four words the store keeps. -/
def labelOf (word : String) : Option String :=
  if Ocsf.labels.contains word then some word else none

end Hub
