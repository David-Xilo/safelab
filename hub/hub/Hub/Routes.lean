import Hub.Json

/-!
The route table's type (D33): one row a route, for the router, the API document's operation, the
manifest's command and MCP read. A row's handler is the API's, so the table is in `Hub/Api.lean`.
-/

namespace Hub.Routes

inductive Verb where
  | get | post
deriving BEq

/-- `GET` routes also allow `HEAD`. -/
def Verb.allow : Verb → String
  | .get => "GET,HEAD"
  | .post => "POST"

def Verb.name : Verb → String
  | .get => "GET"
  | .post => "POST"

/-- The manifest's command on a route. -/
structure Command where
  name : String
  tier : String
  inverse : Option String := none

structure Route (α : Type) where
  verb : Verb
  /-- `{name}` is a parameter. -/
  path : String
  /-- Its `operationId`; the document itself has none. -/
  operation : Option String
  command : Option Command := none
  /-- A read the gateway serves as an MCP tool. -/
  mcp : Bool := false
  handler : α

private def isParam (segment : String) : Bool :=
  segment.startsWith "{" && segment.endsWith "}"

/-- The raw values of `pattern`'s parameters. As the Rust's router, an empty one matches before a
further segment and not at the end. -/
private def matches' (pattern path : List String) (found : Array String := #[]) :
    Option (Array String) :=
  match pattern, path with
  | [], [] => some found
  | p :: ps, s :: ss =>
    if isParam p then
      if s.isEmpty && ps.isEmpty then none else matches' ps ss (found.push s)
    else if p == s then matches' ps ss found
    else none
  | _, _ => none

/-- The first row whose path matches: a static row goes before a parameter beside it. -/
def find? {α} (table : Array (Route α)) (path : String) : Option (Route α × Array String) :=
  let segments := path.splitOn "/"
  table.findSome? fun route =>
    (matches' (route.path.splitOn "/") segments).map (route, ·)

def toJson {α} (table : Array (Route α)) : Json :=
  .arr (table.map fun r => .obj #[
    ("method", .str r.verb.name),
    ("path", .str r.path),
    ("operation", .strOrNull r.operation),
    ("mcp", .bool r.mcp),
    ("command", match r.command with
      | none => .null
      | some c => .obj #[
        ("name", .str c.name), ("tier", .str c.tier), ("inverse", .strOrNull c.inverse)])])

end Hub.Routes
