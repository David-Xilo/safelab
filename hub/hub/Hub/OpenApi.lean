import Hub.Json

/-!
The OpenAPI document. `docs/openapi.json` is its committed pretty form, edited by hand and built in;
`GET /openapi.json` serves it compact, the keys in the document's order.
-/

namespace Hub

/-- The file's bytes, what `safehouse-hub-lean openapi` prints. -/
def openapiText : String := include_str "../../docs/openapi.json"

def openapiCompact : String :=
  match Json.parse? openapiText with
  | some doc => doc.render
  | none => panic! "docs/openapi.json does not parse"

end Hub
