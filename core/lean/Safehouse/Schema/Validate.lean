module

public import Safehouse.Regex
public import Safehouse.Status
public import Std.Data.HashMap

/-!
JSON Schema 2020-12 validator for the contract schemas and shared OCSF exports.
Compiles regex patterns once via `Safehouse.Regex`, asserts `date`, `date-time` and `uri`
formats, evaluates `$ref` against root `$defs` with a bounded recursion depth, and reports
only JSON Pointer paths and schema keywords—never rejected document values.
-/

public section

namespace Safehouse.Schema.Validate

open Lean (Json JsonNumber)

/-- One validation failure: the JSON Pointer path and the schema keyword that refused it.
Never holds a value from the validated document. -/
structure Error where
  path : List String
  keyword : String
  deriving Repr, DecidableEq

/-- RFC 6901 JSON Pointer segment escaping. -/
def escapePointer (seg : String) : String :=
  (seg.replace "~" "~0").replace "/" "~1"

/-- RFC 6901 JSON Pointer for `e.path` (`"/"` at the document root). -/
def Error.pointer (e : Error) : String :=
  if e.path.isEmpty then "/"
  else "/" ++ "/".intercalate (e.path.map escapePointer)

/-- Shape-only report (`at <path>: <keyword>`), carrying no document value. -/
def Error.shape (e : Error) : String :=
  s!"at {e.pointer}: {e.keyword}"

/-- Strip trailing fractional zeros so mathematically equal `JsonNumber`s have the same
canonical `(mantissa, exponent)` pair without allocating powers of 10. -/
def normalizeNum (n : JsonNumber) : Int × Nat :=
  if n.mantissa == 0 then (0, 0)
  else strip n.exponent n.mantissa
where
  strip : Nat → Int → Int × Nat
    | 0, m => (m, 0)
    | e + 1, m =>
      if m % 10 == 0 then strip e (m / 10)
      else (m, e + 1)

/-- Whether `n` has zero fractional part (`type: "integer"`). -/
def isJsonInt (n : JsonNumber) : Bool :=
  (normalizeNum n).2 == 0

/-- Exact mathematical equality of two JSON numbers (`1 == 1.0`). -/
def jsonNumEq (a b : JsonNumber) : Bool :=
  normalizeNum a == normalizeNum b

private def cmpDigitsLex (a b : List Char) : Ordering :=
  match a, b with
  | [], [] => .eq
  | [], d :: ds => if d == '0' then cmpDigitsLex [] ds else .lt
  | d :: ds, [] => if d == '0' then cmpDigitsLex ds [] else .gt
  | d1 :: ds1, d2 :: ds2 =>
    if d1 < d2 then .lt
    else if d1 > d2 then .gt
    else cmpDigitsLex ds1 ds2

private def cmpPosMag (ma : Nat) (ea : Nat) (mb : Nat) (eb : Nat) : Ordering :=
  let sa := toString ma
  let sb := toString mb
  let ordA : Int := (sa.length : Int) - (ea : Int)
  let ordB : Int := (sb.length : Int) - (eb : Int)
  if ordA < ordB then .lt
  else if ordA > ordB then .gt
  else cmpDigitsLex sa.toList sb.toList

/-- Exact mathematical ordering of two JSON numbers, in O(digits) with no `10^e` allocation. -/
def jsonNumCmp (a b : JsonNumber) : Ordering :=
  let (ma, ea) := normalizeNum a
  let (mb, eb) := normalizeNum b
  if ma == 0 && mb == 0 then .eq
  else if ma < 0 && mb ≥ 0 then .lt
  else if ma > 0 && mb ≤ 0 then .gt
  else if ma == 0 then if mb > 0 then .lt else .gt
  else if ma > 0 then cmpPosMag ma.natAbs ea mb.natAbs eb
  else
    match cmpPosMag ma.natAbs ea mb.natAbs eb with
    | .lt => .gt
    | .gt => .lt
    | .eq => .eq

def jsonNumLe (a b : JsonNumber) : Bool :=
  match jsonNumCmp a b with
  | .lt | .eq => true
  | .gt => false

def jsonNumLt (a b : JsonNumber) : Bool :=
  match jsonNumCmp a b with
  | .lt => true
  | .eq | .gt => false

/-- JSON Schema value equality (mathematical number equality, order-independent object keys). -/
partial def jsonValueEq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .num a, .num b => jsonNumEq a b
  | .arr xs, .arr ys =>
    xs.size == ys.size && (xs.toList.zip ys.toList).all (fun (x, y) => jsonValueEq x y)
  | .obj a, .obj b =>
    let al := a.toList
    let bl := b.toList
    al.length == bl.length && al.all fun (k, v) =>
      match (Json.obj b).getObjVal? k with
      | .ok w => jsonValueEq v w
      | .error _ => false
  | _, _ => false

private def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def isAsciiAlpha (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')
private def isAsciiHex (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def parseDigits (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all isAsciiDigit then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

/-- RFC 3339 `full-date` (`YYYY-MM-DD`) with Gregorian calendar bounds. -/
def validDate (s : String) : Bool :=
  let cs := s.toList
  match cs with
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    match parseDigits [y1, y2, y3, y4], parseDigits [m1, m2], parseDigits [d1, d2] with
    | some year, some month, some day =>
      1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ Safehouse.Ocsf.daysInMonth year month
    | _, _, _ => false
  | _ => false

private def parseTz (cs : List Char) : Option (Int × Nat × Nat) :=
  match cs with
  | ['Z'] | ['z'] => some (0, 0, 0)
  | [sign, h1, h2, ':', m1, m2] =>
    if sign != '+' && sign != '-' then none
    else
      match parseDigits [h1, h2], parseDigits [m1, m2] with
      | some h, some m =>
        if h ≤ 23 && m ≤ 59 then some (if sign == '+' then 1 else -1, h, m) else none
      | _, _ => none
  | _ => none

/-- RFC 3339 `date-time` with Gregorian calendar and wall-clock bounds. -/
def validDateTime (s : String) : Bool :=
  let cs := s.toList
  if cs.length < 20 then false
  else
    let datePart := cs.take 10
    if !validDate (String.ofList datePart) then false
    else
      match cs.drop 10 with
      | sep :: h1 :: h2 :: ':' :: mi1 :: mi2 :: ':' :: s1 :: s2 :: rest =>
        if sep != 'T' && sep != 't' then false
        else
          match parseDigits [h1, h2], parseDigits [mi1, mi2], parseDigits [s1, s2] with
          | some hour, some minute, some second =>
            if !(hour ≤ 23 && minute ≤ 59 && second ≤ 60) then false
            else
              let tzPart? : Option (List Char) :=
                match rest with
                | '.' :: afterDot =>
                  let frac := afterDot.takeWhile isAsciiDigit
                  if frac.isEmpty then none else some (afterDot.drop frac.length)
                | _ => some rest
              match tzPart?.bind parseTz with
              | none => false
              | some (sign, tzH, tzM) =>
                if second ≤ 59 then true
                else
                  let totalMin : Int := (hour : Int) * 60 + minute - sign * ((tzH : Int) * 60 + tzM)
                  let utcMin := ((totalMin % 1440) + 1440) % 1440
                  utcMin == 23 * 60 + 59
          | _, _, _ => false
      | _ => false

private def validPercentEscapes : List Char → Bool
  | [] => true
  | '%' :: a :: b :: rest => isAsciiHex a && isAsciiHex b && validPercentEscapes rest
  | '%' :: _ => false
  | _ :: rest => validPercentEscapes rest

private def isUriChar (c : Char) : Bool :=
  0x21 ≤ c.toNat && c.toNat ≤ 0x7e &&
    c != '<' && c != '>' && c != '"' && c != '{' && c != '}' &&
    c != '|' && c != '\\' && c != '^' && c != '`'

private def validAuthority (auth : List Char) : Bool :=
  let (userinfo, afterAt) := match auth.span (· != '@') with
    | (_, []) => ([], auth)
    | (u, _ :: rest) => (u, rest)
  if userinfo.contains '[' || userinfo.contains ']' || afterAt.contains '@' then false
  else
    match afterAt with
    | '[' :: rest =>
      match rest.span (· != ']') with
      | (inner, ']' :: tail) =>
        if inner.isEmpty || inner.contains '[' then false
        else
          match tail with
          | [] => true
          | ':' :: port => port.all isAsciiDigit
          | _ => false
      | _ => false
    | _ =>
      if afterAt.contains '[' || afterAt.contains ']' then false
      else
        match afterAt.span (· != ':') with
        | (_, []) => true
        | (_, ':' :: port) => port.all isAsciiDigit
        | _ => false

/-- RFC 3986 URI check (`format: "uri"`). Brackets `[` and `]` are permitted only around
an authority IP literal, never in userinfo, path, query, or fragment. -/
def validUri (s : String) : Bool :=
  let cs := s.toList
  if cs.isEmpty || !cs.all isUriChar || !validPercentEscapes cs then false
  else if (cs.filter (· == '#')).length > 1 then false
  else
    match cs.span (· != ':') with
    | (first :: schemeRest, ':' :: rest) =>
      let schemeOk := isAsciiAlpha first &&
        schemeRest.all fun c => isAsciiAlpha c || isAsciiDigit c || c == '+' || c == '-' || c == '.'
      if !schemeOk then false
      else
        match rest with
        | '/' :: '/' :: afterSlashes =>
          let (auth, tail) := afterSlashes.span fun c => c != '/' && c != '?' && c != '#'
          validAuthority auth && !tail.contains '[' && !tail.contains ']'
        | _ => !rest.contains '[' && !rest.contains ']'
    | _ => false

inductive ValueType where
  | null | boolean | string | integer | number | array | object
  deriving Repr, DecidableEq

def ValueType.ofName? : String → Option ValueType
  | "null" => some .null
  | "boolean" => some .boolean
  | "string" => some .string
  | "integer" => some .integer
  | "number" => some .number
  | "array" => some .array
  | "object" => some .object
  | _ => none

def ValueType.matches (t : ValueType) (j : Json) : Bool :=
  match t, j with
  | .null, .null => true
  | .boolean, .bool _ => true
  | .string, .str _ => true
  | .integer, .num n => isJsonInt n
  | .number, .num _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

inductive FormatKind where
  | date | dateTime | uri
  deriving Repr, DecidableEq

def FormatKind.ofName? : String → Option FormatKind
  | "date" => some .date
  | "date-time" => some .dateTime
  | "uri" => some .uri
  | _ => none

def FormatKind.matches (f : FormatKind) (s : String) : Bool :=
  match f with
  | .date => validDate s
  | .dateTime => validDateTime s
  | .uri => validUri s

/-- Compiled JSON Schema node; regex patterns are compiled once when the schema is loaded. -/
inductive Node where
  | bool (allow : Bool)
  | obj
      (ref : Option String)
      (types : Option (Array ValueType))
      (constVal : Option Json)
      (enumVals : Option (Array Json))
      (minimum : Option JsonNumber)
      (maximum : Option JsonNumber)
      (exclusiveMinimum : Option JsonNumber)
      (exclusiveMaximum : Option JsonNumber)
      (minLength : Option Nat)
      (maxLength : Option Nat)
      (pattern : Option Regex.Code)
      (format : Option FormatKind)
      (minItems : Option Nat)
      (maxItems : Option Nat)
      (uniqueItems : Bool)
      (items : Option Node)
      (contains : Option Node)
      (minProperties : Option Nat)
      (maxProperties : Option Nat)
      (required : Array String)
      (dependentRequired : Array (String × Array String))
      (dependentSchemas : Array (String × Node))
      (propertyNames : Option Node)
      (properties : Array (String × Node))
      (propertyKeys : Std.HashSet String)
      (additionalProperties : Option Node)
      (allOf : Array Node)
      (anyOf : Option (Array Node))
      (oneOf : Option (Array Node))
      (notSchema : Option Node)
      (ifSchema : Option Node)
      (thenSchema : Option Node)
      (elseSchema : Option Node)

/-- A compiled root JSON Schema with its `$defs` lookup table. -/
structure Compiled where
  root : Node
  defs : Std.HashMap String Node

private def parseTypeField (j : Json) : Except String (Array ValueType) :=
  match j with
  | .str s =>
    match ValueType.ofName? s with
    | some t => .ok #[t]
    | none => .error s!"unknown JSON Schema type: {s}"
  | .arr xs =>
    xs.mapM fun item => do
      let s ← item.getStr?
      match ValueType.ofName? s with
      | some t => .ok t
      | none => .error s!"unknown JSON Schema type: {s}"
  | _ => .error "type must be string or array of strings"

private def parseStrArray (name : String) : Json → Except String (Array String)
  | .arr xs => xs.mapM fun x => x.getStr?
  | _ => .error s!"{name} must be an array of strings"

private def parseRefName (s : String) : Except String String :=
  if s.startsWith "#/$defs/" then
    .ok (s.drop 8).toString
  else
    .error s!"unsupported $ref (only #/$defs/<name> is supported): {s}"

/-- Maximum nested schema/document recursion depth before failing closed. -/
def maxDepth : Nat := 128

/-- Keywords implemented by this validator plus standard JSON Schema 2020-12 pure
annotation/metadata keywords. Any other keyword fails compilation rather than silently
compiling to a no-op. -/
private def supportedKeywords : Std.HashSet String :=
  [ "$schema", "$id", "$defs", "$comment", "title", "description", "default", "examples",
    "deprecated", "readOnly", "writeOnly",
    "$ref", "type", "const", "enum",
    "minimum", "maximum", "exclusiveMinimum", "exclusiveMaximum",
    "minLength", "maxLength", "pattern", "format",
    "minItems", "maxItems", "uniqueItems", "items", "contains",
    "minProperties", "maxProperties", "required", "dependentRequired", "dependentSchemas",
    "propertyNames", "properties", "additionalProperties",
    "allOf", "anyOf", "oneOf", "not", "if", "then", "else"
  ].foldl (init := {}) Std.HashSet.insert

private partial def compileNode (fuel : Nat) (j : Json) : Except String Node := do
  let fuel' ← match fuel with
    | 0 => throw "JSON Schema exceeds maximum nesting depth"
    | n + 1 => pure n
  match j with
  | .bool allow => return .bool allow
  | .obj kv =>
    for (k, _) in kv.toList do
      unless supportedKeywords.contains k do
        throw s!"unsupported JSON Schema keyword: {k}"
    let get? (k : String) : Option Json := (Json.obj kv).getObjVal? k |>.toOption
    let ref ← match get? "$ref" with
      | none => pure none
      | some v => some <$> (v.getStr? >>= parseRefName)
    let types ← match get? "type" with
      | none => pure none
      | some v => some <$> parseTypeField v
    let constVal := get? "const"
    let enumVals ← match get? "enum" with
      | none => pure none
      | some (.arr xs) => pure (some xs)
      | some _ => throw "enum must be an array"
    let optNum (k : String) : Except String (Option JsonNumber) :=
      match get? k with
      | none => pure none
      | some (.num n) => pure (some n)
      | some _ => throw s!"{k} must be a number"
    let optNat (k : String) : Except String (Option Nat) :=
      match get? k with
      | none => pure none
      | some v => some <$> v.getNat?
    let minimum ← optNum "minimum"
    let maximum ← optNum "maximum"
    let exclusiveMinimum ← optNum "exclusiveMinimum"
    let exclusiveMaximum ← optNum "exclusiveMaximum"
    let minLength ← optNat "minLength"
    let maxLength ← optNat "maxLength"
    let pattern ← match get? "pattern" with
      | none => pure none
      | some v =>
        let p ← v.getStr?
        match Regex.compile p with
        | .ok code => pure (some code)
        | .error e => throw s!"pattern {p}: {e}"
    let format ← match get? "format" with
      | none => pure none
      | some v =>
        let f ← v.getStr?
        match FormatKind.ofName? f with
        | some kind => pure (some kind)
        | none => throw s!"unsupported format: {f}"
    let minItems ← optNat "minItems"
    let maxItems ← optNat "maxItems"
    let uniqueItems ← match get? "uniqueItems" with
      | none => pure false
      | some v => v.getBool?
    let optNode (k : String) : Except String (Option Node) :=
      match get? k with
      | none => pure none
      | some v => some <$> compileNode fuel' v
    let items ← optNode "items"
    let contains ← optNode "contains"
    let minProperties ← optNat "minProperties"
    let maxProperties ← optNat "maxProperties"
    let required ← match get? "required" with
      | none => pure #[]
      | some v => parseStrArray "required" v
    let dependentRequired ← match get? "dependentRequired" with
      | none => pure #[]
      | some (.obj dkv) =>
        dkv.toList.toArray.mapM fun (k, v) => do
          return (k, ← parseStrArray s!"dependentRequired.{k}" v)
      | some _ => throw "dependentRequired must be an object"
    let dependentSchemas ← match get? "dependentSchemas" with
      | none => pure #[]
      | some (.obj dkv) =>
        dkv.toList.toArray.mapM fun (k, v) => do
          return (k, ← compileNode fuel' v)
      | some _ => throw "dependentSchemas must be an object"
    let propertyNames ← optNode "propertyNames"
    let properties ← match get? "properties" with
      | none => pure #[]
      | some (.obj pkv) =>
        pkv.toList.toArray.mapM fun (k, v) => do
          return (k, ← compileNode fuel' v)
      | some _ => throw "properties must be an object"
    let propertyKeys := properties.foldl (init := {}) fun acc (k, _) => acc.insert k
    let additionalProperties ← optNode "additionalProperties"
    let nodeArr (k : String) : Except String (Option (Array Node)) :=
      match get? k with
      | none => pure none
      | some (.arr xs) => some <$> xs.mapM (compileNode fuel')
      | some _ => throw s!"{k} must be an array"
    let allOf := (← nodeArr "allOf").getD #[]
    let anyOf ← nodeArr "anyOf"
    let oneOf ← nodeArr "oneOf"
    let notSchema ← optNode "not"
    let ifSchema ← optNode "if"
    let thenSchema ← optNode "then"
    let elseSchema ← optNode "else"
    return .obj ref types constVal enumVals minimum maximum exclusiveMinimum exclusiveMaximum
      minLength maxLength pattern format minItems maxItems uniqueItems items contains
      minProperties maxProperties required dependentRequired dependentSchemas propertyNames
      properties propertyKeys additionalProperties allOf anyOf oneOf notSchema
      ifSchema thenSchema elseSchema
  | _ => throw "JSON Schema must be an object or boolean"

private partial def checkRefs (defs : Std.HashMap String Node) (node : Node) : Except String Unit :=
  match node with
  | .bool _ => .ok ()
  | .obj (ref := ref) (items := items) (contains := contains)
      (dependentSchemas := dependentSchemas) (propertyNames := propertyNames)
      (properties := properties) (additionalProperties := additionalProperties)
      (allOf := allOf) (anyOf := anyOf) (oneOf := oneOf) (notSchema := notSchema)
      (ifSchema := ifSchema) (thenSchema := thenSchema) (elseSchema := elseSchema) .. => do
    if let some refName := ref then
      unless defs.contains refName do
        throw s!"unresolved $ref: #/$defs/{refName}"
    let optCheck (n? : Option Node) : Except String Unit :=
      match n? with | some n => checkRefs defs n | none => .ok ()
    optCheck items
    optCheck contains
    for (_, sub) in dependentSchemas do checkRefs defs sub
    optCheck propertyNames
    for (_, sub) in properties do checkRefs defs sub
    optCheck additionalProperties
    for sub in allOf do checkRefs defs sub
    if let some subs := anyOf then for sub in subs do checkRefs defs sub
    if let some subs := oneOf then for sub in subs do checkRefs defs sub
    optCheck notSchema
    optCheck ifSchema
    optCheck thenSchema
    optCheck elseSchema

/-- Compiles a JSON Schema 2020-12 document, including all `$defs` entries and regexes,
rejecting unsupported keywords and dangling `#/$defs/...` references. -/
def compile (doc : Json) : Except String Compiled := do
  let root ← compileNode maxDepth doc
  let mut defs : Std.HashMap String Node := {}
  if let .ok (.obj dkv) := doc.getObjVal? "$defs" then
    for (name, defJson) in dkv.toList do
      defs := defs.insert name (← compileNode maxDepth defJson)
  checkRefs defs root
  for (_, defNode) in defs.toList do
    checkRefs defs defNode
  return { root, defs }

private partial def canonJson (fuel : Nat) (j : Json) : Option String :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match j with
    | .null => some "n"
    | .bool true => some "b1"
    | .bool false => some "b0"
    | .num n =>
      let (m, e) := normalizeNum n
      some s!"d{m}e{e}"
    | .str s => some s!"s{(Json.str s).compress}"
    | .arr xs => do
      let parts ← xs.toList.mapM (canonJson fuel')
      return "[" ++ ",".intercalate parts ++ "]"
    | .obj kv => do
      let sorted := kv.toList.mergeSort (fun a b => a.1 ≤ b.1)
      let parts ← sorted.mapM fun (k, v) => do
        let cv ← canonJson fuel' v
        return s!"{(Json.str k).compress}:{cv}"
      return "{" ++ ",".intercalate parts ++ "}"

private def hasDuplicateJson (fuel : Nat) (path : List String) (xs : Array Json) :
    Except Error Bool := do
  let mut seen : Std.HashSet String := {}
  for x in xs do
    let some key := canonJson fuel x
      | throw ⟨path, "depth"⟩
    if seen.contains key then
      return true
    seen := seen.insert key
  return false

/-- Validates `doc` against `node`. Normal schema mismatches collect in `.ok errs`;
resource-limit exhaustion (`depth` or regex step/depth/heap limit) returns `.error` so
`not`, `if`, `anyOf`, `oneOf` and `contains` always fail closed instead of flipping a
resource error into a pass. -/
private partial def validateNode (defs : Std.HashMap String Node) (fuel : Nat)
    (path : List String) (node : Node) (doc : Json) : Except Error (List Error) :=
  match fuel with
  | 0 => throw ⟨path, "depth"⟩
  | fuel' + 1 =>
    match node with
    | .bool true => .ok []
    | .bool false => .ok [⟨path, "false"⟩]
    | .obj ref types constVal enumVals minimum maximum exclusiveMinimum exclusiveMaximum
        minLength maxLength pattern format minItems maxItems uniqueItems items contains
        minProperties maxProperties required dependentRequired dependentSchemas propertyNames
        properties propertyKeys additionalProperties allOf anyOf oneOf notSchema
        ifSchema thenSchema elseSchema => do
      let mut errs : List Error := []
      if let some refName := ref then
        match defs.get? refName with
        | some target => errs := errs ++ (← validateNode defs fuel' path target doc)
        | none => throw ⟨path, "$ref"⟩
      if let some ts := types then
        if !ts.any (·.matches doc) then
          errs := errs ++ [⟨path, "type"⟩]
      if let some c := constVal then
        if !jsonValueEq doc c then
          errs := errs ++ [⟨path, "const"⟩]
      if let some es := enumVals then
        if !es.any (jsonValueEq doc) then
          errs := errs ++ [⟨path, "enum"⟩]
      match doc with
      | .num n =>
        if let some lo := minimum then
          if !jsonNumLe lo n then errs := errs ++ [⟨path, "minimum"⟩]
        if let some hi := maximum then
          if !jsonNumLe n hi then errs := errs ++ [⟨path, "maximum"⟩]
        if let some lo := exclusiveMinimum then
          if !jsonNumLt lo n then errs := errs ++ [⟨path, "exclusiveMinimum"⟩]
        if let some hi := exclusiveMaximum then
          if !jsonNumLt n hi then errs := errs ++ [⟨path, "exclusiveMaximum"⟩]
      | .str s =>
        if let some lo := minLength then
          if s.length < lo then errs := errs ++ [⟨path, "minLength"⟩]
        if let some hi := maxLength then
          if s.length > hi then errs := errs ++ [⟨path, "maxLength"⟩]
        if let some code := pattern then
          match Regex.find code s 0 Regex.matchLimit with
          | .some _ => pure ()
          | .none => errs := errs ++ [⟨path, "pattern"⟩]
          | .limit => throw ⟨path, "pattern"⟩
        if let some fmt := format then
          if !fmt.matches s then errs := errs ++ [⟨path, "format"⟩]
      | .arr xs =>
        if let some lo := minItems then
          if xs.size < lo then errs := errs ++ [⟨path, "minItems"⟩]
        if let some hi := maxItems then
          if xs.size > hi then errs := errs ++ [⟨path, "maxItems"⟩]
        if uniqueItems then
          if ← hasDuplicateJson fuel' path xs then
            errs := errs ++ [⟨path, "uniqueItems"⟩]
        if let some itemSchema := items then
          for i in [:xs.size] do
            errs := errs ++ (← validateNode defs fuel' (path ++ [toString i]) itemSchema xs[i]!)
        if let some cSchema := contains then
          let mut found := false
          for el in xs do
            if (← validateNode defs fuel' path cSchema el).isEmpty then
              found := true
              break
          if !found then
            errs := errs ++ [⟨path, "contains"⟩]
      | .obj kv =>
        let entries := kv.toList
        if let some lo := minProperties then
          if entries.length < lo then errs := errs ++ [⟨path, "minProperties"⟩]
        if let some hi := maxProperties then
          if entries.length > hi then errs := errs ++ [⟨path, "maxProperties"⟩]
        for req in required do
          if (doc.getObjVal? req).toOption.isNone then
            errs := errs ++ [⟨path, "required"⟩]
        for (trigger, reqs) in dependentRequired do
          if (doc.getObjVal? trigger).toOption.isSome then
            if reqs.any fun r => (doc.getObjVal? r).toOption.isNone then
              errs := errs ++ [⟨path, "dependentRequired"⟩]
        for (trigger, depSchema) in dependentSchemas do
          if (doc.getObjVal? trigger).toOption.isSome then
            errs := errs ++ (← validateNode defs fuel' path depSchema doc)
        let mut badKeys : Std.HashSet String := {}
        if let some pnSchema := propertyNames then
          for (k, _) in entries do
            if !(← validateNode defs fuel' path pnSchema (.str k)).isEmpty then
              badKeys := badKeys.insert k
          if !badKeys.isEmpty then
            errs := errs ++ [⟨path, "propertyNames"⟩]
        for (k, propSchema) in properties do
          if let .ok v := doc.getObjVal? k then
            errs := errs ++ (← validateNode defs fuel' (path ++ [k]) propSchema v)
        if let some ap := additionalProperties then
          match ap with
          | .bool true => pure ()
          | .bool false =>
            if entries.any fun (k, _) => !propertyKeys.contains k then
              errs := errs ++ [⟨path, "additionalProperties"⟩]
          | .obj .. =>
            for (k, v) in entries do
              if !propertyKeys.contains k && !badKeys.contains k then
                errs := errs ++ (← validateNode defs fuel' (path ++ [k]) ap v)
      | _ => pure ()
      for sub in allOf do
        errs := errs ++ (← validateNode defs fuel' path sub doc)
      if let some subs := anyOf then
        let mut matched := false
        for sub in subs do
          if (← validateNode defs fuel' path sub doc).isEmpty then
            matched := true
            break
        if !matched then
          errs := errs ++ [⟨path, "anyOf"⟩]
      if let some subs := oneOf then
        let mut matched := 0
        for sub in subs do
          if (← validateNode defs fuel' path sub doc).isEmpty then
            matched := matched + 1
        if matched != 1 then
          errs := errs ++ [⟨path, "oneOf"⟩]
      if let some sub := notSchema then
        if (← validateNode defs fuel' path sub doc).isEmpty then
          errs := errs ++ [⟨path, "not"⟩]
      if let some cond := ifSchema then
        if (← validateNode defs fuel' path cond doc).isEmpty then
          if let some t := thenSchema then
            errs := errs ++ (← validateNode defs fuel' path t doc)
        else
          if let some e := elseSchema then
            errs := errs ++ (← validateNode defs fuel' path e doc)
      return errs

/-- Validates `doc` against a compiled schema, returning all shape-only errors. -/
def validate (schema : Compiled) (doc : Json) : List Error :=
  match validateNode schema.defs maxDepth [] schema.root doc with
  | .ok errs => errs
  | .error e => [e]

/-- Returns all validation errors formatted as `at <path>: <keyword>`, with zero values. -/
def errorShapes (schema : Compiled) (doc : Json) : List String :=
  (validate schema doc).map Error.shape

/-- True when `doc` conforms to `schema`. -/
def isValid (schema : Compiled) (doc : Json) : Bool :=
  (validate schema doc).isEmpty

end Safehouse.Schema.Validate
