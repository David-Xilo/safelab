import Hub.Json
import Hub.Time
import Safehouse.Contract
import Std.Data.HashMap
import Std.Data.HashSet

/-!
Per-rule synthetic fixture recall parsed from module status reads (`status.schema.json` and
`batch-status.schema.json`, `safehouse-core v0.25.0`). Compiler-free (imports `Safehouse.Contract`,
never `Lean.*` or `Lake.*`). Holds rule keys, integer counts and optional UTC timestamps only,
never captured data. Malformed entries or contract violations fail closed.
-/

namespace Hub.Recall

open Hub.Time

/-- Field names of a `fixture_recall` object, matching `Safehouse.Status.FixtureRecall.codec.known`. -/
def knownFields : List String := ["rule", "fired", "fixtures", "checked_at"]

/-- One validated per-rule synthetic fixture recall row from a module's status. -/
structure Entry where
  rule : String
  fired : Nat
  fixtures : Nat
  checkedAt : Option String := none
deriving BEq, Inhabited

/-- Whether counts satisfy the contract (`1 ≤ fixtures` and `fired ≤ fixtures`). -/
def Entry.valid (e : Entry) : Bool :=
  Safehouse.validFixtureRecallCounts e.fired e.fixtures

/-- Recall ratio `fired / fixtures` in `[0, 1]`, or `none` when counts violate the contract. -/
def Entry.ratio? (e : Entry) : Option Float :=
  Safehouse.fixtureRecallRatio? e.fired e.fixtures

theorem Entry.valid_iff (e : Entry) :
    e.valid = true ↔ 1 ≤ e.fixtures ∧ e.fired ≤ e.fixtures :=
  Safehouse.validFixtureRecallCounts_iff e.fired e.fixtures

theorem Entry.ratio_isSome_iff (e : Entry) :
    e.ratio?.isSome = true ↔ 1 ≤ e.fixtures ∧ e.fired ≤ e.fixtures :=
  Safehouse.fixtureRecallRatio_isSome_iff e.fired e.fixtures

/-- `^[!#-\[\]-~]{1,200}$`: 1 to 200 printable non-space ASCII bytes, excluding `"` and `\`. -/
def validRuleKey (s : String) : Bool :=
  let bytes := s.toUTF8
  1 ≤ bytes.size && bytes.size ≤ 200 &&
    bytes.toList.all fun b => 33 ≤ b && b ≤ 126 && b != 34 && b != 92

/-- Contract `propertyNames`: non-empty, not a JS prototype key, no C0/DEL/C1 controls. -/
def validPropertyName (k : String) : Bool :=
  !k.isEmpty
    && k != "__proto__" && k != "constructor" && k != "prototype"
    && k.toList.all fun c =>
      let n := c.toNat
      n ≥ 0x20 && (n < 0x7f || n > 0x9f)

private def isAsciiDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- Exact RFC 3339 UTC timestamp with `Z` suffix and up to 9 fractional digits, real Gregorian
date/time (`checked_at` in `status.schema.json` / `batch-status.schema.json`). -/
def validUtcTime (s : String) : Bool :=
  let b := s.toUTF8
  if b.size < 20 || b.size > 30 then false
  else if b[4]! != 45 || b[7]! != 45 || b[10]! != 84 || b[13]! != 58 || b[16]! != 58
      || b[b.size - 1]! != 90 then false
  else
    let fixed := #[0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18]
    if !fixed.all (fun i => isAsciiDigit b[i]!) then false
    else if b[17]! == 54 && b[18]! == 48 then false
    else
      let fracOk :=
        if b.size == 20 then true
        else if b.size == 21 || b[19]! != 46 then false
        else (Array.range (b.size - 21)).all fun k => isAsciiDigit b[20 + k]!
      fracOk && (Ts.parse? s).isSome

/-- Decodes one `fixture_recall` object, failing closed on bad property names, duplicate known
keys, invalid rule keys, out-of-range counts, or malformed `checked_at`. Unknown extra keys with
safe property names are accepted per contract `v0.20.0`/`v0.25.0` and dropped. -/
def Entry.read? (j : Json) : Option Entry := do
  let kvs ← match j with
    | .obj kvs => some kvs
    | _ => none
  if !kvs.all (fun kv => validPropertyName kv.1) then none
  let rule ← (j.one? "rule").bind Json.asStr?
  if !validRuleKey rule then none
  let fired ← (j.one? "fired").bind Json.asU64?
  let fixtures ← (j.one? "fixtures").bind Json.asU64?
  if !Safehouse.validFixtureRecallCounts fired fixtures then none
  let checkedAt ← match kvs.filter (·.1 == "checked_at") with
    | #[] => some none
    | #[(_, v)] =>
      match v.asStr? with
      | some s => if validUtcTime s then some (some s) else none
      | none => none
    | _ => none
  return { rule, fired, fixtures, checkedAt }

def hasDuplicateRule (rows : Array Entry) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  for r in rows do
    if seen.contains r.rule then return true
    seen := seen.insert r.rule
  return false

/-- Cross-row contract check: unique `rule` keys, `1 ≤ fixtures`, and `fired ≤ fixtures`.
`hub/Proofs.lean` proves parity with `Safehouse.Status.fixtureRecallProblem`. -/
def validRows (rows : Array Entry) : Bool :=
  !hasDuplicateRule rows && rows.toList.all Entry.valid

theorem validRows_bounds (rows : Array Entry) (h : validRows rows = true) :
    ∀ r ∈ rows.toList, 1 ≤ r.fixtures ∧ r.fired ≤ r.fixtures := by
  unfold validRows at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro r hmem
  exact (Entry.valid_iff r).mp (h.2 r hmem)

theorem validRows_false_of_zero (rows : Array Entry) (r : Entry)
    (hmem : r ∈ rows.toList) (hz : r.fixtures = 0) :
    validRows rows = false := by
  by_cases h : validRows rows = true
  · have hbounds := validRows_bounds rows h r hmem
    omega
  · cases hv : validRows rows <;> simp_all

theorem validRows_false_of_over (rows : Array Entry) (r : Entry)
    (hmem : r ∈ rows.toList) (hover : r.fired > r.fixtures) :
    validRows rows = false := by
  by_cases h : validRows rows = true
  · have hbounds := validRows_bounds rows h r hmem
    omega
  · cases hv : validRows rows <;> simp_all

theorem validRows_false_of_dup (rows : Array Entry) (hdup : hasDuplicateRule rows = true) :
    validRows rows = false := by
  simp [validRows, hdup]

/-- Parses a `fixture_recall` JSON array fail-closed: returns `none` if not an array, if any entry
is malformed, if any count violates `1 ≤ fixtures ∧ fired ≤ fixtures`, or if any `rule` repeats. -/
def parseArray? (j : Json) : Option (Array Entry) := do
  let xs ← j.asArr?
  let rows ← xs.mapM Entry.read?
  if validRows rows then some rows else none

/-- Extracts validated `fixture_recall` rows from a module's status JSON object (daemon or batch).
Returns `none` when `status` is not an object, or when `fixture_recall` is absent, duplicated, or
invalid (fail-closed). -/
def parseStatus? (status : Json) : Option (Array Entry) := do
  let kvs ← match status with
    | .obj kvs => some kvs
    | _ => none
  match kvs.filter (·.1 == "fixture_recall") with
  | #[(_, v)] => parseArray? v
  | _ => none

def Entry.json (e : Entry) : Json :=
  .obj (#[("rule", .str e.rule), ("fired", .int e.fired), ("fixtures", .int e.fixtures)]
    ++ (match e.checkedAt with | some t => #[("checked_at", .str t)] | none => #[]))

/-- Canonical JSON encoding of validated recall rows (rule keys, counts, optional `checked_at` only). -/
def render (rows : Array Entry) : String :=
  (Json.arr (rows.map Entry.json)).render

/-- Decodes stored recall JSON fail-closed. -/
def parseStored? (text : String) : Option (Array Entry) :=
  (Json.parse? text).bind parseArray?

/-- Builds a `(module, rule) -> ratio` map from stored `(module, json)` recall rows.
Malformed or contract-violating stored rows fail closed to absent (`null` in evaluation)
without affecting other modules. -/
def ratioMap (stored : Array (String × String)) : Std.HashMap (String × String) Float :=
  stored.foldl (init := {}) fun acc (module, text) =>
    match parseStored? text with
    | none => acc
    | some rows =>
      rows.foldl (init := acc) fun acc e =>
        match e.ratio? with
        | some r => acc.insert (module, e.rule) r
        | none => acc

/-! ## Synthetic boundary checks (zero captured data) -/

private def sampleStatus (body : String) : Json :=
  (Json.parse? body).getD .null

#guard validRuleKey "sigma:880973f3-9708-491c-a77b-2a35a1921158"
  && validRuleKey "sniff.download_and_execute"
  && validRuleKey "pkg.malicious_package"
  && validRuleKey "per.ssh"
  && validRuleKey ("".pushn 'a' 200)
  && !["", "".pushn 'a' 201, "bad rule", "a\"b", "a\\b", "a\nb", "a\tb", "aé"].any validRuleKey

#guard validPropertyName "rule" && validPropertyName "newer"
  && !["", "__proto__", "constructor", "prototype", "bad\nkey", "bad\x7fkey", "bad\u0085key"].any validPropertyName

#guard ["2099-01-02T07:55:00Z", "2099-01-02T07:55:00.5Z", "2099-01-02T07:55:00.123456789Z",
    "2024-02-29T23:59:59Z"].all validUtcTime
  && !["", "2099-02-30T00:00:00Z", "2099-13-01T00:00:00Z", "2023-02-29T00:00:00Z",
    "2099-01-02T07:55:60Z", "2099-01-02T07:55:00+00:00", "2099-01-02t07:55:00z",
    "2099-01-02 07:55:00Z", "2099-01-02T07:55:00.Z", "2099-01-02T07:55:00.1234567890Z"].any validUtcTime

-- Valid daemon/batch recall, zero fired, partial recall, extra unknown key stripped on render, round-trip.
private def validStatusDoc : Json := sampleStatus
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"pkg.a\",\"fired\":2,\"fixtures\":2,\"checked_at\":\"2099-01-02T06:00:00Z\",\"newer\":1},{\"rule\":\"pkg.b\",\"fired\":0,\"fixtures\":3}]}"
#guard match parseStatus? validStatusDoc with
  | some rows =>
    rows == #[
      { rule := "pkg.a", fired := 2, fixtures := 2, checkedAt := some "2099-01-02T06:00:00Z" },
      { rule := "pkg.b", fired := 0, fixtures := 3, checkedAt := none }]
    && parseStored? (render rows) == some rows
    && ((render rows).splitOn "newer").length == 1
  | none => false

-- Empty fixture_recall array is valid and yields empty rows.
#guard parseStatus? (sampleStatus "{\"state\":\"idle\",\"fixture_recall\":[]}") == some #[]

-- Missing, non-array, duplicate key, over-total, zero-fixtures, negative, float, duplicate rule,
-- invalid rule key, bad checked_at, null checked_at, prototype key, and mixed valid+invalid rows all fail closed.
#guard [
  "{\"state\":\"ok\"}",
  "{\"state\":\"ok\",\"fixture_recall\":null}",
  "{\"state\":\"ok\",\"fixture_recall\":{\"x.a\":1}}",
  "{\"state\":\"ok\",\"fixture_recall\":[],\"fixture_recall\":[]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":3,\"fixtures\":2}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":2,\"fixtures\":2},{\"rule\":\"x.b\",\"fired\":3,\"fixtures\":2}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":0,\"fixtures\":0}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":-1,\"fixtures\":1}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":1.0,\"fixtures\":2}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":\"1\",\"fixtures\":2}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":1,\"fixtures\":1},{\"rule\":\"x.a\",\"fired\":1,\"fixtures\":2}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"bad rule\",\"fired\":1,\"fixtures\":1}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"\",\"fired\":1,\"fixtures\":1}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":1,\"fixtures\":1,\"checked_at\":null}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":1,\"fixtures\":1,\"checked_at\":\"2099-02-30T00:00:00Z\"}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":1,\"fixtures\":1,\"__proto__\":1}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[{\"rule\":\"x.a\",\"fired\":1,\"fixtures\":1,\"constructor\":1}]}",
  "{\"state\":\"ok\",\"fixture_recall\":[\"not-an-object\"]}",
  "null"
].all fun s => (parseStatus? (sampleStatus s)).isNone

-- Mixed sensors in ratioMap: valid sensor populated, corrupted sensor ignored cleanly.
#guard let m := ratioMap #[
    ("pkg-guard", "[{\"rule\":\"pkg.a\",\"fired\":1,\"fixtures\":2},{\"rule\":\"pkg.b\",\"fired\":0,\"fixtures\":2}]"),
    ("traffic-sniffer", "[{\"rule\":\"r.bad\",\"fired\":3,\"fixtures\":2}]"),
    ("secret-hygiene", "not-json")
  ]
  m[("pkg-guard", "pkg.a")]? == some 0.5
    && m[("pkg-guard", "pkg.b")]? == some 0.0
    && m[("pkg-guard", "pkg.missing")]?.isNone
    && m[("traffic-sniffer", "r.bad")]?.isNone
    && m[("secret-hygiene", "generic-api-key")]?.isNone

end Hub.Recall
