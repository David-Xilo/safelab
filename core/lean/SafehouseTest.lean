module

import Safehouse
import Lake.Toml.Load
import Lean.Parser.Extension
import Std.Data.HashMap

/-!
`lake test`, run from `lean/`: what a theorem cannot reach because `Json.parse` is partial or
a C shim sits in the path. Each check is named; the test prints names and counts, never a
value, and exits non-zero if one fails. Every secret here is generated or made up.
-/

open Lean (Json FromJson ToJson toJson fromJson?)
open Safehouse Safehouse.Ocsf Safehouse.Status Safehouse.Redact Safehouse.Token
open Safehouse.Attention (Item ItemStatus)

/-- Counts of what ran and what failed. -/
structure Tally where
  total : IO.Ref Nat
  failed : IO.Ref Nat

def Tally.check (t : Tally) (name : String) (ok : Bool) : IO Unit := do
  t.total.modify (· + 1)
  unless ok do
    t.failed.modify (· + 1)
    IO.println s!"FAIL {name}"

def contractDir : System.FilePath := ".." / "contract"

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => return j
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- `future_key` added to every record in a document, at every depth. -/
partial def injectUnknown : Json → Json
  | .obj kv => Json.mkObj (("future_key", (1 : Nat) |> toJson) :: kv.toList.map fun (k, v) =>
      -- An action's `params` is an open map of strings, not a record.
      (k, if k == "params" then v else injectUnknown v))
  | .arr xs => .arr (xs.map injectUnknown)
  | j => j

/-- **`roundtrip_fixture`**: the type decodes the document and re-encodes it equal, and also
one with an unknown key in every object. -/
def roundtrip (α : Type) [FromJson α] [ToJson α] (t : Tally) (name : String) (doc : Json) : IO Unit := do
  let once (j : Json) : Bool := match (fromJson? j : Except String α) with
    | .ok x => (toJson x).compress == j.compress
    | .error _ => false
  t.check s!"roundtrip_fixture {name}" (once doc)
  t.check s!"record_ignores_unknown {name}" (once (injectUnknown doc))

def refuses (α : Type) [FromJson α] (t : Tally) (name : String) (doc : Except String Json) : IO Unit :=
  t.check s!"refuses {name}" <| match doc with
    | .ok j => match (fromJson? j : Except String α) with
      | .ok _ => false
      | .error _ => true
    | .error _ => false

def fixtures (t : Tally) : IO Unit := do
  let mut seen := (0, 0, 0, 0)
  let mut pages := 0
  let mut requests := 0
  for entry in ← (contractDir / "fixtures").readDir do
    let file := entry.fileName
    unless file.endsWith ".json" do continue
    let doc ← readJson entry.path
    if file.startsWith "status-" then
      roundtrip Daemon t file doc
      seen := { seen with fst := seen.1 + 1 }
    else if file.startsWith "batch-status-" then
      roundtrip Batch t file doc
      seen := { seen with snd.fst := seen.2.1 + 1 }
    else if file.startsWith "healthz-" then
      roundtrip Healthz t file doc
      seen := { seen with snd.snd.fst := seen.2.2.1 + 1 }
    else if file.startsWith "ocsf-" then
      roundtrip Finding t file doc
      seen := { seen with snd.snd.snd := seen.2.2.2 + 1 }
    else if file.startsWith "attention-" then
      roundtrip Attention.Page t file doc
      pages := pages + 1
    else if file.startsWith "request-attention-" then
      roundtrip Attention.Request t file doc
      requests := requests + 1
  t.check "every type met its fixtures" (seen == (4, 4, 2, 1))
  t.check "every attention type met its fixtures" (pages == 8 && requests == 2)
  IO.println s!"fixtures: {seen.1} status, {seen.2.1} batch, {seen.2.2.1} healthz, {seen.2.2.2} finding, {pages} attention, {requests} request"
  let invalid := contractDir / "fixtures" / "invalid"
  refuses Daemon t "status-ok-past-limit" (.ok (← readJson (invalid / "status-ok-past-limit.json")))
  refuses Daemon t "status-recall-over-total" (.ok (← readJson (invalid / "status-recall-over-total.json")))
  refuses Batch t "batch-status-idle-past-limit" (.ok (← readJson (invalid / "batch-status-idle-past-limit.json")))
  refuses Batch t "batch-status-recall-duplicate-rule" (.ok (← readJson (invalid / "batch-status-recall-duplicate-rule.json")))
  let mut refused := 0
  for entry in ← invalid.readDir do
    if entry.fileName.startsWith "attention-" then
      refuses Attention.Page t entry.fileName (.ok (← readJson entry.path))
      refused := refused + 1
  t.check "every invalid attention fixture was met" (refused == 8)
  let cursors : List (String × Bool) := [("c2", true), ("base64url-or/+=:cursor", true), ("", false),
    ("a cursor", false), ("a\"b", false), ("a\\b", false), ("".pushn 'a' 200, true), ("".pushn 'a' 201, false)]
  for (cursor, want) in cursors do
    t.check "a cursor's shape" (Attention.validCursor cursor == want)
  refuses Attention.Request t "request-attention-limit-zero" (.ok (← readJson (invalid / "request-attention-limit-zero.json")))

def refusals (t : Tally) : IO Unit := do
  refuses Healthz t "healthz down without a reason" (Json.parse "{\"status\":\"down\"}")
  refuses Healthz t "healthz unknown status" (Json.parse "{\"status\":\"up\"}")
  refuses Healthz t "healthz empty reason" (Json.parse "{\"status\":\"down\",\"reason\":\"\"}")
  let finding (cls severity : Nat) : String :=
    s!"\{\"class_uid\":{cls},\"severity_id\":{severity},\"metadata\":\{\"uid\":\"u\",\"version\":\"1.9.0\",\"product\":\{\"name\":\"n\",\"vendor_name\":\"v\",\"version\":\"1\"}},\"finding_info\":\{\"analytic\":\{\"type_id\":1,\"uid\":\"r\"}}}"
  t.check "a minimal finding decodes" <| match Json.parse (finding 2004 1) with
    | .ok j => (fromJson? j : Except String Finding).toBool
    | .error _ => false
  refuses Finding t "another class" (Json.parse (finding 2003 1))
  refuses Finding t "severity 7" (Json.parse (finding 2004 7))
  refuses Finding t "no analytic" (Json.parse "{\"class_uid\":2004,\"metadata\":{\"uid\":\"u\",\"version\":\"1.9.0\",\"product\":{\"name\":\"n\",\"vendor_name\":\"v\",\"version\":\"1\"}},\"finding_info\":{}}")
  let signal (name value : String) := s!"\{\"name\":\"{name}\",\"value\":{value},\"limit\":1,\"unit\":\"count\"}"
  let batch (state reason : String) (signals : List String) :=
    s!"\{\"contract_version\":\"0.1\",\"module\":\"m\",\"version\":\"1\",\"state\":\"{state}\"{reason},\"last_run\":null,\"waiting\":[],\"coverage\":[{",".intercalate signals}]}"
  refuses Batch t "a signal listed twice" (Json.parse (batch "idle" "" [signal "a" "0", signal "a" "0"]))
  refuses Batch t "over, and the reason does not name it"
    (Json.parse (batch "degraded" ",\"reason\":\"other\"" [signal "a" "2"]))
  refuses Batch t "too many decimals" (Json.parse (batch "idle" "" [signal "a" "0.5e-500"]))
  refuses Batch t "an unknown state" (Json.parse (batch "stopped" "" []))
  let recallRow (rule : String) (fired fixtures : Nat) :=
    s!"\{\"rule\":\"{rule}\",\"fired\":{fired},\"fixtures\":{fixtures}}"
  let batchRecall (rows : List String) :=
    s!"\{\"contract_version\":\"0.1\",\"module\":\"m\",\"version\":\"1\",\"state\":\"idle\",\"last_run\":null,\"waiting\":[],\"fixture_recall\":[{",".intercalate rows}]}"
  refuses Batch t "fixture_recall duplicate rule" (Json.parse (batchRecall [recallRow "r.a" 1 1, recallRow "r.a" 1 2]))
  refuses Batch t "fixture_recall fired > fixtures" (Json.parse (batchRecall [recallRow "r.a" 3 2]))
  refuses Batch t "fixture_recall fixtures = 0" (Json.parse (batchRecall [recallRow "r.a" 0 0]))
  let rFull : FixtureRecall := { rule := "r.full", fired := 3, fixtures := 3, checkedAt := some "2099-01-02T06:00:00Z" }
  let rZero : FixtureRecall := { rule := "r.zero", fired := 0, fixtures := 2 }
  let rBadOver : FixtureRecall := { rule := "r.over", fired := 3, fixtures := 2 }
  let rBadZero : FixtureRecall := { rule := "r.bad", fired := 0, fixtures := 0 }
  t.check "FixtureRecall valid and ratio?"
    (rFull.valid && rFull.ratio? == some 1.0 && rZero.valid && rZero.ratio? == some 0.0 &&
     !rBadOver.valid && rBadOver.ratio?.isNone && !rBadZero.valid && rBadZero.ratio?.isNone)
  t.check "fixtureRecallProblem and fixtureRecallError accept valid rows"
    ((fixtureRecallProblem #[rFull, rZero]).isNone && (fixtureRecallError #[rFull, rZero]).isNone)
  t.check "fixtureRecallError rejects duplicate, zero, and over-total rows"
    ((fixtureRecallError #[rFull, rFull]).isSome &&
     (fixtureRecallError #[rBadZero]).isSome &&
     (fixtureRecallError #[rBadOver]).isSome)
  let over := "{\"name\":\"a\",\"value\":2,\"limit\":1,\"unit\":\"seconds\"}"
  match Json.parse over >>= (fromJson? · : Json → Except String Signal),
      Json.parse "{\"name\":\"b\",\"value\":null,\"limit\":0,\"unit\":\"ratio\"}" >>= (fromJson? · : Json → Except String Signal) with
  | .ok s, .ok unknown =>
    let b : Batch := { module := "m", version := "1", own := .idle, lastRun := none, waiting := #[], coverage := some #[s, unknown] }
    let m := ModuleStatus.batch b
    t.check "the reason names the signal" (m.reason == some "a")
    let wire := (toJson b).compress
    t.check "the wire says so" ((wire.splitOn "\"state\":\"degraded\"").length == 2 && (wire.splitOn "\"reason\":\"a\"").length == 2)
    let b2 : Batch := { b with own := .failed, stated := some (some "index gone") }
    t.check "a stated reason keeps its words" ((ModuleStatus.batch b2).reason == some "index gone; a")
    t.check "the wire names the signal after a stated reason" (((toJson b2).compress.splitOn "\"reason\":\"index gone; a\"").length == 2)
    t.check "that document decodes" (fromJson? (toJson b2) : Except String Batch).toBool
    let silent : Batch := { module := "m", version := "1", own := .degraded, lastRun := none, waiting := #[] }
    t.check "a degraded tool that says nothing still has a reason" ((ModuleStatus.batch silent).reason == some "unstated")
    t.check "and the wire says nothing" (((toJson silent).compress.splitOn "\"reason\"").length == 1)
  | _, _ => t.check "signals decode" false
  t.check "Ocsf.Header time" (millis? "2099-01-01T12:00:00Z" == some 4070952000000)
  t.check "Ocsf.Header time with a fraction" (millis? "2099-01-01T12:01:00.123456789Z" == some 4070952060123)
  t.check "Ocsf.Header leap day 2024" (millis? "2024-02-29T00:00:00Z").isSome
  t.check "Ocsf.Header leap day 2000" (millis? "2000-02-29T00:00:00Z").isSome
  for badTime in [
      "2099-01-01", "2099-02-30T00:00:00Z", "2099-02-29T00:00:00Z", "2100-02-29T00:00:00Z",
      "0000-01-01T00:00:00Z", "1969-12-31T23:59:59Z", "2099-13-01T00:00:00Z",
      "2099-01-01T24:00:00Z", "2099-01-01T00:60:00Z", "2099-01-01T00:00:60Z",
      "2099-01-01T00:00:00.123abcZ", "2099-01-01T00:00:00.Z",
      "2099-01-01T00:00:00.1234567890Z"] do
    t.check s!"Ocsf.Header bad time {badTime}" (millis? badTime == none)
  -- Action.extra never emits argv, route, or known keys when encoded.
  let smuggledAction : Attention.Action := {
    command := "accept",
    extra := [("argv", toJson #["sh"]), ("route", toJson "x"), ("tier", toJson "cli"), ("ok_extra", toJson 1)]
  }
  let encodedAction := (toJson smuggledAction).compress
  t.check "Action.encode strips argv" ((encodedAction.splitOn "\"argv\"").length == 1)
  t.check "Action.encode strips route" ((encodedAction.splitOn "\"route\"").length == 1)
  t.check "Action.encode strips omitted known key" ((encodedAction.splitOn "\"tier\"").length == 1)
  t.check "Action.encode keeps unknown extra" ((encodedAction.splitOn "\"ok_extra\"").length == 2)

def headerChecks (t : Tally) : IO Unit := do
  let doc ← readJson (contractDir / "fixtures" / "ocsf-detection-finding-pkg-guard.json")
  match (fromJson? doc : Except String Finding) with
  | .error _ => t.check "the finding decodes" false
  | .ok f =>
    t.check "the fixture's header holds" (f.header.problem detectionFinding).isNone
    t.check "the rule key" (f.rule == "pkg.malicious_package")
    t.check "the label" (f.label == some Label.test)
    t.check "the next step" f.nextStep.isSome
    t.check "the version" (f.header.metadata.version == Ocsf.version)
    t.check "the severity has a rank" (f.header.severity.bind (·.rank?) == some 5)
    let h := f.header
    t.check "type_uid" (({ h with typeUid := some 200402 }).problem detectionFinding).isSome
    t.check "time" (({ h with time := some 1 }).problem detectionFinding).isSome
    t.check "device" (({ h with device := some { typeId := 0 } }).problem detectionFinding).isSome
    t.check "actor" (({ h with actor := some {} }).problem detectionFinding).isSome

/-- The documents `cases/schemas.json` lists for a schema, under `accept` or `refuse`, each
with its reason: inline, or a file under `fixtures/`. -/
def caseDocs (cases : Json) (schema kind : String) : IO (List (String × Json)) := do
  let listed := cases.getObjVal? "schemas" >>= (·.getObjVal? schema) >>= (·.getObjVal? kind)
  let list := match listed with
    | .ok (.arr xs) => xs.toList
    | _ => []
  list.mapM fun c => do
    let reason := (c.getObjVal? "reason" >>= (·.getStr?)).toOption.getD ""
    match c.getObjVal? "doc", c.getObjVal? "fixture" >>= (·.getStr?) with
    | .ok doc, _ => return (reason, doc)
    | _, .ok file => return (reason, ← readJson (contractDir / "fixtures" / file))
    | _, _ => throw (IO.userError s!"{schema}: a case holds a doc or names a fixture")

/-- Lean keeps what the schemas accept: every accepted status and batch status decodes into
its type and encodes back equal, so a key the type does not know is neither refused nor
dropped. Rust holds the same over these cases. -/
def acceptedCases (t : Tally) : IO Unit := do
  let cases ← readJson (contractDir / "cases" / "schemas.json")
  let kept (α : Type) [FromJson α] [ToJson α] (doc : Json) : Bool :=
    match (fromJson? doc : Except String α) with
    | .ok x => (toJson x).compress == doc.compress
    | .error _ => false
  let status ← caseDocs cases "schemas/status.schema.json" "accept"
  let batch ← caseDocs cases "schemas/batch-status.schema.json" "accept"
  for (reason, doc) in status do
    t.check s!"keeps an accepted status: {reason}" (kept Daemon doc)
  for (reason, doc) in batch do
    t.check s!"keeps an accepted batch status: {reason}" (kept Batch doc)
  t.check "every schema met its accepted cases" (!status.isEmpty && !batch.isEmpty)
  IO.println s!"cases: {status.length} status and {batch.length} batch status documents kept"

/-- The keys of `properties` at a path in a schema. -/
def schemaKeys (schema : Json) (path : List String) : Except String (List String) := do
  let node ← path.foldlM (fun j k => j.getObjVal? k) schema
  match ← node.getObjVal? "properties" with
  | .obj kv => return kv.toList.map (·.1)
  | _ => throw "properties is not an object"

/-- Half of the one-source rule, until the schema comes from the type: every key the schema
names is a key the type knows, and the other way where the schema names every key the type
writes. -/
def schemaDrift (t : Tally) : IO Unit := do
  let same (name : String) (schema : Json) (path : List String) (known : List String) : IO Unit :=
    t.check s!"schema keys {name}" <| match schemaKeys schema path with
      | .ok keys => keys.all known.contains && known.all keys.contains
      | .error _ => false
  let status ← readJson (contractDir / "schemas" / "status.schema.json")
  let batch ← readJson (contractDir / "schemas" / "batch-status.schema.json")
  let healthz ← readJson (contractDir / "schemas" / "healthz.schema.json")
  let finding ← readJson (contractDir / "schemas" / "finding.schema.json")
  same "status" status [] Daemon.codec.known
  same "store" status ["properties", "store"] Store.codec.known
  same "ai" status ["properties", "ai"] Ai.codec.known
  same "budget" status ["properties", "ai", "properties", "budget"] Budget.codec.known
  same "signal" status ["$defs", "signal"] Signal.codec.known
  same "fixture_recall" status ["$defs", "fixture_recall"] FixtureRecall.codec.known
  same "batch status" batch [] Batch.codec.known
  same "batch fixture_recall" batch ["$defs", "fixture_recall"] FixtureRecall.codec.known
  same "last_run" batch ["properties", "last_run"] LastRun.codec.known
  same "waiting" batch ["properties", "waiting", "items"] Waiting.codec.known
  same "rule_counts" batch ["properties", "rule_counts", "items"] RuleCount.codec.known
  same "healthz" healthz [] Healthz.codec.known
  let attention ← readJson (contractDir / "schemas" / "attention.schema.json")
  let request ← readJson (contractDir / "schemas" / "attention-request.schema.json")
  same "attention page" attention [] Attention.Page.codec.known
  same "attention item" attention ["$defs", "item"] Attention.Item.codec.known
  same "attention action" attention ["$defs", "action"] Attention.Action.codec.known
  same "attention entity" attention ["$defs", "item", "properties", "entities", "items"] Attention.Entity.codec.known
  same "attention request" request [] Attention.Request.codec.known
  let within (name : String) (path : List String) (known : List String) : IO Unit :=
    t.check s!"schema keys {name}" <| match schemaKeys finding path with
      | .ok keys => keys.all known.contains
      | .error _ => false
  within "finding" [] Finding.codec.known
  within "metadata" ["properties", "metadata"] Metadata.codec.known
  within "finding_info" ["properties", "finding_info"] FindingInfo.codec.known
  within "analytic" ["properties", "finding_info", "properties", "analytic"] Analytic.codec.known
  within "remediation" ["properties", "remediation"] Remediation.codec.known

  -- Every committed schema (enums, constants, bounds, nullability, descriptions) matches Lean types.
  let schemaErrs ← Safehouse.Schema.verifyAll (contractDir / "schemas")
  for e in schemaErrs do
    IO.println s!"  schema mismatch: {e}"
  t.check "all 11 contract schemas match Lean types" schemaErrs.isEmpty
  t.check "generated schemas have no additionalProperties: false"
    ((Safehouse.Schema.generated.flatMap fun (_, j) => Safehouse.Schema.closedPaths "" j).isEmpty)

  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let setObjKey (j : Json) (key : String) (val : Option Json) : Json :=
    match j with
    | .obj kv =>
      let filtered := kv.toList.filter fun (k, _) => k != key
      Json.mkObj (match val with | some v => filtered ++ [(key, v)] | none => filtered)
    | other => other
  -- Negative checks: verifySchema and checkManifest catch drift in enums, required fields,
  -- nullability, bounds, and additionalProperties.
  let driftedEnum := match healthz.getObjVal? "properties" with
    | .ok props =>
      setObjKey healthz "properties" (some (setObjKey props "status" (some (Json.mkObj [("enum", toJson #["ok", "failing"])]))))
    | .error _ => .null
  let driftedEnumErrs := Safehouse.Schema.verifySchema "healthz" Safehouse.Schema.healthzSchema driftedEnum
  t.check "schema verifier catches drifted enum"
    (!driftedEnumErrs.isEmpty && driftedEnumErrs.all (fun e => hasSub e "healthz.properties.status.enum"))
  let closedHealthz := setObjKey healthz "additionalProperties" (some (toJson false))
  let closedHealthzErrs := Safehouse.Schema.verifySchema "healthz" Safehouse.Schema.healthzSchema closedHealthz
  t.check "schema verifier catches unexpected additionalProperties: false"
    (!closedHealthzErrs.isEmpty && closedHealthzErrs.all (fun e => hasSub e "healthz.additionalProperties"))
  let nullableReason := match healthz.getObjVal? "properties" with
    | .ok props =>
      match props.getObjVal? "reason" with
      | .ok r => setObjKey healthz "properties" (some (setObjKey props "reason" (some (setObjKey r "type" (some (toJson #["string", "null"]))))))
      | .error _ => .null
    | .error _ => .null
  let nullableReasonErrs := Safehouse.Schema.verifySchema "healthz" Safehouse.Schema.healthzSchema nullableReason
  t.check "schema verifier catches nullability drift"
    (!nullableReasonErrs.isEmpty && nullableReasonErrs.all (fun e => hasSub e "healthz.properties.reason.type"))
  let manifest ← readJson (contractDir / "schemas" / "manifest.schema.json")
  -- Remove only properties.unix_socket from the committed manifest schema.
  let noUnixSock :=
    match manifest.getObjVal? "properties" with
    | .ok props => setObjKey manifest "properties" (some (setObjKey props "unix_socket" none))
    | .error _ => manifest
  let noUnixErrs := Safehouse.Schema.checkManifest noUnixSock
  t.check "checkManifest catches missing properties.unix_socket specifically"
    (!noUnixErrs.isEmpty && noUnixErrs.all (fun e => hasSub e "properties.unix_socket"))
  -- Drift only properties.unix_socket.maxLength from 107 to 108.
  let badMaxLen :=
    match manifest.getObjVal? "properties" with
    | .ok props =>
      match props.getObjVal? "unix_socket" with
      | .ok us =>
        let us' := setObjKey us "maxLength" (some (toJson (108 : Nat)))
        setObjKey manifest "properties" (some (setObjKey props "unix_socket" (some us')))
      | .error _ => manifest
    | .error _ => manifest
  t.check "checkManifest catches drifted unix_socket.maxLength specifically"
    (Safehouse.Schema.checkManifest badMaxLen ==
      ["manifest.schema.json.properties.unix_socket.maxLength: mismatch with unixSocketMaxBytes"])
  -- Remove only dependentRequired from the committed manifest schema.
  let noDepReq := setObjKey manifest "dependentRequired" none
  t.check "checkManifest catches missing dependentRequired specifically"
    (Safehouse.Schema.checkManifest noDepReq ==
      ["manifest.schema.json.dependentRequired: missing"])
  -- Drop the batch unix_socket clause from allOf while keeping everything else intact.
  let badAllOf :=
    match manifest.getObjVal? "allOf" with
    | .ok (.arr clauses) =>
      let trimmed := if clauses.size ≥ 1 then clauses.extract 0 (clauses.size - 1) else clauses
      setObjKey manifest "allOf" (some (.arr trimmed))
    | _ => manifest
  let allOfErrs := Safehouse.Schema.checkManifest badAllOf
  t.check "checkManifest catches drifted allOf clause specifically"
    (!allOfErrs.isEmpty && allOfErrs.all (fun e => hasSub e "manifest.schema.json.allOf"))

/-- A fixed-seed xorshift, as the Rust tests have it: the same secrets on every run. -/
def nextRandom (x : UInt64) : UInt64 :=
  let a := x ^^^ (x <<< 13)
  let b := a ^^^ (a >>> 7)
  b ^^^ (b <<< 17)

def alnum : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"

def strField (j : Json) (key : String) : String :=
  (j.getObjVal? key >>= (·.getStr?)).toOption.getD ""

/-- `[REDACTED:<id>]` as `[R]`, as the shared cases write it. -/
def mask (marker : Regex.Code) (text : String) : String := Id.run do
  let some found := Regex.findAll marker text | return "limit"
  let mut out := ""
  let mut cursor := 0
  for offsets in found do
    out := out ++ Regex.slice text cursor offsets[0]! ++ "[R]"
    cursor := offsets[1]!
  return out ++ Regex.slice text cursor text.utf8ByteSize

def pairsOf (j : Json) : List (String × String) :=
  match j with
  | .arr xs => xs.toList.filterMap fun p => match p with
    | .arr ys => match (ys[0]? : Option Json), (ys[1]? : Option Json) with
      | some (Json.str a), some (Json.str b) => some (a, b)
      | _, _ => none
    | _ => none
  | _ => []

def redaction (t : Tally) : IO Unit := do
  let some r := Redactor.load.toOption | do t.check "the rules compile" false; return
  IO.println s!"redact: {r.ruleCount} rules"
  let cases ← readJson (contractDir / "rules" / "cases.json")
  t.check "rule_count" ((cases.getObjValAs? Nat "rule_count").toOption == some r.ruleCount)
  t.check "ids" (ids.size == 10 && ids[0]? == some "argv-secret-flag")

  -- The fills, in sorted name order.
  let mut rng : UInt64 := 0x5eed1234abcd0001
  let mut fills : List (String × String) := []
  let fillObj := (cases.getObjVal? "fill").toOption.getD .null
  let fillList := match fillObj with
    | .obj kv => kv.toList
    | _ => []
  for (name, f) in fillList do
    let alphabetName := strField f "alphabet"
    let alphabet := (if alphabetName == "alnum" then alnum else alphabetName).toList.toArray
    let length := (f.getObjValAs? Nat "length").toOption.getD 0
    let mut value := strField f "prefix"
    for _ in [:length] do
      rng := nextRandom rng
      value := value.push alphabet[(rng % alphabet.size.toUInt64).toNat]!
    fills := fills ++ [("{" ++ name ++ "}", value)]
  let fill (template : String) : String := fills.foldl (fun s (k, v) => s.replace k v) template
  let some marker := (Regex.compile "\\[REDACTED:[^\\]]*\\]").toOption | do t.check "the marker compiles" false; return

  let list (key : String) : List Json := match cases.getObjVal? key with
    | .ok (.arr xs) => xs.toList
    | _ => []
  let mut count := fills.length
  for (template, want) in pairsOf (.arr (list "redacted").toArray) do
    t.check s!"redacted {template}" (mask marker (r.text (fill template)) == fill want)
    count := count + 1
  for (input, want) in pairsOf (.arr (list "exact").toArray) do
    t.check s!"exact {count}" (r.text input == want)
    count := count + 1
  for item in list "unchanged" do
    let input := fill (item.getStr?.toOption.getD "")
    t.check s!"unchanged {input}" (r.text input == input)
    count := count + 1
  IO.println s!"redact: {count} shared cases"
  t.check "the shared case count" (count == 221)

  -- What the lower-case shortcut and the translation rest on.
  let ascii (s : String) : Bool := s.toList.all fun c => decide (c.toNat < 128)
  let rules := sniffFile.rules ++ gitleaksFile.rules
  let allowlists := rules.flatMap (·.allowlists) ++ (gitleaksFile.allowlist.toList ++ sniffFile.allowlist.toList).toArray
  t.check "every keyword is ASCII" (rules.all fun d => d.keywords.all ascii)
  t.check "every stopword is ASCII" (allowlists.all fun a => a.stopwords.all ascii)
  let patterns := rules.filterMap (·.regex) ++ allowlists.flatMap (·.regexes)
  t.check "no rule writes {, which RE2 and PCRE2 read differently" (patterns.all fun p => (p.splitOn "{,").length == 1)
  t.check "no rule uses \\K, \\R or \\X" (patterns.all fun p => [ "\\K", "\\R", "\\X" ].all fun e => (p.splitOn e).length == 1)
  IO.println s!"redact: {patterns.size} patterns"

  -- The limit fails closed, invalid UTF-8 / out-of-bounds start fails closed, and multi-line curl stays linear.
  t.check "a pattern out of steps takes the whole text" (r.textWith 1 (fill "--password {password} tail") == limitMarker)
  let crCurl := "curl " ++ String.join (List.replicate 50 "a\r") ++ " -u x"
  t.check "multi-line curl with CR does not hit regex-limit" (r.text crCurl == crCurl)
  let crlfCurl := "curl -s \\\r\n  -H 'Authorization: Bearer " ++ fill "{token}" ++ "'\r\n  https://example.com"
  t.check "multi-line curl with CRLF redacts cleanly" (r.text crlfCurl != limitMarker && mask marker (r.text crlfCurl) == "curl -s \\\r\n  -H 'Authorization: [R]'\r\n  https://example.com")
  match Regex.compile "(a|b)+c" with
  | .ok code =>
    t.check "find stops at the limit" (match Regex.find code "ababababc" 0 1 with | .limit => true | _ => false)
    t.check "find fails closed on zero limit" (match Regex.find code "abc" 0 0 with | .limit => true | _ => false)
    t.check "find fails closed on start > len" (match Regex.find code "abc" 99 1000 with | .limit => true | _ => false)
    t.check "find fails closed on mid-codepoint UTF-8 start" (match Regex.find code "éabc" 1 1000 with | .limit => true | _ => false)
    t.check "an allowlist's regex at the limit allows nothing" (!Regex.isMatch code "ababababc" 1)
    t.check "findAll stops at the limit" (Regex.findAll code "ababababc" 1).isNone
  | .error _ => t.check "the limit's pattern compiles" false
  match Regex.compile "(a|aa)+$" with
  | .ok slow =>
    let evil := "".pushn 'a' 40 ++ "b"
    t.check "find caps excessive caller limit" (match Regex.find slow evil 0 0xffffffff with | .limit => true | _ => false)
  | .error _ => t.check "slow pattern compiles" false
  -- Input byte limit fails closed; exact limit still scans.
  let limFlag := " --" ++ "password" ++ "="
  let limSuffix := limFlag ++ "demo"
  let atLim := "".pushn 'a' (Redact.maxInputBytes - limSuffix.utf8ByteSize) ++ limSuffix
  t.check "redact at maxInputBytes still redacts" (r.text atLim |>.endsWith (limFlag ++ "[REDACTED:argv-secret-flag]"))
  t.check "redact over maxInputBytes fails closed" (r.text ("".pushn 'a' (Redact.maxInputBytes + 1)) == Redact.inputLimitMarker)
  -- Line allowlist cache and line boundaries across many matches on one long line.
  let mut lineRng : UInt64 := 0x13374242abcd0001
  let alnumArr := alnum.toList.toArray
  let mut synTok := ""
  for _ in [:28] do
    lineRng := nextRandom lineRng
    synTok := synTok.push alnumArr[(lineRng % alnumArr.size.toUInt64).toNat]!
  let entry := " auth: \"" ++ synTok ++ "\""
  let line1 := "--mount=type=secret,id=s" ++ String.join (List.replicate 80 entry)
  let line2 := String.join (List.replicate 80 entry)
  let outLines := (r.text (line1 ++ "\n" ++ line2)).splitOn "\n"
  t.check "line allowlist keeps allowlisted line and redacts non-allowlisted line"
    (outLines.length == 2 && outLines[0]! == line1 && (outLines[1]!.splitOn synTok).length == 1 &&
     (outLines[1]!.splitOn "[REDACTED:generic-api-key]").length == 81)
  -- Long quoted/unquoted values and adversarial non-matching inputs must not trip PCRE2 limits.
  let longVal := "".pushn 'x' 2048
  let pwPrefix := "--" ++ "password" ++ "="
  let quotedIn := "cmd " ++ pwPrefix ++ "\"" ++ longVal ++ "\" --ok"
  let quotedWant := "cmd " ++ pwPrefix ++ "\"[REDACTED:argv-secret-flag]\" --ok"
  t.check "long quoted secret redacts without hitting regex-limit" (r.text quotedIn == quotedWant)
  let envPrefix := "export API_" ++ "TOKEN" ++ "="
  let unquotedIn := envPrefix ++ longVal ++ " && echo ok"
  let unquotedWant := envPrefix ++ "[REDACTED:env-secret-assignment] && echo ok"
  t.check "long unquoted secret redacts without hitting regex-limit" (r.text unquotedIn == unquotedWant)
  let manyAwsFlags := "aws" ++ String.join (List.replicate 40 " --flag") ++ " --output text"
  t.check "many aws flags with t do not hit regex-limit" (r.text manyAwsFlags == manyAwsFlags)
  let manyAwsStages := "aws" ++ String.join (List.replicate 30 " --flag") ++ " configure" ++
    String.join (List.replicate 30 " --flag") ++ " set" ++ String.join (List.replicate 30 " --flag") ++ " region us-east-1"
  t.check "many aws configure set flags do not hit regex-limit" (r.text manyAwsStages == manyAwsStages)
  let curlU := "curl " ++ "-u "
  let noColonCurl := curlU ++ "".pushn 'a' 4096 ++ " https://example.com"
  t.check "4096-char curl -u without colon does not hit regex-limit" (r.text noColonCurl == noColonCurl)
  let noColonAnsiCurl := curlU ++ String.join (List.replicate 1000 "$'a'") ++ " https://example.com"
  t.check "repeated ansi quotes in curl -u without colon do not hit regex-limit" (r.text noColonAnsiCurl == noColonAnsiCurl)
  let authHdr := "Authorization" ++ ": "
  let longAuth := "curl -H '" ++ authHdr ++ "Bearer " ++ longVal ++ "' https://example.com"
  t.check "long quoted Authorization redacts cleanly" (r.text longAuth == "curl -H '" ++ authHdr ++ "[REDACTED:auth-header]' https://example.com")
  let qParam := "?access_" ++ "token="
  let longQuery := "https://example.com/v1" ++ qParam ++ longVal ++ "&ok=1"
  t.check "long query secret redacts cleanly" (r.text longQuery == "https://example.com/v1" ++ qParam ++ "[REDACTED:url-query-secret]&ok=1")
  let myPrefix := "mysql" ++ " -u root " ++ "-p"
  let longMysql := myPrefix ++ "\"" ++ longVal ++ "\" shop"
  t.check "long quoted mysql password redacts cleanly" (r.text longMysql == myPrefix ++ "\"[REDACTED:mysql-password-arg]\" shop")
  -- Exact rule-ID regressions for key bypass fixes.
  let vaultTok := fill "hvs.{vault_letters}{vault_tail}"
  t.check "vault hvs token with 24-letter prefix fires vault-service-token"
    (r.text ("echo " ++ vaultTok) == "echo [REDACTED:vault-service-token]")
  let antKey := fill "sk-ant-api03-{ant_body}AA"
  t.check "anthropic key before ) fires anthropic-api-key"
    (r.text ("echo $(cmd " ++ antKey ++ ")") == "echo $(cmd [REDACTED:anthropic-api-key])")
  let spPrefix := "sshpass" ++ " " ++ "-p "
  let sshpassLine := spPrefix ++ fill "{password}" ++ " ssh -p 2222 host"
  t.check "sshpass lazy optional redacts first arg and leaves ssh port"
    (r.text sshpassLine == spPrefix ++ "[REDACTED:sshpass-arg] ssh -p 2222 host")
  let curlUser := "curl " ++ "-u "
  let curlUserLine := curlUser ++ "alice:x" ++ fill "{password}" ++ " https://example.com"
  t.check "anchored curl-auth-user allowlist redacts x-prefixed password"
    (r.text curlUserLine == curlUser ++ "[REDACTED:curl-auth-user] https://example.com")
  let curlProxy := "curl " ++ "-U "
  let uFlag := " " ++ "-u "
  let multiCurl := curlProxy ++ "proxy" ++ ":" ++ fill "{password}" ++ uFlag ++ "alice" ++ ":" ++ fill "{word1}" ++ " https://example.com"
  t.check "multi-flag curl-auth-user redacts both proxy and user credentials"
    (r.text multiCurl == curlProxy ++ "[REDACTED:curl-auth-user]" ++ uFlag ++ "[REDACTED:curl-auth-user] https://example.com")
  let pgPrefix := "psql postgres://app" ++ ":"
  t.check "url-userinfo-password redacts hash-containing password"
    (r.text (pgPrefix ++ "pa#" ++ fill "{password}" ++ "@db/shop") == pgPrefix ++ "[REDACTED:url-userinfo-password]@db/shop")
  t.check "auth-header redacts pipe-containing bearer token"
    (r.text (authHdr ++ "Bearer 7|" ++ fill "{password}") == authHdr ++ "[REDACTED:auth-header]")

  -- The engine's meaning against RE2's.
  let matches_ (p text : String) : Bool := match Regex.compile p with
    | .ok c => Regex.isMatch c text
    | .error _ => false
  t.check "\\s holds no vertical tab" (!matches_ "a\\sb" "a\x0bb" && matches_ "a\\sb" "a\tb")
  t.check "[\\s] holds no vertical tab" (!matches_ "a[\\s]b" "a\x0bb" && matches_ "a[\\s]b" "a b")
  t.check "\\S holds the vertical tab" (matches_ "a\\Sb" "a\x0bb" && !matches_ "a\\Sb" "a b")
  t.check "[\\S] holds the vertical tab" (matches_ "a[\\S]b" "a\x0bb" && !matches_ "a[\\S]b" "a b")
  t.check "[^\\s] holds it, a class's first ] is a literal" (matches_ "a[^\\s]b" "a\x0bb" && matches_ "[]\\s]" "]")
  t.check "a POSIX class" (matches_ "^[[:alnum:]\\s]+$" "a b" && !matches_ "^[[:alnum:]]+$" "a b")
  t.check "\\w and \\b are ASCII" (!matches_ "^\\w$" "é" && !matches_ "é\\b" "é")
  t.check "$ is the end only" (!matches_ "a$" "a\n" && matches_ "a\\z" "a")
  t.check ". stops at a line feed only" (!matches_ "a.b" "a\nb" && matches_ "a.b" "a\rb")
  t.check "(?i) folds k with U+212A" (matches_ "(?i)key" "Key")
  t.check "a { that repeats nothing is a literal" (matches_ "^\\${x}$" "${x}")
  t.check "a bad pattern is refused" (Regex.compile "(a").toOption.isNone
  match Regex.compile "x*" with
  | .ok code =>
    t.check "an empty match moves on one character" ((Regex.findAll code "é").map (·.size) == some 2)
  | .error _ => t.check "x* compiles" false
  t.check "lower" (lower "KEY İD" == "key id")
  t.check "contains" (containsBytes "abcabd".toUTF8 "abd".toUTF8 && !containsBytes "abc".toUTF8 "abd".toUTF8)
  t.check "shannon" ((shannon "aabb" - 0.5 * 2.0).abs < 1e-9 && shannon "" == 0)
  t.check "the line" (lineAround "ab\ncd\nef" 3 5 == "cd")

  -- Contract types wired with `Redacted` (`title`, `next_step`/`remediation.desc`, `reason`).
  -- Wire equivalence `toJson x = toJson (x.mapText Redacted.toString)` is proved by theorem.
  let secretTitle := fill "curl -H 'Authorization: Bearer {token}' https://example.org"
  let pwFlag := "--" ++ "password"
  let secretStep := fill ("Rotate " ++ pwFlag ++ " {password} now")
  let wantStep := "Rotate " ++ pwFlag ++ " [R] now"
  let rawItem : Item := {
    uid := "it-1", title := secretTitle, module_ := "example-module",
    nextStep := some secretStep
  }
  let redItem : Attention.RedactedItem := rawItem.redact r
  t.check "RedactedItem redacts title" (mask marker redItem.title.toString == "curl -H 'Authorization: [R]' https://example.org")
  t.check "RedactedItem redacts nextStep" (redItem.nextStep.map (fun s => mask marker s.toString) == some wantStep)
  t.check "RedactedItem decodes back as Item" <|
    match (fromJson? (toJson redItem) : Except String Item) with
    | .ok back => back.title == redItem.title.toString && back.nextStep == redItem.nextStep.map Redacted.toString
    | .error _ => false
  let rawPage : Attention.Page := { items := #[rawItem], nextCursor := none }
  let redPage : Attention.RedactedPage := rawPage.redact r
  let redPageWire := (toJson redPage).compress
  t.check "RedactedPage holds no raw secret" ((redPageWire.splitOn (fill "{token}")).length == 1 && (redPageWire.splitOn (fill "{password}")).length == 1)

  let rawFinding : Finding := {
    header := { metadata := { uid := "f-1", version := Ocsf.version, product := { name := "example-module", vendorName := "safehouse", version := "0.1.0" } } }
    info := { analytic := { typeId := 1, uid := "example.rule" }, title := some secretTitle }
    remediation := some { desc := some secretStep }
  }
  let redFinding : RedactedFinding := rawFinding.redact r
  t.check "RedactedFinding redacts title and remediation.desc"
    (redFinding.info.title.map (fun s => mask marker s.toString) == some "curl -H 'Authorization: [R]' https://example.org"
     && redFinding.nextStep.map (fun s => mask marker s.toString) == some wantStep)

  let rawHealthz : Healthz := { status := .down, reason := some secretStep }
  let redHealthz : RedactedHealthz := rawHealthz.redact r
  t.check "RedactedHealthz redacts reason" (redHealthz.reason.map (fun s => mask marker s.toString) == some wantStep)

  let rawBatch : Batch := {
    module := "example-module", version := "0.1.0", own := .degraded,
    stated := some (some secretStep), lastRun := none, waiting := #[],
    fixtureRecall := some #[{ rule := "ex.rule", fired := 2, fixtures := 2 }]
  }
  let redBatch : RedactedBatch := rawBatch.redact r
  t.check "RedactedBatch redacts reason" (redBatch.stated.join.map (fun s => mask marker s.toString) == some wantStep)
  t.check "RedactedBatch preserves fixtureRecall" (redBatch.fixtureRecall.map (·.size) == some 1)
  t.check "RedactedBatch decodes back as Batch" (fromJson? (toJson redBatch) : Except String Batch).toBool

  let rawDaemon : Daemon := {
    module := "example-module", version := "0.1.0", own := .degraded,
    stated := some (some secretStep), since := "2099-01-01T00:00:00Z", lastEventTime := none,
    counts := [], drops := none, queueDepth := none, store := { bytes := none, events := none },
    ai := { mode := .off, providerState := none, budget := none },
    fixtureRecall := some #[{ rule := "ex.rule", fired := 1, fixtures := 2 }]
  }
  let redDaemon : RedactedDaemon := rawDaemon.redact r
  t.check "RedactedDaemon redacts reason" (redDaemon.stated.join.map (fun s => mask marker s.toString) == some wantStep)
  t.check "RedactedDaemon preserves fixtureRecall" (redDaemon.fixtureRecall.map (·.size) == some 1)
  t.check "RedactedDaemon decodes back as Daemon" (fromJson? (toJson redDaemon) : Except String Daemon).toBool
  t.check "ModuleStatus.fixtureRecall" ((ModuleStatus.daemon rawDaemon).fixtureRecall.size == 1 && (ModuleStatus.batch rawBatch).fixtureRecall.size == 1)
  t.check "ModuleStatus.redactedReason" ((((ModuleStatus.daemon rawDaemon).redactedReason r).map (fun s => mask marker s.toString)) == some wantStep)

def scanAndPathFilter (t : Tally) : IO Unit := do
  -- 1. Regex.findMatches / Regex.Match structured accessors and step limit.
  match Regex.compile "([a-z]+)=([0-9]+)(?::([a-z]+))?" with
  | .ok code =>
    match Regex.findMatches code "x=12 y=34:ok" with
    | some ms =>
      t.check "Regex.findMatches count" (ms.size == 2)
      t.check "Regex.Match text and groups"
        (ms[0]!.text "x=12 y=34:ok" == "x=12" &&
         ms[0]!.groupText? "x=12 y=34:ok" 1 == some "x" &&
         ms[0]!.groupText? "x=12 y=34:ok" 2 == some "12" &&
         ms[0]!.groupText? "x=12 y=34:ok" 3 == none &&
         ms[1]!.groupText? "x=12 y=34:ok" 3 == some "ok")
    | none => t.check "Regex.findMatches returns matches" false
  | .error _ => t.check "Regex.findMatches pattern compiles" false
  match Regex.compile "(a|b)+c" with
  | .ok code =>
    t.check "Regex.findMatches stops at limit" (Regex.findMatches code "ababababc" 1).isNone
  | .error _ => t.check "Regex.findMatches limit pattern compiles" false

  -- 2. Public Regex.Ac Aho-Corasick API: folding, deduplication, uppercase bytes, refusals.
  t.check "Regex.Ac.empty" (Regex.Ac.empty.isEmpty && Regex.Ac.empty.stateCount == 0)
  match Regex.Ac.compile #[("Key", 10), ("token", 20), ("key_id", 30)] with
  | some dfa =>
    t.check "Regex.Ac.any matches folded U+212A and U+0130"
      (dfa.any "prefix Key_İd suffix" && !dfa.any "plain text")
    let scanned := (dfa.scan "KEY_İD and TOKEN and key").map (·.qsort (· < ·))
    t.check "Regex.Ac.scan deduplicates matched tags" (scanned == some #[10, 20, 30])
    t.check "Regex.Ac.scan empty on miss" (dfa.scan "nothing here" == some #[])
  | none => t.check "Regex.Ac.compile succeeds" false
  match Regex.Ac.compileBytes #[("API".toUTF8, 7)] with
  | some dfa =>
    t.check "Regex.Ac.compileBytes folds uppercase ASCII bytes" (dfa.scan "my api" == some #[7])
  | none => t.check "Regex.Ac.compileBytes succeeds" false
  match Regex.Ac.compileWords #["alpha", "beta"] with
  | some dfa => t.check "Regex.Ac.compileWords" (dfa.any "BETA" && !dfa.any "gamma")
  | none => t.check "Regex.Ac.compileWords succeeds" false
  t.check "Regex.Ac refuses empty keyword" (Regex.Ac.compile #[("", 1)]).isNone
  t.check "Regex.Ac refuses non-ASCII keyword" (Regex.Ac.compile #[("café", 1)]).isNone

  -- 3. Public Regex.PathFilter API: include, exclude, combined, invalid, step-limit fail-safe.
  t.check "PathFilter.empty allows all" (Regex.PathFilter.empty.allows "any/path.txt")
  match Regex.PathFilter.compile #["(?i)\\.(?:env|yaml)$"] #["(?:^|/)node_modules/"] with
  | .ok pf =>
    t.check "PathFilter counts" (pf.includeCount == 1 && pf.excludeCount == 1)
    t.check "PathFilter allows included non-excluded" (pf.allows "cfg/app.yaml" && pf.allows ".env")
    t.check "PathFilter refuses non-included" (!pf.allows "src/main.rs")
    t.check "PathFilter exclude overrides include" (!pf.allows "node_modules/pkg/app.yaml")
  | .error _ => t.check "PathFilter.compile succeeds" false
  t.check "PathFilter refuses bad regex" (Regex.PathFilter.ofExclude #["("]).toOption.isNone
  match Regex.PathFilter.ofInclude #["(a|b)+c"], Regex.PathFilter.ofExclude #["(a|b)+c"] with
  | .ok incF, .ok excF =>
    t.check "PathFilter include fails closed on regex limit" (!incF.allows "ababababc" 1)
    t.check "PathFilter exclude fails safe on regex limit" (excF.allows "ababababc" 1)
    t.check "PathFilter.allows? reports none on include limit"
      (incF.allows? "ababababc" 1 == none && incF.allows? "ababababc" 5 == none)
    t.check "PathFilter.allows? reports none on exclude limit"
      (excF.allows? "ababababc" 1 == none && excF.allows? "ababababc" 5 == none)
  | _, _ => t.check "PathFilter limit patterns compile" false
  t.check "PathFilter.empty.allows? is some true" (Regex.PathFilter.empty.allows? "any/path.txt" == some true)
  match Regex.PathFilter.ofInclude #["(a|b)+c", "^a"], Regex.PathFilter.ofExclude #["(a|b)+c", "^a"] with
  | .ok incOr, .ok excOr =>
    t.check "PathFilter.allows? resolves true when a later include matches"
      (incOr.allows? "ababababc" 5 == some true)
    t.check "PathFilter.allows? resolves false when a later exclude matches"
      (excOr.allows? "ababababc" 5 == some false)
  | _, _ => t.check "PathFilter multi-pattern compiles" false
  match Regex.PathFilter.compile #["\\.env$"] #["(a|b)+c"] with
  | .ok missInc =>
    t.check "PathFilter.allows? short-circuits some false when include cleanly misses"
      (missInc.allows? "ababababc" 1 == some false)
  | .error _ => t.check "PathFilter short-circuit compiles" false

  -- 4. Path regex audit across embedded rule files.
  let rules := sniffFile.rules ++ gitleaksFile.rules
  let allowlists := rules.flatMap (·.allowlists) ++ (gitleaksFile.allowlist.toList ++ sniffFile.allowlist.toList).toArray
  let pathPatterns := rules.filterMap (·.path) ++ allowlists.flatMap (·.paths)
  t.check "embedded rule files carry path patterns" (pathPatterns.size ≥ 30)
  t.check "no path pattern uses {, \\K, \\R or \\X"
    (pathPatterns.all fun p => ["{,", "\\K", "\\R", "\\X"].all fun e => (p.splitOn e).length == 1)

  -- 5. Redactor.loadAll, match-returning scan, line numbers, path rules and path allowlists.
  let some rText := Redactor.load.toOption | do t.check "Redactor.load for scan" false; return
  let some rAll := Redactor.loadAll.toOption | do t.check "Redactor.loadAll compiles" false; return
  t.check "Redactor.loadAll adds all 5 path rules" (rAll.ruleCount == rText.ruleCount + 5)

  let rng0 : UInt64 := 0x9182736455667788
  let alnumArr := alnum.toList.toArray
  let gen (n : Nat) (state : UInt64) : String × UInt64 := Id.run do
    let mut s := ""
    let mut cur := state
    for _ in [:n] do
      cur := nextRandom cur
      s := s.push alnumArr[(cur % alnumArr.size.toUInt64).toNat]!
    return (s, cur)
  let (ghBody, rng1) := gen 36 rng0
  let ghpTok := "ghp" ++ "_" ++ ghBody
  let (pwBody, rng2) := gen 18 rng1
  let (genBody, _) := gen 28 rng2

  -- Unmerged multi-rule matches + leading-newline line attribution + redactMatches parity.
  let envKey := "GITHUB_" ++ "TOKEN"
  let multiText := "echo hello\nexport " ++ envKey ++ "=" ++ ghpTok ++ "\n# done\n"
  match rAll.scan multiText (some "src/deploy.sh") with
  | .ok hits =>
    let idsFound := hits.map (·.ruleId)
    t.check "scan returns unmerged sniff + provider matches"
      (idsFound.contains "env-secret-assignment" && idsFound.contains "github-pat")
    t.check "scan attributes leading-newline matches to line 2"
      (hits.all fun m => m.startLine == 2 && m.endLine == 2 && m.secretText multiText == ghpTok)
    t.check "redactMatches matches Redactor.text"
      (redactMatches multiText hits == rAll.text multiText && rAll.text multiText == rText.text multiText)
  | .error _ => t.check "scan succeeds on multi-rule text" false

  -- Rule-level path regexes: nuget-config-password, hashicorp-tf-password, pkcs12-file.
  let nugetXml := "<add key=\"ClearText" ++ "Password\" value=\"" ++ pwBody ++ "\" />"
  t.check "nuget-config-password fires on NuGet.Config"
    (match rAll.scan nugetXml (some "app/NuGet.Config") with
     | .ok hits => hits.any (·.ruleId == "nuget-config-password")
     | .error _ => false)
  t.check "nuget-config-password skipped on non-matching path and path=none"
    (match rAll.scan nugetXml (some "app/other.xml"), rAll.scan nugetXml none with
     | .ok h1, .ok h2 => !h1.any (·.ruleId == "nuget-config-password") && !h2.any (·.ruleId == "nuget-config-password")
     | _, _ => false)
  let tfLine := "administrator_login_" ++ "password = \"" ++ pwBody.toLower ++ "\""
  t.check "hashicorp-tf-password fires on .tf and skips .txt"
    (match rAll.scan tfLine (some "infra/main.tf"), rAll.scan tfLine (some "infra/main.txt") with
     | .ok h1, .ok h2 => h1.any (·.ruleId == "hashicorp-tf-password") && !h2.any (·.ruleId == "hashicorp-tf-password")
     | _, _ => false)
  t.check "pkcs12-file fires path-only on .p12 and skips .pem, none, and node_modules"
    (match rAll.scan "" (some "certs/app.p12"), rAll.scan "" (some "certs/app.pem"),
           rAll.scan "" none, rAll.scan "" (some "node_modules/pkg/app.p12") with
     | .ok h1, .ok h2, .ok h3, .ok h4 =>
       h1.any (fun m => m.ruleId == "pkcs12-file" && m.isPathOnly && m.startLine == 0) &&
       h2.isEmpty && h3.isEmpty && h4.isEmpty
     | _, _, _, _ => false)

  -- Allowlist paths: OR rule allowlist (github-pat), AND rule allowlist (generic-api-key), global paths.
  let patLine := "token = \"" ++ ghpTok ++ "\""
  t.check "github-pat path allowlist skips @octokit/auth-token/README.md"
    (match rAll.scan patLine (some "src/app.ts"),
           rAll.scan patLine (some "pkg/@octokit/auth-token/README.md") with
     | .ok h1, .ok h2 => h1.any (·.ruleId == "github-pat") && !h2.any (·.ruleId == "github-pat")
     | _, _ => false)
  let bbLine := "LICENSE_KEY = \"" ++ genBody ++ "\""
  t.check "generic-api-key AND path+line allowlist applies only when both match"
    (match rAll.scan bbLine (some "meta/recipe.bb"),
           rAll.scan bbLine (some "meta/recipe.txt"),
           rAll.scan ("API_KEY = \"" ++ genBody ++ "\"") (some "meta/recipe.bb") with
     | .ok h1, .ok h2, .ok h3 =>
       !h1.any (·.ruleId == "generic-api-key") &&
       h2.any (·.ruleId == "generic-api-key") &&
       h3.any (·.ruleId == "generic-api-key")
     | _, _, _ => false)
  t.check "Redactor.pathAllowed reflects gitleaks global path allowlist"
    (!rAll.pathAllowed "package-lock.json" &&
     !rAll.pathAllowed "vendor/node_modules/a.js" &&
     !rAll.pathAllowed ".git" &&
     rAll.pathAllowed "src/main.lean")
  t.check "scan with globalPathFilter skips allowlisted paths across all rule files"
    (match rAll.scan multiText (some "package-lock.json") (some rAll.globalPathFilter),
           rAll.scan multiText (some "package-lock.json") none with
     | .ok hFiltered, .ok hPerFile =>
       hFiltered.isEmpty &&
       !hPerFile.any (·.ruleId == "github-pat") &&
       hPerFile.any (·.ruleId == "env-secret-assignment")
     | _, _ => false)

  -- Fail-closed errors on scanWith: inputLimit (text and path) and regexLimit (content and rule.path).
  t.check "scanWith fails closed with inputLimit on text"
    (match rAll.scanWith Regex.matchLimit "abcdef" none none 5 with
     | .error .inputLimit => true
     | _ => false)
  t.check "scanWith fails closed with inputLimit on path"
    (match rAll.scanWith Regex.matchLimit "" (some "abcdef") none 5 with
     | .error .inputLimit => true
     | _ => false)
  t.check "scanWith fails closed with regexLimit on content"
    (match rAll.scanWith 1 ("--" ++ "password=" ++ pwBody) none none maxInputBytes with
     | .error .regexLimit => true
     | _ => false)
  t.check "scanWith fails closed with regexLimit on rule.path"
    (match rAll.scanWith 1 "" (some ("a/".pushn 'x' 64 ++ ".p12")) none maxInputBytes with
     | .error .regexLimit => true
     | _ => false)
  match Regex.PathFilter.ofInclude #["(a|b)+c"], Regex.PathFilter.ofExclude #["(a|b)+c"] with
  | .ok incF, .ok excF =>
    t.check "scanWith fails closed with regexLimit on PathFilter include"
      (match rAll.scanWith 1 multiText (some "ababababc") (some incF) maxInputBytes with
       | .error .regexLimit => true
       | _ => false)
    t.check "scanWith fails closed with regexLimit on PathFilter exclude"
      (match rAll.scanWith 1 multiText (some "ababababc") (some excF) maxInputBytes with
       | .error .regexLimit => true
       | _ => false)
  | _, _ => t.check "scanWith PathFilter limit patterns compile" false
  match Regex.PathFilter.ofInclude #["\\.env$"] with
  | .ok envOnly =>
    t.check "scanWith skips cleanly non-included path"
      (match rAll.scanWith Regex.matchLimit multiText (some "src/deploy.sh") (some envOnly) maxInputBytes with
       | .ok hits => hits.isEmpty
       | .error _ => false)
  | .error _ => t.check "scanWith include-only filter compiles" false

  -- loadFiles global allowlist: AND with paths + other criteria must not exempt by path alone.
  let testRule : RuleDef := {
    id := "test-key", regex := some "TESTKEY=([A-Z0-9_]+)", keywords := #["testkey"],
    entropyMilli := 0, secretGroup := 1, hasPath := false, allowlists := #[]
  }
  let andPathRegexFile : RuleFile := {
    allowlist := some {
      regexes := #["DUMMY_VALUE"], target := .secret, stopwords := #[],
      allMustMatch := true, hasPathOrCommit := true, paths := #["\\.env$"], hasCommit := false
    }
    rules := #[testRule]
  }
  match Redactor.loadFiles [andPathRegexFile] true with
  | .ok rAnd =>
    t.check "AND global allowlist with paths+regexes does not populate globalPathFilter"
      (rAnd.globalPathFilter.excludeCount == 0 && rAnd.pathAllowed "app/.env")
    t.check "AND global allowlist with paths+regexes still detects secret when regex misses"
      (match rAnd.scan "TESTKEY=REAL_SECRET" (some "app/.env") (some rAnd.globalPathFilter) with
       | .ok hits => hits.size == 1 && hits[0]!.ruleId == "test-key"
       | .error _ => false)
    t.check "AND global allowlist with paths+regexes exempts when both path and regex match"
      (match rAnd.scan "TESTKEY=DUMMY_VALUE" (some "app/.env") (some rAnd.globalPathFilter) with
       | .ok hits => hits.isEmpty
       | .error _ => false)
    t.check "AND global allowlist with paths+regexes still detects when path misses"
      (match rAnd.scan "TESTKEY=DUMMY_VALUE" (some "app/other.txt") (some rAnd.globalPathFilter) with
       | .ok hits => hits.size == 1 && hits[0]!.ruleId == "test-key"
       | .error _ => false)
  | .error _ => t.check "loadFiles AND global path+regex compiles" false
  let andPathStopwordFile : RuleFile := {
    allowlist := some {
      regexes := #[], target := .secret, stopwords := #["placeholder"],
      allMustMatch := true, hasPathOrCommit := true, paths := #["\\.env$"], hasCommit := false
    }
    rules := #[testRule]
  }
  match Redactor.loadFiles [andPathStopwordFile] true with
  | .ok rStop =>
    t.check "AND global allowlist with paths+stopwords does not populate globalPathFilter"
      (rStop.globalPathFilter.excludeCount == 0 && rStop.pathAllowed "app/.env")
  | .error _ => t.check "loadFiles AND global path+stopwords compiles" false
  let andPathCommitFile : RuleFile := {
    allowlist := some {
      regexes := #[], target := .secret, stopwords := #[],
      allMustMatch := true, hasPathOrCommit := true, paths := #["\\.env$"], hasCommit := true
    }
    rules := #[testRule]
  }
  match Redactor.loadFiles [andPathCommitFile] true with
  | .ok rCom =>
    t.check "AND global allowlist with paths+commits does not populate globalPathFilter"
      (rCom.globalPathFilter.excludeCount == 0 && rCom.pathAllowed "app/.env")
  | .error _ => t.check "loadFiles AND global path+commits compiles" false
  let andPathOnlyFile : RuleFile := {
    allowlist := some {
      regexes := #[], target := .secret, stopwords := #[],
      allMustMatch := true, hasPathOrCommit := true, paths := #["\\.env$"], hasCommit := false
    }
    rules := #[testRule]
  }
  match Redactor.loadFiles [andPathOnlyFile] true with
  | .ok rPathOnly =>
    t.check "AND global allowlist with paths alone populates globalPathFilter and skips"
      (rPathOnly.globalPathFilter.excludeCount == 1 &&
       !rPathOnly.pathAllowed "app/.env" &&
       rPathOnly.pathAllowed "app/other.txt" &&
       match rPathOnly.scan "TESTKEY=REAL_SECRET" (some "app/.env") none with
       | .ok hits => hits.isEmpty
       | .error _ => false)
  | .error _ => t.check "loadFiles AND global path-only compiles" false
  IO.println s!"scan: {rAll.ruleCount} rules ({rAll.globalPathFilter.excludeCount} global path excludes)"

def processUids (t : Tally) : IO Unit := do
  let doc ← readJson (contractDir / "ids" / "process-uid.json")
  t.check "the namespace" (strField doc "namespace" == processUidNamespace)
  let cases := match doc.getObjVal? "cases" with
    | .ok (.arr xs) => xs.toList
    | _ => []
  t.check "five cases" (cases.length == 5)
  for c in cases do
    let pid := (c.getObjValAs? Nat "pid").toOption.getD 0
    let ticks := (c.getObjValAs? Nat "start_ticks").toOption.getD 0
    t.check s!"process_uid {pid} {ticks}"
      (Id.processUid (strField c "boot_id") pid.toUInt32 ticks.toUInt64 == strField c "uid")

def hexOf (b : ByteArray) : String :=
  let digit (n : Nat) := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

def hashes (t : Tally) : IO Unit := do
  t.check "sha1 abc" (hexOf (Hash.sha1 "abc".toUTF8) == "a9993e364706816aba3e25717850c26c9cd0d89d")
  t.check "sha256 abc" (hexOf (Hash.sha256 "abc".toUTF8) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  -- RFC 4231, test case 1.
  t.check "hmac sha256" (hexOf (Hash.hmacSha256 (ByteArray.mk (Array.replicate 20 0x0b)) "Hi There".toUTF8)
    == "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
  t.check "ctEq" (Hash.ctEq "ab".toUTF8 "ab".toUTF8 && !Hash.ctEq "ab".toUTF8 "ac".toUTF8 && !Hash.ctEq "ab".toUTF8 "abc".toUTF8 && !Hash.ctEq ByteArray.empty ByteArray.empty)

/-- 43 base64url characters, the shape a new token has. -/
def tokenText : String := "q7Zk2v9XbN4cW1eR8tYuI0oPaSdFgHjKlZxCvBnM-_3"
/-- 64 hex digits, the shape `openssl rand -hex 32` writes. -/
def hexToken : String := "6f1c0b9e2d7a4c3b8e5f0a1d2c3b4a5968778695a4b3c2d1e0f9e8d7c6b5a493" -- gitleaks:allow trufflehog:ignore
def otherText : String := "Q7Zk2v9XbN4cW1eR8tYuI0oPaSdFgHjKlZxCvBnM-_3"

def writeFile (path : System.FilePath) (bytes : ByteArray) (mode : String) : IO Unit := do
  if ← path.pathExists then IO.FS.removeFile path
  IO.FS.writeBinFile path bytes
  let _ ← IO.Process.run { cmd := "chmod", args := #[mode, path.toString] }

def isFormat : Except LoadError WriteToken → Bool
  | .error .format => true
  | _ => false

/-- The 11 tests of `rust/tests/token.rs`, one function each. -/
def loadsAFileOnlyItsOwnerCanRead (t : Tally) (dir : System.FilePath) : IO Unit := do
  let path := dir / "write.token"
  for (text, mode) in [(tokenText ++ "\n", "600"), (tokenText, "400"), (hexToken ++ "\n", "600")] do
    writeFile path text.toUTF8 mode
    t.check "loads_a_file_only_its_owner_can_read" <| match ← WriteToken.load path with
      | .ok w => w.bearer == s!"Bearer {text.trimAsciiEnd}"
      | .error _ => false

def refusesGroupOrOtherAccess (t : Tally) (dir : System.FilePath) : IO Unit := do
  let path := dir / "write.token"
  for (mode, n) in [("640", 0o640), ("604", 0o604), ("620", 0o620), ("602", 0o602), ("660", 0o660),
      ("644", 0o644), ("666", 0o666), ("610", 0o610)] do
    writeFile path tokenText.toUTF8 mode
    t.check s!"refuses_group_or_other_access {mode}" <| match ← WriteToken.load path with
      | .error (.mode m) => m == n
      | _ => false

def refusesAFileAnotherUserOwns (t : Tally) (dir : System.FilePath) : IO Unit := do
  let caller ← PeerUid.ownUid
  let path ←
    if caller == 0 then
      let p := dir / "other.token"
      writeFile p tokenText.toUTF8 "600"
      let _ ← IO.Process.run { cmd := "chown", args := #["65534:65534", p.toString] }
      pure p
    else
      -- A file root owns that anyone may open.
      pure (System.FilePath.mk "/etc/passwd")
  t.check "refuses_a_file_another_user_owns" <| match ← WriteToken.load path with
    | .error (.notOwned owner gotCaller) => owner != gotCaller && gotCaller == caller
    | _ => false

def refusesASymlinkADirectoryAndAFifo (t : Tally) (dir : System.FilePath) : IO Unit := do
  let target := dir / "write.token"
  writeFile target tokenText.toUTF8 "600"
  let link := dir / "link.token"
  let _ ← IO.Process.run { cmd := "ln", args := #["-s", target.toString, link.toString] }
  t.check "refuses a symlink" <| match ← WriteToken.load link with
    | .error (.open _) => true
    | _ => false
  let sub := dir / "sub"
  IO.FS.createDir sub
  t.check "refuses a directory" <| match ← WriteToken.load sub with
    | .error .notRegular => true
    | _ => false
  let fifo := dir / "fifo.token"
  let _ ← IO.Process.run { cmd := "mkfifo", args := #["-m", "600", fifo.toString] }
  t.check "refuses a fifo" <| match ← WriteToken.load fifo with
    | .error .notRegular => true
    | _ => false
  t.check "refuses a missing file" <| match ← WriteToken.load (dir / "missing.token") with
    | .error (.open _) => true
    | _ => false
  t.check "refuses a path with embedded NUL" <| match ← WriteToken.load (System.FilePath.mk (target.toString ++ "\x00ignored")) with
    | .error (.open _) => true
    | _ => false
  let realSub := dir / "real"
  let nested := realSub / "sub"
  IO.FS.createDirAll nested
  let nestedTok := nested / "write.token"
  writeFile nestedTok tokenText.toUTF8 "600"
  t.check "loads nested token through real directories" (← WriteToken.load nestedTok).toBool
  let parentLink := dir / "parent-link"
  let ancLink := dir / "anc-link"
  let _ ← IO.Process.run { cmd := "ln", args := #["-s", nested.toString, parentLink.toString] }
  let _ ← IO.Process.run { cmd := "ln", args := #["-s", realSub.toString, ancLink.toString] }
  t.check "refuses immediate parent symlink" <| match ← WriteToken.load (parentLink / "write.token") with
    | .error (.open _) => true
    | _ => false
  t.check "refuses deeper ancestor symlink" <| match ← WriteToken.load (ancLink / "sub" / "write.token") with
    | .error (.open _) => true
    | _ => false

def refusesAFileThatHoldsNoToken (t : Tally) (dir : System.FilePath) : IO Unit := do
  let path := dir / "write.token"
  let short := (tokenText.take (minTokenLen - 1)).toString
  let long := String.ofList (List.replicate (maxTokenLen + 1) 'a')
  let texts := ["", "\n", short, long, tokenText ++ "\n\n", tokenText ++ " ", " " ++ tokenText,
    tokenText ++ "\r\n", tokenText ++ "=", tokenText ++ "+/"]
  for text in texts do
    writeFile path text.toUTF8 "600"
    t.check "refuses_a_file_that_holds_no_token" (isFormat (← WriteToken.load path))
  writeFile path (ByteArray.mk ((#[0xff, 0xfe] : Array UInt8) ++ (Array.replicate 50 97))) "600"
  t.check "refuses a file that is not UTF-8" (isFormat (← WriteToken.load path))
  writeFile path (ByteArray.mk (Array.replicate 2048 97)) "600"
  t.check "refuses a large file" <| match ← WriteToken.load path with
    | .error .tooLarge => true
    | _ => false

def theToken : Except String WriteToken :=
  (WriteToken.parse tokenText).mapError toString

def holds (text part : String) : Bool := (text.splitOn part).length > 1

def neverPrintsTheToken (t : Tally) (w : WriteToken) : IO Unit := do
  t.check "never_prints_the_token: Repr" (!holds (repr w).pretty tokenText)
  t.check "never_prints_the_token: an error" <| match WriteToken.parse (tokenText ++ "!") with
    | .error e => !holds (toString e) ((tokenText.take 10).toString)
    | .ok _ => false
  t.check "never_prints_the_token: a refusal" <|
    match w.checkBearer (some s!"Bearer {otherText}".toUTF8) with
    | .error e => !holds (repr e).pretty ((otherText.take 10).toString)
    | .ok _ => false

def bearerAcceptsTheTokenOnly (t : Tally) (w : WriteToken) : IO Unit := do
  let say (v : String) := w.checkBearer (some v.toUTF8)
  let isOk : Except Refused Unit → Bool := fun r => match r with | .ok _ => true | _ => false
  let isErr (e : Refused) : Except Refused Unit → Bool := fun r => match r with | .error x => x == e | _ => false
  for v in [s!"Bearer {tokenText}", s!"bearer {tokenText}", s!"BEARER  {tokenText} ", w.bearer] do
    t.check "bearer_accepts_the_token_only: right" (isOk (say v))
  t.check "bearer: none" (isErr .missing (w.checkBearer none))
  for v in [s!"Bearer {otherText}", s!"Bearer {tokenText.drop 1}", s!"Bearer {tokenText}x",
      s!"Bearer {tokenText} {tokenText}", s!"Bearer {String.ofList (List.replicate 10000 'a')}"] do
    t.check "bearer: wrong" (isErr .wrong (say v))
  for v in [s!"Basic {tokenText}", s!"Bearer{tokenText}", "Bearer ", "", tokenText] do
    t.check "bearer: malformed" (isErr .malformed (say v))
  t.check "bearer: not UTF-8" (isErr .wrong (w.checkBearer (some (ByteArray.mk #[66, 101, 97, 114, 101, 114, 32, 0xff, 0xfe]))))

def sessionEq (r : Except SessionRefused Session) (s : Session) : Bool :=
  match r with
  | .ok x => x == s
  | .error _ => false

def isRefused (e : SessionRefused) : Except SessionRefused Session → Bool
  | .error x => x == e
  | .ok _ => false

def now₀ : Nat := 1800000000

def sessionCookieRoundTrips (t : Tally) (w : WriteToken) : IO Unit := do
  let (session, value) ← w.newSession now₀ 3600
  t.check "session id length" (session.id.length == 32)
  t.check "session expiry" (session.expiresAt == 1800003600)
  t.check "the value holds no token" (!holds value tokenText)
  t.check "session_cookie_round_trips" (sessionEq (w.checkSession value.toUTF8 now₀) session)
  t.check "one second before its end" (sessionEq (w.checkSession value.toUTF8 1800003599) session)
  let header := s!"theme=dark; {sessionCookie}={value}; other=1"
  t.check "from a header" (sessionEq (w.checkCookie (some header.toUTF8) now₀) session)
  let (a, _) ← w.newSession now₀ 3600
  let (b, _) ← w.newSession now₀ 3600
  t.check "two ids differ" (a.id != b.id)
  t.check "the id is a version 7 UUID" ((session.id.toList[12]? == some '7') && (['8', '9', 'a', 'b'].contains (session.id.toList[16]?.getD ' ')))

def setCookieKeepsTheSession (t : Tally) (w : WriteToken) : IO Unit := do
  let (session, value) ← w.newSession now₀ 600
  t.check "set_cookie" <| match w.setCookie session now₀ with
    | .ok header => header == s!"{sessionCookie}={value}; Max-Age=600; Path=/; HttpOnly; SameSite=Strict"
    | .error _ => false
  t.check "set_cookie late" <| match w.setCookie session 1800000700 with
    | .ok header => holds header "; Max-Age=0;"
    | .error _ => false
  for badId in ["", "abc; Domain=evil.test", "abc\r\nSet-Cookie: x=1", "has.dot", "has space",
      String.ofList (List.replicate 65 'a')] do
    t.check s!"set_cookie refuses malformed id" <|
      match w.setCookie { id := badId, expiresAt := 1800000600 } now₀ with
      | .error .malformed => true
      | _ => false

def sessionCookieRefuses (t : Tally) (w : WriteToken) : IO Unit := do
  let (session, value) ← w.newSession now₀ 60
  let check (v : String) := w.checkSession v.toUTF8 now₀
  t.check "expired" (isRefused .expired (w.checkSession value.toUTF8 1800000060))
  let some rotated := (WriteToken.parse otherText).toOption | do t.check "other parses" false; return
  t.check "a new token ends every session" (isRefused .forged (rotated.checkSession value.toUTF8 now₀))
  let mac := (value.splitOn ".").getLast!
  t.check "a later expiry" (isRefused .forged (check s!"v1.{session.id}.{session.expiresAt + 3600}.{mac}"))
  let a32 := String.ofList (List.replicate 32 'a')
  t.check "another id" (isRefused .forged (check s!"v1.{a32}.{session.expiresAt}.{mac}"))
  let bytes := value.toUTF8.toList
  let flipped := bytes.dropLast ++ [if bytes.getLast! == 48 then 49 else 48]
  t.check "a flipped digit" (isRefused .forged (w.checkSession (ByteArray.mk flipped.toArray) now₀))
  let foreign := (rotated.setCookie { id := "attacker", expiresAt := 2 ^ 64 - 1 } now₀).toOption.getD ""
  let foreignValue := ((foreign.splitOn "=")[1]!.splitOn ";")[0]!
  t.check "a foreign signature" (isRefused .forged (check foreignValue))
  let upper := String.ofList (mac.toList.map Char.toUpper)
  let a65 := String.ofList (List.replicate 65 'a')
  let bad := ["", "v1", s!"v2.{session.id}.{session.expiresAt}.{mac}", s!"v1.{session.id}.{session.expiresAt}",
    s!"v1..{session.expiresAt}.{mac}", s!"v1.{session.id}..{mac}", s!"v1.{session.id}.+{session.expiresAt}.{mac}",
    s!"v1.{session.id}.99999999999999999999999.{mac}", s!"v1.a.b.{session.id}.{session.expiresAt}.{mac}",
    s!"v1.{session.id}.{session.expiresAt}.{upper}", s!"v1.{session.id}.{session.expiresAt}.{mac.drop 1}",
    s!"v1.{session.id} x.{session.expiresAt}.{mac}", s!"v1.{a65}.{session.expiresAt}.{mac}"]
  for b in bad do
    t.check "session_cookie_refuses malformed" (isRefused .malformed (check b))
  t.check "not UTF-8" (isRefused .malformed (w.checkSession (ByteArray.mk #[0xff, 46, 0xfe]) now₀))

def cookieHeaderNeedsOne (t : Tally) (w : WriteToken) : IO Unit := do
  let (_, value) ← w.newSession now₀ 60
  t.check "no header" (isRefused .missing (w.checkCookie none now₀))
  t.check "no session cookie" (isRefused .missing (w.checkCookie (some "theme=dark; x=1".toUTF8) now₀))
  t.check "a longer name" (isRefused .missing (w.checkCookie (some s!"x{sessionCookie}={value}".toUTF8) now₀))
  t.check "twice" (isRefused .malformed (w.checkCookie (some s!"{sessionCookie}={value}; {sessionCookie}={value}".toUTF8) now₀))

def sessionProofBindsOriginAndPort (t : Tally) (w : WriteToken) : IO Unit := do
  t.check "proof header name" (sessionProofHeader == "X-Safehouse-Proof")
  for ok in ["http://127.0.0.1:7800", "https://127.0.0.1:443", "http://[::1]:7800",
      "https://localhost:65535", "http://127.0.0.1:1"] do
    t.check s!"isValidOrigin accepts {ok}" (isValidOrigin ok)
  for bad in ["", "http://127.0.0.1", "http://127.0.0.1:0", "http://127.0.0.1:07800",
      "http://127.0.0.1:65536", "http://127.0.0.1:7800/", "http://127.0.0.1:7800/path",
      "http://127.0.0.1:7800?q=1", "http://127.0.0.1:7800#frag", "http://user@localhost:7800",
      "ws://127.0.0.1:7800", "http://LOCALHOST:7800", "http://[::1]:7800\n",
      "http://[:::]:7800", "http://[a::b::c]:7800", "http://a..b:7800",
      "http://" ++ "".pushn 'a' 250 ++ ":7800"] do
    t.check "isValidOrigin refuses bad origin" (!isValidOrigin bad)
  let fixed : Session := { id := "sess0123456789abcdef", expiresAt := 1800003600 }
  let origin := "http://127.0.0.1:7800"
  let want := "v1.89fbc0272c6c194a249703df295328eb" ++ "4ee6ea9ff696c2c1c076c67ff0a04e30"
  let proof := (w.sessionProof fixed origin).toOption.getD ""
  t.check "sessionProof matches golden vector" (proof == want)
  let cookieHdr := ((w.setCookie fixed now₀).toOption.getD "").splitOn ";" |>.head!
  t.check "checkCookieWithProof accepts matching origin" <|
    match w.checkCookieWithProof (some cookieHdr.toUTF8) (some proof.toUTF8) origin now₀ with
    | .ok s => s == fixed
    | .error _ => false
  t.check "checkCookieWithProof refuses cross-port origin"
    (isRefused .forged (w.checkCookieWithProof (some cookieHdr.toUTF8) (some proof.toUTF8) "http://127.0.0.1:7801" now₀))
  let isProofRefused (want : SessionRefused) : Except SessionRefused Unit → Bool
    | .error e => e == want
    | _ => false
  t.check "checkSessionProof refuses cross-scheme"
    (isProofRefused .forged (w.checkSessionProof fixed "https://127.0.0.1:7800" (some proof.toUTF8)))
  t.check "checkSessionProof refuses cross-host"
    (isProofRefused .forged (w.checkSessionProof fixed "http://localhost:7800" (some proof.toUTF8)))
  t.check "checkSessionProof refuses cross-session"
    (isProofRefused .forged (w.checkSessionProof { id := "other0123456789abcde", expiresAt := fixed.expiresAt } origin (some proof.toUTF8)))
  let some rotated := (WriteToken.parse otherText).toOption | do t.check "other parses" false; return
  t.check "checkSessionProof refuses rotated token"
    (isProofRefused .forged (rotated.checkSessionProof fixed origin (some proof.toUTF8)))
  t.check "checkCookieWithProof refuses missing proof"
    (isRefused .missing (w.checkCookieWithProof (some cookieHdr.toUTF8) none origin now₀))
  t.check "checkCookieWithProof refuses malformed proof"
    (isRefused .malformed (w.checkCookieWithProof (some cookieHdr.toUTF8) (some "v2.00".toUTF8) origin now₀))
  t.check "checkCookieWithProof refuses invalid origin"
    (isRefused .malformed (w.checkCookieWithProof (some cookieHdr.toUTF8) (some proof.toUTF8) "http://127.0.0.1" now₀))
  t.check "checkCookieWithProof refuses expired session"
    (isRefused .expired (w.checkCookieWithProof (some cookieHdr.toUTF8) (some proof.toUTF8) origin 1800003600))

def tokens (t : Tally) : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    loadsAFileOnlyItsOwnerCanRead t dir
    refusesGroupOrOtherAccess t dir
    refusesAFileAnotherUserOwns t dir
    refusesASymlinkADirectoryAndAFifo t dir
    refusesAFileThatHoldsNoToken t dir
  finally
    IO.FS.removeDirAll dir
  match theToken with
  | .ok w =>
    neverPrintsTheToken t w
    bearerAcceptsTheTokenOnly t w
    sessionCookieRoundTrips t w
    setCookieKeepsTheSession t w
    sessionCookieRefuses t w
    cookieHeaderNeedsOne t w
    sessionProofBindsOriginAndPort t w
  | .error _ => t.check "the token parses" false

/-- The two paged fixtures are one walk: every item once, and the first page's cursor is the
request that reads the second. -/
def pagedFixtures (t : Tally) : IO Unit := do
  let page (name : String) : IO Attention.Page := do
    match fromJson? (← readJson (contractDir / "fixtures" / name)) with
    | .ok p => return p
    | .error e => throw (IO.userError s!"{name}: {e}")
  let first ← page "attention-paged-first.json"
  let last ← page "attention-paged-last.json"
  let next : Except String Attention.Request :=
    fromJson? (← readJson (contractDir / "fixtures" / "request-attention-next.json"))
  t.check "the first page's cursor reads the next" <| match next with
    | .ok r => r.cursor.isSome && r.cursor == first.nextCursor
    | .error _ => false
  t.check "the last page has no cursor" last.nextCursor.isNone
  let uids := (first.items ++ last.items).toList.map (·.uid)
  t.check "the walk holds every item once" (uids.length == 3 && uids.eraseDups.length == 3)

/-- `cut` serves a read of 1,329 items, 4.3 MB in all, in encoded JSON pages under the 1 MiB
bound: `Page.bound` and `walk_flatten` are proved abstractly; this checks real JSON sizing and
round-trip plus oversized-item handling. -/
def walks (t : Tally) : IO Unit := do
  let items : List Item := (List.range 1329).map fun n =>
    { uid := s!"example-{n}", title := "".pushn 'x' 3200, module_ := "example-module" }
  let pages := Attention.walk Attention.itemBytes Attention.itemBudget 5000 items
  t.check "a large read takes at least five pages" (pages.length ≥ 5)
  let mut allUnderBound := true
  let mut allDecoded := true
  let mut roundTrippedUids : List String := []
  let mut cursors := 0
  for (page, i) in pages.zipIdx do
    let cursor := if i + 1 == pages.length then none else some ("x".pushn 'x' 199)
    if cursor.isSome then cursors := cursors + 1
    let doc : Attention.Page := { items := page.toArray, nextCursor := cursor, coreTag := some "v0.15.0" }
    let text := (toJson doc).compress
    if (Attention.boundProblem text).isSome then allUnderBound := false
    match Json.parse text >>= (fromJson? · : Json → Except String Attention.Page) with
    | .ok back => roundTrippedUids := roundTrippedUids ++ back.items.toList.map (·.uid)
    | .error _ => allDecoded := false
  t.check "every serialized page fits under the 1 MiB bound" allUnderBound
  t.check "every serialized page decodes back with all items in order" (allDecoded && roundTrippedUids == items.map (·.uid))
  t.check "a cursor on every page but the last" (cursors + 1 == pages.length)
  let few := Attention.cutItems 2 items
  t.check "a limit stops the page" (few.1.length == 2 && few.2.length == 1327)
  let clamped := Attention.cutItems 0 items
  t.check "limit 0 clamps to 1 and never stalls" (clamped.1.length == 1 && clamped.2.length == 1328)
  -- Oversized head item never emits premature next_cursor = null.
  let big : Item := { uid := "big", title := "".pushn 'x' (pageMaxBytes + 10), module_ := "example-module" }
  let small : Item := { uid := "small", title := "ok", module_ := "example-module" }
  let stalled := Attention.cutItems 10 [big, small]
  t.check "oversized item does not emit null cursor" (Attention.nextCursor (·.uid) stalled == some "big")
  t.check "nextCursor? errors on oversized item" (Attention.nextCursor? (·.uid) stalled).toOption.isNone
  let walkedOver := Attention.walk Attention.itemBytes Attention.itemBudget 10 [big, small]
  t.check "walk skips oversized item and keeps later ones" (walkedOver.flatten.map (·.uid) == ["small"])
  t.check "a page over the bound fails" (Attention.boundProblem ("".pushn 'x' (pageMaxBytes + 1))).isSome
  t.check "a page at the bound passes" (Attention.boundProblem ("".pushn 'x' pageMaxBytes)).isNone
  t.check "attention request accepts limit 10000"
    ((fromJson? (Json.mkObj [("limit", toJson (10000 : Nat))]) : Except String Attention.Request).toBool)
  t.check "attention request refuses limit 10001"
    (!(fromJson? (Json.mkObj [("limit", toJson (10001 : Nat))]) : Except String Attention.Request).toBool)
  -- Coverage checks scale linearly on large signal arrays.
  let bigSigs : Array Status.Signal := (List.range 200).toArray.map fun i =>
    { name := s!"sig_{i}", value := some 2.0, limit := 1.0, unit := .count }
  let bigReason := "; ".intercalate (bigSigs.toList.map (·.name))
  t.check "coverageProblem accepts 200 valid signals"
    (Status.coverageProblem false (some bigReason) bigSigs).isNone
  t.check "coverageProblem detects missing signal in 200"
    (Status.coverageProblem false (some ("; ".intercalate ((bigSigs.toList.drop 1).map (·.name)))) bigSigs).isSome
  t.check "coverageProblem detects duplicate in 200"
    (Status.coverageProblem false (some bigReason)
      (bigSigs.push { name := "sig_0", value := some 2.0, limit := 1.0, unit := .count })).isSome

/-- Threshold, `closed_at` precedence, and malformed-time checks; open/undated non-expiry is
proved by `expired_only_if_closed` and `undated_stays`. -/
def closedItems (t : Tally) : IO Unit := do
  let now : Int := (millis? "2099-02-01T00:00:00Z").getD 0
  let at' (days : Int) : Option String :=
    match days with
    | 1 => some "2099-01-31T00:00:00Z"
    | 30 => some "2099-01-02T00:00:00Z"
    | 31 => some "2099-01-01T00:00:00Z"
    | _ => some "2098-11-03T00:00:00Z"
  let item (status : Option ItemStatus) (closedAt lastSeen : Option String) : Item :=
    { uid := "a", title := "t", module_ := "x", status, closedAt, lastSeen }
  for (name, it, want) in [
    ("suppressed past", item (some .suppressed) (at' 31) none, true),
    ("resolved past", item (some .resolved) (at' 31) none, true),
    ("exactly the days", item (some .resolved) (at' 30) none, false),
    ("inside", item (some .suppressed) (at' 1) none, false),
    ("closed_at wins", item (some .resolved) (at' 1) (at' 90), false),
    ("last_seen next", item (some .resolved) none (at' 31), true),
    ("a bad time", item (some .resolved) (some "yesterday") (at' 90), false)] do
    t.check s!"expired {name}" (it.expired now == want)

/-- The contract README's decision verb table, row by row, against `Verb.ofName?` and
`Input.targets`: from each status, every status the input may give, and none where it is
refused. -/
def verbs (t : Tally) : IO Unit := do
  let verb (name : String) : Option Attention.Input := (Attention.Verb.ofName? name).map .verb
  let n : ItemStatus := .new
  let p : ItemStatus := .inProgress
  let s3 : ItemStatus := .suppressed
  let r : ItemStatus := .resolved
  let table : List (String × Option Attention.Input × List (List ItemStatus)) := [
    ("ack", verb "ack", [[p], [], [], []]),
    ("accept", verb "accept", [[s3], [s3], [], []]),
    ("suppress", verb "suppress", [[s3], [s3], [], []]),
    ("allow", verb "allow", [[s3], [s3], [], []]),
    ("fp", verb "fp", [[s3], [s3], [], []]),
    ("real", verb "real", [[n, r], [n, r], [n, r], [n, r]]),
    ("confirm", verb "confirm", [[n, r], [n, r], [n, r], [n, r]]),
    ("reopen", verb "reopen", [[], [], [n], [n]]),
    ("unallow", verb "unallow", [[], [], [n], [n]]),
    ("resolve", verb "resolve", [[r], [r], [], []]),
    ("gone fact", some .gone, [[r], [r], [], []]),
    ("fact seen again", some .seenAgain, [[], [], [], [n]])]
  for (name, input, want) in table do
    t.check s!"verb {name}" <| match input with
      | some i => ItemStatus.all.map i.targets == want
      | none => false
  for name in ["entry-add", "apply", "restore", "purge", "Accept", ""] do
    t.check s!"{name} is no decision" (Attention.Verb.ofName? name).isNone

def writeLog (path : System.FilePath) (text : String) : IO Unit := IO.FS.writeFile path text

def logs (t : Tally) : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    let log := dir / "events.jsonl"
    let want (name word : String) (got : Option String) : IO Unit :=
      t.check s!"log: {name}" <| match got with
        | some p => (p.splitOn word).length > 1
        | none => false
    t.check "log: no log yet" (← LogCap.check log 10).isNone
    writeLog log "123456789\n"
    t.check "log: at its cap" (← LogCap.check log 10).isNone
    writeLog log "1234567890\n"
    want "over its cap" "over its cap" (← LogCap.check log 10)
    want "a cap over the contract's" "not within" (← LogCap.check log (logCapBytes + 1))
    want "a cap of nothing" "not within" (← LogCap.check log 0)
    writeLog log ""
    writeLog (LogCap.rotated log logKeepFiles) "{}\n"
    t.check "log: the last rotated file kept" (← LogCap.check log 10).isNone
    writeLog (LogCap.rotated log 2) "1234567890\n"
    want "rotated file over its cap" "over its cap" (← LogCap.check log 10)
    IO.FS.removeFile (LogCap.rotated log 2)
    writeLog (LogCap.rotated log (logKeepFiles + 2)) "{}\n"
    want "a .6 file too many" "past the 4 rotated files" (← LogCap.check log 10)
    IO.FS.removeFile (LogCap.rotated log (logKeepFiles + 2))
    writeLog (LogCap.rotated log (logKeepFiles + 1)) "{}\n"
    want "a file too many" "past the 4 rotated files" (← LogCap.check log 10)
    IO.FS.removeFile (LogCap.rotated log (logKeepFiles + 1))
    -- Trailing empty string from splitOn "\n" is stripped, not treated as a real line.
    writeLog log "{\"uid\":\"a\"}\n"
    IO.FS.removeFile (LogCap.rotated log logKeepFiles)
    want "empty string not matched falsely" "1 of 1 kept lines" (← LogCap.checkCompaction log 1000 [""])
    let openLine := "{\"uid\":\"open\"}"
    let suppressed := "{\"uid\":\"suppressed\"}"
    let old := "{\"uid\":\"old\"}"
    let kept := [openLine, suppressed]
    writeLog log (suppressed ++ "\n")
    writeLog (LogCap.rotated log logKeepFiles) (openLine ++ "\n" ++ old ++ "\n")
    t.check "log: both carried" (← LogCap.checkCompaction log 1000 kept).isNone
    writeLog (LogCap.rotated log logKeepFiles) (old ++ "\n")
    want "one gone" "1 of 2 kept lines" (← LogCap.checkCompaction log 1000 kept)
    writeLog log ("{\"uid\": \"suppressed\"}\n" ++ openLine ++ "\n")
    want "a rewritten line is gone" "1 of 2 kept lines" (← LogCap.checkCompaction log 1000 kept)
    writeLog log ("{\"a\":" ++ openLine ++ "}\n" ++ suppressed ++ "\n")
    want "inside a longer line is gone" "1 of 2 kept lines" (← LogCap.checkCompaction log 1000 kept)
    writeLog log (openLine ++ "\n" ++ suppressed)
    want "cut in a line" "ends inside a line" (← LogCap.checkCompaction log 1000 kept)
    writeLog log (String.join (List.replicate 100 (openLine ++ "\n")) ++ suppressed ++ "\n")
    want "over the cap after a compaction" "over its cap" (← LogCap.checkCompaction log 1000 kept)
    t.check "log: no kept set" (← LogCap.checkCompaction (dir / "audit.jsonl") 1000 []).isNone
    writeLog log (old ++ "\n")
    t.check "log: a message holds no line or path" <|
      match ← LogCap.checkCompaction log 1000 ["{\"uid\":\"captured\"}"] with
      | some p => !["events.jsonl", "old", "captured"].any fun leak => (p.splitOn leak).length > 1
      | none => false
  finally
    IO.FS.removeDirAll dir

def peerUids (t : Tally) : IO Unit := do
  let sample4 : String :=
    "  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode\n" ++
    "   0: 0100007F:1E78 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 1\n" ++
    "   1: 0100007F:1E78 0100007F:A000 01 00000000:00000000 00:00000000 00000000  1000        0 2\n" ++
    "   2: 0200007F:1E7A 00000000:0000 0A 00000000:00000000 00:00000000 00000000  2000        0 3\n" ++
    "   3: 00000000:1E7D 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 4\n" ++
    "   4: 0100007F:A002 0100007F:1E78 01 00000000:00000000 00:00000000 00000000  1000        0 5\n"
  let sample6 : String :=
    "  sl  local_address                         remote_address                        st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode\n" ++
    "   0: 00000000000000000000000001000000:1E78 00000000000000000000000001000000:A003 03 00000000:00000000 00:00000000 00000000   995        0 6\n" ++
    "   1: 0000000000000000FFFF00000100007F:1F40 0000000000000000FFFF00000100007F:A004 01 00000000:00000000 00:00000000 00000000  1000        0 7\n" ++
    "   2: 00000000000000000000000000000000:1F41 00000000000000000000000000000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 8\n"
  let tables := [sample4, sample6]
  t.check "peeruid parse v4" (PeerUid.parseAddr? "0100007F:1E78" == some (PeerUid.Addr.loopback4 7800))
  t.check "peeruid parse v6" (PeerUid.parseAddr? "00000000000000000000000001000000:1E78" == some (PeerUid.Addr.loopback6 7800))
  t.check "peeruid parse mapped v4" (PeerUid.parseAddr? "0000000000000000FFFF00000100007F:1F40" == some (PeerUid.Addr.loopback4 8000))
  t.check "peeruid rejects bad addr" (PeerUid.parseAddr? "0100007G:1E78" == none && PeerUid.parseAddr? "0100007F" == none)
  t.check "peeruid farUid v4" (PeerUid.farUidIn tables (PeerUid.Addr.loopback4 0xA000) (PeerUid.Addr.loopback4 7800) == some 1000)
  t.check "peeruid farUid ignores own half" (PeerUid.farUidIn tables (PeerUid.Addr.loopback4 0xA002) (PeerUid.Addr.loopback4 7800) == none)
  t.check "peeruid farUid v6 syn_recv" (PeerUid.farUidIn tables (PeerUid.Addr.loopback6 0xA003) (PeerUid.Addr.loopback6 7800) == some 995)
  t.check "peeruid farUid mapped v4" (PeerUid.farUidIn tables (PeerUid.Addr.loopback4 0xA004) (PeerUid.Addr.loopback4 8000) == some 1000)
  t.check "peeruid exact loopback ip" (PeerUid.listenerUidsIn tables (PeerUid.Addr.loopback4 7802) == [])
  t.check "peeruid 127.0.0.2 matches self" (PeerUid.verifyListenerIn tables (PeerUid.Addr.v4 127 0 0 2 7802) 2000 == none)
  t.check "peeruid 0.0.0.0 wildcard v4" (PeerUid.verifyListenerIn tables (PeerUid.Addr.loopback4 7805) 1000 == none)
  t.check "peeruid 0.0.0.0 wildcard not v6" (PeerUid.verifyListenerIn tables (PeerUid.Addr.loopback6 7805) 1000).isSome
  t.check "peeruid :: wildcard v6 and v4" (PeerUid.verifyListenerIn tables (PeerUid.Addr.loopback6 8001) 1000 == none && PeerUid.verifyListenerIn tables (PeerUid.Addr.loopback4 8001) 1000 == none)
  t.check "peeruid foreign listener refused" (PeerUid.verifyListenerIn tables (PeerUid.Addr.loopback4 7800) 2000).isSome
  t.check "peeruid refusal messages" (PeerUid.refusal 7800 1000 (some 1000) == none && (PeerUid.refusal 7800 1000 (some 0)).isSome && (PeerUid.refusal 7800 1000 none).isSome)
  let me ← PeerUid.ownUid
  t.check "peeruid ownUid readable" (me < 4294967296)
  let pdir ← IO.FS.createTempDir
  try
    let f1 := pdir / "tcp"
    let f2 := pdir / "tcp6"
    let miss := pdir / "missing"
    IO.FS.writeFile f1 "header\n"
    IO.FS.writeFile f2 "header6\n"
    t.check "peeruid readTablesFrom fails closed when second missing" ((← PeerUid.readTablesFrom [f1, miss]).isEmpty)
    t.check "peeruid readTablesFrom fails closed when first missing" ((← PeerUid.readTablesFrom [miss, f1]).isEmpty)
    t.check "peeruid readTablesFrom reads both when present" ((← PeerUid.readTablesFrom [f1, f2]) == ["header\n", "header6\n"])
  finally
    IO.FS.removeDirAll pdir

def unixPeers (t : Tally) : IO Unit := do
  let eq {α : Type} [BEq α] (a b : Except UnixPeer.Error α) : Bool :=
    match a, b with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false
  -- Path validation boundary checks (mode/policy predicates are proved in Safehouse.UnixPeer).
  let maxPath := "/run/" ++ "".pushn 'a' (unixSocketMaxBytes - 10) ++ ".sock"
  t.check "unixpeer validateSocketPath valid" (UnixPeer.validateSocketPath "/run/safehouse/svc.sock" && UnixPeer.validateSocketPath maxPath)
  for bad in ["", "/", "rel.sock", "run/a.sock", "/run/safehouse/", "/run//a.sock", "/run/./a.sock",
      "/run/../etc/passwd", "/run/..", maxPath ++ "x", "/run/a\x00b.sock"] do
    t.check s!"unixpeer validateSocketPath refuses {bad.length}" (!UnixPeer.validateSocketPath bad)

  -- Live AF_UNIX SO_PEERCRED accept/refuse and 0750/0660 mode checks.
  let me ← UnixPeer.ownUid
  let grp ← UnixPeer.ownGid
  let otherUid := me + 1
  let otherGid := grp + 1
  t.check "unixpeer ownUid matches PeerUid.ownUid" (me == (← PeerUid.ownUid))

  -- Bad fd refuses cleanly.
  t.check "unixpeer peerCredFd refuses bad fd" <| match ← UnixPeer.peerCredFd 999999 with
    | .error (.os _) => true
    | _ => false
  t.check "unixpeer peerCredFd refuses overflow fd" <| match ← UnixPeer.peerCredFd 0xffffffff with
    | .error (.os _) => true
    | _ => false

  let outer ← IO.FS.createTempDir
  let sockDir := outer / "sock"
  let sockPath := sockDir / "svc.sock"
  try
    IO.FS.createDir sockDir
    let _ ← IO.Process.run { cmd := "chmod", args := #["750", sockDir.toString] }
    let pyScript :=
      "import os, socket, sys\n" ++
      "p = sys.argv[1]\n" ++
      "s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)\n" ++
      "s.bind(p)\n" ++
      "os.chmod(p, 0o660)\n" ++
      "s.listen(8)\n" ++
      "print(os.getpid(), flush=True)\n" ++
      "s.settimeout(0.05)\n" ++
      "while True:\n" ++
      "    try:\n" ++
      "        c, _ = s.accept()\n" ++
      "        c.close()\n" ++
      "    except TimeoutError:\n" ++
      "        pass\n" ++
      "    if not os.path.exists(sys.argv[2]):\n" ++
      "        break\n" ++
      "s.close()\n"
    let keepFile := outer / "keep"
    IO.FS.writeFile keepFile "1"
    let child ← IO.Process.spawn {
      cmd := "python3"
      args := #["-c", pyScript, sockPath.toString, keepFile.toString]
      stdout := .piped
      stderr := .inherit
    }
    try
      let pidLine ← child.stdout.getLine
      let listenerPid := pidLine.trimAscii.toString.toNat?.getD 0
      t.check "unixpeer test listener started" (listenerPid > 0)

      -- Live verified AF_UNIX connections returning closeable Conn + PeerCred.
      match ← UnixPeer.connectPeerCred sockPath with
      | .ok (conn, c) =>
        t.check "unixpeer connectPeerCred reads kernel uid/gid/pid"
          (c.pid == listenerPid && c.uid == me && c.gid == grp)
        let mfd ← conn.fd
        t.check "unixpeer Conn.fd is some while open" mfd.isSome
        if let some liveFd := mfd then
          t.check "unixpeer peerCredFd works on live Conn.fd"
            (eq (← UnixPeer.peerCredFd liveFd) (.ok c))
        t.check "unixpeer Conn.peerCred matches"
          (eq (← conn.peerCred) (.ok c))
        conn.close
        t.check "unixpeer Conn.fd is none after close" (← conn.fd).isNone
        t.check "unixpeer Conn.peerCred refuses after close"
          (eq (← conn.peerCred) (.error .notConnected))
        conn.close
      | .error _ => t.check "unixpeer connectPeerCred succeeded" false

      match ← UnixPeer.connectUid sockPath me with
      | .ok (conn, c) =>
        t.check "unixpeer connectUid accepts own uid" (c.uid == me)
        conn.close
      | .error _ => t.check "unixpeer connectUid accepts own uid" false

      t.check "unixpeer connectUid refuses foreign uid" <|
        match ← UnixPeer.connectUid sockPath otherUid with
        | .error (.wrongUid u e) => u == me && e == otherUid
        | _ => false

      match ← UnixPeer.connectUidGid sockPath me grp with
      | .ok (conn, c) =>
        t.check "unixpeer connectUidGid accepts own uid/gid" (c.uid == me && c.gid == grp)
        conn.close
      | .error _ => t.check "unixpeer connectUidGid accepts own uid/gid" false

      t.check "unixpeer connectUidGid refuses foreign gid" <|
        match ← UnixPeer.connectUidGid sockPath me otherGid with
        | .error (.wrongGid g e) => g == grp && e == otherGid
        | .ok _ => false
        | .error _ => false

      match ← UnixPeer.connectAny sockPath [.ofUid otherUid, .ofUidGid me grp] with
      | .ok (conn, c) =>
        t.check "unixpeer connectAny accepts matching policy" (c.uid == me && c.gid == grp)
        conn.close
      | .error _ => t.check "unixpeer connectAny accepts matching policy" false

      t.check "unixpeer connectAny refuses empty policy" <|
        match ← UnixPeer.connectAny sockPath [] with
        | .error (.unauthorizedPeer u g) => u == me && g == grp
        | _ => false

      match ← UnixPeer.connectVerified sockPath me grp me grp (.ofUidGid me grp) with
      | .ok (conn, c) =>
        t.check "unixpeer connectVerified returns live Conn and PeerCred"
          (c.pid == listenerPid && c.uid == me && c.gid == grp && (← conn.fd).isSome)
        conn.close
      | .error _ => t.check "unixpeer connectVerified returns live Conn and PeerCred" false

      t.check "unixpeer connectVerified refuses wrong peer" <|
        match ← UnixPeer.connectVerified sockPath me grp me grp (.ofUid otherUid) with
        | .error (.wrongUid u e) => u == me && e == otherUid
        | _ => false

      -- connectVerified refuses bad socket mode and bad dir mode without connecting.
      let _ ← IO.Process.run { cmd := "chmod", args := #["666", sockPath.toString] }
      t.check "unixpeer connectVerified refuses 0666 socket" <|
        match ← UnixPeer.connectVerified sockPath me grp me grp (.ofUidGid me grp) with
        | .error (.socketMode m) => m == 0o666
        | _ => false
      let _ ← IO.Process.run { cmd := "chmod", args := #["660", sockPath.toString] }

      let _ ← IO.Process.run { cmd := "chmod", args := #["755", sockDir.toString] }
      t.check "unixpeer connectVerified refuses 0755 dir" <|
        match ← UnixPeer.connectVerified sockPath me grp me grp (.ofUidGid me grp) with
        | .error (.dirMode m) => m == 0o755
        | _ => false
      let _ ← IO.Process.run { cmd := "chmod", args := #["00750", sockDir.toString] }

      -- 0750 socket-dir and 0660 socket-file checks.
      t.check "unixpeer checkSocketDir accepts 0750" (eq (← UnixPeer.checkSocketDir sockDir me grp) (.ok ()))
      t.check "unixpeer checkSocketFile accepts 0660" (eq (← UnixPeer.checkSocketFile sockPath me grp) (.ok ()))
      t.check "unixpeer checkSocketPath accepts 0750+0660" (eq (← UnixPeer.checkSocketPath sockPath me grp) (.ok ()))

      -- Stricter 0700 dir and 0600 socket accepted.
      let _ ← IO.Process.run { cmd := "chmod", args := #["700", sockDir.toString] }
      let _ ← IO.Process.run { cmd := "chmod", args := #["600", sockPath.toString] }
      t.check "unixpeer checkSocketPath accepts 0700+0600" (eq (← UnixPeer.checkSocketPath sockPath me grp) (.ok ()))

      -- Restore 0750 / 0660 and check wrong owner/group.
      let _ ← IO.Process.run { cmd := "chmod", args := #["00750", sockDir.toString] }
      let _ ← IO.Process.run { cmd := "chmod", args := #["660", sockPath.toString] }
      t.check "unixpeer dir wrong owner" (eq (← UnixPeer.checkSocketDir sockDir otherUid grp) (.error (.wrongOwner me otherUid)))
      t.check "unixpeer dir wrong group" (eq (← UnixPeer.checkSocketDir sockDir me otherGid) (.error (.wrongGroup grp otherGid)))
      t.check "unixpeer sock wrong owner" (eq (← UnixPeer.checkSocketFile sockPath otherUid grp) (.error (.wrongOwner me otherUid)))
      t.check "unixpeer sock wrong group" (eq (← UnixPeer.checkSocketFile sockPath me otherGid) (.error (.wrongGroup grp otherGid)))

      -- Wider directory modes (world, group-write, special bits) refused live.
      for (ms, mn) in [("755", 0o755), ("770", 0o770), ("2750", 0o2750)] do
        let _ ← IO.Process.run { cmd := "chmod", args := #[ms, sockDir.toString] }
        t.check s!"unixpeer dir mode {ms} refused" (eq (← UnixPeer.checkSocketDir sockDir me grp) (.error (.dirMode mn)))
        t.check s!"unixpeer path dir mode {ms} refused" (eq (← UnixPeer.checkSocketPath sockPath me grp) (.error (.dirMode mn)))
      let _ ← IO.Process.run { cmd := "chmod", args := #["00750", sockDir.toString] }

      -- Wider socket modes (world, exec, special bits) refused live.
      for (ms, mn) in [("666", 0o666), ("760", 0o760), ("1660", 0o1660)] do
        let _ ← IO.Process.run { cmd := "chmod", args := #[ms, sockPath.toString] }
        t.check s!"unixpeer sock mode {ms} refused" (eq (← UnixPeer.checkSocketFile sockPath me grp) (.error (.socketMode mn)))
        t.check s!"unixpeer path sock mode {ms} refused" (eq (← UnixPeer.checkSocketPath sockPath me grp) (.error (.socketMode mn)))
      let _ ← IO.Process.run { cmd := "chmod", args := #["660", sockPath.toString] }

      -- Symlinks and non-socket / non-directory types refused.
      let dirLink := outer / "dir-link"
      let _ ← IO.Process.run { cmd := "ln", args := #["-s", sockDir.toString, dirLink.toString] }
      t.check "unixpeer refuses symlink dir" (eq (← UnixPeer.checkSocketDir dirLink me grp) (.error .symlink))
      t.check "unixpeer refuses path through symlink dir" (eq (← UnixPeer.checkSocketPath (dirLink / "svc.sock") me grp) (.error .symlink))

      let sockLink := sockDir / "sock-link"
      let _ ← IO.Process.run { cmd := "ln", args := #["-s", sockPath.toString, sockLink.toString] }
      t.check "unixpeer refuses symlink socket" (eq (← UnixPeer.checkSocketFile sockLink me grp) (.error .symlink))
      t.check "unixpeer refuses symlink socket in path" (eq (← UnixPeer.checkSocketPath sockLink me grp) (.error .symlink))

      let regular := sockDir / "plain"
      writeFile regular "x".toUTF8 "660"
      t.check "unixpeer refuses regular file as socket" (eq (← UnixPeer.checkSocketFile regular me grp) (.error .notSocket))
      t.check "unixpeer refuses regular file in path" (eq (← UnixPeer.checkSocketPath regular me grp) (.error .notSocket))
      t.check "unixpeer refuses regular file as dir" (eq (← UnixPeer.checkSocketDir regular me grp) (.error .notDirectory))

      let fileLink := outer / "file-link"
      let _ ← IO.Process.run { cmd := "ln", args := #["-s", regular.toString, fileLink.toString] }
      t.check "unixpeer refuses symlink to regular file as dir" (eq (← UnixPeer.checkSocketDir fileLink me grp) (.error .symlink))

      -- Error string never leaks file paths.
      t.check "unixpeer error leaks no path" <| match ← UnixPeer.checkSocketPath regular me grp with
        | .error e => !holds (toString e) "plain" && !holds (toString e) outer.toString
        | .ok _ => false

      -- Ancestor symlink above immediate parent is refused everywhere.
      let ancReal := outer / "anc-real"
      let ancSub := ancReal / "sub"
      IO.FS.createDirAll ancSub
      let _ ← IO.Process.run { cmd := "chmod", args := #["750", ancSub.toString] }
      let ancSock := ancSub / "a.sock"
      let ancKeep := outer / "anc-keep"
      IO.FS.writeFile ancKeep "1"
      let ancChild ← IO.Process.spawn {
        cmd := "python3"
        args := #["-c", pyScript, ancSock.toString, ancKeep.toString]
        stdout := .piped
        stderr := .inherit
      }
      try
        let _ ← ancChild.stdout.getLine
        let ancLink := outer / "anc-link"
        let _ ← IO.Process.run { cmd := "ln", args := #["-s", ancReal.toString, ancLink.toString] }
        let viaDir := ancLink / "sub"
        let viaSock := viaDir / "a.sock"
        t.check "unixpeer checkSocketDir refuses ancestor symlink" (eq (← UnixPeer.checkSocketDir viaDir me grp) (.error .symlink))
        t.check "unixpeer checkSocketFile refuses ancestor symlink" (eq (← UnixPeer.checkSocketFile viaSock me grp) (.error .symlink))
        t.check "unixpeer checkSocketPath refuses ancestor symlink" (eq (← UnixPeer.checkSocketPath viaSock me grp) (.error .symlink))
        t.check "unixpeer connectVerified refuses ancestor symlink" <|
          match ← UnixPeer.connectVerified viaSock me grp me grp (.ofUidGid me grp) with
          | .error .symlink => true
          | _ => false
      finally
        if ← ancKeep.pathExists then IO.FS.removeFile ancKeep
        let _ ← ancChild.wait

      -- Trailing slash, dot, parent traversal, double slash, and relative paths refused.
      for bad in [sockDir.toString ++ "/", sockDir.toString ++ "/.", sockDir.toString ++ "/..",
          "/" ++ sockDir.toString, "relative/dir"] do
        t.check "unixpeer checkSocketDir refuses malformed path" (eq (← UnixPeer.checkSocketDir bad me grp) (.error .invalidPath))
        t.check "unixpeer checkSocketFile refuses malformed path" (eq (← UnixPeer.checkSocketFile bad me grp) (.error .invalidPath))
      t.check "unixpeer checkSocketFile refuses bare root" (eq (← UnixPeer.checkSocketFile "/" me grp) (.error .invalidPath))
      t.check "unixpeer validateDirPath accepts root" (UnixPeer.validateDirPath "/" && !UnixPeer.validateSocketFilePath "/")
    finally
      if ← keepFile.pathExists then IO.FS.removeFile keepFile
      let _ ← child.wait
  finally
    let _ ← IO.Process.run { cmd := "chmod", args := #["700", sockDir.toString] }
    IO.FS.removeDirAll outer

/-! ### Contract conformance runner (`contract/conform.sh` and `lake test`) -/

partial def tomlValueToJson : Lake.Toml.Value → Except String Json
  | .string _ s => .ok (.str s)
  | .integer _ n => .ok (Json.num (Lean.JsonNumber.fromInt n))
  | .float _ x =>
    match Lean.JsonNumber.fromFloat? x with
    | .inr n => .ok (.num n)
    | .inl _ => .error "non-finite float in TOML"
  | .boolean _ b => .ok (.bool b)
  | .dateTime _ dt => .ok (.str (toString dt))
  | .array _ xs => .arr <$> xs.mapM tomlValueToJson
  | .table' _ t => tomlTableToJson t
where
  tomlTableToJson (t : Lake.Toml.Table) : Except String Json := do
    let pairs ← t.items.toList.mapM fun (k, v) => do
      let key ← match k with
        | .str .anonymous s => .ok s
        | _ => .error "invalid TOML key"
      return (key, ← tomlValueToJson v)
    return Json.mkObj pairs

def parseTomlJson (fileName text : String) : IO (Except String Json) := do
  let ictx := Lean.Parser.mkInputContext text fileName
  match ← (Lake.Toml.loadToml ictx).toBaseIO with
  | .error _ => return .error "not TOML"
  | .ok table =>
    match tomlValueToJson (.table' .missing table) with
    | .ok j => return .ok j
    | .error _ => return .error "not TOML"

def parseDocument (fileName text : String) : IO (Except String Json) := do
  if fileName.endsWith ".toml" then
    parseTomlJson fileName text
  else
    match Json.parse text with
    | .ok j => return .ok j
    | .error _ => return .error "not JSON"

def readFixtureDoc (name : String) : IO Json := do
  let path := contractDir / "fixtures" / name
  let text ← IO.FS.readFile path
  match ← parseDocument name text with
  | .ok j => return j
  | .error e => throw (IO.userError s!"{name}: {e}")

structure ConformContext where
  prefixes : Array (String × Array String)
  schemas : Std.HashMap String Schema.Validate.Compiled
  casesJson : Json

def loadConformContext : IO ConformContext := do
  let casesJson ← readJson (contractDir / "cases" / "schemas.json")
  let prefixes ← match casesJson.getObjVal? "prefixes" with
    | .ok (.arr xs) =>
      xs.mapM fun entry => do
        let p ← match entry.getObjVal? "prefix" >>= (·.getStr?) with
          | .ok s => pure s
          | .error e => throw (IO.userError s!"schemas.json prefix: {e}")
        let ss ← match entry.getObjVal? "schemas" with
          | .ok (.arr arr) =>
            arr.mapM fun s => match s.getStr? with
              | .ok v => pure v
              | .error e => throw (IO.userError s!"schemas.json prefix schema: {e}")
          | _ => throw (IO.userError "schemas.json prefix schemas is not an array")
        return (p, ss)
    | _ => throw (IO.userError "schemas.json: prefixes is not an array")
  let mut schemas : Std.HashMap String Schema.Validate.Compiled := {}
  match casesJson.getObjVal? "schemas" with
  | .ok (.obj kv) =>
    for (schemaPath, _) in kv.toList do
      let doc ← readJson (contractDir / schemaPath)
      match Schema.Validate.compile doc with
      | .ok compiled => schemas := schemas.insert schemaPath compiled
      | .error e => throw (IO.userError s!"{schemaPath}: compile failed: {e}")
  | _ => throw (IO.userError "schemas.json: schemas is not an object")
  return { prefixes, schemas, casesJson }

def coverageErrorForSchema (schemaPath : String) (doc : Json) : Except String (Option String) := do
  if schemaPath != "schemas/status.schema.json" && schemaPath != "schemas/batch-status.schema.json" then
    return none
  let stateStr ← doc.getObjVal? "state" >>= (·.getStr?)
  let healthy ←
    if schemaPath == "schemas/status.schema.json" then
      match Status.DaemonOwn.ofWire? stateStr with
      | some own => pure own.healthy
      | none => throw s!"unknown daemon state"
    else
      match Status.BatchOwn.ofWire? stateStr with
      | some own => pure own.healthy
      | none => throw s!"unknown batch state"
  let reason : Option String ← match doc.getObjVal? "reason" with
    | .ok .null | .error _ => pure none
    | .ok (.str r) => pure (some r)
    | .ok _ => throw "reason must be string or null"
  let coverage : Array Status.Signal ← match doc.getObjVal? "coverage" with
    | .error _ => pure #[]
    | .ok j => fromJson? j
  return Status.coverageError healthy stateStr reason coverage

def fixtureRecallErrorForSchema (schemaPath : String) (doc : Json) : Except String (Option String) := do
  if schemaPath != "schemas/status.schema.json" && schemaPath != "schemas/batch-status.schema.json" then
    return none
  let rows : Array Status.FixtureRecall ← match doc.getObjVal? "fixture_recall" with
    | .error _ => pure #[]
    | .ok j => fromJson? j
  return Status.fixtureRecallError rows

def fixtureRecallProblemForSchema (schemaPath : String) (doc : Json) :
    Except String (Option String) := do
  if schemaPath != "schemas/status.schema.json" && schemaPath != "schemas/batch-status.schema.json" then
    return none
  let rows : Array Status.FixtureRecall ← match doc.getObjVal? "fixture_recall" with
    | .error _ => pure #[]
    | .ok j => fromJson? j
  return Status.fixtureRecallProblem rows

/-- Validates every non-`.txt` file in `dir` against the schemas its filename prefix names in
`contract/cases/schemas.json`, plus the coverage and fixture-recall clauses for status documents.
Reports only file names, JSON Pointer paths and keywords, never document values. -/
def conformDir (ctx : ConformContext) (dir : System.FilePath) : IO (Nat × List String) := do
  let entries := (← dir.readDir).qsort fun a b => a.fileName < b.fileName
  let mut checked : Nat := 0
  let mut problems : List String := []
  for entry in entries do
    let name := entry.fileName
    let isDir ← try
        pure ((← entry.path.metadata).type == .dir)
      catch _ =>
        pure false
    if isDir || name.endsWith ".txt" then
      continue
    let matched := ctx.prefixes.find? fun (p, _) => name.startsWith p
    let some (_, schemaPaths) := matched
      | do
        problems := problems ++ [s!"{name}: no schema for this file name"]
        continue
    let text ← try
        pure (some (← IO.FS.readFile entry.path))
      catch _ =>
        pure none
    let some content := text
      | do
        problems := problems ++ [s!"{name}: unreadable"]
        continue
    let parsed ← parseDocument name content
    let doc ← match parsed with
      | .ok d => pure d
      | .error e =>
        problems := problems ++ [s!"{name}: {e}"]
        continue
    for schemaPath in schemaPaths do
      let some compiled := ctx.schemas.get? schemaPath
        | do
          problems := problems ++ [s!"{name} against {schemaPath}: unknown schema"]
          continue
      let shapes := Schema.Validate.errorShapes compiled doc
      if shapes.isEmpty then
        match coverageErrorForSchema schemaPath doc with
        | .ok none => pure ()
        | .ok (some covErr) => problems := problems ++ [s!"{name}: {covErr}"]
        | .error _ => problems := problems ++ [s!"{name}: coverage: unreadable"]
        match fixtureRecallProblemForSchema schemaPath doc with
        | .ok none => pure ()
        | .ok (some recErr) => problems := problems ++ [s!"{name}: {recErr}"]
        | .error _ => problems := problems ++ [s!"{name}: fixture_recall: unreadable"]
      else
        for shape in shapes do
          problems := problems ++ [s!"{name} against {schemaPath}: {shape}"]
    checked := checked + 1
  return (checked, problems)

def everyFixtureMatchesItsSchema (t : Tally) (ctx : ConformContext) : IO Unit := do
  let (checked, problems) ← conformDir ctx (contractDir / "fixtures")
  for p in problems do
    IO.eprintln s!"  {p}"
  t.check "every_fixture_matches_its_schema: no problems" problems.isEmpty
  t.check "every_fixture_matches_its_schema: at least 20 fixtures" (checked ≥ 20)
  IO.println s!"conform: checked {checked} fixtures, {problems.length} problems"

def schemaCasesHold (t : Tally) (ctx : ConformContext) : IO Unit := do
  let schemasObj ← match ctx.casesJson.getObjVal? "schemas" with
    | .ok (.obj kv) => pure kv.toList
    | _ => throw (IO.userError "schemas.json: schemas is not an object")
  let mut caseCount : Nat := 0
  for (schemaPath, entry) in schemasObj do
    let some compiled := ctx.schemas.get? schemaPath
      | do t.check s!"schema compiled: {schemaPath}" false; continue
    let accepts := match entry.getObjVal? "accept" with | .ok (.arr xs) => xs.toList | _ => []
    let refuses := match entry.getObjVal? "refuse" with | .ok (.arr xs) => xs.toList | _ => []
    t.check s!"schema has accept and refuse cases: {schemaPath}" (!accepts.isEmpty && !refuses.isEmpty)
    let readCaseDoc (c : Json) : IO Json := do
      match c.getObjVal? "doc", c.getObjVal? "fixture" >>= (·.getStr?) with
      | .ok doc, .error _ => return doc
      | .error _, .ok name => readFixtureDoc name
      | _, _ => throw (IO.userError s!"{schemaPath}: case must have doc or fixture")
    for c in accepts do
      let reason := strField c "reason"
      let doc ← readCaseDoc c
      let errs := Schema.Validate.validate compiled doc
      let cov := coverageErrorForSchema schemaPath doc
      let rec_ := fixtureRecallErrorForSchema schemaPath doc
      let ok := errs.isEmpty && (match cov with | .ok none => true | _ => false)
        && (match rec_ with | .ok none => true | _ => false)
      unless ok do
        IO.eprintln s!"  accept failed {schemaPath} ({reason}): {errs.map (·.shape)}"
      t.check s!"schema accept {schemaPath}: {reason}" ok
      caseCount := caseCount + 1
    for c in refuses do
      let reason := strField c "reason"
      let doc ← readCaseDoc c
      let errs := Schema.Validate.validate compiled doc
      match c.getObjVal? "coverage" >>= (·.getStr?), c.getObjVal? "fixture_recall" >>= (·.getStr?) with
      | .ok wantCov, _ =>
        let ok := errs.isEmpty && match coverageErrorForSchema schemaPath doc with
          | .ok (some msg) => holds msg wantCov
          | _ => false
        unless ok do
          IO.eprintln s!"  coverage refuse failed {schemaPath} ({reason}): schema={errs.map (·.shape)} cov={coverageErrorForSchema schemaPath doc}"
        t.check s!"schema refuse coverage {schemaPath}: {reason}" ok
      | _, .ok wantRec =>
        let ok := errs.isEmpty && match fixtureRecallErrorForSchema schemaPath doc with
          | .ok (some msg) => holds msg wantRec
          | _ => false
        unless ok do
          IO.eprintln s!"  fixture_recall refuse failed {schemaPath} ({reason}): schema={errs.map (·.shape)} rec={fixtureRecallErrorForSchema schemaPath doc}"
        t.check s!"schema refuse fixture_recall {schemaPath}: {reason}" ok
      | .error _, .error _ =>
        let atOk := match c.getObjVal? "at" >>= (·.getStr?) with
          | .ok wantAt => errs.any fun e => e.pointer == wantAt
          | .error _ => true
        let ok := !errs.isEmpty && atOk
        unless ok do
          IO.eprintln s!"  refuse failed {schemaPath} ({reason}): got {errs.map (·.shape)}"
        t.check s!"schema refuse {schemaPath}: {reason}" ok
      caseCount := caseCount + 1
  IO.println s!"conform: checked {caseCount} schema cases across {schemasObj.length} schemas"

def casesCoverTheContract (t : Tally) (ctx : ConformContext) : IO Unit := do
  for dir in ["schemas", "ocsf"] do
    for entry in ← (contractDir / dir).readDir do
      let path := s!"{dir}/{entry.fileName}"
      t.check s!"cases cover {path}" (ctx.schemas.get? path).isSome
      if dir == "schemas" then
        let doc ← readJson (contractDir / path)
        let wantId := s!"https://safehouse.local/contract/{Safehouse.contractVersion}/{entry.fileName}"
        t.check s!"schema $id matches contractVersion: {entry.fileName}" (strField doc "$id" == wantId)
  for (prefix_, schemaPaths) in ctx.prefixes do
    for schemaPath in schemaPaths do
      t.check s!"prefix {prefix_} schema has cases: {schemaPath}" (ctx.schemas.get? schemaPath).isSome
  let mut refusedFixtures : Std.HashSet String := {}
  if let .ok (.obj kv) := ctx.casesJson.getObjVal? "schemas" then
    for (_, entry) in kv.toList do
      if let .ok (.arr rs) := entry.getObjVal? "refuse" then
        for r in rs do
          if let .ok name := r.getObjVal? "fixture" >>= (·.getStr?) then
            refusedFixtures := refusedFixtures.insert name
  for entry in ← (contractDir / "fixtures" / "invalid").readDir do
    let rel := s!"invalid/{entry.fileName}"
    t.check s!"invalid fixture is a refused case: {rel}" (refusedFixtures.contains rel)

def fixtureActionsNameDeclaredCommands (t : Tally) : IO Unit := do
  let mut manifests : Std.HashMap String Json := {}
  let entries ← (contractDir / "fixtures").readDir
  for entry in entries do
    if entry.fileName.startsWith "manifest-" then
      let doc ← readFixtureDoc entry.fileName
      let name := strField doc "name"
      if !name.isEmpty then
        manifests := manifests.insert name doc
  let mut checked : Nat := 0
  for entry in entries do
    unless entry.fileName.startsWith "attention-" do continue
    let doc ← readFixtureDoc entry.fileName
    let page : Attention.Page ← match fromJson? doc with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"{entry.fileName}: {e}")
    for item in page.items do
      match item.action, manifests.get? item.module_ with
      | some action, some manifest =>
        let cmd? := (manifest.getObjVal? "commands" >>= (·.getObjVal? action.command)).toOption
        t.check s!"fixture action {entry.fileName}: {item.module_} declares {action.command}" cmd?.isSome
        if let some cmd := cmd? then
          for (param, value) in action.params.getD [] do
            let pat? := (cmd.getObjVal? "params" >>= (·.getObjVal? param) >>= (·.getObjVal? "pattern") >>= (·.getStr?)).toOption
            t.check s!"fixture action {entry.fileName}: {action.command} declares param {param}" pat?.isSome
            if let some pat := pat? then
              let matched := match Regex.compile pat with
                | .ok code => Regex.isMatch code value
                | .error _ => false
              t.check s!"fixture action {entry.fileName}: param {param} matches pattern" matched
        checked := checked + 1
      | _, _ => pure ()
  t.check "fixture_actions_name_declared_commands: at least 3 checked" (checked ≥ 3)

partial def editAtPointer (keys : List String) (newVal : Option Json) (doc : Json) :
    Except String Json :=
  match keys, doc with
  | [], _ =>
    match newVal with
    | some v => .ok v
    | none => .error "cannot delete root"
  | [k], .obj kv =>
    let pairs := kv.toList
    if (pairs.lookup k).isNone then .error s!"missing key {k}"
    else
      let updated := match newVal with
        | some v => pairs.map fun (key, val) => if key == k then (key, v) else (key, val)
        | none => pairs.filter fun (key, _) => key != k
      .ok (Json.mkObj updated)
  | [k], .arr xs =>
    match k.toNat?, newVal with
    | some idx, some v =>
      if idx < xs.size then .ok (.arr (xs.set! idx v))
      else .error s!"index out of bounds: {idx}"
    | _, _ => .error s!"invalid array edit at {k}"
  | k :: rest, .obj kv => do
    let pairs := kv.toList
    let some cur := pairs.lookup k | throw s!"missing key {k}"
    let next ← editAtPointer rest newVal cur
    return Json.mkObj (pairs.map fun (key, val) => if key == k then (key, next) else (key, val))
  | k :: rest, .arr xs => do
    let some idx := k.toNat? | throw s!"not an index: {k}"
    if h : idx < xs.size then
      let next ← editAtPointer rest newVal xs[idx]
      return .arr (xs.set idx next h)
    else
      throw s!"index out of bounds: {idx}"
  | _, _ => .error "pointer target is not a container"

def withCopiedFixtures (f : System.FilePath → IO Unit) : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    for entry in ← (contractDir / "fixtures").readDir do
      let meta_ ← entry.path.metadata
      if meta_.type != .dir then
        IO.FS.writeBinFile (dir / entry.fileName) (← IO.FS.readBinFile entry.path)
    f dir
  finally
    IO.FS.removeDirAll dir

def plantAndRestore (t : Tally) (ctx : ConformContext) (dir : System.FilePath)
    (file pointer : String) (value : Option Json) (want : String) : IO Unit := do
  let path := dir / file
  let original ← IO.FS.readFile path
  let (_, before) ← conformDir ctx dir
  t.check s!"plant before {file} {pointer}" before.isEmpty
  let doc ← match Json.parse original with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"{file}: {e}")
  let keys := (pointer.drop 1).toString.splitOn "/"
  let mutated ← match editAtPointer keys value doc with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"{file} {pointer}: {e}")
  IO.FS.writeFile path mutated.compress
  let (_, problems) ← conformDir ctx dir
  let onlyTarget := !problems.isEmpty && problems.all fun p => p.startsWith (file ++ " ")
  let hasWant := problems.any fun p => holds p want
  unless onlyTarget && hasWant do
    IO.eprintln s!"  plant failed {file} {pointer}: got {problems}, want {want}"
  t.check s!"plant refuses {file} {pointer}" (onlyTarget && hasWant)
  IO.FS.writeFile path original
  let (_, after) ← conformDir ctx dir
  t.check s!"plant restore {file} {pointer}" after.isEmpty

def conformFailsOnPlantedBadTime (t : Tally) (ctx : ConformContext) : IO Unit :=
  withCopiedFixtures fun dir => do
    for (file, pointer, badTime) in [
      ("attention-persist-watch.json", "/items/0/first_seen", "2099-02-30T09:00:00Z"),
      ("status-sniffer.json", "/since", "2099-13-01T00:00:00Z"),
      ("batch-status-pkg-guard.json", "/last_run/started", "2099-01-02T24:00:00Z"),
      ("runs-mop.json", "/runs/0/started", "2099-01-02T10:60:00Z"),
      ("process-sniffer.json", "/events/0/time_dt", "2099-02-30T10:00:00Z")
    ] do
      plantAndRestore t ctx dir file pointer (some (.str badTime)) s!"at {pointer}: format"

def conformFailsOnProcessWithoutAnchorFields (t : Tally) (ctx : ConformContext) : IO Unit :=
  withCopiedFixtures fun dir => do
    for (pointer, value) in [
      ("/events/0/process/uid", none),
      ("/events/0/process/pid", none),
      ("/events/0/device/boot_uid", none),
      ("/events/0/process", none),
      ("/events/0/activity_id", some (toJson (3 : Nat))),
      ("/events/0/process/session/uid", some (.str "s-4100")),
      ("/events/0/process/parent_process/uid", some (toJson (4200 : Nat)))
    ] do
      plantAndRestore t ctx dir "process-sniffer.json" pointer value "at /events"

def conformErrorShapesLeakNoValues (t : Tally) (ctx : ConformContext) : IO Unit := do
  let canary := "CANARY_SECRET_VALUE_918273645"
  let cases : List (String × Json) := [
    ("schemas/error.schema.json", Json.mkObj [("error", toJson (42 : Nat))]),
    ("schemas/healthz.schema.json", Json.mkObj [("status", .str canary)]),
    ("schemas/attention-request.schema.json", Json.mkObj [("cursor", .str s!"bad {canary}")]),
    ("schemas/page.schema.json", Json.mkObj [("items", .arr #[]), ("next_cursor", .str s!"bad {canary}")]),
    ("schemas/status.schema.json", Json.mkObj [
      ("contract_version", .str canary), ("module", .str "x"), ("version", .str "1"),
      ("state", .str "ok"), ("since", .str canary), ("last_event_time", .null),
      ("counts", Json.mkObj [(s!"{canary}\nkey", .str canary)]), ("drops", .null),
      ("queue_depth", .null), ("store", Json.mkObj [("bytes", .null), ("events", .null)]),
      ("ai", Json.mkObj [("mode", .str "off"), ("provider_state", .str "unused"), ("budget", .null)]),
      ("fixture_recall", .arr #[Json.mkObj [("rule", .str s!"bad {canary}"), ("fired", toJson (0 : Nat)), ("fixtures", toJson (0 : Nat))]])
    ]),
    ("schemas/manifest.schema.json", Json.mkObj [
      ("contract_version", .str "0.1"), ("name", .str "x"), ("code", .str "XX"),
      ("version", .str "1"), ("kind", .str "batch"), ("language", .str "lean"),
      ("status_command", toJson #["x"]),
      ("commands", Json.mkObj [("c", Json.mkObj [
        ("tier", .str "safe"), ("argv", toJson #["x"]), (canary, .str canary)
      ])])
    ])
  ]
  for (schemaPath, doc) in cases do
    let some compiled := ctx.schemas.get? schemaPath
      | do t.check s!"canary schema loaded {schemaPath}" false; continue
    let shapes := Schema.Validate.errorShapes compiled doc
    t.check s!"canary refused without value leak: {schemaPath}"
      (!shapes.isEmpty && shapes.all fun s => !holds s canary)

def conformFixtureRecallLeaksNoValues (t : Tally) (ctx : ConformContext) : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    let canaryOver := "CANARY_RULE_OVER_918273645"
    let canaryDup := "CANARY_RULE_DUP_918273645"
    let statusDoc ← readFixtureDoc "status-sniffer.json"
    let statusWithBad := match statusDoc with
      | .obj kv => Json.mkObj (kv.toList ++ [(
          "fixture_recall",
          Json.arr #[Json.mkObj [
            ("rule", .str canaryOver),
            ("fired", toJson (99 : Nat)),
            ("fixtures", toJson (42 : Nat))
          ]]
        )])
      | other => other
    IO.FS.writeFile (dir / "status-recall-noleak.json") statusWithBad.compress
    let batchDoc ← readFixtureDoc "batch-status-pkg-guard.json"
    let batchWithBad := match batchDoc with
      | .obj kv => Json.mkObj (kv.toList ++ [(
          "fixture_recall",
          Json.arr #[
            Json.mkObj [
              ("rule", .str canaryDup),
              ("fired", toJson (11 : Nat)),
              ("fixtures", toJson (22 : Nat))
            ],
            Json.mkObj [
              ("rule", .str canaryDup),
              ("fired", toJson (33 : Nat)),
              ("fixtures", toJson (44 : Nat))
            ]
          ]
        )])
      | other => other
    IO.FS.writeFile (dir / "batch-status-recall-noleak.json") batchWithBad.compress
    let (checked, problems) ← conformDir ctx dir
    t.check "conform fixture_recall no-leak checks both files" (checked == 2 && problems.length == 2)
    t.check "conform fixture_recall reports fired exceeds fixtures"
      (problems.any fun p => holds p "status-recall-noleak.json" && holds p "fired exceeds fixtures")
    t.check "conform fixture_recall reports duplicate rule"
      (problems.any fun p => holds p "batch-status-recall-noleak.json" && holds p "listed twice")
    let forbidden := [canaryOver, canaryDup, "99", "42", "11", "22", "33", "44"]
    t.check "conform fixture_recall problems leak no rule or counts"
      (problems.all fun p => forbidden.all fun tok => !holds p tok)
    let canaryZero := "CANARY_RULE_ZERO_918273645"
    t.check "fixtureRecallProblem zero fixtures leaks no rule" <|
      match Status.fixtureRecallProblem #[{ rule := canaryZero, fired := 0, fixtures := 0 }] with
      | some msg => holds msg "at least 1" && !holds msg canaryZero
      | none => false
  finally
    IO.FS.removeDirAll dir

def conformOutputs (t : Tally) (ctx : ConformContext) : IO Unit := do
  match ← IO.getEnv "SAFEHOUSE_CONFORM_DIR" with
  | none | some "" =>
    IO.println "conform: SAFEHOUSE_CONFORM_DIR is not set"
  | some dir =>
    let (checked, problems) ← conformDir ctx (System.FilePath.mk dir)
    for p in problems do
      IO.eprintln s!"  {p}"
    t.check "conform_outputs: no problems" problems.isEmpty
    t.check "conform_outputs: checked at least one output" (checked > 0)
    IO.println s!"conform: checked {checked} outputs, {problems.length} problems"

def validatorEdgeCases (t : Tally) : IO Unit := do
  -- Mathematical number comparison & equality without large exponent allocations.
  t.check "validate: 1 == 1.0" (Schema.Validate.jsonNumEq ⟨1, 0⟩ ⟨10, 1⟩)
  t.check "validate: 0 == 0e-500" (Schema.Validate.jsonNumEq ⟨0, 0⟩ ⟨0, 500⟩)
  t.check "validate: isJsonInt 1.0" (Schema.Validate.isJsonInt ⟨10, 1⟩ && !Schema.Validate.isJsonInt ⟨15, 1⟩)
  t.check "validate: 10 < 10.1" (Schema.Validate.jsonNumCmp ⟨10, 0⟩ ⟨101, 1⟩ == .lt)
  t.check "validate: 100 < 100.01" (Schema.Validate.jsonNumCmp ⟨100, 0⟩ ⟨10001, 2⟩ == .lt)
  t.check "validate: -2 < -1" (Schema.Validate.jsonNumCmp ⟨-2, 0⟩ ⟨-1, 0⟩ == .lt)
  t.check "validate: huge exponent 1e-500 > 0" (Schema.Validate.jsonNumCmp ⟨1, 500⟩ ⟨0, 0⟩ == .gt)
  -- Format checks: date, date-time, uri.
  t.check "validate: validDate leap years"
    (Schema.Validate.validDate "2024-02-29" && Schema.Validate.validDate "2000-02-29" &&
     !Schema.Validate.validDate "2099-02-29" && !Schema.Validate.validDate "2100-02-29")
  t.check "validate: validDateTime offsets & leap second"
    (Schema.Validate.validDateTime "2099-01-01T00:00:00+02:00" &&
     Schema.Validate.validDateTime "2099-01-01T23:59:60Z" &&
     !Schema.Validate.validDateTime "2099-01-01T10:00:60Z" &&
     !Schema.Validate.validDateTime "2099-01-01T00:00:00.Z")
  t.check "validate: validUri"
    (Schema.Validate.validUri "http://127.0.0.1:7801" &&
     Schema.Validate.validUri "wss://[::1]:7801/stream" &&
     !Schema.Validate.validUri "/relative/path" &&
     !Schema.Validate.validUri "http://a@b@localhost:1" &&
     !Schema.Validate.validUri "http://127.0.0.1/%ZZ" &&
     !Schema.Validate.validUri "http://127.0.0.1:7801/[x]" &&
     !Schema.Validate.validUri "http://[u]@localhost:7801" &&
     !Schema.Validate.validUri "urn:a[b]")
  -- Unimplemented assertion keywords and dangling $refs fail compilation cleanly.
  t.check "validate: compile rejects unimplemented multipleOf keyword"
    (Schema.Validate.compile (Json.mkObj [("multipleOf", toJson (5 : Nat))])).toOption.isNone
  t.check "validate: compile rejects unimplemented patternProperties keyword"
    (Schema.Validate.compile (Json.mkObj [("patternProperties", Json.mkObj [("^a", Json.mkObj [("type", .str "string")])])])).toOption.isNone
  t.check "validate: compile rejects dangling $ref inside not"
    (Schema.Validate.compile (Json.mkObj [("not", Json.mkObj [("$ref", .str "#/$defs/typo")])])).toOption.isNone
  t.check "validate: compile rejects dangling $ref inside $defs"
    (Schema.Validate.compile (Json.mkObj [
      ("$defs", Json.mkObj [("a", Json.mkObj [("$ref", .str "#/$defs/missing")])])
    ])).toOption.isNone
  -- Direct runtime fail-closed check: a dangling $ref under `not` throws instead of passing.
  let rawDangling : Schema.Validate.Compiled := {
    root := match Schema.Validate.compile (Json.mkObj [
      ("not", Json.mkObj [("$ref", .str "#/$defs/a")]),
      ("$defs", Json.mkObj [("a", Json.mkObj [("type", .str "string")])])
    ]) with
      | .ok c => c.root
      | .error _ => .bool false
    defs := {}
  }
  t.check "validate: runtime dangling $ref under not fails closed"
    ((Schema.Validate.validate rawDangling (.str "x")).any fun e => e.keyword == "$ref")
  -- uniqueItems treats 1 and 1.0 as duplicates and compares objects independent of key order.
  let uniqueSchema := Json.mkObj [("type", .str "array"), ("uniqueItems", .bool true)]
  match Schema.Validate.compile uniqueSchema with
  | .ok compiled =>
    t.check "validate: uniqueItems refuses 1 and 1.0"
      (!Schema.Validate.isValid compiled (.arr #[.num ⟨1, 0⟩, .num ⟨10, 1⟩]))
    t.check "validate: uniqueItems refuses reordered equal objects"
      (!Schema.Validate.isValid compiled (.arr #[
        Json.mkObj [("a", toJson (1 : Nat)), ("b", toJson (2 : Nat))],
        Json.mkObj [("b", toJson (2 : Nat)), ("a", toJson (1 : Nat))]
      ]))
    t.check "validate: uniqueItems accepts distinct items"
      (Schema.Validate.isValid compiled (.arr #[toJson (1 : Nat), toJson (2 : Nat)]))
  | .error _ => t.check "validate: uniqueItems schema compiles" false
  -- Recursive $ref fails closed at maxDepth rather than overflowing, including inside `not` and `if`.
  let recSchema := Json.mkObj [
    ("$ref", .str "#/$defs/node"),
    ("$defs", Json.mkObj [("node", Json.mkObj [
      ("type", .str "object"),
      ("properties", Json.mkObj [("next", Json.mkObj [("$ref", .str "#/$defs/node")])])
    ])])
  ]
  match Schema.Validate.compile recSchema with
  | .ok compiled =>
    let deep := (List.range 70).foldl (init := Json.mkObj []) fun acc _ => Json.mkObj [("next", acc)]
    let errs := Schema.Validate.validate compiled deep
    t.check "validate: cyclic depth limit fails closed"
      (errs.any fun e => e.keyword == "depth")
  | .error _ => t.check "validate: recursive schema compiles" false
  let notRecSchema := Json.mkObj [
    ("not", Json.mkObj [("$ref", .str "#/$defs/node")]),
    ("$defs", Json.mkObj [("node", Json.mkObj [
      ("type", .str "object"),
      ("properties", Json.mkObj [("next", Json.mkObj [("$ref", .str "#/$defs/node")])])
    ])])
  ]
  match Schema.Validate.compile notRecSchema with
  | .ok compiled =>
    let deep := (List.range 70).foldl (init := Json.mkObj []) fun acc _ => Json.mkObj [("next", acc)]
    let errs := Schema.Validate.validate compiled deep
    t.check "validate: depth limit inside `not` fails closed"
      (errs.any fun e => e.keyword == "depth")
  | .error _ => t.check "validate: not-recursive schema compiles" false
  -- Regex match/depth limit inside `not` fails closed instead of flipping to a pass.
  let notSlowRegex := Json.mkObj [("not", Json.mkObj [("pattern", .str "(a|aa)+$")])]
  match Schema.Validate.compile notSlowRegex with
  | .ok compiled =>
    let evil := "".pushn 'a' 40 ++ "b"
    let errs := Schema.Validate.validate compiled (.str evil)
    t.check "validate: regex limit inside `not` fails closed"
      (errs.any fun e => e.keyword == "pattern")
  | .error _ => t.check "validate: not-slow-regex schema compiles" false
  -- Deeply nested schema fails compilation cleanly at maxDepth.
  let deepSchema := (List.range 135).foldl (init := Json.mkObj [("type", .str "string")])
    fun acc _ => Json.mkObj [("not", acc)]
  t.check "validate: schema compile enforces maxDepth"
    (Schema.Validate.compile deepSchema).toOption.isNone
  -- Deeply nested document under uniqueItems fails closed at maxDepth.
  match Schema.Validate.compile uniqueSchema with
  | .ok compiled =>
    let deepVal := (List.range 135).foldl (init := Json.mkObj []) fun acc _ => Json.mkObj [("a", acc)]
    let errs := Schema.Validate.validate compiled (.arr #[deepVal])
    t.check "validate: uniqueItems enforces maxDepth"
      (errs.any fun e => e.keyword == "depth")
  | .error _ => t.check "validate: uniqueItems depth check" false

def runConformSuite (t : Tally) (full : Bool) : IO Unit := do
  let ctx ← loadConformContext
  everyFixtureMatchesItsSchema t ctx
  schemaCasesHold t ctx
  if full then
    casesCoverTheContract t ctx
    fixtureActionsNameDeclaredCommands t
    conformErrorShapesLeakNoValues t ctx
    validatorEdgeCases t
  conformFailsOnPlantedBadTime t ctx
  conformFailsOnProcessWithoutAnchorFields t ctx
  conformFixtureRecallLeaksNoValues t ctx
  conformOutputs t ctx

public def main (args : List String) : IO UInt32 := do
  let t : Tally := { total := ← IO.mkRef 0, failed := ← IO.mkRef 0 }
  match args with
  | ["conform"] =>
    runConformSuite t false
    let total ← t.total.get
    let failed ← t.failed.get
    IO.println s!"conform (Lean): {total} checks, {failed} failed"
    return if failed == 0 then 0 else 1
  | [] =>
    fixtures t
    refusals t
    headerChecks t
    acceptedCases t
    schemaDrift t
    pagedFixtures t
    walks t
    closedItems t
    verbs t
    logs t
    hashes t
    processUids t
    redaction t
    scanAndPathFilter t
    tokens t
    peerUids t
    unixPeers t
    runConformSuite t true
    let total ← t.total.get
    let failed ← t.failed.get
    IO.println s!"lake test: {total} checks, {failed} failed"
    return if failed == 0 then 0 else 1
  | _ =>
    IO.eprintln "usage: safehouseTest [conform]"
    return 2
