import PkgGuard.Shim

/-!
# Observed unshimmed installs

Handles the `pkg-guard observe` batch command invoked via `/run/safehouse/gateway.sock` ->
`safehouse-batch.socket` when the split-UID `User=safehouse` `pkg-guard-watch` timer sees an
unshimmed package-manager install in `traffic-sniffer`.

Rules:
- Definite OSV MAL hit (`all` or matching `version`) -> **High** `pkg.installed` finding.
- Unpinned OSV MAL hit (`unpinned`) -> **Medium** `pkg.installed` finding.
- No OSV hit with `origin = agent` -> **Medium** `pkg.installed` finding.
- No OSV hit with `origin ≠ agent` -> ignored (no finding written).

Command lines, URLs, and host paths are never accepted, stored, or emitted. Findings are
deduplicated atomically by `finding_info.uid` under `LOCK_EX` so overlapping poll windows and
retries are idempotent.
-/

namespace PkgGuard.Observe

open Lean (Json ToJson toJson)
open System (FilePath)
open Std (HashSet)
open Safehouse.Ocsf (Severity)

def ruleInstalled : String := "pkg.installed"

/-- Process origin as reported by `traffic-sniffer`'s `unmapped.sniff.origin`. -/
inductive Origin where
  | agent
  | human
  | program
  | unknown
  deriving DecidableEq, Repr, Inhabited

def Origin.toWire : Origin → String
  | .agent => "agent"
  | .human => "human"
  | .program => "program"
  | .unknown => "unknown"

def Origin.ofWire? : String → Option Origin
  | "agent" => some .agent
  | "human" => some .human
  | "program" => some .program
  | "unknown" => some .unknown
  | _ => none

theorem Origin.ofWire_toWire (o : Origin) : ofWire? o.toWire = some o := by cases o <;> rfl

/-- Strictly validated observation input (zero command line, URL, or host path). -/
structure Input where
  processUid : String
  observedAt : Time
  tool : String
  command : String
  eco : Ecosystem
  name : String
  requested : String
  exact : Bool
  origin : Origin
  pid : Nat
  deriving Repr

/-! ## Strict parameter validation (mirrors `safehouse.module.toml` `[commands.observe]`) -/

def isLowerHex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Canonical lowercase UUID (`8-4-4-4-12`). -/
def validUuid (s : String) : Bool :=
  let cs := s.toList
  cs.length == 36 &&
    (cs.zipIdx 0).all fun (c, i) =>
      if i == 8 || i == 13 || i == 18 || i == 23 then c == '-' else isLowerHex c

def validTool (s : String) : Bool := Shim.tools.contains s

def validCommand (s : String) : Bool :=
  let cs := s.toList
  match cs with
  | [] => false
  | first :: rest =>
    'a' ≤ first && first ≤ 'z' && cs.length ≤ 32 &&
      rest.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == ' ' || c == '-'

private def isAsciiAlnum (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')

private def pkgStartChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '_'

private def pkgBodyChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '.' || c == '_' || c == '~' || c == '-'

private def scopeBodyChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '.' || c == '_' || c == '-'

/-- Valid registry package name for npm (with optional `@scope/`), PyPI, or crates.io.
Refuses paths, URLs, whitespace, colons, control/bidi chars, and leading hyphens. -/
def validPackageName (eco : Ecosystem) (name : String) : Bool :=
  if name.isEmpty || name.length > 256 || !cleanText name || Shim.notRegistryName name ||
      name.contains ':' || name.any Char.isWhitespace then
    false
  else if eco == .npm && name.startsWith "@" then
    match (name.drop 1).toString.splitOn "/" with
    | [scope, pkg] =>
      match scope.toList, pkg.toList with
      | s0 :: sr, p0 :: pr =>
        scope.length ≤ 128 && pkg.length ≤ 214 &&
          pkgStartChar s0 && sr.all scopeBodyChar &&
          pkgStartChar p0 && pr.all pkgBodyChar
      | _, _ => false
    | _ => false
  else if name.contains '/' then
    false
  else
    match name.toList with
    | p0 :: pr => name.length ≤ 214 && pkgStartChar p0 && pr.all pkgBodyChar
    | [] => false

/-- Supported ecosystems for install observations (`npm`, `pypi`, `crates.io`). -/
def observeEcosystem? : String → Option Ecosystem
  | "npm" => some .npm
  | "pypi" => some .pypi
  | "crates.io" => some .cratesIo
  | _ => none

/-- Parses `<ecosystem>/<name>` as passed by `[commands.observe]` `--package`. -/
def parsePackageParam (s : String) : Except String (Ecosystem × String) :=
  match s.splitOn "/" with
  | ecoStr :: rest@(_ :: _) =>
    match observeEcosystem? ecoStr with
    | none => .error "package ecosystem must be npm, pypi, or crates.io"
    | some eco =>
      let name := "/".intercalate rest
      if validPackageName eco name then .ok (eco, name)
      else .error "package name is not a valid registry package"
  | _ => .error "package must be <ecosystem>/<name>"

def formatPackageParam (eco : Ecosystem) (name : String) : String :=
  eco.keyPrefix ++ "/" ++ name

/-- Whether a cleaned version token pins a single exact release. -/
def isExactPin (eco : Ecosystem) (v : String) : Bool :=
  if v.isEmpty then false
  else match eco with
    | .npm => Shim.exactSemver v
    | .cratesIo => Shim.exactSemver v && !v.startsWith "v"
    | .pypi =>
      !v.any fun c =>
        c == '=' || c == '<' || c == '>' || c == '~' || c == ',' ||
          c == ';' || c == '*' || c == '(' || c == ')'
    | .go | .ubuntu => false

def validVersionToken (v : String) : Bool :=
  !v.isEmpty && v.length ≤ 256 && cleanText v && !Shim.remoteSpecifier v &&
    v.all fun c => 0x21 ≤ c.toNat && c.toNat ≤ 0x7e && c != '/' && c != ':' && c != '@'

/-- Parses `none` or `pin:<version>` as passed by `[commands.observe]` `--version`. -/
def parseVersionParam (eco : Ecosystem) (s : String) : Except String (String × Bool) :=
  if s == "none" then
    .ok ("", false)
  else if s.startsWith "pin:" then
    let v := (s.drop 4).toString
    if !validVersionToken v then
      .error "version must be printable non-whitespace without URL/path separators"
    else
      let exact := isExactPin eco v
      let normalized := if exact && (eco == .npm || eco == .cratesIo) then Shim.trimExact v else v
      .ok (normalized, exact)
  else
    .error "version must be none or pin:<version>"

/-- Formats a `Request`'s version into the strict `none | pin:<ver>` gateway parameter form,
dropping any remote/URL/hostile/whitespace version text. -/
def formatVersionParam (r : Request) : String :=
  if validVersionToken r.version then "pin:" ++ r.version else "none"

/-- Parses all required `[commands.observe]` CLI parameters into a validated `Input`. -/
def parseInput (processUid observedAtStr tool command pkgParam verParam originStr pidStr : String) :
    Except String Input := do
  unless validUuid processUid do throw "invalid process_uid"
  unless observedAtStr.endsWith "Z" do throw "observed_at must be UTC with Z suffix"
  let some observedAt := Time.parse? observedAtStr | throw "invalid observed_at timestamp"
  unless validTool tool do throw "invalid tool"
  unless validCommand command do throw "invalid command"
  let (eco, name) ← parsePackageParam pkgParam
  let (requested, exact) ← parseVersionParam eco verParam
  let some origin := Origin.ofWire? originStr | throw "invalid origin"
  if pidStr.isEmpty || pidStr.length > 10 || !pidStr.all Char.isDigit then
    throw "invalid pid"
  let some pid := pidStr.toNat? | throw "invalid pid"
  return { processUid, observedAt, tool, command, eco, name, requested, exact, origin, pid }

/-! ## Pure decision and theorems -/

/-- Outcome of evaluating one observed unshimmed install. -/
inductive Outcome where
  | ignore
  | raise (severity : Severity) (kind : MatchKind) (malIds : List String)
  deriving DecidableEq, Repr

/-- Decides whether an observed unshimmed install raises a finding and at what severity:
- Definite OSV MAL hit (`all` or `version`) -> `High` (`4`)
- Unpinned OSV MAL hit (`unpinned`) -> `Medium` (`3`)
- No OSV hit + `origin = agent` -> `Medium` (`3`, `match = miss`, `malIds = []`)
- No OSV hit + `origin ≠ agent` -> ignored. -/
def decide (hit? : Option Hit) (origin : Origin) : Outcome :=
  match hit? with
  | some h =>
    let sev : Severity := if h.kind.definite then .high else .medium
    .raise sev h.kind (h.entries.map (·.id))
  | none =>
    match origin with
    | .agent => .raise .medium .miss []
    | .human | .program | .unknown => .ignore

/-- Definite OSV MAL hits always raise a High finding, regardless of process origin. -/
theorem decide_osv_definite_high (h : Hit) (origin : Origin) (hd : h.kind.definite = true) :
    decide (some h) origin = .raise .high h.kind (h.entries.map (·.id)) := by
  simp [decide, hd]

/-- Unpinned OSV MAL hits raise a Medium finding. -/
theorem decide_osv_unpinned_medium (h : Hit) (origin : Origin) (hu : h.kind = .unpinned) :
    decide (some h) origin = .raise .medium .unpinned (h.entries.map (·.id)) := by
  simp [decide, hu, MatchKind.definite]

/-- Agent-origin unshimmed installs without an OSV hit raise a Medium finding. -/
theorem decide_agent_unshimmed_medium :
    decide none .agent = .raise .medium .miss [] := rfl

/-- Clean unshimmed installs from non-agent origins raise no finding. -/
theorem decide_clean_non_agent_ignore (origin : Origin) (hne : origin ≠ .agent) :
    decide none origin = .ignore := by
  cases origin <;> simp_all [decide]

/-! ## Finding construction -/

/-- Stable finding UID: distinct per installing process (`process_uid`), package, requested
version, and MAL IDs (or `"unshimmed"` namespace when no OSV hit). -/
def findingUid (inp : Input) (malIds : List String) : String :=
  if malIds.isEmpty then
    uidOf ["unshimmed", inp.eco.key inp.name, inp.requested, inp.processUid]
  else
    uidOf ([inp.eco.key inp.name, inp.requested] ++ malIds ++ [inp.processUid])

/-- Fixed per-rule next step for observed findings (zero captured data, no `/`, `@`, or digits). -/
def nextStep : MatchKind → String
  | .all | .version => "Remove the package and inspect the process in traffic-sniffer"
  | .unpinned => "Check the installed version against affected ones and inspect the process in traffic-sniffer"
  | .miss => "Inspect the agent process in traffic-sniffer and route installs through the pkg-guard shims"

#guard [MatchKind.all, .version, .unpinned, .miss].all (Shim.fixedWords ∘ nextStep)

def Input.request (inp : Input) : Request :=
  { eco := inp.eco.keyPrefix, name := inp.name, version := inp.requested, exact := inp.exact }

def pkgJson (inp : Input) (kind : MatchKind) (malIds : List String) : Json :=
  Json.mkObj
    [ ("tool", Json.str inp.tool), ("command", Json.str inp.command),
      ("ecosystem", Json.str inp.eco.keyPrefix), ("name", Json.str inp.name),
      ("requested", Json.str inp.requested), ("match", Json.str kind.toWire),
      ("mal_ids", Json.arr (malIds.map Json.str).toArray), ("action", Json.str "observed"),
      ("origin", Json.str inp.origin.toWire) ]

/-- Clamps the sniffer's `observed_at` to `<= now` (UTC) so a future-dated clock-skewed
timestamp never writes a future finding that `Reads.ruleCounts` would drop. -/
def eventTime (observedAt now : Time) : Time :=
  { Time.clamp observedAt now with offset := 0 }

/-- `eventTime` is never after `now`. -/
theorem eventTime_not_after_now (observedAt now : Time) :
    Time.after (eventTime observedAt now) now = false := by
  have h := Time.clamp_not_after observedAt now
  simpa [eventTime, Time.after] using h

/-- Builds the OCSF 2004 Detection Finding for an observed unshimmed install. Clamps the event
timestamp to `<= now` and never stores a command line, URL, or host path. -/
def observedFinding (hostname metadataUid : String) (inp : Input) (now : Time)
    (sev : Severity) (kind : MatchKind) (malIds : List String) (test : Bool) :
    Safehouse.Ocsf.Finding :=
  let eco := inp.eco.keyPrefix
  let uid := findingUid inp malIds
  let evTime := eventTime inp.observedAt now
  let isMal := !malIds.isEmpty
  let title :=
    if isMal then s!"Known-malicious {eco} package installed outside the shims: {inp.name}"
    else s!"Agent installed {eco} package outside the shims: {inp.name}"
  let msg :=
    if !isMal then
      s!"Agent ran unshimmed {inp.tool} {inp.command} for {eco} package {inp.name}"
    else if kind == .unpinned then
      s!"{eco} package {inp.name} was installed with {inp.tool} {inp.command} outside the pkg-guard shims without a pinned version: some versions are known-malicious"
    else
      s!"Known-malicious {eco} package {inp.name} was installed with {inp.tool} {inp.command} outside the pkg-guard shims"
  let types := if isMal then #["malicious-package"] else #["unshimmed-install"]
  let malwareExtra :=
    if isMal then
      [("malware", Json.arr (malIds.map fun id => Json.mkObj
        [ ("uid", Json.str id), ("name", Json.str (eco ++ "/" ++ inp.name)),
          ("classification_ids", Json.arr #[toJson (0 : Nat)]),
          ("provider", Json.str "OSV (ossf/malicious-packages)") ]).toArray)]
    else []
  { header := {
      metadata := Audit.metadata metadataUid now (if test then some #[Safehouse.Ocsf.Label.test] else none)
      activityId := some Events.activityCreate, categoryUid := some 2,
      typeUid := some (Safehouse.Ocsf.typeUid Safehouse.Ocsf.detectionFinding Events.activityCreate),
      severity := some sev,
      time := some (Audit.millis evTime), timeDt := some evTime.format,
      message := some msg,
      device := some { typeId := 2, hostname := some hostname },
      actor := some { process := some { pid := some inp.pid, uid := some inp.processUid, name := some inp.tool } } }
    info := {
      analytic := { typeId := 1, uid := ruleInstalled, name := some "Unshimmed package install" },
      uid := some uid, title := some title, types := some types }
    status := some .new
    isAlert := some true
    remediation := some { desc := some (nextStep kind) }
    extra := malwareExtra ++ [("unmapped", Json.mkObj [("pkg", pkgJson inp kind malIds)])] }

/-- Every observed finding's `time` and `time_dt` are clamped to `<= now`. -/
theorem observedFinding_time_clamped (hostname metadataUid : String) (inp : Input) (now : Time)
    (sev : Severity) (kind : MatchKind) (malIds : List String) (test : Bool) :
    (observedFinding hostname metadataUid inp now sev kind malIds test).header.time =
      some (Audit.millis (eventTime inp.observedAt now)) ∧
    (observedFinding hostname metadataUid inp now sev kind malIds test).header.timeDt =
      some (eventTime inp.observedAt now).format ∧
    Time.after (eventTime inp.observedAt now) now = false :=
  ⟨rfl, rfl, eventTime_not_after_now inp.observedAt now⟩

/-- Every observed finding carries the `pkg.installed` rule key. -/
theorem observedFinding_rule_installed (hostname metadataUid : String) (inp : Input) (now : Time)
    (sev : Severity) (kind : MatchKind) (malIds : List String) (test : Bool) :
    (observedFinding hostname metadataUid inp now sev kind malIds test).info.analytic.uid =
      ruleInstalled := rfl

/-- An observed finding's `actor.process` never carries `extra` fields (such as `cmd_line`). -/
theorem observedFinding_process_no_extra (hostname metadataUid : String) (inp : Input) (now : Time)
    (sev : Severity) (kind : MatchKind) (malIds : List String) (test : Bool) :
    (observedFinding hostname metadataUid inp now sev kind malIds test).header.actor =
      some { process := some { pid := some inp.pid, uid := some inp.processUid, name := some inp.tool, extra := [] } } := rfl

/-- An agent-origin unshimmed finding without OSV hits never gets a `test` label from `isTest`. -/
theorem observedFinding_unshimmed_no_test (hostname metadataUid : String) (inp : Input) (now : Time)
    (listed : HashSet String) :
    (observedFinding hostname metadataUid inp now .medium .miss []
      (Shim.isTest listed [] none)).header.metadata.labels = none := by
  simp [observedFinding, Audit.metadata, Shim.isTest]

/-! ## Execution (`pkg-guard observe`) -/

/-- Evaluates one validated observation against the local malicious-package index and, if it
raises a finding, deduplicates and appends one OCSF 2004 event to `events.jsonl` under `LOCK_EX`.
Fails closed (exits non-zero without host paths, secrets, or command lines) when `index.tsv` is
missing or unreadable so `watch` keeps its cursor and retries on the next pass. -/
def run (dir : FilePath) (inp : Input) : IO Unit := do
  let index := Store.indexPath dir
  let key := inp.eco.key inp.name
  unless ← index.pathExists do
    throw (IO.userError "observe: malicious-package index is missing (run pkg-guard update)")
  let entries ←
    try
      let m ← Lookup.entriesFor index (HashSet.emptyWithCapacity.insert key)
      pure (m.getD key [])
    catch _ =>
      throw (IO.userError "observe: malicious-package index is unreadable")
  match decide (hit inp.request entries) inp.origin with
  | .ignore =>
    IO.println "ignored"
  | .raise sev kind malIds =>
    Store.makeDirs dir
    let listed ← Shim.readTestRecords dir
    let test := Shim.isTest listed malIds none
    let now ← Time.now
    let host ← Audit.hostname
    let uid := findingUid inp malIds
    let finding := observedFinding host (← Audit.uuid7 (Audit.millis now)) inp now sev kind malIds test
    let appended ← Events.appendIfAbsent (Events.eventsPath dir) uid (toJson finding)
    if appended then
      IO.println s!"recorded {uid}"
    else
      IO.println s!"duplicate {uid}"

#guard validUuid "f179c67f-d4a1-541e-9166-2e70e8ddfe30" &&
  !validUuid "F179c67f-d4a1-541e-9166-2e70e8ddfe30" &&
  !validUuid "not-a-uuid"
#guard (parsePackageParam "npm/@scope/pkg-guard-test-mal").isOk &&
  (parsePackageParam "pypi/pkg_guard_test").isOk &&
  (parsePackageParam "crates.io/pkg-guard-test-crate").isOk &&
  !(parsePackageParam "npm/https://example.invalid/a.tgz").isOk &&
  !(parsePackageParam "npm/-evil").isOk &&
  !(parsePackageParam "ruby/evil").isOk
#guard (parseVersionParam .npm "none").toOption == some ("", false) &&
  (parseVersionParam .npm "pin:1.2.3").toOption == some ("1.2.3", true) &&
  (parseVersionParam .npm "pin:^1.2.3").toOption == some ("^1.2.3", false) &&
  !(parseVersionParam .npm "pin:https://mirror.invalid/x.tgz").isOk &&
  !(parseVersionParam .npm "1.2.3").isOk

end PkgGuard.Observe
