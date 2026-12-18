module

public import Safehouse.Ocsf
public import Std.Data.HashSet

/-!
A daemon's `GET /status`, a batch tool's `status --json`, `healthz`, the per-rule counts and
the coverage signals. A module's `state` is a function of its own health and its signals: a
module past a limit cannot say it is healthy.
-/

@[expose] public section

namespace Safehouse.Status

open Lean (Json JsonNumber FromJson ToJson toJson fromJson?)
open Safehouse.Ocsf (Severity)
open Safehouse.Redact (Redacted Redactor)

/-- A natural number, or `none` for unknown. Unknown is null on the wire, never 0. -/
abbrev Count := Option Nat

/-- A signal's unit. A ratio is a share from 0 to 1. -/
inductive SignalUnit where
  | count | perMinute | ratio | seconds
  deriving Repr, DecidableEq

def SignalUnit.all : List SignalUnit := [.count, .perMinute, .ratio, .seconds]

theorem SignalUnit.mem_all (x : SignalUnit) : x ∈ SignalUnit.all := by cases x <;> decide

def SignalUnit.toWire : SignalUnit → String
  | .count => "count" | .perMinute => "per_minute" | .ratio => "ratio" | .seconds => "seconds"

def SignalUnit.ofWire? : String → Option SignalUnit
  | "count" => some .count | "per_minute" => some .perMinute | "ratio" => some .ratio
  | "seconds" => some .seconds | _ => none

theorem SignalUnit.ofWire_toWire (x : SignalUnit) : ofWire? x.toWire = some x := by cases x <;> rfl

instance : ToJson SignalUnit := ⟨fun x => toJson x.toWire⟩
instance : FromJson SignalUnit := ⟨closedFromJson "signal unit" SignalUnit.ofWire?⟩

/-- A number as the wire wrote it, with a bounded exponent. -/
def boundedNumber (n : JsonNumber) : Except String JsonNumber :=
  if n.exponent ≤ Num.maxExponent then .ok n else .error "number has too many decimals"

/-- One coverage signal: how much of its input the module sees. `limit` is the highest
healthy value. `value` is `none` when it is not known. -/
structure Signal where
  name : String
  value : Option JsonNumber
  limit : JsonNumber
  unit : SignalUnit
  extra : Fields := []

def Signal.codec : Codec Signal where
  known := ["name", "value", "limit", "unit"]
  read f extra := do
    let value : Option JsonNumber ← need f "value"
    let limit : JsonNumber ← need f "limit"
    return {
      name := ← need f "name", value := ← value.mapM boundedNumber,
      limit := ← boundedNumber limit, unit := ← need f "unit", extra }
  write x := put "name" x.name ++ put "value" x.value ++ put "limit" x.limit ++ put "unit" x.unit
  extra x := x.extra

instance : FromJson Signal := ⟨Signal.codec.decode⟩
instance : ToJson Signal := ⟨Signal.codec.encode⟩

/-- Whether the value is known and over the limit. -/
def Signal.over (s : Signal) : Bool :=
  match s.value with
  | some v => !decide (Num.le v s.limit)
  | none => false

/-- **A signal is healthy exactly when `value ≤ limit`; an unknown value is never over.** -/
theorem healthy_iff_le_limit (s : Signal) :
    s.over = false ↔ ∀ v, s.value = some v → Num.le v s.limit := by
  unfold Signal.over
  cases h : s.value <;> simp

/-- The names of the signals over their limits. -/
def overNames (coverage : Array Signal) : List String :=
  (coverage.toList.filter Signal.over).map (·.name)

/-- The names of the signals over their limits joined with `; `, the separator of a reason's
parts; `none` when none is. -/
def coverageReason (coverage : Array Signal) : Option String :=
  match overNames coverage with
  | [] => none
  | names => some ("; ".intercalate names)

def hasDupSignalName (coverage : Array Signal) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  for s in coverage do
    if seen.contains s.name then return true
    seen := seen.insert s.name
  return false

def partSetOf (text : String) : Std.HashSet String :=
  (text.splitOn "; ").foldl (init := {}) Std.HashSet.insert

/-- The coverage clause the schema cannot check: names are unique, and a signal over its
limit needs a state that is not healthy and its name as one of the reason's parts. -/
def coverageProblem (healthy : Bool) (reason : Option String) (coverage : Array Signal) :
    Option String :=
  if hasDupSignalName coverage then some "coverage: a signal is listed twice"
  else
    let overs := overNames coverage
    if overs.isEmpty then none
    else if healthy then some "coverage: a signal is over its limit but the state is healthy"
    else
      let partSet := (reason.map partSetOf).getD {}
      if overs.all partSet.contains then none
      else some "coverage: a signal is over its limit but the reason does not name it"

/-- Like `coverageProblem`, naming the duplicate or over-limit signal and the wire state.
Signal names and states are schema-validated identifiers, never captured data. -/
def coverageError (healthy : Bool) (state : String) (reason : Option String)
    (coverage : Array Signal) : Option String := Id.run do
  let partSet := (reason.map partSetOf).getD {}
  let mut seen : Std.HashSet String := {}
  for s in coverage do
    if seen.contains s.name then
      return some s!"coverage: {s.name} is listed twice"
    seen := seen.insert s.name
    if !s.over then
      continue
    if healthy then
      return some s!"coverage: {s.name} is over its limit but the state is {state}"
    if !partSet.contains s.name then
      return some s!"coverage: {s.name} is over its limit but the reason does not name it"
  return none

/-- Synthetic fixture recall for one rule: how many of the rule's fixtures fired.
`fixtures ≥ 1`, `fired ≤ fixtures`, and each `rule` appears at most once in a status's
`fixture_recall` list (`fixtureRecallProblem` and `fixtureRecallError` check these).
Holds rule keys, counts and optional UTC timestamps only, never captured data. -/
structure FixtureRecall where
  rule : String
  fired : Nat
  fixtures : Nat
  checkedAt : Option String := none
  extra : Fields := []

def FixtureRecall.valid (r : FixtureRecall) : Bool :=
  Safehouse.validFixtureRecallCounts r.fired r.fixtures

def FixtureRecall.ratio? (r : FixtureRecall) : Option Float :=
  Safehouse.fixtureRecallRatio? r.fired r.fixtures

theorem FixtureRecall.valid_iff (r : FixtureRecall) :
    r.valid = true ↔ 1 ≤ r.fixtures ∧ r.fired ≤ r.fixtures :=
  Safehouse.validFixtureRecallCounts_iff r.fired r.fixtures

theorem FixtureRecall.ratio_isSome_iff (r : FixtureRecall) :
    r.ratio?.isSome = true ↔ 1 ≤ r.fixtures ∧ r.fired ≤ r.fixtures :=
  Safehouse.fixtureRecallRatio_isSome_iff r.fired r.fixtures

def FixtureRecall.codec : Codec FixtureRecall where
  known := ["rule", "fired", "fixtures", "checked_at"]
  read f extra := return {
    rule := ← need f "rule", fired := ← need f "fired", fixtures := ← need f "fixtures",
    checkedAt := ← may f "checked_at", extra }
  write x := put "rule" x.rule ++ put "fired" x.fired ++ put "fixtures" x.fixtures
    ++ putMay "checked_at" x.checkedAt
  extra x := x.extra

instance : FromJson FixtureRecall := ⟨FixtureRecall.codec.decode⟩
instance : ToJson FixtureRecall := ⟨FixtureRecall.codec.encode⟩

def hasDupRecallRule (rows : Array FixtureRecall) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  for r in rows do
    if seen.contains r.rule then return true
    seen := seen.insert r.rule
  return false

/-- The fixture-recall clause the schema cannot check: rule keys are unique, `fixtures ≥ 1`,
and `fired ≤ fixtures`. -/
def fixtureRecallProblem (rows : Array FixtureRecall) : Option String :=
  if hasDupRecallRule rows then some "fixture_recall: a rule is listed twice"
  else if rows.toList.any (fun r => r.fixtures == 0) then some "fixture_recall: fixtures must be at least 1"
  else if rows.toList.any (fun r => decide (r.fired > r.fixtures)) then some "fixture_recall: fired exceeds fixtures"
  else none

/-- Like `fixtureRecallProblem`, naming the offending rule key and counts. Rule keys are
schema-validated identifiers, never captured data. -/
def fixtureRecallError (rows : Array FixtureRecall) : Option String := Id.run do
  let mut seen : Std.HashSet String := {}
  for r in rows do
    if seen.contains r.rule then
      return some s!"fixture_recall: {r.rule} is listed twice"
    seen := seen.insert r.rule
    if r.fixtures == 0 then
      return some s!"fixture_recall: {r.rule} has fixtures 0 (minimum 1)"
    if r.fired > r.fixtures then
      return some s!"fixture_recall: {r.rule} has fired ({r.fired}) > fixtures ({r.fixtures})"
  return none

/-- **Every row in a valid `fixture_recall` list has `1 ≤ fixtures` and `fired ≤ fixtures`.** -/
theorem fixtureRecallProblem_none_bounds (rows : Array FixtureRecall)
    (hok : fixtureRecallProblem rows = none) :
    ∀ r ∈ rows.toList, 1 ≤ r.fixtures ∧ r.fired ≤ r.fixtures := by
  unfold fixtureRecallProblem at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · rename_i _ hnoZero hnoOver
        intro r hmem
        have hnz : r.fixtures ≠ 0 := by
          intro hz
          have : rows.toList.any (fun x => x.fixtures == 0) = true :=
            List.any_eq_true.mpr ⟨r, hmem, by simp [hz]⟩
          exact hnoZero this
        have hle : r.fired ≤ r.fixtures := by
          cases Nat.lt_or_ge r.fixtures r.fired with
          | inl hgt =>
            have : rows.toList.any (fun x => decide (x.fired > x.fixtures)) = true :=
              List.any_eq_true.mpr ⟨r, hmem, by simp [hgt]⟩
            exact absurd this hnoOver
          | inr hle => exact hle
        exact ⟨Nat.pos_of_ne_zero hnz, hle⟩

/-- **A row with `fixtures = 0` is always rejected by `fixtureRecallProblem`.** -/
theorem fixtureRecallProblem_of_zero (rows : Array FixtureRecall) (r : FixtureRecall)
    (hmem : r ∈ rows.toList) (hzero : r.fixtures = 0) :
    (fixtureRecallProblem rows).isSome = true := by
  unfold fixtureRecallProblem
  split
  · rfl
  · have hz : rows.toList.any (fun x => x.fixtures == 0) = true :=
      List.any_eq_true.mpr ⟨r, hmem, by simp [hzero]⟩
    simp [hz]

/-- **A row with `fired > fixtures` is always rejected by `fixtureRecallProblem`.** -/
theorem fixtureRecallProblem_of_over (rows : Array FixtureRecall) (r : FixtureRecall)
    (hmem : r ∈ rows.toList) (hover : r.fired > r.fixtures) :
    (fixtureRecallProblem rows).isSome = true := by
  unfold fixtureRecallProblem
  split
  · rfl
  · split
    · rfl
    · have ho : rows.toList.any (fun x => decide (x.fired > x.fixtures)) = true :=
        List.any_eq_true.mpr ⟨r, hmem, by simp [hover]⟩
      simp [ho]

/-- A reason's text, or a fixed word when a state that is not healthy has none. -/
def orUnstated (healthy : Bool) (text : String) : Option String :=
  if text != "" then some text
  else if healthy then none
  else some "unstated"

theorem orUnstated_unhealthy (text : String) : ∃ r, orUnstated false text = some r ∧ r ≠ "" := by
  unfold orUnstated
  by_cases h : text = ""
  · exact ⟨"unstated", by simp [h], by decide⟩
  · exact ⟨text, by simp [h], h⟩

/-- What a reader shows as the reason: what the module stated, with the name of each signal
over its limit that it did not state. A state that is not healthy always has one. -/
def explain (healthy : Bool) (stated : Option String) (coverage : Array Signal) : Option String :=
  let said := stated.getD ""
  let partSet := partSetOf said
  let missing := (overNames coverage).filter (!partSet.contains ·)
  orUnstated healthy ("; ".intercalate ((if said.isEmpty then [] else [said]) ++ missing))

/-- What goes on the wire as `reason`: the stated key as it came, unless a signal over its
limit is missing from it. -/
def wireReason (stated : Option (Option String)) (coverage : Array Signal) :
    Option (Option String) :=
  let said := stated.join
  let partSet := partSetOf (said.getD "")
  if (overNames coverage).all partSet.contains then stated
  else some (explain true said coverage)

/-- A daemon's own health, before its signals. -/
inductive DaemonOwn where
  | starting | ok | degraded | down
  deriving Repr, DecidableEq

def DaemonOwn.all : List DaemonOwn := [.starting, .ok, .degraded, .down]

theorem DaemonOwn.mem_all (x : DaemonOwn) : x ∈ DaemonOwn.all := by cases x <;> decide

def DaemonOwn.toWire : DaemonOwn → String
  | .starting => "starting" | .ok => "ok" | .degraded => "degraded" | .down => "down"

def DaemonOwn.ofWire? : String → Option DaemonOwn
  | "starting" => some .starting | "ok" => some .ok | "degraded" => some .degraded
  | "down" => some .down | _ => none

theorem DaemonOwn.ofWire_toWire (x : DaemonOwn) : ofWire? x.toWire = some x := by cases x <;> rfl

def DaemonOwn.healthy : DaemonOwn → Bool
  | .starting | .ok => true
  | .degraded | .down => false

instance : ToJson DaemonOwn := ⟨fun x => toJson x.toWire⟩
instance : FromJson DaemonOwn := ⟨closedFromJson "state" DaemonOwn.ofWire?⟩

/-- A batch tool's own health, before its signals. -/
inductive BatchOwn where
  | idle | running | waiting | degraded | failed
  deriving Repr, DecidableEq

def BatchOwn.all : List BatchOwn := [.idle, .running, .waiting, .degraded, .failed]

theorem BatchOwn.mem_all (x : BatchOwn) : x ∈ BatchOwn.all := by cases x <;> decide

def BatchOwn.toWire : BatchOwn → String
  | .idle => "idle" | .running => "running" | .waiting => "waiting" | .degraded => "degraded"
  | .failed => "failed"

def BatchOwn.ofWire? : String → Option BatchOwn
  | "idle" => some .idle | "running" => some .running | "waiting" => some .waiting
  | "degraded" => some .degraded | "failed" => some .failed | _ => none

theorem BatchOwn.ofWire_toWire (x : BatchOwn) : ofWire? x.toWire = some x := by cases x <;> rfl

def BatchOwn.healthy : BatchOwn → Bool
  | .idle | .running | .waiting => true
  | .degraded | .failed => false

instance : ToJson BatchOwn := ⟨fun x => toJson x.toWire⟩
instance : FromJson BatchOwn := ⟨closedFromJson "state" BatchOwn.ofWire?⟩

inductive AiMode where
  | jev | local | off
  deriving Repr, DecidableEq

def AiMode.all : List AiMode := [.jev, .local, .off]

theorem AiMode.mem_all (x : AiMode) : x ∈ AiMode.all := by cases x <;> decide

def AiMode.toWire : AiMode → String
  | .jev => "jev" | .local => "local" | .off => "off"

def AiMode.ofWire? : String → Option AiMode
  | "jev" => some .jev | "local" => some .local | "off" => some .off | _ => none

theorem AiMode.ofWire_toWire (x : AiMode) : ofWire? x.toWire = some x := by cases x <;> rfl

instance : ToJson AiMode := ⟨fun x => toJson x.toWire⟩
instance : FromJson AiMode := ⟨closedFromJson "ai.mode" AiMode.ofWire?⟩

inductive ProviderState where
  | ok | degraded | down | unused
  deriving Repr, DecidableEq

def ProviderState.all : List ProviderState := [.ok, .degraded, .down, .unused]

theorem ProviderState.mem_all (x : ProviderState) : x ∈ ProviderState.all := by cases x <;> decide

def ProviderState.toWire : ProviderState → String
  | .ok => "ok" | .degraded => "degraded" | .down => "down" | .unused => "unused"

def ProviderState.ofWire? : String → Option ProviderState
  | "ok" => some .ok | "degraded" => some .degraded | "down" => some .down
  | "unused" => some .unused | _ => none

theorem ProviderState.ofWire_toWire (x : ProviderState) : ofWire? x.toWire = some x := by
  cases x <;> rfl

instance : ToJson ProviderState := ⟨fun x => toJson x.toWire⟩
instance : FromJson ProviderState := ⟨closedFromJson "ai.provider_state" ProviderState.ofWire?⟩

structure Store where
  bytes : Count
  events : Count
  extra : Fields := []

def Store.codec : Codec Store where
  known := ["bytes", "events"]
  read f extra := return { bytes := ← need f "bytes", events := ← need f "events", extra }
  write x := put "bytes" x.bytes ++ put "events" x.events
  extra x := x.extra

instance : FromJson Store := ⟨Store.codec.decode⟩
instance : ToJson Store := ⟨Store.codec.encode⟩

/-- A budget's unit: `calls`, `tokens` or `usd`. -/
inductive BudgetUnit where
  | calls | tokens | usd
  deriving Repr, DecidableEq

def BudgetUnit.all : List BudgetUnit := [.calls, .tokens, .usd]

theorem BudgetUnit.mem_all (x : BudgetUnit) : x ∈ BudgetUnit.all := by cases x <;> decide

def BudgetUnit.toWire : BudgetUnit → String
  | .calls => "calls" | .tokens => "tokens" | .usd => "usd"

def BudgetUnit.ofWire? : String → Option BudgetUnit
  | "calls" => some .calls | "tokens" => some .tokens | "usd" => some .usd | _ => none

theorem BudgetUnit.ofWire_toWire (x : BudgetUnit) : ofWire? x.toWire = some x := by cases x <;> rfl

instance : ToJson BudgetUnit := ⟨fun x => toJson x.toWire⟩
instance : FromJson BudgetUnit := ⟨closedFromJson "budget.unit" BudgetUnit.ofWire?⟩

/-- A budget's window: `minute`, `day` or `run`. -/
inductive BudgetWindow where
  | minute | day | run
  deriving Repr, DecidableEq

def BudgetWindow.all : List BudgetWindow := [.minute, .day, .run]

theorem BudgetWindow.mem_all (x : BudgetWindow) : x ∈ BudgetWindow.all := by cases x <;> decide

def BudgetWindow.toWire : BudgetWindow → String
  | .minute => "minute" | .day => "day" | .run => "run"

def BudgetWindow.ofWire? : String → Option BudgetWindow
  | "minute" => some .minute | "day" => some .day | "run" => some .run | _ => none

theorem BudgetWindow.ofWire_toWire (x : BudgetWindow) : ofWire? x.toWire = some x := by
  cases x <;> rfl

instance : ToJson BudgetWindow := ⟨fun x => toJson x.toWire⟩
instance : FromJson BudgetWindow := ⟨closedFromJson "budget.window" BudgetWindow.ofWire?⟩

structure Budget where
  used : Option JsonNumber
  cap : Option JsonNumber
  unit : BudgetUnit
  window : BudgetWindow
  extra : Fields := []

def Budget.codec : Codec Budget where
  known := ["used", "cap", "unit", "window"]
  read f extra := return {
    used := ← need f "used", cap := ← need f "cap", unit := ← need f "unit",
    window := ← need f "window", extra }
  write x := put "used" x.used ++ put "cap" x.cap ++ put "unit" x.unit ++ put "window" x.window
  extra x := x.extra

instance : FromJson Budget := ⟨Budget.codec.decode⟩
instance : ToJson Budget := ⟨Budget.codec.encode⟩

structure Ai where
  mode : AiMode
  providerState : Option ProviderState
  budget : Option Budget
  extra : Fields := []

def Ai.codec : Codec Ai where
  known := ["mode", "provider_state", "budget"]
  read f extra := return {
    mode := ← need f "mode", providerState := ← need f "provider_state",
    budget := ← need f "budget", extra }
  write x := put "mode" x.mode ++ put "provider_state" x.providerState ++ put "budget" x.budget
  extra x := x.extra

instance : FromJson Ai := ⟨Ai.codec.decode⟩
instance : ToJson Ai := ⟨Ai.codec.encode⟩

/-- `GET /status` of a daemon. The state on the wire comes from `state`. Parameterized by `T`
so wire decoding uses `String` (`Daemon`) while outbound status enforces `Redacted` on
`reason` (`RedactedDaemon`). -/
structure DaemonOf (T : Type) where
  contractVersion : String := Safehouse.contractVersion
  module : String
  version : String
  own : DaemonOwn
  /-- The key as stated: absent, null or text. Readers take `reason`. -/
  stated : Option (Option T) := none
  since : String
  lastEventTime : Option String
  counts : List (String × Count)
  drops : Count
  queueDepth : Count
  store : Store
  ai : Ai
  coverage : Option (Array Signal) := none
  fixtureRecall : Option (Array FixtureRecall) := none
  extra : Fields := []

/-- Wire-decoded daemon status. -/
abbrev Daemon := DaemonOf String

/-- Outbound daemon status whose `reason` carries `Redacted` text. -/
abbrev RedactedDaemon := DaemonOf Redacted

/-- How a run ended, or `running` while it runs: `last_run.outcome` and a run's `outcome`. -/
inductive Outcome where
  | succeeded | failed | waiting | cancelled | running
  deriving Repr, DecidableEq

def Outcome.all : List Outcome := [.succeeded, .failed, .waiting, .cancelled, .running]

theorem Outcome.mem_all (x : Outcome) : x ∈ Outcome.all := by cases x <;> decide

def Outcome.toWire : Outcome → String
  | .succeeded => "succeeded" | .failed => "failed" | .waiting => "waiting"
  | .cancelled => "cancelled" | .running => "running"

def Outcome.ofWire? : String → Option Outcome
  | "succeeded" => some .succeeded | "failed" => some .failed | "waiting" => some .waiting
  | "cancelled" => some .cancelled | "running" => some .running | _ => none

theorem Outcome.ofWire_toWire (x : Outcome) : ofWire? x.toWire = some x := by cases x <;> rfl

instance : ToJson Outcome := ⟨fun x => toJson x.toWire⟩
instance : FromJson Outcome := ⟨closedFromJson "outcome" Outcome.ofWire?⟩
instance : ToString Outcome := ⟨Outcome.toWire⟩

/-- `status --json` of a batch tool. -/
structure LastRun where
  id : String
  started : String
  finished : Option String
  outcome : Outcome
  costUsd : Option JsonNumber
  /-- Path of the last-run record on disk. -/
  record : String
  extra : Fields := []

def LastRun.codec : Codec LastRun where
  known := ["id", "started", "finished", "outcome", "cost_usd", "record"]
  read f extra := return {
    id := ← need f "id", started := ← need f "started", finished := ← need f "finished",
    outcome := ← need f "outcome", costUsd := ← need f "cost_usd", record := ← need f "record",
    extra }
  write x := put "id" x.id ++ put "started" x.started ++ put "finished" x.finished
    ++ put "outcome" x.outcome ++ put "cost_usd" x.costUsd ++ put "record" x.record
  extra x := x.extra

instance : FromJson LastRun := ⟨LastRun.codec.decode⟩
instance : ToJson LastRun := ⟨LastRun.codec.encode⟩

structure Waiting where
  what : String
  why : String
  /-- Optional, and null when not known. -/
  count : Option Count := none
  extra : Fields := []

def Waiting.codec : Codec Waiting where
  known := ["what", "why", "count"]
  read f extra := return {
    what := ← need f "what", why := ← need f "why", count := ← may f "count", extra }
  write x := put "what" x.what ++ put "why" x.why ++ putMay "count" x.count
  extra x := x.extra

instance : FromJson Waiting := ⟨Waiting.codec.decode⟩
instance : ToJson Waiting := ⟨Waiting.codec.encode⟩

/-- The label column of findings that have no label. -/
def labelNone : String := "none"

/-- The findings of one rule first raised on one UTC day, at one severity, that carry one
label now. -/
structure RuleCount where
  rule : String
  /-- `YYYY-MM-DD`, UTC. -/
  day : String
  severity : Severity
  /-- One of `Ocsf.Label`, or `labelNone`. -/
  label : String
  count : Nat
  extra : Fields := []

def RuleCount.codec : Codec RuleCount where
  known := ["rule", "day", "severity_id", "label", "count"]
  read f extra := return {
    rule := ← need f "rule", day := ← need f "day", severity := ← need f "severity_id",
    label := ← need f "label", count := ← need f "count", extra }
  write x := put "rule" x.rule ++ put "day" x.day ++ put "severity_id" x.severity
    ++ put "label" x.label ++ put "count" x.count
  extra x := x.extra

instance : FromJson RuleCount := ⟨RuleCount.codec.decode⟩
instance : ToJson RuleCount := ⟨RuleCount.codec.encode⟩

structure BatchOf (T : Type) where
  contractVersion : String := Safehouse.contractVersion
  module : String
  version : String
  own : BatchOwn
  /-- The key as stated: absent, null or text. Readers take `reason`. -/
  stated : Option (Option T) := none
  lastRun : Option LastRun
  waiting : Array Waiting
  ruleCounts : Option (Array RuleCount) := none
  coverage : Option (Array Signal) := none
  fixtureRecall : Option (Array FixtureRecall) := none
  extra : Fields := []

/-- Wire-decoded batch status. -/
abbrev Batch := BatchOf String

/-- Outbound batch status whose `reason` carries `Redacted` text. -/
abbrev RedactedBatch := BatchOf Redacted

/-- One module's status, a daemon's or a batch tool's. -/
inductive ModuleStatus where
  | daemon (d : Daemon)
  | batch (b : Batch)

/-- A module's state: the wire's `state`, of the module's kind. -/
inductive State where
  | daemon (s : DaemonOwn)
  | batch (s : BatchOwn)
  deriving Repr, DecidableEq

def State.healthy : State → Bool
  | .daemon s => s.healthy
  | .batch s => s.healthy

def anyOver (coverage : Option (Array Signal)) : Bool :=
  !(overNames (coverage.getD #[])).isEmpty

def DaemonOf.state {T : Type} (d : DaemonOf T) : DaemonOwn :=
  if d.own.healthy && anyOver d.coverage then .degraded else d.own

def BatchOf.state {T : Type} (b : BatchOf T) : BatchOwn :=
  if b.own.healthy && anyOver b.coverage then .degraded else b.own

abbrev Daemon.state (d : Daemon) : DaemonOwn := DaemonOf.state d
abbrev Batch.state (b : Batch) : BatchOwn := BatchOf.state b

def DaemonOf.known : List String :=
  ["contract_version", "module", "version", "state", "reason", "since", "last_event_time",
   "counts", "drops", "queue_depth", "store", "ai", "coverage", "fixture_recall"]

def DaemonOf.mapText {α β : Type} (f : α → β) (d : DaemonOf α) : DaemonOf β :=
  { contractVersion := d.contractVersion, module := d.module, version := d.version, own := d.own,
    stated := d.stated.map (·.map f), since := d.since, lastEventTime := d.lastEventTime,
    counts := d.counts, drops := d.drops, queueDepth := d.queueDepth, store := d.store, ai := d.ai,
    coverage := d.coverage, fixtureRecall := d.fixtureRecall, extra := d.extra }

/-- Redacts a daemon status for the wire, resolving any missing coverage signal names into
`reason` before redacting. -/
def Daemon.redact (r : Redactor) (d : Daemon) : RedactedDaemon :=
  let resolved := wireReason d.stated (d.coverage.getD #[])
  { contractVersion := d.contractVersion, module := d.module, version := d.version, own := d.own,
    stated := resolved.map (·.map (Redact.redact r)), since := d.since,
    lastEventTime := d.lastEventTime, counts := d.counts, drops := d.drops,
    queueDepth := d.queueDepth, store := d.store, ai := d.ai,
    coverage := d.coverage, fixtureRecall := d.fixtureRecall, extra := d.extra }

def Daemon.codec : Codec Daemon where
  known := DaemonOf.known
  read f extra := do
    let own : DaemonOwn ← need f "state"
    let stated : Option (Option String) ← may f "reason"
    let coverage : Option (Array Signal) ← may f "coverage"
    if let some p := coverageProblem own.healthy stated.join (coverage.getD #[]) then throw p
    let fixtureRecall : Option (Array FixtureRecall) ← may f "fixture_recall"
    if let some p := fixtureRecallProblem (fixtureRecall.getD #[]) then throw p
    let counts ← match f.lookup "counts" with
      | some j => openMapFromJson j
      | none => .error "missing key counts"
    return {
      contractVersion := ← need f "contract_version", module := ← need f "module",
      version := ← need f "version", own, stated, since := ← need f "since",
      lastEventTime := ← need f "last_event_time", counts, drops := ← need f "drops",
      queueDepth := ← need f "queue_depth", store := ← need f "store", ai := ← need f "ai",
      coverage, fixtureRecall, extra }
  write x := put "contract_version" x.contractVersion ++ put "module" x.module
    ++ put "version" x.version ++ put "state" x.state
    ++ putMay "reason" (wireReason x.stated (x.coverage.getD #[])) ++ put "since" x.since
    ++ put "last_event_time" x.lastEventTime ++ [("counts", openMapToJson x.counts)]
    ++ put "drops" x.drops ++ put "queue_depth" x.queueDepth ++ put "store" x.store
    ++ put "ai" x.ai ++ putMay "coverage" x.coverage ++ putMay "fixture_recall" x.fixtureRecall
  extra x := x.extra

def RedactedDaemon.write (x : RedactedDaemon) : Fields :=
  put "contract_version" x.contractVersion ++ put "module" x.module
    ++ put "version" x.version ++ put "state" x.state
    ++ putMay "reason" x.stated ++ put "since" x.since
    ++ put "last_event_time" x.lastEventTime ++ [("counts", openMapToJson x.counts)]
    ++ put "drops" x.drops ++ put "queue_depth" x.queueDepth ++ put "store" x.store
    ++ put "ai" x.ai ++ putMay "coverage" x.coverage ++ putMay "fixture_recall" x.fixtureRecall

def RedactedDaemon.encode (x : RedactedDaemon) : Json :=
  let extras := x.extra.filter fun kv => !DaemonOf.known.contains kv.1
  Json.mkObj (extras ++ x.write)

instance : FromJson Daemon := ⟨Daemon.codec.decode⟩
instance : ToJson Daemon := ⟨Daemon.codec.encode⟩
instance : ToJson RedactedDaemon := ⟨RedactedDaemon.encode⟩

def BatchOf.known : List String :=
  ["contract_version", "module", "version", "state", "reason", "last_run", "waiting",
   "rule_counts", "coverage", "fixture_recall"]

def BatchOf.mapText {α β : Type} (f : α → β) (b : BatchOf α) : BatchOf β :=
  { contractVersion := b.contractVersion, module := b.module, version := b.version, own := b.own,
    stated := b.stated.map (·.map f), lastRun := b.lastRun, waiting := b.waiting,
    ruleCounts := b.ruleCounts, coverage := b.coverage, fixtureRecall := b.fixtureRecall,
    extra := b.extra }

/-- Redacts a batch status for the wire, resolving any missing coverage signal names into
`reason` before redacting. -/
def Batch.redact (r : Redactor) (b : Batch) : RedactedBatch :=
  let resolved := wireReason b.stated (b.coverage.getD #[])
  { contractVersion := b.contractVersion, module := b.module, version := b.version, own := b.own,
    stated := resolved.map (·.map (Redact.redact r)), lastRun := b.lastRun, waiting := b.waiting,
    ruleCounts := b.ruleCounts, coverage := b.coverage, fixtureRecall := b.fixtureRecall,
    extra := b.extra }

def Batch.codec : Codec Batch where
  known := BatchOf.known
  read f extra := do
    let own : BatchOwn ← need f "state"
    let stated : Option (Option String) ← may f "reason"
    let coverage : Option (Array Signal) ← may f "coverage"
    if let some p := coverageProblem own.healthy stated.join (coverage.getD #[]) then throw p
    let fixtureRecall : Option (Array FixtureRecall) ← may f "fixture_recall"
    if let some p := fixtureRecallProblem (fixtureRecall.getD #[]) then throw p
    return {
      contractVersion := ← need f "contract_version", module := ← need f "module",
      version := ← need f "version", own, stated, lastRun := ← need f "last_run",
      waiting := ← need f "waiting", ruleCounts := ← may f "rule_counts", coverage,
      fixtureRecall, extra }
  write x := put "contract_version" x.contractVersion ++ put "module" x.module
    ++ put "version" x.version ++ put "state" x.state
    ++ putMay "reason" (wireReason x.stated (x.coverage.getD #[])) ++ put "last_run" x.lastRun
    ++ put "waiting" x.waiting ++ putMay "rule_counts" x.ruleCounts ++ putMay "coverage" x.coverage
    ++ putMay "fixture_recall" x.fixtureRecall
  extra x := x.extra

def RedactedBatch.write (x : RedactedBatch) : Fields :=
  put "contract_version" x.contractVersion ++ put "module" x.module
    ++ put "version" x.version ++ put "state" x.state
    ++ putMay "reason" x.stated ++ put "last_run" x.lastRun
    ++ put "waiting" x.waiting ++ putMay "rule_counts" x.ruleCounts ++ putMay "coverage" x.coverage
    ++ putMay "fixture_recall" x.fixtureRecall

def RedactedBatch.encode (x : RedactedBatch) : Json :=
  let extras := x.extra.filter fun kv => !BatchOf.known.contains kv.1
  Json.mkObj (extras ++ x.write)

instance : FromJson Batch := ⟨Batch.codec.decode⟩
instance : ToJson Batch := ⟨Batch.codec.encode⟩
instance : ToJson RedactedBatch := ⟨RedactedBatch.encode⟩

namespace ModuleStatus

def state : ModuleStatus → State
  | .daemon d => .daemon d.state
  | .batch b => .batch b.state

def signals : ModuleStatus → Array Signal
  | .daemon d => d.coverage.getD #[]
  | .batch b => b.coverage.getD #[]

def fixtureRecall : ModuleStatus → Array FixtureRecall
  | .daemon d => d.fixtureRecall.getD #[]
  | .batch b => b.fixtureRecall.getD #[]

def stated : ModuleStatus → Option String
  | .daemon d => d.stated.join
  | .batch b => b.stated.join

/-- Why the state is what it is, with every signal over its limit named. -/
def reason (m : ModuleStatus) : Option String :=
  explain m.state.healthy m.stated m.signals

/-- The module's reason passed through `Safehouse.Redact.redact`. -/
def redactedReason (r : Redactor) (m : ModuleStatus) : Option Redacted :=
  m.reason.map (Redact.redact r)

/-- **A module past a limit is not `ok`**, nor any other healthy state. -/
theorem blind_never_ok (m : ModuleStatus) (past : ∃ s ∈ m.signals, s.over = true) :
    m.state.healthy = false := by
  obtain ⟨s, mem, over⟩ := past
  have any : ∀ c : Option (Array Signal), s ∈ c.getD #[] → anyOver c = true := by
    intro c hc
    have : s ∈ c.getD #[] := hc
    have hne : (overNames (c.getD #[])) ≠ [] := by
      simp only [overNames]
      intro h
      have := List.map_eq_nil_iff.mp h
      have := List.filter_eq_nil_iff.mp this s (by simpa using hc)
      simp [over] at this
    simpa [anyOver, List.isEmpty_iff] using hne
  cases m with
  | daemon d =>
    have h := any d.coverage mem
    simp only [state, State.healthy, Daemon.state, DaemonOf.state, h, Bool.and_true]
    cases hown : d.own <;> simp [DaemonOwn.healthy]
  | batch b =>
    have h := any b.coverage mem
    simp only [state, State.healthy, Batch.state, BatchOf.state, h, Bool.and_true]
    cases hown : b.own <;> simp [BatchOwn.healthy]

/-- **A degraded module has a reason**, and so has every other state that is not healthy. -/
theorem degraded_has_reason (m : ModuleStatus) (sick : m.state.healthy = false) :
    ∃ r, m.reason = some r ∧ r ≠ "" := by
  unfold reason
  rw [sick]
  exact orUnstated_unhealthy _

end ModuleStatus

/-- `GET /healthz`. A reason is required on `down`. -/
inductive Health where
  | ok | down
  deriving Repr, DecidableEq

def Health.all : List Health := [.ok, .down]

theorem Health.mem_all (x : Health) : x ∈ Health.all := by cases x <;> decide

def Health.toWire : Health → String
  | .ok => "ok" | .down => "down"

def Health.ofWire? : String → Option Health
  | "ok" => some .ok | "down" => some .down | _ => none

theorem Health.ofWire_toWire (x : Health) : ofWire? x.toWire = some x := by cases x <;> rfl

instance : ToJson Health := ⟨fun x => toJson x.toWire⟩
instance : FromJson Health := ⟨closedFromJson "status" Health.ofWire?⟩

structure HealthzOf (T : Type) where
  status : Health
  reason : Option T := none
  extra : Fields := []

/-- Wire-decoded `/healthz`. -/
abbrev Healthz := HealthzOf String

/-- Outbound `/healthz` whose `reason` carries `Redacted` text. -/
abbrev RedactedHealthz := HealthzOf Redacted

def HealthzOf.known : List String := ["status", "reason"]

def HealthzOf.mapText {α β : Type} (f : α → β) (x : HealthzOf α) : HealthzOf β :=
  { status := x.status, reason := x.reason.map f, extra := x.extra }

def HealthzOf.write {T : Type} [ToJson T] (x : HealthzOf T) : Fields :=
  put "status" x.status ++ putMay "reason" x.reason

def HealthzOf.encode {T : Type} [ToJson T] (x : HealthzOf T) : Json :=
  let extras := x.extra.filter fun kv => !HealthzOf.known.contains kv.1
  Json.mkObj (extras ++ x.write)

def Healthz.redact (r : Redactor) (x : Healthz) : RedactedHealthz :=
  x.mapText (Redact.redact r)

def Healthz.codec : Codec Healthz where
  known := HealthzOf.known
  read f extra := do
    let status : Health ← need f "status"
    let reason : Option String ← may f "reason"
    if reason == some "" then throw "reason is empty"
    if status == .down && reason.isNone then throw "down needs a reason"
    return { status, reason, extra }
  write := HealthzOf.write
  extra x := x.extra

instance : FromJson Healthz := ⟨Healthz.codec.decode⟩
instance {T : Type} [ToJson T] : ToJson (HealthzOf T) := ⟨HealthzOf.encode⟩

theorem HealthzOf.toJson_redacted_eq (x : RedactedHealthz) :
    toJson x = toJson (x.mapText Redacted.toString) := by
  simp only [toJson, HealthzOf.encode, HealthzOf.write, HealthzOf.mapText, put]
  cases x.reason <;> simp [putMay, Redacted.toJson_eq]

end Safehouse.Status
