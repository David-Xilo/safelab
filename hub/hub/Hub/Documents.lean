import Hub.Json
import Hub.Replay

/-!
Typed evaluation and digest documents. Readers default missing legacy fields and ignore unknown
ones; served responses return kept documents as stored.
-/

namespace Hub.Documents

/-- A daily budget a rule can go over. -/
inductive Budget where
  | high
  | medium
  | lowOpen
deriving BEq, Inhabited

def Budget.word : Budget → String
  | .high => "high"
  | .medium => "medium"
  | .lowOpen => "low_open"

/-- Only this program writes these words, so no kept document holds another (plan D38). -/
def Budget.ofWord? : String → Option Budget
  | "high" => some .high
  | "medium" => some .medium
  | "low_open" => some .lowOpen
  | _ => none

/-- Default daily alert budgets and opening policy. -/
structure Budgets where
  highADay : Nat := 1
  mediumADay : Nat := 3
  lowOpen : Nat := 0
  alonePrecision : Float := 0.5
  aloneLabels : Nat := 10

def Budgets.alone (b : Budgets) (real benign : Nat) : Bool :=
  let labels := real + benign
  labels ≥ b.aloneLabels
    && (labels == 0 || Float.ofNat real / Float.ofNat labels ≥ b.alonePrecision)

def Budgets.json (b : Budgets) : Json :=
  .obj #[
    ("high_a_day", .int b.highADay), ("medium_a_day", .int b.mediumADay),
    ("low_open", .int b.lowOpen),
    ("alone_precision", if b.alonePrecision.isFinite then .float b.alonePrecision else .null),
    ("alone_labels", .int b.aloneLabels)]

/-! ## The evaluation -/

structure RuleDay where
  module : String
  rule : String
  raised : Nat := 0
  routine : Nat := 0
  test : Nat := 0
  high : Nat := 0
  medium : Nat := 0
  lowOpen : Nat := 0
  incidentsOpened : Nat := 0
  real : Nat := 0
  benign : Nat := 0
  precision : Option Float := none
  fixtureRecall : Option Float := none
  opensAlone : Bool := false
  over : Array Budget := #[]

def RuleDay.json (r : RuleDay) : Json :=
  .obj #[
    ("module", .str r.module), ("rule", .str r.rule), ("raised", .int r.raised),
    ("routine", .int r.routine), ("test", .int r.test), ("high", .int r.high),
    ("medium", .int r.medium), ("low_open", .int r.lowOpen),
    ("incidents_opened", .int r.incidentsOpened), ("real", .int r.real),
    ("benign", .int r.benign),
    ("precision", match r.precision with | some p => .float p | none => .null),
    ("recall", match r.fixtureRecall with
      | some v => if v.isFinite then .float v else .null
      | none => .null),
    ("opens_alone", .bool r.opensAlone),
    ("over", .arr (r.over.map (.str ·.word)))]

structure ToLabel where
  module : String
  rule : String
  finding : String

def ToLabel.json (t : ToLabel) : Json :=
  .obj #[("module", .str t.module), ("rule", .str t.rule), ("finding", .str t.finding)]

structure Evaluation where
  day : String
  generatedAt : String
  kept : Bool := false
  budgets : Budgets
  rules : Array RuleDay
  overBudget : Nat
  unrated : Nat
  labelThese : Array ToLabel
  /-- The weekly replay's newest run at the day's end and its four cases, fired or missed, and the
  other runs judged in the day (root row 67); none while the replay is not on (plan D46), and then
  the document has no such key. -/
  replay : Option Replay.Standing := none

def Evaluation.json (e : Evaluation) : Json :=
  .obj (#[
    ("day", .str e.day), ("generated_at", .str e.generatedAt), ("kept", .bool e.kept),
    ("budgets", e.budgets.json), ("rules", .arr (e.rules.map RuleDay.json)),
    ("over_budget", .int e.overBudget), ("unrated", .int e.unrated),
    ("label_these", .arr (e.labelThese.map ToLabel.json))]
    ++ (e.replay.map fun r => ("replay", r.json)).toArray)

/-- A rule over a budget on a kept day. -/
structure KeptRule where
  module : String
  rule : String
  raised : Nat
  budgets : Array Budget

/-- What the hub reads back of a kept evaluation. -/
structure KeptEvaluation where
  day : Option String
  generatedAt : Option String
  overBudget : Nat
  over : Array KeptRule

private def text (j : Json) (key : String) : Option String :=
  (j.get? key).bind Json.asStr?

private def KeptRule.read? (r : Json) : Option KeptRule := do
  let words ← (r.get? "over").bind Json.asArr?
  if words.isEmpty then none
  return {
    module := (text r "module").getD ""
    rule := (text r "rule").getD ""
    raised := ((r.get? "raised").bind Json.asU64?).getD 0
    budgets := words.filterMap fun w => w.asStr?.bind Budget.ofWord? }

def KeptEvaluation.read (doc : Json) : KeptEvaluation :=
  { day := text doc "day"
    generatedAt := text doc "generated_at"
    overBudget := ((doc.get? "over_budget").bind Json.asU64?).getD 0
    over := (((doc.get? "rules").bind Json.asArr?).getD #[]).filterMap KeptRule.read? }

/-! ## The digest -/

structure WeekDates where
  start : String
  end' : String
  utcOffset : String

def WeekDates.json (w : WeekDates) : Json :=
  .obj #[("start", .str w.start), ("end", .str w.end'), ("utc_offset", .str w.utcOffset)]

structure IncidentCounts where
  opened : Int
  resolved : Int
  openHigh : Int

def IncidentCounts.json (c : IncidentCounts) : Json :=
  .obj #[("opened", .int c.opened), ("resolved", .int c.resolved), ("open_high", .int c.openHigh)]

/-- Findings by OCSF severity: `unknown` holds 0 and none given, `other` 99. -/
structure BySeverity where
  unknown : Int := 0
  informational : Int := 0
  low : Int := 0
  medium : Int := 0
  high : Int := 0
  critical : Int := 0
  fatal : Int := 0
  other : Int := 0

def BySeverity.add (b : BySeverity) : Option Int → BySeverity
  | some 1 => { b with informational := b.informational + 1 }
  | some 2 => { b with low := b.low + 1 }
  | some 3 => { b with medium := b.medium + 1 }
  | some 4 => { b with high := b.high + 1 }
  | some 5 => { b with critical := b.critical + 1 }
  | some 6 => { b with fatal := b.fatal + 1 }
  | some 99 => { b with other := b.other + 1 }
  | _ => { b with unknown := b.unknown + 1 }

def BySeverity.total (b : BySeverity) : Int :=
  b.unknown + b.informational + b.low + b.medium + b.high + b.critical + b.fatal + b.other

def BySeverity.json (b : BySeverity) : Json :=
  .obj #[
    ("unknown", .int b.unknown), ("informational", .int b.informational), ("low", .int b.low),
    ("medium", .int b.medium), ("high", .int b.high), ("critical", .int b.critical),
    ("fatal", .int b.fatal), ("other", .int b.other)]

structure Findings where
  new : BySeverity := {}
  closed : BySeverity := {}

def Findings.json (f : Findings) : Json :=
  .obj #[("new", f.new.json), ("closed", f.closed.json)]

/-- A count the module does not have is the outer `none`, left out; one the hub could not compute
the inner `none`, `null`. -/
structure ModuleWeek where
  module : String
  code : String
  findings : Option (Option Findings)
  failedRuns : Option (Option Int)
  downSeconds : Int

def ModuleWeek.json (m : ModuleWeek) : Json :=
  .obj (#[("module", .str m.module), ("code", .str m.code)]
    ++ (match m.findings with
        | some f => #[("findings", match f with | some f => f.json | none => .null)]
        | none => #[])
    ++ (match m.failedRuns with
        | some n => #[("failed_runs", .intOrNull n)]
        | none => #[])
    ++ #[("down_seconds", .int m.downSeconds)])

structure Totals where
  new : Option Int
  closed : Option Int

def Totals.json (t : Totals) : Json :=
  .obj #[("new", .intOrNull t.new), ("closed", .intOrNull t.closed)]

structure Changes where
  incidentsOpened : Int
  incidentsResolved : Int
  incidentsOpenHigh : Int
  findingsNew : Option Int
  findingsClosed : Option Int

def Changes.json (c : Changes) : Json :=
  .obj #[
    ("incidents_opened", .int c.incidentsOpened), ("incidents_resolved", .int c.incidentsResolved),
    ("incidents_open_high", .int c.incidentsOpenHigh), ("findings_new", .intOrNull c.findingsNew),
    ("findings_closed", .intOrNull c.findingsClosed)]

structure RuleWeek where
  module : String
  rule : String
  days : Nat := 0
  budgets : Array Budget := #[]

def RuleWeek.json (r : RuleWeek) : Json :=
  .obj #[
    ("module", .str r.module), ("rule", .str r.rule), ("days", .int r.days),
    ("budgets", .arr (r.budgets.map (.str ·.word)))]

structure Digest where
  id : String
  week : WeekDates
  generatedAt : String
  incidents : IncidentCounts
  findings : Totals
  failedRuns : Option Int
  gatewayDownSeconds : Int
  modules : Array ModuleWeek
  changes : Option Changes
  unread : Array String
  rulesOverBudget : Array RuleWeek
  writesRefused : Int

def Digest.json (d : Digest) : Json :=
  .obj #[
    ("id", .str d.id), ("week", d.week.json), ("generated_at", .str d.generatedAt),
    ("incidents", d.incidents.json), ("findings", d.findings.json),
    ("failed_runs", .intOrNull d.failedRuns), ("gateway_down_seconds", .int d.gatewayDownSeconds),
    ("modules", .arr (d.modules.map ModuleWeek.json)),
    ("changes", match d.changes with | some c => c.json | none => .null),
    ("unread", .arr (d.unread.map .str)),
    ("rules_over_budget", .arr (d.rulesOverBudget.map RuleWeek.json)),
    ("writes_refused", .int d.writesRefused)]

/-- What a digest reads of the week before's. -/
structure KeptCounts where
  opened : Option Int
  resolved : Option Int
  openHigh : Option Int
  findingsNew : Option Int
  findingsClosed : Option Int

def KeptCounts.read (doc : Json) : KeptCounts :=
  { opened := doc.int? "/incidents/opened"
    resolved := doc.int? "/incidents/resolved"
    openHigh := doc.int? "/incidents/open_high"
    findingsNew := doc.int? "/findings/new"
    findingsClosed := doc.int? "/findings/closed" }

/-- This week's counts less the week before's: a missing incident count reads as 0, a missing or
`null` findings count gives `null`. -/
def Changes.against (before : KeptCounts) (i : IncidentCounts) (f : Totals) : Changes :=
  let less (now then' : Option Int) : Option Int := do return (← now) - (← then')
  { incidentsOpened := i.opened - before.opened.getD 0
    incidentsResolved := i.resolved - before.resolved.getD 0
    incidentsOpenHigh := i.openHigh - before.openHigh.getD 0
    findingsNew := less f.new before.findingsNew
    findingsClosed := less f.closed before.findingsClosed }

end Hub.Documents
