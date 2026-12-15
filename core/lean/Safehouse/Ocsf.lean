module

public import Safehouse.Json
public import Safehouse.Contract
public import Safehouse.Redact

/-!
The OCSF envelope and the Detection Finding, class 2004. Each record names the keys a
reader branches on; every other OCSF field stays in its extras and goes back on the wire.
-/

@[expose] public section

namespace Safehouse.Ocsf

open Lean (Json FromJson ToJson toJson fromJson?)
open Safehouse.Redact (Redacted Redactor)

-- The labels of a finding, in `metadata.labels`: `benign` and `real` from the user's
-- decision, `routine` and `test` from code when it is raised. The field is open.
namespace Label
def benign : String := "benign"
def real : String := "real"
def routine : String := "routine"
def test : String := "test"
def all : List String := [benign, real, routine, test]
end Label

/-- OCSF `severity_id`. No `Ord`: two severities compare only through `rank?`. -/
inductive Severity where
  | unknown | informational | low | medium | high | critical | fatal | other
  deriving Repr, DecidableEq

def Severity.all : List Severity :=
  [.unknown, .informational, .low, .medium, .high, .critical, .fatal, .other]

theorem Severity.mem_all (s : Severity) : s ∈ Severity.all := by cases s <;> decide

def Severity.id : Severity → Nat
  | .unknown => 0 | .informational => 1 | .low => 2 | .medium => 3 | .high => 4
  | .critical => 5 | .fatal => 6 | .other => 99

def Severity.ofId? : Nat → Option Severity
  | 0 => some .unknown | 1 => some .informational | 2 => some .low | 3 => some .medium
  | 4 => some .high | 5 => some .critical | 6 => some .fatal | 99 => some .other
  | _ => none

theorem Severity.ofId_id (s : Severity) : Severity.ofId? s.id = some s := by cases s <;> rfl

/-- The order of the severities that have one. -/
def Severity.rank? : Severity → Option Nat
  | .unknown | .other => none
  | .informational => some 1 | .low => some 2 | .medium => some 3 | .high => some 4
  | .critical => some 5 | .fatal => some 6

theorem rank_none_iff_unknown_or_other (s : Severity) :
    s.rank? = none ↔ s = .unknown ∨ s = .other := by
  cases s <;> simp [Severity.rank?]

/-- A short word for terminals. -/
def Severity.label : Severity → String
  | .unknown => "unknown" | .informational => "info" | .low => "low" | .medium => "medium"
  | .high => "high" | .critical => "critical" | .fatal => "fatal" | .other => "other"

instance : ToJson Severity := ⟨fun s => toJson s.id⟩
instance : FromJson Severity where
  fromJson? j := do
    let n ← j.getNat?
    match Severity.ofId? n with
    | some s => .ok s
    | none => .error "unknown severity_id"

/-- OCSF `status_id`: a contract's finding is in one of these four. -/
inductive Status where
  | new | inProgress | suppressed | resolved
  deriving Repr, DecidableEq

def Status.all : List Status := [.new, .inProgress, .suppressed, .resolved]

theorem Status.mem_all (s : Status) : s ∈ Status.all := by cases s <;> decide

def Status.id : Status → Nat
  | .new => 1 | .inProgress => 2 | .suppressed => 3 | .resolved => 4

def Status.ofId? : Nat → Option Status
  | 1 => some .new | 2 => some .inProgress | 3 => some .suppressed | 4 => some .resolved
  | _ => none

theorem Status.ofId_id (s : Status) : Status.ofId? s.id = some s := by cases s <;> rfl

instance : ToJson Status := ⟨fun s => toJson s.id⟩
instance : FromJson Status where
  fromJson? j := do
    let n ← j.getNat?
    match Status.ofId? n with
    | some s => .ok s
    | none => .error "unknown status_id"

structure Product where
  name : String
  vendorName : String
  version : String
  extra : Fields := []

def Product.codec : Codec Product where
  known := ["name", "vendor_name", "version"]
  read f extra := return {
    name := ← need f "name", vendorName := ← need f "vendor_name",
    version := ← need f "version", extra }
  write x := put "name" x.name ++ put "vendor_name" x.vendorName ++ put "version" x.version
  extra x := x.extra

instance : FromJson Product := ⟨Product.codec.decode⟩
instance : ToJson Product := ⟨Product.codec.encode⟩

structure Metadata where
  uid : String
  version : String
  product : Product
  profiles : Option (Array String) := none
  /-- A finding's label, at most one of `Label`. -/
  labels : Option (Array String) := none
  extra : Fields := []

def Metadata.codec : Codec Metadata where
  known := ["uid", "version", "product", "profiles", "labels"]
  read f extra := return {
    uid := ← need f "uid", version := ← need f "version", product := ← need f "product",
    profiles := ← may f "profiles", labels := ← may f "labels", extra }
  write x := put "uid" x.uid ++ put "version" x.version ++ put "product" x.product
    ++ putMay "profiles" x.profiles ++ putMay "labels" x.labels
  extra x := x.extra

instance : FromJson Metadata := ⟨Metadata.codec.decode⟩
instance : ToJson Metadata := ⟨Metadata.codec.encode⟩

structure Device where
  typeId : Nat
  hostname : Option String := none
  uid : Option String := none
  bootUid : Option String := none
  extra : Fields := []

def Device.codec : Codec Device where
  known := ["type_id", "hostname", "uid", "boot_uid"]
  read f extra := return {
    typeId := ← need f "type_id", hostname := ← may f "hostname", uid := ← may f "uid",
    bootUid := ← may f "boot_uid", extra }
  write x := put "type_id" x.typeId ++ putMay "hostname" x.hostname ++ putMay "uid" x.uid
    ++ putMay "boot_uid" x.bootUid
  extra x := x.extra

instance : FromJson Device := ⟨Device.codec.decode⟩
instance : ToJson Device := ⟨Device.codec.encode⟩

structure User where
  uid : Option String := none
  name : Option String := none
  extra : Fields := []

def User.codec : Codec User where
  known := ["uid", "name"]
  read f extra := return { uid := ← may f "uid", name := ← may f "name", extra }
  write x := putMay "uid" x.uid ++ putMay "name" x.name
  extra x := x.extra

instance : FromJson User := ⟨User.codec.decode⟩
instance : ToJson User := ⟨User.codec.encode⟩

/-- A process. `uid` is the stable identity from `Safehouse.Id.processUid`. -/
structure Process where
  pid : Option Nat := none
  uid : Option String := none
  name : Option String := none
  extra : Fields := []

def Process.codec : Codec Process where
  known := ["pid", "uid", "name"]
  read f extra := return { pid := ← may f "pid", uid := ← may f "uid", name := ← may f "name", extra }
  write x := putMay "pid" x.pid ++ putMay "uid" x.uid ++ putMay "name" x.name
  extra x := x.extra

instance : FromJson Process := ⟨Process.codec.decode⟩
instance : ToJson Process := ⟨Process.codec.encode⟩

structure Actor where
  process : Option Process := none
  user : Option User := none
  extra : Fields := []

def Actor.codec : Codec Actor where
  known := ["process", "user"]
  read f extra := return { process := ← may f "process", user := ← may f "user", extra }
  write x := putMay "process" x.process ++ putMay "user" x.user
  extra x := x.extra

instance : FromJson Actor := ⟨Actor.codec.decode⟩
instance : ToJson Actor := ⟨Actor.codec.encode⟩

/-- The OCSF version the types conform to. -/
def version : String := "1.9.0"

/-- OCSF `type_uid = class_uid * 100 + activity_id`. -/
def typeUid (classUid activityId : Nat) : Nat := classUid * 100 + activityId

/-- The fields every class shares, but for `class_uid`. -/
structure Header where
  metadata : Metadata
  activityId : Option Nat := none
  categoryUid : Option Nat := none
  typeUid : Option Nat := none
  severity : Option Severity := none
  time : Option Int := none
  timeDt : Option String := none
  message : Option String := none
  device : Option Device := none
  actor : Option Actor := none

def Header.known : List String :=
  ["metadata", "activity_id", "category_uid", "type_uid", "severity_id", "time", "time_dt",
   "message", "device", "actor"]

def Header.read (f : Fields) : Except String Header := return {
  metadata := ← need f "metadata", activityId := ← may f "activity_id",
  categoryUid := ← may f "category_uid", typeUid := ← may f "type_uid",
  severity := ← may f "severity_id", time := ← may f "time", timeDt := ← may f "time_dt",
  message := ← may f "message", device := ← may f "device", actor := ← may f "actor" }

def Header.write (x : Header) : Fields :=
  put "metadata" x.metadata ++ putMay "activity_id" x.activityId
    ++ putMay "category_uid" x.categoryUid ++ putMay "type_uid" x.typeUid
    ++ putMay "severity_id" x.severity ++ putMay "time" x.time ++ putMay "time_dt" x.timeDt
    ++ putMay "message" x.message ++ putMay "device" x.device ++ putMay "actor" x.actor

/-- Days since 1970-01-01 of a civil date, using signed arithmetic so `year = 0` never
underflows. -/
def daysFromCivil (year month day : Nat) : Int :=
  let y : Int := if month ≤ 2 then (year : Int) - 1 else (year : Int)
  let era := (if y ≥ 0 then y else y - 399) / 400
  let yearOfEra := y - era * 400
  let shifted : Int := if month > 2 then (month : Int) - 3 else (month : Int) + 9
  let dayOfYear := (153 * shifted + 2) / 5 + (day : Int) - 1
  let dayOfEra := yearOfEra * 365 + yearOfEra / 4 - yearOfEra / 100 + dayOfYear
  era * 146097 + dayOfEra - 719468

theorem daysFromCivil_epoch : daysFromCivil 1970 1 1 = 0 := by decide

/-- Gregorian leap year. -/
def isLeapYear (year : Nat) : Bool :=
  (year % 4 == 0 && year % 100 != 0) || year % 400 == 0

/-- Days in a Gregorian calendar month; 0 for an invalid month. -/
def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear year then 29 else 28
  | _ => 0

/-- The milliseconds of a contract time, `YYYY-MM-DDThh:mm:ss[.fraction]Z` with `year ≥ 1970`,
a valid Gregorian calendar date, valid wall clock and 1 to 9 fractional digits when a dot is
present; digits past the millisecond are dropped, as chrono's `timestamp_millis` drops them. -/
def millis? (time : String) : Option Int := do
  let digits (s : String) (wantLen : Nat) : Option Nat :=
    if s.length == wantLen && s.all Char.isDigit then s.toNat? else none
  guard (time.endsWith "Z")
  let body := (time.dropEnd 1).toString
  let (main, ms) ← match body.splitOn "." with
    | [m] => some (m, 0)
    | [m, f] =>
      if 1 ≤ f.length && f.length ≤ 9 && f.all Char.isDigit then
        match ((f ++ "00").take 3).toString.toNat? with
        | some v => some (m, v)
        | none => none
      else none
    | _ => none
  let [date, clock] := main.splitOn "T" | none
  let [yStr, moStr, dStr] := date.splitOn "-" | none
  let [hStr, miStr, sStr] := clock.splitOn ":" | none
  let year ← digits yStr 4
  let month ← digits moStr 2
  let day ← digits dStr 2
  let hour ← digits hStr 2
  let minute ← digits miStr 2
  let second ← digits sStr 2
  guard (1970 ≤ year && 1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ daysInMonth year month)
  guard (hour ≤ 23 && minute ≤ 59 && second ≤ 59)
  return daysFromCivil year month day * 86400000
    + (hour : Int) * 3600000 + (minute : Int) * 60000 + (second : Int) * 1000 + (ms : Int)

theorem daysInMonth_feb_nonleap : daysInMonth 2099 2 = 28 := by decide
theorem daysInMonth_feb_leap : daysInMonth 2024 2 = 29 := by decide
theorem daysInMonth_feb_century : daysInMonth 2100 2 = 28 := by decide
theorem daysInMonth_feb_400 : daysInMonth 2000 2 = 29 := by decide
theorem daysFromCivil_year0_no_underflow : daysFromCivil 0 1 1 < daysFromCivil 1 1 1 := by decide

/-- The checks every class shares: `type_uid`, `time` against `time_dt`, and OCSF's "device
needs hostname or uid" and "actor needs process or user". `none` when they hold. -/
def Header.problem (x : Header) (classUid : Nat) : Option String :=
  match x.typeUid, x.activityId with
  | some t, some a => if t != Safehouse.Ocsf.typeUid classUid a then some "type_uid does not match class and activity" else rest1
  | _, _ => rest1
where
  rest1 : Option String :=
    match x.time, x.timeDt with
    | some t, some dt => if millis? dt != some t then some "time does not match time_dt" else rest2
    | _, _ => rest2
  rest2 : Option String :=
    match x.device with
    | some d => if d.hostname.isNone && d.uid.isNone then some "device needs hostname or uid" else rest3
    | none => rest3
  rest3 : Option String :=
    match x.actor with
    | some a => if a.process.isNone && a.user.isNone then some "actor needs process or user" else none
    | none => none

/-- Any OCSF event: the class as read, the header, and all else as it came. -/
structure Envelope where
  classUid : Nat
  header : Header
  extra : Fields := []

def Envelope.codec : Codec Envelope where
  known := "class_uid" :: Header.known
  read f extra := return { classUid := ← need f "class_uid", header := ← Header.read f, extra }
  write x := put "class_uid" x.classUid ++ x.header.write
  extra x := x.extra

instance : FromJson Envelope := ⟨Envelope.codec.decode⟩
instance : ToJson Envelope := ⟨Envelope.codec.encode⟩

/-- The rule behind a finding. `uid` is the rule key: it names the rule, never one finding. -/
structure Analytic where
  typeId : Nat
  uid : String
  name : Option String := none
  extra : Fields := []

def Analytic.codec : Codec Analytic where
  known := ["type_id", "uid", "name"]
  read f extra := return {
    typeId := ← need f "type_id", uid := ← need f "uid", name := ← may f "name", extra }
  write x := put "type_id" x.typeId ++ put "uid" x.uid ++ putMay "name" x.name
  extra x := x.extra

instance : FromJson Analytic := ⟨Analytic.codec.decode⟩
instance : ToJson Analytic := ⟨Analytic.codec.encode⟩

structure FindingInfoOf (T : Type) where
  analytic : Analytic
  uid : Option String := none
  title : Option T := none
  types : Option (Array String) := none
  extra : Fields := []

/-- Wire-decoded `finding_info`. -/
abbrev FindingInfo := FindingInfoOf String

/-- Outbound `finding_info` whose `title` carries `Redacted` text. -/
abbrev RedactedFindingInfo := FindingInfoOf Redacted

def FindingInfoOf.known : List String := ["analytic", "uid", "title", "types"]

def FindingInfoOf.mapText {α β : Type} (f : α → β) (x : FindingInfoOf α) : FindingInfoOf β :=
  { analytic := x.analytic, uid := x.uid, title := x.title.map f, types := x.types, extra := x.extra }

def FindingInfoOf.write {T : Type} [ToJson T] (x : FindingInfoOf T) : Fields :=
  put "analytic" x.analytic ++ putMay "uid" x.uid ++ putMay "title" x.title
    ++ putMay "types" x.types

def FindingInfoOf.encode {T : Type} [ToJson T] (x : FindingInfoOf T) : Json :=
  let extras := x.extra.filter fun kv => !FindingInfoOf.known.contains kv.1
  Json.mkObj (extras ++ x.write)

def FindingInfo.redact (r : Redactor) (x : FindingInfo) : RedactedFindingInfo :=
  x.mapText (Redact.redact r)

def FindingInfo.codec : Codec FindingInfo where
  known := FindingInfoOf.known
  read f extra := return {
    analytic := ← need f "analytic", uid := ← may f "uid", title := ← may f "title",
    types := ← may f "types", extra }
  write := FindingInfoOf.write
  extra x := x.extra

instance : FromJson FindingInfo := ⟨FindingInfo.codec.decode⟩
instance {T : Type} [ToJson T] : ToJson (FindingInfoOf T) := ⟨FindingInfoOf.encode⟩

theorem FindingInfoOf.toJson_redacted_eq (x : RedactedFindingInfo) :
    toJson x = toJson (x.mapText Redacted.toString) := by
  simp only [toJson, FindingInfoOf.encode, FindingInfoOf.write, FindingInfoOf.mapText]
  cases x.title <;> simp [putMay, Redacted.toJson_eq]

/-- OCSF `remediation`. On a finding, `desc` is the next step: fixed words per rule key. -/
structure RemediationOf (T : Type) where
  desc : Option T := none
  extra : Fields := []

/-- Wire-decoded `remediation`. -/
abbrev Remediation := RemediationOf String

/-- Outbound `remediation` whose `desc` (`next_step`) carries `Redacted` text. -/
abbrev RedactedRemediation := RemediationOf Redacted

def RemediationOf.known : List String := ["desc"]

def RemediationOf.mapText {α β : Type} (f : α → β) (x : RemediationOf α) : RemediationOf β :=
  { desc := x.desc.map f, extra := x.extra }

def RemediationOf.write {T : Type} [ToJson T] (x : RemediationOf T) : Fields :=
  putMay "desc" x.desc

def RemediationOf.encode {T : Type} [ToJson T] (x : RemediationOf T) : Json :=
  let extras := x.extra.filter fun kv => !RemediationOf.known.contains kv.1
  Json.mkObj (extras ++ x.write)

def Remediation.redact (r : Redactor) (x : Remediation) : RedactedRemediation :=
  x.mapText (Redact.redact r)

def Remediation.codec : Codec Remediation where
  known := RemediationOf.known
  read f extra := return { desc := ← may f "desc", extra }
  write := RemediationOf.write
  extra x := x.extra

instance : FromJson Remediation := ⟨Remediation.codec.decode⟩
instance {T : Type} [ToJson T] : ToJson (RemediationOf T) := ⟨RemediationOf.encode⟩

theorem RemediationOf.toJson_redacted_eq (x : RedactedRemediation) :
    toJson x = toJson (x.mapText Redacted.toString) := by
  simp only [toJson, RemediationOf.encode, RemediationOf.write, RemediationOf.mapText]
  cases x.desc <;> simp [putMay, Redacted.toJson_eq]

/-- The class of every `Finding`. -/
def detectionFinding : Nat := 2004

/-- A Detection Finding. `class_uid` is no field: this type writes 2004 and reads nothing
else. The rule key is required by the type, since `finding_info.analytic` is. -/
structure FindingOf (T : Type) where
  header : Header
  info : FindingInfoOf T
  status : Option Status := none
  isAlert : Option Bool := none
  remediation : Option (RemediationOf T) := none
  extra : Fields := []

/-- Wire-decoded Detection Finding. -/
abbrev Finding := FindingOf String

/-- Outbound Detection Finding whose `finding_info.title` and `remediation.desc` are `Redacted`. -/
abbrev RedactedFinding := FindingOf Redacted

def FindingOf.known : List String :=
  "class_uid" :: "finding_info" :: "status_id" :: "is_alert" :: "remediation" :: Header.known

def FindingOf.mapText {α β : Type} (f : α → β) (x : FindingOf α) : FindingOf β :=
  { header := x.header, info := x.info.mapText f, status := x.status,
    isAlert := x.isAlert, remediation := x.remediation.map (·.mapText f), extra := x.extra }

/-- The finding's rule key. -/
def FindingOf.rule {T : Type} (x : FindingOf T) : String := x.info.analytic.uid

/-- The next step, when the finding has one. -/
def FindingOf.nextStep {T : Type} (x : FindingOf T) : Option T := x.remediation.bind (·.desc)

/-- The finding's label, the one in `metadata.labels`, when it has one. -/
def FindingOf.label {T : Type} (x : FindingOf T) : Option String := do
  (← x.header.metadata.labels)[0]?

abbrev Finding.rule (x : Finding) : String := FindingOf.rule x
abbrev Finding.nextStep (x : Finding) : Option String := FindingOf.nextStep x
abbrev Finding.label (x : Finding) : Option String := FindingOf.label x

def FindingOf.write {T : Type} [ToJson T] (x : FindingOf T) : Fields :=
  put "class_uid" detectionFinding ++ x.header.write ++ put "finding_info" x.info
    ++ putMay "status_id" x.status ++ putMay "is_alert" x.isAlert
    ++ putMay "remediation" x.remediation

def FindingOf.encode {T : Type} [ToJson T] (x : FindingOf T) : Json :=
  let extras := x.extra.filter fun kv => !FindingOf.known.contains kv.1
  Json.mkObj (extras ++ x.write)

def Finding.redact (r : Redactor) (x : Finding) : RedactedFinding :=
  x.mapText (Redact.redact r)

def Finding.codec : Codec Finding where
  known := FindingOf.known
  read f extra := do
    let cls : Nat ← need f "class_uid"
    if cls != detectionFinding then throw "class_uid is not 2004"
    return {
      header := ← Header.read f, info := ← need f "finding_info", status := ← may f "status_id",
      isAlert := ← may f "is_alert", remediation := ← may f "remediation", extra }
  write := FindingOf.write
  extra x := x.extra

instance : FromJson Finding := ⟨Finding.codec.decode⟩
instance {T : Type} [ToJson T] : ToJson (FindingOf T) := ⟨FindingOf.encode⟩

/-- A finding's `class_uid` on the wire is 2004 whatever its fields, and its first key. -/
theorem finding_class_uid {T : Type} [ToJson T] (x : FindingOf T) :
    (FindingOf.write x).head? = some ("class_uid", toJson detectionFinding) := rfl

theorem FindingOf.toJson_redacted_eq (x : RedactedFinding) :
    toJson x = toJson (x.mapText Redacted.toString) := by
  have hinfo : x.info.encode = (x.info.mapText Redacted.toString).encode :=
    FindingInfoOf.toJson_redacted_eq x.info
  simp only [toJson, FindingOf.encode, FindingOf.write, FindingOf.mapText, put, hinfo]
  cases x.remediation <;> simp [putMay, RemediationOf.toJson_redacted_eq]

end Safehouse.Ocsf
