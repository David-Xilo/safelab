import Std.Time

/-!
Times as the Rust daemon's `jiff` reads and prints them: a `Timestamp` from RFC 3339 and the
wider forms jiff takes (`?since=`, a cursor), its one printed form, UTC days, and the local time
the digest's week is in.
-/

namespace Hub.Time

/-- A floor second and the nanoseconds within it. -/
structure Ts where
  sec : Int
  nano : Nat := 0
deriving BEq

structure Day where
  year : Int
  month : Nat
  day : Nat
deriving BEq

def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp : Int := ((m : Int) + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def civilFromDays (z : Int) : Day :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  { year := yoe + era * 400 + (if m ≤ 2 then 1 else 0), month := m.toNat, day := d.toNat }

private def leap (y : Int) : Bool :=
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def monthDays (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else 31

/-- `Timestamp::MIN` and `MAX` in seconds, jiff's bounds. -/
def minSec : Int := -377705023201
def maxSec : Int := 253402207200

private def pad (width n : Nat) : String :=
  let s := toString n
  "".pushn '0' (width - s.length) ++ s

private def showYear (y : Int) : String :=
  if y < 0 then "-" ++ pad 6 y.natAbs
  else if y > 9999 then "+" ++ pad 6 y.toNat
  else pad 4 y.toNat

def Day.show (d : Day) : String :=
  s!"{showYear d.year}-{pad 2 d.month}-{pad 2 d.day}"

def Day.days (d : Day) : Int := daysFromCivil d.year d.month d.day

def Day.start (d : Day) : Ts := { sec := d.days * 86400 }

/-- The day `n` days after, in jiff's civil range or not at all. -/
def Day.add (d : Day) (n : Int) : Option Day :=
  let moved := civilFromDays (d.days + n)
  if -9999 ≤ moved.year && moved.year ≤ 9999 then some moved else none

/-- Jiff's `Timestamp` display: UTC, the fraction only as long as it needs. -/
def Ts.show (t : Ts) : String :=
  let day := civilFromDays (t.sec / 86400)
  let rest := (t.sec % 86400).toNat
  let frac :=
    if t.nano == 0 then "" else
    let digits := pad 9 t.nano
    let kept := digits.toList.reverse.dropWhile (· == '0') |>.reverse
    "." ++ String.ofList kept
  s!"{day.show}T{pad 2 (rest / 3600)}:{pad 2 (rest / 60 % 60)}:{pad 2 (rest % 60)}{frac}Z"

def Ts.day (t : Ts) : Day := civilFromDays (t.sec / 86400)

/-- `t` up to its whole second, `none` past jiff's last one. -/
def Ts.ceil? (t : Ts) : Option Ts :=
  if t.nano == 0 then some t
  else if t.sec + 1 ≤ maxSec then some { sec := t.sec + 1 }
  else none

/-- Nanoseconds since 1970, what `Link` reads. -/
def Ts.nanos (t : Ts) : Int := t.sec * 1000000000 + t.nano

/-- `as_millisecond`: toward zero, as jiff's. -/
def Ts.millis (t : Ts) : Int := Int.tdiv t.nanos 1000000

instance : LT Ts := ⟨fun a b => a.nanos < b.nanos⟩
instance (a b : Ts) : Decidable (a < b) := inferInstanceAs (Decidable (a.nanos < b.nanos))
instance : Inhabited Ts := ⟨{ sec := 0 }⟩

/-- `t` moved by whole seconds; the store's stamps are nowhere near jiff's ends. -/
def Ts.addSeconds (t : Ts) (n : Int) : Ts := { t with sec := t.sec + n }

/-- The one clock (D33): every stamp the hub writes comes from `wholeNow`, every UTC day from
`Ts.day`, every UTC midnight from `Day.start`, every day read from `Day.parse?`. The time now. -/
def now : IO Ts := do
  let t ← Std.Time.Timestamp.now
  let nanos : Int := t.toNanosecondsSinceUnixEpoch.toInt
  return { sec := nanos / 1000000000, nano := (nanos % 1000000000).toNat }

/-- Now in whole seconds, so the hub's own stamps sort as text in time order; the module times it
copies keep their decimals. -/
def wholeNow : IO Ts := do
  return { sec := (← now).sec }

/-! ## Local time, what the digest's week is in -/

abbrev Zone := Std.Time.TimeZone.ZoneRules

/-- A POSIX rule as zone rules: the library takes a rule only past a last transition. -/
private def ruleZone (r : Std.Time.TimeZone.RecurringRule) : Zone :=
  let first := Std.Time.TimeZone.ZoneRules.ofTimeZone
    (Std.Time.TimeZone.mk r.stdOffset r.stdName r.stdName false)
  { first with
    transitions := #[{ time := Std.Time.Second.Offset.ofInt (-(2 ^ 40)),
                       localTimeType := first.initialLocalTimeType }]
    transitionRule := some r }

/-- `TimeZone::system()`: `TZ` unset is `/etc/localtime`; empty is UTC; a POSIX rule, a zone name or
a path is read as jiff reads it; a zone that cannot be read behaves like UTC. -/
def localZone : IO Zone := do
  let utc := Std.Time.TimeZone.ZoneRules.UTC
  match ← IO.getEnv "TZ" with
  | some "" => return utc
  | some tz =>
    if !tz.startsWith ":" then
      if let .ok rule := Std.Time.TimeZone.parsePosixTz tz then
        return ruleZone rule
    try Std.Time.Database.TZdb.default.getLocalZoneRules catch _ => return utc
  | none =>
    try Std.Time.Database.TZdb.localRules "/etc/localtime" catch _ => return utc

/-- The seconds a zone is ahead of UTC at a second. -/
def offsetAt (z : Zone) (sec : Int) : Int :=
  (z.timezoneAt (Std.Time.Timestamp.ofSecondsSinceUnixEpoch (.ofInt sec))).offset.second.val

/-- The local date of `t`. -/
def Ts.localDay (t : Ts) (z : Zone) : Day :=
  civilFromDays ((t.sec + offsetAt z t.sec) / 86400)

/-- How many days `d` is after its Monday. -/
def Day.sinceMonday (d : Day) : Nat :=
  ((d.days + 3) % 7).toNat

/-- Hour `hour` of the local date `d`, by jiff's `compatible`: in a gap the offset before it, in a
fold the earlier time. -/
def Day.atHour (d : Day) (z : Zone) (hour : Nat) : Ts :=
  let wall := d.days * 86400 + hour * 3600
  let before := offsetAt z (wall - 86400)
  let after := offsetAt z (wall + 86400)
  let early := wall - before
  let late := wall - after
  let sec :=
    match offsetAt z early == before, offsetAt z late == after with
    | true, true => min early late
    | false, true => late
    | _, _ => early
  { sec }

/-! ## Jiff's Temporal grammar, as far as a `Timestamp` takes it -/

private abbrev P := StateT Nat Option

private def peek (s : ByteArray) : P (Option UInt8) := do
  return s[← get]?

private def skip : P Unit := modify (· + 1)

private def nope {α} : P α := failure

private def is (b : Option UInt8) (c : Char) : Bool :=
  b == some c.toUInt8

private def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

private def isAlpha (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

private def digits (s : ByteArray) (n : Nat) : P Nat := do
  let mut v := 0
  for _ in [0:n] do
    match ← peek s with
    | some b =>
      if !isDigit b then nope
      v := v * 10 + (b.toNat - 48)
      skip
    | none => nope
  return v

private def eat (s : ByteArray) (c : Char) : P Bool := do
  if is (← peek s) c then
    skip
    return true
  return false

private def date (s : ByteArray) : P Day := do
  let first ← peek s
  let year : Int ← do
    if is first '+' || is first '-' then
      skip
      let y ← digits s 6
      if y > 9999 || (y == 0 && is first '-') then nope
      pure (if is first '-' then -(y : Int) else y)
    else
      let y ← digits s 4
      pure (y : Int)
  let extended ← eat s '-'
  let month ← digits s 2
  if month < 1 || month > 12 then nope
  if extended then
    if !(← eat s '-') then nope
  let day ← digits s 2
  if day < 1 || day > monthDays year month then nope
  return { year, month, day }

/-- 1 to 9 digits as nanoseconds; a tenth is left for the caller to stumble on. -/
private def fraction (s : ByteArray) : P Nat := do
  let mut v := 0
  let mut n := 0
  while n < 9 do
    match ← peek s with
    | some b =>
      if !isDigit b then break
      v := v * 10 + (b.toNat - 48)
      n := n + 1
      skip
    | none => break
  if n == 0 then nope
  return v * 10 ^ (9 - n)

/-- Whether the time goes on: a colon if extended, two digits if not. -/
private def more (s : ByteArray) (extended : Bool) : P Bool := do
  if extended then
    eat s ':'
  else
    let i ← get
    match s[i]?, s[i + 1]? with
    | some a, some b => return isDigit a && isDigit b
    | _, _ => return false

/-- Seconds of the day and nanoseconds. -/
private def time (s : ByteArray) : P (Nat × Nat) := do
  let hour ← digits s 2
  if hour > 23 then nope
  let extended := is (← peek s) ':'
  if !(← more s extended) then return (hour * 3600, 0)
  let minute ← digits s 2
  if minute > 59 then nope
  let base := hour * 3600 + minute * 60
  if !(← more s extended) then return (base, 0)
  let second ← digits s 2
  if second > 60 then nope
  let second := if second == 60 then 59 else second
  let nano ← do
    if is (← peek s) '.' || is (← peek s) ',' then
      skip
      fraction s
    else pure 0
  return (base + second, nano)

/-- A numeric offset's seconds, after its sign. `sub` allows seconds, as the time's own offset does
and a bracketed one does not. -/
private def numeric (s : ByteArray) (sub : Bool) : P Int := do
  let first ← peek s
  if !(is first '+' || is first '-') then nope
  skip
  let hours ← digits s 2
  if hours > 25 then nope
  let extended := is (← peek s) ':'
  let sep : P Bool := do
    if extended then eat s ':'
    else return ((← peek s).any isDigit)
  let mut total := hours * 3600
  if ← sep then
    let minutes ← digits s 2
    if minutes > 59 then nope
    total := total + minutes * 60
    if !sub then
      if is (← peek s) ':' then nope
    else if ← sep then
      let seconds ← digits s 2
      if seconds > 59 then nope
      total := total + seconds
      if is (← peek s) '.' || is (← peek s) ',' then
        skip
        let nano ← fraction s
        if nano ≥ 500000000 then total := total + 1
  if total > 93599 then nope
  return if is first '-' then -(total : Int) else total

private def offset (s : ByteArray) : P Int := do
  let first ← peek s
  if is first 'Z' || is first 'z' then
    skip
    return 0
  numeric s true

private def takeWhile1 (s : ByteArray) (lead rest : UInt8 → Bool) : P Unit := do
  match ← peek s with
  | some b =>
    if !lead b then nope
    skip
  | none => nope
  repeat
    match ← peek s with
    | some b =>
      if !rest b then break
      skip
    | none => break

private def isUnder (b : UInt8) : Bool := b == 95

private def annotationKey (s : ByteArray) : P Unit :=
  takeWhile1 s (fun b => isUnder b || (97 ≤ b && b ≤ 122))
    (fun b => isUnder b || b == 45 || isDigit b || (97 ≤ b && b ≤ 122))

private def annotationValues (s : ByteArray) : P Unit := do
  let part : P Unit := takeWhile1 s (fun b => isAlpha b || isDigit b) (fun b => isAlpha b || isDigit b)
  part
  while ← eat s '-' do
    part

private def closeBracket (s : ByteArray) : P Unit := do
  if !(← eat s ']') then nope

private def ianaName (s : ByteArray) : P Unit := do
  let lead := fun b => isUnder b || b == 46 || isAlpha b
  let rest := fun b => lead b || b == 43 || b == 45 || isDigit b
  takeWhile1 s lead rest
  while ← eat s '/' do
    takeWhile1 s lead rest

/-- A time-zone annotation, if the first bracket holds one; a key's bracket is left alone. -/
private def timeZoneAnnotation (s : ByteArray) : P Unit := do
  let start ← get
  skip
  let _ ← eat s '!'
  let first ← peek s
  if is first '+' || is first '-' then
    discard <| numeric s false
    closeBracket s
    return
  ianaName s
  if is (← peek s) '=' then
    set start
    return
  closeBracket s

private def annotations (s : ByteArray) : P Unit := do
  if !is (← peek s) '[' then return
  timeZoneAnnotation s
  while is (← peek s) '[' do
    skip
    if ← eat s '!' then
      nope
    annotationKey s
    if !(← eat s '=') then nope
    annotationValues s
    closeBracket s

private def timestamp (s : ByteArray) : P Ts := do
  let d ← date s
  let sep ← peek s
  if !(is sep 'T' || is sep 't' || is sep ' ') then nope
  skip
  let (seconds, nano) ← time s
  let off ← offset s
  annotations s
  if (← get) != s.size then nope
  let sec := d.days * 86400 + seconds - off
  if sec < minSec || sec > maxSec then nope
  return { sec, nano }

/-- `text.parse::<Timestamp>()`. -/
def Ts.parse? (text : String) : Option Ts :=
  (timestamp text.toUTF8).run' 0

/-- `parse_day`: ten bytes, `YYYY-MM-DD`. -/
def Day.parse? (text : String) : Option Day :=
  let s := text.toUTF8
  if s.size != 10 then none else
  let run : P Day := do
    let d ← date s
    if (← get) != 10 then nope
    return d
  run.run' 0

#guard daysFromCivil 9999 12 30 * 86400 + 22 * 3600 == maxSec
  && daysFromCivil (-9999) 1 2 * 86400 + 3600 + 59 * 60 + 59 == minSec
#guard (Ts.parse? "2026-11-05T12:00:00Z").map Ts.show == some "2026-11-05T12:00:00Z"
  && (Ts.parse? "2026-11-05T12:00:00.500+01:00").map Ts.show == some "2026-11-05T11:00:00.5Z"
  && (Ts.parse? "1969-12-31T23:59:59.5Z").map Ts.show == some "1969-12-31T23:59:59.5Z"
#guard ["2026-11-05", "2026-11-05T12:00:00", "2026-02-29T12:00:00Z",
  "9999-12-30T22:00:01Z"].all fun s => (Ts.parse? s).isNone
#guard (Day.parse? "2024-02-29").map Day.show == some "2024-02-29"
  && (Day.parse? "2023-02-29").isNone && (Day.parse? "20240229xx").isNone
  && ((Day.parse? "0000-01-01").bind (·.add (-29))).map (·.start.show)
    == some "-000001-12-03T00:00:00Z"

end Hub.Time
