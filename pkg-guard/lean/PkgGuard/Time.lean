import Std.Time

/-!
# Instants as the data files write them

RFC 3339 with the offset the source gave, as Go's `time.Time` keeps and marshals it. An instant
compares by the moment, whatever its offset. The zero is Go's: year 1, written out.
-/

namespace PkgGuard

structure Time where
  /-- Seconds since 1970, in UTC. -/
  secs : Int := -62135596800
  nanos : Nat := 0
  /-- The offset of the text it came from, in seconds. -/
  offset : Int := 0
  deriving Inhabited, BEq, Repr

namespace Time

def zero : Time := {}

def isZero (t : Time) : Bool := t.secs == -62135596800 && t.nanos == 0

def after (a b : Time) : Bool :=
  a.secs > b.secs || (a.secs == b.secs && a.nanos > b.nanos)

/-- Clamps `t` to `<= now` so a clock-skewed future timestamp never exceeds `now`. -/
def clamp (t now : Time) : Time :=
  if after t now then now else t

theorem clamp_not_after (t now : Time) : after (clamp t now) now = false := by
  unfold clamp
  split
  · simp [after]
  · next h =>
    cases ha : after t now <;> simp_all

/-- Days since 1970-01-01 of a civil date (Hinnant's `days_from_civil`). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The civil date of a day number, Hinnant's `civil_from_days`. -/
def civilFromDays (z : Int) : Int × Nat × Nat :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  (y, m.toNat, d.toNat)

def daysInMonth (y : Nat) (m : Nat) : Nat :=
  match m with
  | 2 => if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Exactly `n` digits at the front. -/
def digits (n : Nat) (cs : List Char) : Option (Nat × List Char) :=
  go n 0 cs
where
  go : Nat → Nat → List Char → Option (Nat × List Char)
    | 0, acc, cs => some (acc, cs)
    | k + 1, acc, c :: cs =>
      if c.isDigit then go k (acc * 10 + (c.toNat - 48)) cs else none
    | _ + 1, _, [] => none

def expect (c : Char) : List Char → Option (List Char)
  | x :: cs => if x == c then some cs else none
  | [] => none

/-- The digits of a fraction, as nanoseconds; past the ninth they are cut, as Go cuts them. -/
def fraction (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then none else
  let nine := (ds.take 9 ++ List.replicate (9 - ds.length) '0')
  let value := nine.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  some (value, cs.drop ds.length)

/-- `2006-01-02T15:04:05.999999999Z` or with `+hh:mm`. -/
def parse? (s : String) : Option Time := do
  let (year, cs) ← digits 4 s.toList
  let cs ← expect '-' cs
  let (month, cs) ← digits 2 cs
  let cs ← expect '-' cs
  let (day, cs) ← digits 2 cs
  let cs ← expect 'T' cs
  let (hour, cs) ← digits 2 cs
  let cs ← expect ':' cs
  let (minute, cs) ← digits 2 cs
  let cs ← expect ':' cs
  let (second, cs) ← digits 2 cs
  let (nanos, cs) ← match cs with
    | '.' :: rest => fraction rest
    | _ => some (0, cs)
  let offset : Int ← match cs with
    | ['Z'] => some 0
    | sign :: rest =>
      if sign != '+' && sign != '-' then none else do
      let (h, rest) ← digits 2 rest
      let rest ← expect ':' rest
      let (m, rest) ← digits 2 rest
      if !rest.isEmpty || h ≥ 24 || m ≥ 60 then none else
      let o : Int := (h * 3600 + m * 60 : Nat)
      some (if sign == '+' then o else -o)
    | [] => none
  if month < 1 || month > 12 || day < 1 || day > daysInMonth year month
      || hour ≥ 24 || minute ≥ 60 || second ≥ 60 then none
  else
    let local_ := daysFromCivil year month day * 86400 + (hour * 3600 + minute * 60 + second : Nat)
    some { secs := local_ - offset, nanos, offset }

def pad (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- The date and clock in `sep`-separated form, at its own offset. -/
def clock (t : Time) (timeSep : String) : String :=
  let l := t.secs + t.offset
  let day := l / 86400
  let rest := (l - day * 86400).toNat
  let (y, m, d) := civilFromDays day
  s!"{pad 4 y.toNat}-{pad 2 m}-{pad 2 d}T{pad 2 (rest / 3600)}{timeSep}{pad 2 (rest / 60 % 60)}{timeSep}{pad 2 (rest % 60)}"

/-- As `MarshalJSON` writes it: the fraction without its trailing zeros. -/
def format (t : Time) : String :=
  let frac :=
    if t.nanos == 0 then ""
    else
      let ds := (pad 9 t.nanos).toList.reverse.dropWhile (· == '0') |>.reverse
      "." ++ String.ofList ds
  let zone :=
    if t.offset == 0 then "Z"
    else
      let a := t.offset.natAbs
      (if t.offset < 0 then "-" else "+") ++ pad 2 (a / 3600) ++ ":" ++ pad 2 (a / 60 % 60)
  clock t ":" ++ frac ++ zone

/-- A run's ID, the Go `2006-01-02T150405.000000000Z`, which sorts by time. -/
def runId (t : Time) : String := clock t "" ++ "." ++ pad 9 t.nanos ++ "Z"

def now : IO Time := do
  let ns := (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.toInt
  let secs := ns / 1000000000
  return { secs, nanos := (ns - secs * 1000000000).toNat }

#guard (parse? "2099-01-02T03:04:05.120Z").map format == some "2099-01-02T03:04:05.12Z"
#guard (parse? "2099-01-02T03:04:05.1234567891Z").map format == some "2099-01-02T03:04:05.123456789Z"
#guard (parse? "2099-01-02T03:04:05+01:30").map format == some "2099-01-02T03:04:05+01:30"
#guard (parse? "2099-01-02T03:04:05-08:00").map format == some "2099-01-02T03:04:05-08:00"
#guard (parse? "0001-01-01T00:00:00Z").map isZero == some true
#guard format zero == "0001-01-01T00:00:00Z"
#guard (parse? "2096-02-29T00:00:00Z").isSome && (parse? "2099-02-29T00:00:00Z").isNone
#guard ["2099-13-01T00:00:00Z", "2099-01-01T24:00:00Z", "2099-01-01T00:00:60Z",
  "2099-01-01T00:00:00", "2099-01-01T00:00:00.Z"].all fun s => (parse? s).isNone
#guard (do after (← parse? "2099-01-01T00:00:00+01:00") (← parse? "2098-12-31T22:59:59Z")) == some true
#guard (do after (← parse? "2099-01-01T00:00:00+01:00") (← parse? "2098-12-31T23:00:00Z")) == some false
#guard (parse? "2099-01-02T03:04:05.5Z").map runId == some "2099-01-02T030405.500000000Z"

end Time

end PkgGuard
