import PkgGuard.Order

/-!
# Debian and Ubuntu versions

dpkg's order: `epoch:upstream-revision`, compared part by part with `verrevcmp`. A part is
runs of other characters and of digits, in turn. In a run of other characters `~` sorts
below the end of the part, the end below a letter, a letter below anything else; digits
compare by value. So `1.0~rc1 < 1.0 < 1.0a < 1.0+b`, and `1.0-0`, `1.00` and `1.0` are one
version.

A parsed part is a list of integers that compares the same way as a plain list: each
character's weight, `0` where a run ends, then the digits' value, and a last `0` for the
part's end. The weight of `~` is below that `0`, and every other weight above it. It never
fails: an epoch that is not a number stays in the upstream part.
-/

namespace PkgGuard

attribute [local instance] lexOrd

structure Dpkg where
  epoch : Nat
  upstream : List Int
  revision : List Int
  deriving DecidableEq, Repr

namespace Dpkg

def weight (c : Char) : Int :=
  if c = '~' then -1
  else if c.isAlpha then c.toNat
  else c.toNat + 256

/-- A part as its comparison list. `num` is the value of the digits being read. -/
def partFrom : List Char → Option Nat → List Int
  | [], none => [0, 0, 0]
  | [], some n => [n, 0]
  | c :: cs, none =>
    if c.isDigit then 0 :: partFrom cs (some (c.toNat - '0'.toNat))
    else weight c :: partFrom cs none
  | c :: cs, some n =>
    if c.isDigit then partFrom cs (some (n * 10 + (c.toNat - '0'.toNat)))
    else (n : Int) :: weight c :: partFrom cs none

def part (cs : List Char) : List Int := partFrom cs none

/-- The characters before the last `-` and those after it; no `-` is no revision. -/
def splitRevision (cs : List Char) : List Char × List Char :=
  match cs.reverse.span (· ≠ '-') with
  | (rev, _ :: up) => (up.reverse, rev.reverse)
  | (_, []) => (cs, [])

/-- The digits before the first `:`, when they are all digits. -/
def splitEpoch (cs : List Char) : Nat × List Char :=
  match cs.span (· ≠ ':') with
  | (e@(_ :: _), _ :: rest) =>
    if e.all Char.isDigit then (e.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0, rest)
    else (0, cs)
  | _ => (0, cs)

def parse (s : String) : Dpkg :=
  let (epoch, rest) := splitEpoch s.toList
  let (up, rev) := splitRevision rest
  { epoch, upstream := part up, revision := part rev }

def key (v : Dpkg) : Nat × List Int × List Int := (v.epoch, v.upstream, v.revision)

instance : Ord Dpkg := ⟨fun a b => compare (key a) (key b)⟩

theorem compare_eq_key (a b : Dpkg) : compare a b = compare (key a) (key b) := rfl

theorem key_inj : ∀ a b : Dpkg, key a = key b → a = b := by
  intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

instance : Std.TransOrd Dpkg := transCmp_of_key compare key compare_eq_key
instance : Std.LawfulEqOrd Dpkg := lawfulEqCmp_of_key compare key compare_eq_key key_inj

def lt (a b : Dpkg) : Prop := compare (key a) (key b) = .lt

theorem lt_strictTotalOrder : StrictTotalOrder Dpkg.lt := by
  have h := strictTotalOrder_of_lawful (α := Dpkg)
  simp only [compare_eq_key] at h
  exact h

theorem compare_lt_iff (a b : Dpkg) : compare a b = .lt ↔ Dpkg.lt a b := by
  rw [compare_eq_key]; rfl

theorem compare_eq_iff (a b : Dpkg) : compare a b = .eq ↔ a = b :=
  Std.LawfulEqCmp.compare_eq_iff_eq

theorem compare_gt_iff (a b : Dpkg) : compare a b = .gt ↔ Dpkg.lt b a := by
  rw [← compare_lt_iff]
  exact ⟨Std.OrientedCmp.lt_of_gt, Std.OrientedCmp.gt_of_lt⟩

end Dpkg

end PkgGuard
