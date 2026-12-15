import PkgGuard.Order

/-!
# npm, cargo and Go versions

The Go code parses npm, crates.io and Go versions, and every OSV `SEMVER` range, with one
lenient parser: osv-scalibr's `ParseSemverVersion`. This is that parser and its
order. It never fails:

- one leading `v` is dropped, so Go's `v1.2.3` is `1.2.3`;
- digits and dots make the numeric components, an empty component is skipped, a missing
  one is `0`; the first other character starts the prerelease text;
- past three components the rest join the prerelease text as `.<n>`, after it;
- the prerelease text loses what follows a `+` (build metadata) and one leading `-`, and
  splits on `.`: an identifier that reads as a base-10 integer (an optional sign, then
  digits) is numeric, any other is text.

A Go pseudo-version (`v0.0.0-20990101000000-abcdef123456`, or `v1.2.4-0.2099…`) is a
prerelease and orders by its timestamp, the text identifier after the release.
-/

namespace PkgGuard

attribute [local instance] lexOrd

/-- A prerelease identifier. -/
inductive Ident where
  | num (n : Int)
  | str (s : String)
  deriving DecidableEq, Repr

/-- A semver-like version: three components and the prerelease identifiers, `[]` for a
release. -/
structure SemVer where
  major : Nat
  minor : Nat
  patch : Nat
  pre : List Ident
  deriving DecidableEq, Repr

namespace Ident

/-- Numeric identifiers compare by value, text ones by their characters, and a numeric
one is below a text one. -/
def cmp : Ident → Ident → Ordering
  | num a, num b => compare a b
  | str a, str b => compare a b
  | num _, str _ => .lt
  | str _, num _ => .gt

def key : Ident → Nat × Int × String
  | num n => (0, n, "")
  | str s => (1, 0, s)

theorem key_inj : ∀ a b : Ident, key a = key b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [key]

theorem cmp_eq_key (a b : Ident) : cmp a b = compare (key a) (key b) := by
  cases a <;> cases b <;>
    simp [cmp, key, compare_pair, Std.ReflCmp.compare_self] <;> rfl

end Ident

namespace SemVer

/-- Identifier lists compare left to right; a list that is a prefix of the other is lower. -/
def cmpIds : List Ident → List Ident → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match Ident.cmp a b with
    | .eq => cmpIds as bs
    | o => o

/-- A release is above any of its prereleases. -/
def cmpPre : List Ident → List Ident → Ordering
  | [], [] => .eq
  | [], _ :: _ => .gt
  | _ :: _, [] => .lt
  | as, bs => cmpIds as bs

/-- The comparison, written as the Go code compares: components, then prerelease. -/
protected def compare (a b : SemVer) : Ordering :=
  (compare a.major b.major).then <| (compare a.minor b.minor).then <|
    (compare a.patch b.patch).then (cmpPre a.pre b.pre)

instance : Ord SemVer := ⟨SemVer.compare⟩

def key (v : SemVer) : Nat × Nat × Nat × Nat × List (Nat × Int × String) :=
  (v.major, v.minor, v.patch, (if v.pre = [] then 1 else 0), v.pre.map Ident.key)

theorem cmpIds_eq_key (as bs : List Ident) :
    cmpIds as bs = compare (as.map Ident.key) (bs.map Ident.key) := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [cmpIds, List.map_cons, List.compare_cons_cons, ← Ident.cmp_eq_key, ← ih]
      cases Ident.cmp a b <;> rfl

theorem compare_eq_key (a b : SemVer) : compare a b = compare (key a) (key b) := by
  show SemVer.compare a b = _
  simp only [SemVer.compare, key, compare_pair]
  congr 3
  cases ha : a.pre <;> cases hb : b.pre <;> simp [cmpPre, cmpIds_eq_key] <;> rfl

theorem key_inj : ∀ a b : SemVer, key a = key b → a = b := by
  intro ⟨a1, a2, a3, ap⟩ ⟨b1, b2, b3, bp⟩ h
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, -, h⟩ := h
  have : ap = bp := map_inj Ident.key_inj ap bp h
  subst this; rfl

instance : Std.TransOrd SemVer := transCmp_of_key compare key compare_eq_key
instance : Std.LawfulEqOrd SemVer := lawfulEqCmp_of_key compare key compare_eq_key key_inj

def lt (a b : SemVer) : Prop := compare (key a) (key b) = .lt

theorem lt_strictTotalOrder : StrictTotalOrder SemVer.lt := by
  have h := strictTotalOrder_of_lawful (α := SemVer)
  simp only [compare_eq_key] at h
  exact h

theorem compare_lt_iff (a b : SemVer) : compare a b = .lt ↔ SemVer.lt a b := by
  rw [compare_eq_key]; rfl

theorem compare_eq_iff (a b : SemVer) : compare a b = .eq ↔ a = b :=
  Std.LawfulEqCmp.compare_eq_iff_eq

theorem compare_gt_iff (a b : SemVer) : compare a b = .gt ↔ SemVer.lt b a := by
  rw [← compare_lt_iff]
  exact ⟨Std.OrientedCmp.lt_of_gt, Std.OrientedCmp.gt_of_lt⟩

def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- Splits the version text after an optional `v` into components and prerelease text,
as the Go code's `parseSemverLike`. -/
def scan : List Char → List Nat → Option Nat → List Nat × List Char
  | [], comps, cur => (comps ++ cur.toList, [])
  | c :: rest, comps, cur =>
    if c.isDigit then scan rest comps (some (cur.getD 0 * 10 + digitVal c))
    else if c = '.' then scan rest (comps ++ cur.toList) none
    else (comps ++ cur.toList, c :: rest)

/-- `splitOn`'s loop: the current piece and the pieces so far, each reversed, so it runs in
constant stack on a long version. -/
def splitOnAux (sep : Char) : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: cs, cur, acc =>
    if c = sep then splitOnAux sep cs [] (cur.reverse :: acc) else splitOnAux sep cs (c :: cur) acc

/-- Splits on a character, keeping empty pieces, as Go's `strings.Split`. -/
def splitOn (sep : Char) (cs : List Char) : List (List Char) := splitOnAux sep cs [] []

def natOf? (cs : List Char) : Option Nat :=
  if cs ≠ [] ∧ cs.all Char.isDigit then some (cs.foldl (fun n c => n * 10 + digitVal c) 0)
  else none

/-- A base-10 integer with an optional sign, as Go's `big.Int.SetString(s, 10)`. -/
def intOf? : List Char → Option Int
  | '-' :: ds => (natOf? ds).map fun n => -(n : Int)
  | '+' :: ds => (natOf? ds).map fun n => (n : Int)
  | ds => (natOf? ds).map fun n => (n : Int)

def identOf (cs : List Char) : Ident :=
  match intOf? cs with
  | some n => .num n
  | none => .str (String.ofList cs)

def preOf (build : List Char) : List Ident :=
  let b := build.takeWhile (· ≠ '+')
  let b := match b with
    | '-' :: r => r
    | r => r
  if b = [] then [] else (splitOn '.' b).map identOf

def parseChars (cs : List Char) : SemVer :=
  let cs := match cs with
    | 'v' :: r => r
    | r => r
  let (comps, build) := scan cs [] none
  let extra := (comps.drop 3).flatMap fun n => '.' :: Nat.toDigits 10 n
  { major := comps.getD 0 0, minor := comps.getD 1 0, patch := comps.getD 2 0,
    pre := preOf (build ++ extra) }

/-- Parses a version as osv-scalibr's `ParseSemverVersion`; it never fails. -/
def parse (s : String) : SemVer := parseChars s.toList

end SemVer

end PkgGuard
