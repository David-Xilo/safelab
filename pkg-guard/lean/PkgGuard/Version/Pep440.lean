import PkgGuard.Version.SemVer

/-!
# PyPI versions (PEP 440)

The Go code parses PyPI versions with osv-scalibr's `ParsePyPIVersion`. This is
that parser and its order. It never fails:

- the text is lower-cased (ASCII letters only; the Go code lower-cases all of Unicode,
  which changes no version a registry accepts);
- PEP 440's grammar, the regex of PEP 440's appendix B: an epoch `N!`, the release
  `N(.N)*`, a prerelease `a`, `b` or `rc` (spelled also `alpha`, `beta`, `c`, `pre`,
  `preview`), a post-release (`.postN`, `-N`, `rev`, `r`), a dev release (`.devN`), a
  local part after `+`, separators `-`, `_` or `.`, a missing number `0`;
- text outside that grammar is a legacy version, ordered below every PEP 440 one and
  among legacy versions by setuptools' old part encoding.

The order (PEP 440): epoch, release (trailing zeros dropped, so `1.0 = 1.0.0`), then a
dev release with no pre or post part lowest, then prereleases by phase and number, then
the release; post-releases after it; a dev release just below what it develops; a local
part above the same version without one, its numeric segments above text ones.
-/

namespace PkgGuard

attribute [local instance] lexOrd

inductive PreTag where
  | a
  | b
  | rc
  deriving DecidableEq, Repr

def PreTag.rank : PreTag → Nat
  | .a => 0
  | .b => 1
  | .rc => 2

theorem PreTag.rank_inj : ∀ x y : PreTag, x.rank = y.rank → x = y := by
  intro x y; cases x <;> cases y <;> simp [rank]

inductive LocalSeg where
  | num (n : Nat)
  | str (s : String)
  deriving DecidableEq, Repr

/-- A version in PEP 440's grammar. `release` has no trailing zero. -/
structure Pep440Std where
  epoch : Nat
  release : List Nat
  pre : Option (PreTag × Nat)
  post : Option Nat
  dev : Option Nat
  localPart : List LocalSeg
  deriving DecidableEq, Repr

/-- A PyPI version: PEP 440, or legacy text in setuptools' part encoding. -/
inductive Pep440 where
  | legacy (parts : String)
  | std (v : Pep440Std)
  deriving DecidableEq, Repr

namespace LocalSeg

/-- Numeric segments compare by value, text ones by their characters, and a numeric one
is above a text one. -/
def cmp : LocalSeg → LocalSeg → Ordering
  | num a, num b => compare a b
  | str a, str b => compare a b
  | num _, str _ => .gt
  | str _, num _ => .lt

def key : LocalSeg → Nat × String × Nat
  | str s => (0, s, 0)
  | num n => (1, "", n)

theorem key_inj : ∀ a b : LocalSeg, key a = key b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [key]

theorem cmp_eq_key (a b : LocalSeg) : cmp a b = compare (key a) (key b) := by
  cases a <;> cases b <;>
    simp [cmp, key, compare_pair, Std.ReflCmp.compare_self] <;> rfl

end LocalSeg

namespace Pep440Std

/-- A dev release with no pre or post part sorts below every prerelease of its release
(`1.0.dev0 < 1.0a0`). -/
def devOnly (v : Pep440Std) : Bool := v.pre.isNone && v.post.isNone && v.dev.isSome

/-- Written as the Go code's `comparePre`. -/
def cmpPre (a b : Pep440Std) : Ordering :=
  match a.devOnly, b.devOnly with
  | true, true => .eq
  | true, false => .lt
  | false, true => .gt
  | false, false =>
    match a.pre, b.pre with
    | none, none => .eq
    | none, some _ => .gt
    | some _, none => .lt
    | some (x, m), some (y, n) => (compare x.rank y.rank).then (compare m n)

/-- No post part is below any post part. -/
def cmpPost : Option Nat → Option Nat → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some m, some n => compare m n

/-- No dev part is above any dev part. -/
def cmpDev : Option Nat → Option Nat → Ordering
  | none, none => .eq
  | none, some _ => .gt
  | some _, none => .lt
  | some m, some n => compare m n

def cmpLocal : List LocalSeg → List LocalSeg → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match LocalSeg.cmp a b with
    | .eq => cmpLocal as bs
    | o => o

/-- The comparison, written as the Go code's `pypiCompareVersion`. The release lists
carry no trailing zero, so comparing them left to right is the Go code's comparison with
zero padding. -/
protected def compare (a b : Pep440Std) : Ordering :=
  (compare a.epoch b.epoch).then <| (compare a.release b.release).then <|
    (cmpPre a b).then <| (cmpPost a.post b.post).then <|
      (cmpDev a.dev b.dev).then (cmpLocal a.localPart b.localPart)

def preKey (v : Pep440Std) : Nat × Nat × Nat :=
  if v.devOnly then (0, 0, 0) else
    match v.pre with
    | some (t, n) => (1, t.rank, n)
    | none => (2, 0, 0)

def devKey : Option Nat → Nat × Nat
  | none => (1, 0)
  | some n => (0, n)

abbrev Key := Nat × List Nat × (Nat × Nat × Nat) × Option Nat × (Nat × Nat) ×
  List (Nat × String × Nat)

def key (v : Pep440Std) : Key :=
  (v.epoch, v.release, preKey v, v.post, devKey v.dev, v.localPart.map LocalSeg.key)

theorem cmpPre_eq_key (a b : Pep440Std) : cmpPre a b = compare (preKey a) (preKey b) := by
  unfold cmpPre preKey
  cases a.devOnly <;> cases b.devOnly <;> (try rfl) <;>
    rcases a.pre with _ | ⟨x, m⟩ <;> rcases b.pre with _ | ⟨y, n⟩ <;>
    simp [compare_pair, Std.ReflCmp.compare_self] <;> rfl

theorem cmpPost_eq (a b : Option Nat) : cmpPost a b = compare a b := by
  cases a <;> cases b <;> rfl

theorem cmpDev_eq_key (a b : Option Nat) : cmpDev a b = compare (devKey a) (devKey b) := by
  cases a <;> cases b <;> simp [cmpDev, devKey, compare_pair, Std.ReflCmp.compare_self] <;> rfl

theorem cmpLocal_eq_key (as bs : List LocalSeg) :
    cmpLocal as bs = compare (as.map LocalSeg.key) (bs.map LocalSeg.key) := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [cmpLocal, List.map_cons, List.compare_cons_cons, ← LocalSeg.cmp_eq_key, ← ih]
      cases LocalSeg.cmp a b <;> rfl

theorem compare_eq_key (a b : Pep440Std) :
    Pep440Std.compare a b = compare (key a) (key b) := by
  simp only [Pep440Std.compare, key, compare_pair, cmpPre_eq_key, cmpPost_eq, cmpDev_eq_key,
    cmpLocal_eq_key]

theorem key_inj : ∀ a b : Pep440Std, key a = key b → a = b := by
  intro ⟨ae, ar, ap, apo, ad, al⟩ ⟨be, br, bp, bpo, bd, bl⟩ h
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hp, rfl, hd, hl⟩ := h
  have hd : ad = bd := by
    cases ad <;> cases bd <;> simp_all [devKey]
  subst hd
  have hl : al = bl := map_inj LocalSeg.key_inj al bl hl
  subst hl
  have : ap = bp := by
    simp only [preKey, devOnly] at hp
    rcases ap with _ | ⟨x, m⟩ <;> rcases bp with _ | ⟨y, n⟩ <;> cases apo <;> cases ad <;>
      simp_all
    all_goals exact PreTag.rank_inj x y hp.1
  subst this; rfl

end Pep440Std

namespace Pep440

/-- Legacy versions are below PEP 440 ones and compare by their encoded parts. -/
protected def compare : Pep440 → Pep440 → Ordering
  | legacy a, legacy b => compare a b
  | legacy _, std _ => .lt
  | std _, legacy _ => .gt
  | std a, std b => Pep440Std.compare a b

instance : Ord Pep440 := ⟨Pep440.compare⟩

def zeroKey : Pep440Std.Key := (0, [], (0, 0, 0), none, (0, 0), [])

def key : Pep440 → Nat × String × Pep440Std.Key
  | legacy s => (0, s, zeroKey)
  | std v => (1, "", v.key)

theorem compare_eq_key (a b : Pep440) : compare a b = compare (key a) (key b) := by
  show Pep440.compare a b = _
  cases a <;> cases b <;>
    simp [Pep440.compare, key, compare_pair, Std.ReflCmp.compare_self,
      Pep440Std.compare_eq_key] <;> rfl

theorem key_inj : ∀ a b : Pep440, key a = key b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [key]
  exact Pep440Std.key_inj _ _ h

instance : Std.TransOrd Pep440 := transCmp_of_key compare key compare_eq_key
instance : Std.LawfulEqOrd Pep440 := lawfulEqCmp_of_key compare key compare_eq_key key_inj

def lt (a b : Pep440) : Prop := compare (key a) (key b) = .lt

theorem lt_strictTotalOrder : StrictTotalOrder Pep440.lt := by
  have h := strictTotalOrder_of_lawful (α := Pep440)
  simp only [compare_eq_key] at h
  exact h

theorem compare_lt_iff (a b : Pep440) : compare a b = .lt ↔ Pep440.lt a b := by
  rw [compare_eq_key]; rfl

theorem compare_eq_iff (a b : Pep440) : compare a b = .eq ↔ a = b :=
  Std.LawfulEqCmp.compare_eq_iff_eq

theorem compare_gt_iff (a b : Pep440) : compare a b = .gt ↔ Pep440.lt b a := by
  rw [← compare_lt_iff]
  exact ⟨Std.OrientedCmp.lt_of_gt, Std.OrientedCmp.gt_of_lt⟩

open SemVer (digitVal natOf?)

/-- `\s` in the Go regex. -/
def isSpace (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\x0c'

def isSep (c : Char) : Bool := c = '-' || c = '_' || c = '.'

def isAlnum (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'z')

def digits : List Char → Option Nat → Option (Nat × List Char)
  | c :: r, acc =>
    if c.isDigit then digits r (some (acc.getD 0 * 10 + digitVal c))
    else acc.map (·, c :: r)
  | [], acc => acc.map (·, [])

def optSep : List Char → List Char
  | c :: r => if isSep c then r else c :: r
  | [] => []

def release : List Char → Nat → List Nat → List Nat × List Char
  | c :: r, cur, acc =>
    if c.isDigit then release r (cur * 10 + digitVal c) acc
    else if c = '.' && (r.head?.map Char.isDigit).getD false then release r 0 (acc ++ [cur])
    else (acc ++ [cur], c :: r)
  | [], cur, acc => (acc ++ [cur], [])

def word (w : String) (cs : List Char) : Option (List Char) :=
  if w.toList.isPrefixOf cs then some (cs.drop w.length) else none

/-- The first spelling that matches, tried longest first: the regex's alternation with a
shorter spelling can only fail on the letters left over. -/
def spelling : List (String × α) → List Char → Option (α × List Char)
  | [], _ => none
  | (w, x) :: ws, cs =>
    match word w cs with
    | some r => some (x, r)
    | none => spelling ws cs

def number (cs : List Char) : Nat × List Char :=
  let r := optSep cs
  match digits r none with
  | some (n, r) => (n, r)
  | none => (0, r)

def preP (cs : List Char) : Option ((PreTag × Nat) × List Char) :=
  match spelling [("preview", PreTag.rc), ("alpha", .a), ("beta", .b), ("pre", .rc),
      ("rc", .rc), ("a", .a), ("b", .b), ("c", .rc)] (optSep cs) with
  | some (t, r) => let (n, r) := number r; some ((t, n), r)
  | none => none

def postP (cs : List Char) : Option (Nat × List Char) :=
  match cs with
  | '-' :: r =>
    match digits r none with
    | some (n, r) => some (n, r)
    | none => postWord cs
  | _ => postWord cs
where
  postWord (cs : List Char) : Option (Nat × List Char) :=
    match spelling [("post", ()), ("rev", ()), ("r", ())] (optSep cs) with
    | some ((), r) => some (number r)
    | none => none

def devP (cs : List Char) : Option (Nat × List Char) :=
  match word "dev" (optSep cs) with
  | some r => some (number r)
  | none => none

def localSegs : List Char → List Char → List (List Char) → Option (List (List Char) × List Char)
  | c :: r, cur, acc =>
    if isAlnum c then localSegs r (cur ++ [c]) acc
    else if isSep c && cur ≠ [] && (r.head?.map isAlnum).getD false then
      localSegs r [] (acc ++ [cur])
    else if cur = [] then none else some (acc ++ [cur], c :: r)
  | [], cur, acc => if cur = [] then none else some (acc ++ [cur], [])

def localSeg (cs : List Char) : LocalSeg :=
  match natOf? cs with
  | some n => .num n
  | none => .str (String.ofList cs)

def stripZeros (l : List Nat) : List Nat := (l.reverse.dropWhile (· = 0)).reverse

/-- The PEP 440 grammar over lower-cased text, or `none` outside it. -/
def parseStd (cs : List Char) : Option Pep440Std := do
  let cs := cs.dropWhile isSpace
  let cs := match cs with
    | 'v' :: r => r
    | r => r
  let (epoch, cs) := match digits cs none with
    | some (n, '!' :: r) => (n, r)
    | _ => (0, cs)
  let (rel, cs) ← match cs with
    | c :: r => if c.isDigit then some (release r (digitVal c) []) else none
    | [] => none
  let (pre, cs) := match preP cs with
    | some (p, r) => (some p, r)
    | none => (none, cs)
  let (post, cs) := match postP cs with
    | some (n, r) => (some n, r)
    | none => (none, cs)
  let (dev, cs) := match devP cs with
    | some (n, r) => (some n, r)
    | none => (none, cs)
  let (loc, cs) ← match cs with
    | '+' :: r => localSegs r [] []
    | r => some ([], r)
  if cs.all isSpace then
    some { epoch, release := stripZeros rel, pre, post, dev, localPart := loc.map localSeg }
  else none

/-- `tokens`' loop: the current token and the tokens so far, each reversed, so it runs in
constant stack on a long version. -/
def tokensAux : List Char → List Char → Nat → List (List Char) → List (List Char)
  | [], cur, _, out => (if cur = [] then out else cur.reverse :: out).reverse
  | c :: r, cur, kind, out =>
    let k := if c.isDigit then 1 else if 'a' ≤ c && c ≤ 'z' then 2 else 0
    if k ≠ 0 && k = kind then tokensAux r (c :: cur) kind out
    else
      let out := if cur = [] then out else cur.reverse :: out
      if k ≠ 0 then tokensAux r [c] k out
      else if c = '.' || c = '-' then tokensAux r [] 0 ([c] :: out)
      else tokensAux r [] 0 out

/-- Runs of digits, runs of letters, and single `.` and `-`, as the Go regex
`(\d+|[a-z]+|\.|-)`; anything else is skipped. -/
def tokens (cs : List Char) : List (List Char) := tokensAux cs [] 0 []

def legacyPart (p : List Char) : List Char :=
  let p := if p = "pre".toList || p = "preview".toList || p = "rc".toList then ['c']
    else if p = ['-'] then "final-".toList
    else if p = "dev".toList then ['@']
    else p
  match p with
  | c :: _ => if c.isDigit then List.replicate (8 - p.length) '0' ++ p else '*' :: p
  | [] => p

/-- Adds one encoded part to the parts so far, newest first, as `parsePyPIVersionParts`. -/
def pushPart (acc : List (List Char)) (p : List Char) : List (List Char) :=
  if p = [] || p = ['.'] then acc else
    let q := legacyPart p
    let acc := if q.head? = some '*' then
        let acc := if compare (String.ofList q) "*final" = .lt then
            acc.dropWhile (· = "*final-".toList) else acc
        acc.dropWhile (· = "00000000".toList)
      else acc
    q :: acc

def legacyOf (cs : List Char) : String :=
  String.ofList ((tokens cs ++ ["final".toList]).foldl pushPart []).reverse.flatten

def lower (s : String) : List Char := s.toList.map Char.toLower

/-- Parses a version as osv-scalibr's `ParsePyPIVersion`; it never fails. -/
def parse (s : String) : Pep440 :=
  match parseStd (lower s) with
  | some v => .std v
  | none => .legacy (legacyOf (lower s))

end Pep440

end PkgGuard
