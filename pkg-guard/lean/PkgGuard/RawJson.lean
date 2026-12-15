/-!
# JSON over bytes, keeping a value's raw bytes

An index line holds a record's `ranges` as the source wrote them (their key order, their
numbers), and an export runs to gigabytes of JSON of which the index keeps a fraction. `Lean.Json`
sorts object keys and builds every value, so OSV records go through this scanner and everything
else (the meta, the run records, the KEV catalogue) through `Lean.Json`.

The syntax is `encoding/json`'s: a string holds no raw control character, a number has no
leading zero, and the nesting stops at 64 (matching `Lockfile.maxDepth`, so `Lean.Json.parse`
never overflows the stack on an emitted spec). Strings decode as Go decodes them: a byte that
is not UTF-8 and a lone surrogate escape each become U+FFFD. The difference: field names match
exactly, where Go also takes them in any case.
-/

namespace PkgGuard.RawJson

/-- The bytes `start` to `stop` of a document: one value, without the space around it. -/
structure Span where
  start : Nat
  stop : Nat
  deriving Inhabited

/-- The byte at `i`; past the end `0`, which no JSON token holds. -/
@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

@[inline] def isSpace (c : UInt8) : Bool := c == 0x20 || c == 0x0a || c == 0x0d || c == 0x09

partial def skipSpace (b : ByteArray) (i : Nat) : Nat :=
  if isSpace (byteAt b i) then skipSpace b (i + 1) else i

@[inline] def isDigit (c : UInt8) : Bool := 0x30 ≤ c && c ≤ 0x39

def isHex (c : UInt8) : Bool :=
  isDigit c || (0x61 ≤ c && c ≤ 0x66) || (0x41 ≤ c && c ≤ 0x46)

/-! The `skip` functions return the end of what they read, and `0` on a syntax error: nothing
ends at 0, and a value is read per string of a list that can hold thousands. -/

/-- From just after the opening quote. -/
partial def skipString (b : ByteArray) (i : Nat) : Nat :=
  let c := byteAt b i
  if c == 0x22 then i + 1
  else if c < 0x20 then 0
  else if c != 0x5c then skipString b (i + 1)
  else
    let e := byteAt b (i + 1)
    if e == 0x75 then
      if isHex (byteAt b (i + 2)) && isHex (byteAt b (i + 3)) && isHex (byteAt b (i + 4))
          && isHex (byteAt b (i + 5)) then skipString b (i + 6)
      else 0
    else if e == 0x22 || e == 0x5c || e == 0x2f || e == 0x62 || e == 0x66 || e == 0x6e
        || e == 0x72 || e == 0x74 then skipString b (i + 2)
    else 0

partial def skipDigits (b : ByteArray) (i : Nat) : Nat :=
  if isDigit (byteAt b i) then skipDigits b (i + 1) else i

def skipNumber (b : ByteArray) (i : Nat) : Nat :=
  let i := if byteAt b i == 0x2d then i + 1 else i
  let first := byteAt b i
  if !isDigit first then 0 else
  let i := if first == 0x30 then i + 1 else skipDigits b i
  let fraction :=
    if byteAt b i == 0x2e then
      let j := skipDigits b (i + 1)
      if j == i + 1 then 0 else j
    else i
  if fraction == 0 then 0 else
  let c := byteAt b fraction
  if c == 0x65 || c == 0x45 then
    let s := byteAt b (fraction + 1)
    let k := if s == 0x2b || s == 0x2d then fraction + 2 else fraction + 1
    let j := skipDigits b k
    if j == k then 0 else j
  else fraction

def skipWord (b : ByteArray) (i : Nat) (word : List UInt8) : Nat :=
  go i word
where
  go (i : Nat) : List UInt8 → Nat
    | [] => i
    | c :: cs => if byteAt b i == c then go (i + 1) cs else 0

def maxDepth : Nat := 64

mutual
  /-- From the first byte of a value. -/
  partial def skipValue (b : ByteArray) (i : Nat) (depth : Nat := 0) : Nat :=
    let c := byteAt b i
    if c == 0x22 then skipString b (i + 1)
    else if c == 0x7b then
      if depth ≥ maxDepth then 0 else
      let j := skipSpace b (i + 1)
      if byteAt b j == 0x7d then j + 1 else skipFields b j (depth + 1)
    else if c == 0x5b then
      if depth ≥ maxDepth then 0 else
      let j := skipSpace b (i + 1)
      if byteAt b j == 0x5d then j + 1 else skipItems b j (depth + 1)
    else if c == 0x74 then skipWord b i [0x74, 0x72, 0x75, 0x65]
    else if c == 0x66 then skipWord b i [0x66, 0x61, 0x6c, 0x73, 0x65]
    else if c == 0x6e then skipWord b i [0x6e, 0x75, 0x6c, 0x6c]
    else skipNumber b i

  partial def skipFields (b : ByteArray) (i : Nat) (depth : Nat) : Nat :=
    if byteAt b i != 0x22 then 0 else
    let j := skipString b (i + 1)
    if j == 0 then 0 else
    let j := skipSpace b j
    if byteAt b j != 0x3a then 0 else
    let j := skipValue b (skipSpace b (j + 1)) depth
    if j == 0 then 0 else
    let j := skipSpace b j
    let c := byteAt b j
    if c == 0x7d then j + 1
    else if c == 0x2c then skipFields b (skipSpace b (j + 1)) depth
    else 0

  partial def skipItems (b : ByteArray) (i : Nat) (depth : Nat) : Nat :=
    let j := skipValue b i depth
    if j == 0 then 0 else
    let j := skipSpace b j
    let c := byteAt b j
    if c == 0x5d then j + 1
    else if c == 0x2c then skipItems b (skipSpace b (j + 1)) depth
    else 0
end

/-- The first value of a document, as a streaming decoder reads it: what follows is not read. -/
def first? (b : ByteArray) : Option Span :=
  let i := skipSpace b 0
  let j := skipValue b i
  if j == 0 then none else some ⟨i, j⟩

/-- The whole document as one value: only space may follow it. -/
def whole? (b : ByteArray) : Option Span :=
  match first? b with
  | some s => if skipSpace b s.stop == b.size then some s else none
  | none => none

/-! ## Reading a value already checked -/

def hexValue (c : UInt8) : Nat :=
  if isDigit c then (c - 0x30).toNat
  else if c ≥ 0x61 then (c - 0x61).toNat + 10
  else (c - 0x41).toNat + 10

def u4 (b : ByteArray) (i : Nat) : Nat :=
  hexValue (byteAt b i) * 4096 + hexValue (byteAt b (i + 1)) * 256
    + hexValue (byteAt b (i + 2)) * 16 + hexValue (byteAt b (i + 3))

def pushRune (out : ByteArray) (r : Nat) : ByteArray :=
  if r < 0x80 then out.push r.toUInt8
  else if r < 0x800 then (out.push (0xc0 + r / 64).toUInt8).push (0x80 + r % 64).toUInt8
  else if r < 0x10000 then
    ((out.push (0xe0 + r / 4096).toUInt8).push (0x80 + r / 64 % 64).toUInt8).push
      (0x80 + r % 64).toUInt8
  else
    (((out.push (0xf0 + r / 262144).toUInt8).push (0x80 + r / 4096 % 64).toUInt8).push
      (0x80 + r / 64 % 64).toUInt8).push (0x80 + r % 64).toUInt8

def replacement : Nat := 0xfffd

/-- The length of the valid UTF-8 sequence at `i`, `0` when there is none: no overlong form, no
surrogate, nothing past U+10FFFF. -/
def utf8Length (b : ByteArray) (i : Nat) : Nat :=
  let c := byteAt b i
  let c1 := byteAt b (i + 1)
  let c2 := byteAt b (i + 2)
  let c3 := byteAt b (i + 3)
  let tail (x : UInt8) : Bool := 0x80 ≤ x && x ≤ 0xbf
  if c < 0x80 then 1
  else if c < 0xc2 then 0
  else if c < 0xe0 then if tail c1 then 2 else 0
  else if c < 0xf0 then
    let low : UInt8 := if c == 0xe0 then 0xa0 else 0x80
    let high : UInt8 := if c == 0xed then 0x9f else 0xbf
    if low ≤ c1 && c1 ≤ high && tail c2 then 3 else 0
  else if c < 0xf5 then
    let low : UInt8 := if c == 0xf0 then 0x90 else 0x80
    let high : UInt8 := if c == 0xf4 then 0x8f else 0xbf
    if low ≤ c1 && c1 ≤ high && tail c2 && tail c3 then 4 else 0
  else 0

/-- From just after the opening quote of a checked string, to its closing quote. -/
partial def unquote (b : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  let c := byteAt b i
  if c == 0x22 then out
  else if c == 0x5c then
    let e := byteAt b (i + 1)
    if e == 0x75 then
      let r := u4 b (i + 2)
      if 0xd800 ≤ r && r < 0xe000 then
        let low := if byteAt b (i + 6) == 0x5c && byteAt b (i + 7) == 0x75 then u4 b (i + 8) else 0
        if r < 0xdc00 && 0xdc00 ≤ low && low < 0xe000 then
          unquote b (i + 12) (pushRune out (0x10000 + (r - 0xd800) * 1024 + (low - 0xdc00)))
        else unquote b (i + 6) (pushRune out replacement)
      else unquote b (i + 6) (pushRune out r)
    else
      let o : UInt8 :=
        if e == 0x62 then 0x08 else if e == 0x66 then 0x0c else if e == 0x6e then 0x0a
        else if e == 0x72 then 0x0d else if e == 0x74 then 0x09 else e
      unquote b (i + 2) (out.push o)
  else if c < 0x80 then unquote b (i + 1) (out.push c)
  else
    let n := utf8Length b i
    if n == 0 then unquote b (i + 1) (pushRune out replacement)
    else unquote b (i + n) (out.append (b.extract i (i + n)))

/-- A checked string as text. `unquote` writes only valid UTF-8, so the check cannot fail. -/
def stringAt (b : ByteArray) (s : Span) : String :=
  (String.fromUTF8? (unquote b (s.start + 1) ByteArray.empty)).getD ""

@[inline] def isNull (b : ByteArray) (s : Span) : Bool := byteAt b s.start == 0x6e
@[inline] def isString (b : ByteArray) (s : Span) : Bool := byteAt b s.start == 0x22
@[inline] def isObject (b : ByteArray) (s : Span) : Bool := byteAt b s.start == 0x7b
@[inline] def isArray (b : ByteArray) (s : Span) : Bool := byteAt b s.start == 0x5b

/-- The members of a checked object, in order. -/
partial def fields (b : ByteArray) (s : Span) : Array (String × Span) :=
  let i := skipSpace b (s.start + 1)
  if byteAt b i == 0x7d then #[] else go i #[]
where
  go (i : Nat) (acc : Array (String × Span)) : Array (String × Span) :=
    let keyEnd := skipString b (i + 1)
    let key := stringAt b ⟨i, keyEnd⟩
    let v := skipSpace b (skipSpace b keyEnd + 1)
    let stop := skipValue b v
    let acc := acc.push (key, ⟨v, stop⟩)
    let j := skipSpace b stop
    if byteAt b j == 0x2c then go (skipSpace b (j + 1)) acc else acc

/-- The items of a checked array, in order. -/
partial def items (b : ByteArray) (s : Span) : Array Span :=
  let i := skipSpace b (s.start + 1)
  if byteAt b i == 0x5d then #[] else go i #[]
where
  go (i : Nat) (acc : Array Span) : Array Span :=
    let stop := skipValue b i
    let acc := acc.push ⟨i, stop⟩
    let j := skipSpace b stop
    if byteAt b j == 0x2c then go (skipSpace b (j + 1)) acc else acc

/-- The member named `k`, the last one when the name repeats. -/
def field? (fs : Array (String × Span)) (k : String) : Option Span :=
  (fs.findRev? (·.1 == k)).map (·.2)

/-! ## Writing as `encoding/json` writes -/

def hexDigit (n : Nat) : UInt8 := (if n < 10 then 0x30 + n else 0x61 + n - 10).toUInt8

def pushU (out : ByteArray) (r : Nat) : ByteArray :=
  (((((out.push 0x5c).push 0x75).push (hexDigit (r / 4096 % 16))).push (hexDigit (r / 256 % 16))).push
    (hexDigit (r / 16 % 16))).push (hexDigit (r % 16))

/-- The bytes of a U+2028 or U+2029 at `i`: `json.Marshal` escapes them with `<`, `>` and `&`. -/
@[inline] def isLineSeparator (b : ByteArray) (i : Nat) : Bool :=
  byteAt b i == 0xe2 && byteAt b (i + 1) == 0x80 && (byteAt b (i + 2) &&& 0xfe) == 0xa8

/-- A string as `json.Marshal` writes it. -/
def pushStringStep (b : ByteArray) (i : Nat) (out : ByteArray) : Nat × ByteArray :=
  let c := byteAt b i
  if c == 0x22 || c == 0x5c then (i + 1, (out.push 0x5c).push c)
  else if c == 0x08 then (i + 1, (out.push 0x5c).push 0x62)
  else if c == 0x0c then (i + 1, (out.push 0x5c).push 0x66)
  else if c == 0x0a then (i + 1, (out.push 0x5c).push 0x6e)
  else if c == 0x0d then (i + 1, (out.push 0x5c).push 0x72)
  else if c == 0x09 then (i + 1, (out.push 0x5c).push 0x74)
  else if c < 0x20 || c == 0x3c || c == 0x3e || c == 0x26 then (i + 1, pushU out c.toNat)
  else if i + 3 ≤ b.size && isLineSeparator b i then
    (i + 3, pushU out (0x2028 + (byteAt b (i + 2) - 0xa8).toNat))
  else (i + 1, out.push c)

theorem pushStringStep_gt (b : ByteArray) (i : Nat) (out : ByteArray) :
    i < (pushStringStep b i out).1 := by
  unfold pushStringStep
  dsimp only
  repeat (split <;> try omega)

def pushString (out : ByteArray) (s : String) : ByteArray :=
  let b := s.toUTF8
  go b 0 (out.push 0x22) |>.push 0x22
where
  go (b : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
    if _ : i < b.size then
      let r := pushStringStep b i out
      go b r.1 r.2
    else out
  termination_by b.size - i
  decreasing_by
    have := pushStringStep_gt b i out
    omega

/-- Like `pushString`, stopping and returning `none` as soon as `out` exceeds `limit` bytes. -/
def pushStringLimit (limit : Nat) (out : ByteArray) (s : String) : Option ByteArray :=
  let b := s.toUTF8
  let out := out.push 0x22
  if out.size > limit then none
  else
    match go b 0 out with
    | none => none
    | some out =>
      let out := out.push 0x22
      if out.size > limit then none else some out
where
  go (b : ByteArray) (i : Nat) (out : ByteArray) : Option ByteArray :=
    if _ : i < b.size then
      let r := pushStringStep b i out
      if r.2.size > limit then none
      else go b r.1 r.2
    else some out
  termination_by b.size - i
  decreasing_by
    have := pushStringStep_gt b i out
    omega

/-- One step of compacting a checked JSON value into `out`: strips non-string whitespace,
escapes `<`, `>`, `&`, U+2028 and U+2029 as `json.Marshal` writes a `json.RawMessage`, and
replaces any invalid UTF-8 byte sequence with U+FFFD (`pushRune out replacement`), matching
`unquote`. -/
def pushCompactStep (b : ByteArray) (stop i : Nat) (inString : Bool) (out : ByteArray) :
    Nat × Bool × ByteArray :=
  let c := byteAt b i
  if c == 0x3c || c == 0x3e || c == 0x26 then
    (i + 1, inString, pushU out c.toNat)
  else if i + 3 ≤ stop && isLineSeparator b i then
    (i + 3, inString, pushU out (0x2028 + (byteAt b (i + 2) - 0xa8).toNat))
  else if inString then
    if c == 0x5c then
      if i + 1 < stop && byteAt b (i + 1) < 0x80 then
        (i + 2, true, (out.push c).push (byteAt b (i + 1)))
      else
        (i + 1, true, out.push c)
    else if c < 0x80 then
      (i + 1, c != 0x22, out.push c)
    else
      let n := utf8Length b i
      if n > 0 && i + n ≤ stop && i + n ≤ b.size then
        (i + n, true, out.append (b.extract i (i + n)))
      else
        (i + 1, true, pushRune out replacement)
  else if isSpace c then
    (i + 1, false, out)
  else if c < 0x80 then
    (i + 1, c == 0x22, out.push c)
  else
    let n := utf8Length b i
    if n > 0 && i + n ≤ stop && i + n ≤ b.size then
      (i + n, false, out.append (b.extract i (i + n)))
    else
      (i + 1, false, pushRune out replacement)

theorem pushCompactStep_gt (b : ByteArray) (stop i : Nat) (inString : Bool) (out : ByteArray) :
    i < (pushCompactStep b stop i inString out).1 := by
  unfold pushCompactStep
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · split
        · split <;> omega
        · split
          · omega
          · split
            · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
            · omega
      · split
        · omega
        · split
          · omega
          · split
            · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
            · omega

/-- A checked value without its space and with `<`, `>`, `&` and the line separators escaped,
as `json.Marshal` writes a `json.RawMessage`, replacing invalid UTF-8 bytes with U+FFFD. -/
def pushCompact (out : ByteArray) (b : ByteArray) (s : Span) : ByteArray :=
  go s.start false out
where
  go (i : Nat) (inString : Bool) (out : ByteArray) : ByteArray :=
    if _ : i < s.stop then
      let r := pushCompactStep b s.stop i inString out
      go r.1 r.2.1 r.2.2
    else out
  termination_by s.stop - i
  decreasing_by
    have := pushCompactStep_gt b s.stop i inString out
    omega

/-- Like `pushCompact`, stopping and returning `none` if the output exceeds `limit` bytes. -/
def pushCompactLimit (limit : Nat) (out : ByteArray) (b : ByteArray) (s : Span) :
    Option ByteArray :=
  if out.size > limit then none else go s.start false out
where
  go (i : Nat) (inString : Bool) (out : ByteArray) : Option ByteArray :=
    if _ : i < s.stop then
      let r := pushCompactStep b s.stop i inString out
      if r.2.2.size > limit then none
      else go r.1 r.2.1 r.2.2
    else some out
  termination_by s.stop - i
  decreasing_by
    have := pushCompactStep_gt b s.stop i inString out
    omega

/-! ## UTF-8 validity proofs for `pushCompact` -/

/-- Strictly valid UTF-8 from byte offset `i` with `fuel` steps, matching `c/common.h`'s
`is_valid_utf8`. -/
def validUtf8Fuel (b : ByteArray) (i : Nat) : Nat → Bool
  | 0 => !(i < b.size)
  | fuel + 1 =>
    if i < b.size then
      let n := utf8Length b i
      if n == 0 || i + n > b.size then false
      else validUtf8Fuel b (i + n) fuel
    else true

def isValidUtf8 (b : ByteArray) : Bool := validUtf8Fuel b 0 b.size

theorem byteAt_append (a b : ByteArray) (i : Nat) :
    byteAt (a ++ b) i = if i < a.size then byteAt a i else byteAt b (i - a.size) := by
  unfold byteAt
  simp only [ByteArray.size_append]
  by_cases h1 : i < a.size
  · have h2 : i < a.size + b.size := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    exact ByteArray.getElem_append_left h1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i < a.size + b.size
    · have h3 : i - a.size < b.size := by omega
      simp only [h2, h3, ↓reduceDIte]
      exact ByteArray.getElem_append_right (Nat.not_lt.mp h1)
    · have h3 : ¬ (i - a.size < b.size) := by omega
      simp [h2, h3]

theorem byteAt_extract (b : ByteArray) (start stop i : Nat) (hstop : stop ≤ b.size) :
    byteAt (b.extract start stop) i =
      if start + i < stop then byteAt b (start + i) else 0 := by
  unfold byteAt
  simp only [ByteArray.size_extract, Nat.min_eq_left hstop]
  by_cases h1 : start + i < stop
  · have h2 : i < stop - start := by omega
    have h3 : start + i < b.size := by omega
    simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    exact ByteArray.getElem_extract (by simp [ByteArray.size_extract, Nat.min_eq_left hstop]; omega)
  · have h2 : ¬ (i < stop - start) := by omega
    simp [h1, h2]

theorem utf8Length_congr (a b : ByteArray) (i j : Nat)
    (h0 : byteAt a i = byteAt b j)
    (h1 : byteAt a (i + 1) = byteAt b (j + 1))
    (h2 : byteAt a (i + 2) = byteAt b (j + 2))
    (h3 : byteAt a (i + 3) = byteAt b (j + 3)) :
    utf8Length a i = utf8Length b j := by
  unfold utf8Length
  simp [h0, h1, h2, h3]

theorem byteAt_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  rw [byteAt_append]; simp [h]

theorem byteAt_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    byteAt (a ++ b) i = byteAt b (i - a.size) := by
  rw [byteAt_append]; simp [Nat.not_lt.mpr h]

/-- If `utf8Length a i` is non-zero and `b` agrees with `a` on those `utf8Length a i` bytes
starting at `j`, then `utf8Length b j = utf8Length a i`. -/
theorem utf8Length_eq_of_prefix (a b : ByteArray) (i j : Nat)
    (hn : utf8Length a i ≠ 0)
    (heq : ∀ k, k < utf8Length a i → byteAt b (j + k) = byteAt a (i + k)) :
    utf8Length b j = utf8Length a i := by
  have hpos : 0 < utf8Length a i := Nat.pos_of_ne_zero hn
  have h0 : byteAt b j = byteAt a i := by simpa using heq 0 hpos
  have hlen := fun k (hk : k < utf8Length a i) => heq k hk
  unfold utf8Length at hn hlen ⊢
  dsimp only at hn hlen ⊢
  rw [h0]
  by_cases hc0 : byteAt a i < 0x80
  · simp [hc0]
  · simp only [hc0, ↓reduceIte] at hn hlen ⊢
    by_cases hc1 : byteAt a i < 0xc2
    · simp [hc1] at hn
    · simp only [hc1, ↓reduceIte] at hn hlen ⊢
      by_cases hc2 : byteAt a i < 0xe0
      · simp only [hc2, ↓reduceIte] at hn hlen ⊢
        by_cases ht : (decide (0x80 ≤ byteAt a (i + 1)) && decide (byteAt a (i + 1) ≤ 0xbf)) = true
        · simp only [ht, ↓reduceIte] at hlen
          have h1 : byteAt b (j + 1) = byteAt a (i + 1) := hlen 1 (by decide)
          simp [h1, ht]
        · simp [ht] at hn
      · simp only [hc2, ↓reduceIte] at hn hlen ⊢
        by_cases hc3 : byteAt a i < 0xf0
        · simp only [hc3, ↓reduceIte] at hn hlen ⊢
          by_cases ht :
              (decide ((if byteAt a i == 0xe0 then (0xa0 : UInt8) else 0x80) ≤ byteAt a (i + 1)) &&
               decide (byteAt a (i + 1) ≤ (if byteAt a i == 0xed then (0x9f : UInt8) else 0xbf)) &&
               (decide (0x80 ≤ byteAt a (i + 2)) && decide (byteAt a (i + 2) ≤ 0xbf))) = true
          · simp only [ht, ↓reduceIte] at hlen
            have h1 : byteAt b (j + 1) = byteAt a (i + 1) := hlen 1 (by decide)
            have h2 : byteAt b (j + 2) = byteAt a (i + 2) := hlen 2 (by decide)
            simp [h1, h2]
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hn
            contradiction
        · simp only [hc3, ↓reduceIte] at hn hlen ⊢
          by_cases hc4 : byteAt a i < 0xf5
          · simp only [hc4, ↓reduceIte] at hn hlen ⊢
            by_cases ht :
                (decide ((if byteAt a i == 0xf0 then (0x90 : UInt8) else 0x80) ≤ byteAt a (i + 1)) &&
                 decide (byteAt a (i + 1) ≤ (if byteAt a i == 0xf4 then (0x8f : UInt8) else 0xbf)) &&
                 (decide (0x80 ≤ byteAt a (i + 2)) && decide (byteAt a (i + 2) ≤ 0xbf)) &&
                 (decide (0x80 ≤ byteAt a (i + 3)) && decide (byteAt a (i + 3) ≤ 0xbf))) = true
            · simp only [ht, ↓reduceIte] at hlen
              have h1 : byteAt b (j + 1) = byteAt a (i + 1) := hlen 1 (by decide)
              have h2 : byteAt b (j + 2) = byteAt a (i + 2) := hlen 2 (by decide)
              have h3 : byteAt b (j + 3) = byteAt a (i + 3) := hlen 3 (by decide)
              simp [h1, h2, h3]
            · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hn
              contradiction
          · simp [hc4] at hn

theorem utf8Length_append_left (a b : ByteArray) (i : Nat)
    (hn : utf8Length a i ≠ 0) (hle : i + utf8Length a i ≤ a.size) :
    utf8Length (a ++ b) i = utf8Length a i :=
  utf8Length_eq_of_prefix a (a ++ b) i i hn fun k hk => byteAt_append_left a b (i + k) (by omega)

theorem validUtf8Fuel_mono (b : ByteArray) :
    ∀ (f1 f2 i : Nat), b.size - i ≤ f1 → f1 ≤ f2 →
      validUtf8Fuel b i f1 = validUtf8Fuel b i f2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 i hle _
    have hge : ¬ (i < b.size) := by omega
    cases f2 <;> simp [validUtf8Fuel, hge]
  | succ f1 ih =>
    intro f2 i hle h12
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [validUtf8Fuel]
      by_cases hlt : i < b.size
      · simp only [hlt, ↓reduceIte]
        by_cases hbad : (utf8Length b i == 0 || decide (i + utf8Length b i > b.size)) = true
        · simp [hbad]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hpos : 0 < utf8Length b i := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
            omega
          exact ih f2 (i + utf8Length b i) (by omega) (by omega)
      · simp [hlt]

theorem validUtf8Fuel_append_right (a b : ByteArray) :
    ∀ (fuel i : Nat), a.size ≤ i →
      validUtf8Fuel (a ++ b) i fuel = validUtf8Fuel b (i - a.size) fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hge
    simp only [validUtf8Fuel, ByteArray.size_append]
    by_cases hlt : i < a.size + b.size
    · have hlt' : i - a.size < b.size := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ (i - a.size < b.size) := by omega
      simp [hlt, hlt']
  | succ fuel ih =>
    intro i hge
    simp only [validUtf8Fuel, ByteArray.size_append]
    by_cases hlt : i < a.size + b.size
    · have hlt' : i - a.size < b.size := by omega
      simp only [hlt, hlt', ↓reduceIte]
      have hlen : utf8Length (a ++ b) i = utf8Length b (i - a.size) := by
        apply utf8Length_congr
        · exact byteAt_append_right a b i hge
        · rw [byteAt_append_right a b (i + 1) (by omega)]; congr 1; omega
        · rw [byteAt_append_right a b (i + 2) (by omega)]; congr 1; omega
        · rw [byteAt_append_right a b (i + 3) (by omega)]; congr 1; omega
      rw [hlen]
      have hgt : (decide (i + utf8Length b (i - a.size) > a.size + b.size)) =
          (decide (i - a.size + utf8Length b (i - a.size) > b.size)) := by
        by_cases h : i + utf8Length b (i - a.size) > a.size + b.size
        · have h' : i - a.size + utf8Length b (i - a.size) > b.size := by omega
          simp [h, h']
        · have h' : ¬ (i - a.size + utf8Length b (i - a.size) > b.size) := by omega
          simp [h, h']
      rw [hgt]
      split
      · rfl
      · have heq : i + utf8Length b (i - a.size) - a.size =
            i - a.size + utf8Length b (i - a.size) := by omega
        rw [← heq]
        exact ih (i + utf8Length b (i - a.size)) (by omega)
    · have hlt' : ¬ (i - a.size < b.size) := by omega
      simp [hlt, hlt']

theorem validUtf8Fuel_append (a b : ByteArray) :
    ∀ (fa i : Nat), a.size - i ≤ fa → i ≤ a.size →
      validUtf8Fuel a i fa = true → isValidUtf8 b = true →
      validUtf8Fuel (a ++ b) i (fa + b.size) = true := by
  intro fa
  induction fa with
  | zero =>
    intro i hfa hle _ hb
    have heq : i = a.size := by omega
    subst heq
    rw [Nat.zero_add, validUtf8Fuel_append_right a b b.size a.size (Nat.le_refl _), Nat.sub_self]
    exact hb
  | succ fa ih =>
    intro i hfa hle ha hb
    by_cases hlt : i < a.size
    · simp only [validUtf8Fuel, hlt, ↓reduceIte] at ha
      by_cases hbad : (utf8Length a i == 0 || decide (i + utf8Length a i > a.size)) = true
      · simp [hbad] at ha
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at ha
        have hn_ne : utf8Length a i ≠ 0 := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
          exact hbad.1
        have hbound : i + utf8Length a i ≤ a.size := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
          omega
        have hlen := utf8Length_append_left a b i hn_ne hbound
        rw [Nat.add_right_comm]
        simp only [validUtf8Fuel, ByteArray.size_append]
        have hlt' : i < a.size + b.size := by omega
        have hbad' : (utf8Length (a ++ b) i == 0 || decide (i + utf8Length (a ++ b) i > a.size + b.size)) = false := by
          rw [hlen]
          have h1 : (utf8Length a i == 0) = false := beq_false_of_ne hn_ne
          have h2 : ¬ (i + utf8Length a i > a.size + b.size) := by omega
          simp [h1, h2]
        simp only [hlt', ↓reduceIte, hbad', Bool.false_eq_true]
        rw [hlen]
        exact ih (i + utf8Length a i) (by omega) hbound ha hb
    · have heq : i = a.size := by omega
      subst heq
      rw [validUtf8Fuel_append_right a b _ a.size (Nat.le_refl _), Nat.sub_self]
      rw [← validUtf8Fuel_mono b b.size (fa + 1 + b.size) 0 (by omega) (by omega)]
      exact hb

theorem isValidUtf8_append (a b : ByteArray) (ha : isValidUtf8 a = true)
    (hb : isValidUtf8 b = true) : isValidUtf8 (a ++ b) = true := by
  unfold isValidUtf8
  rw [ByteArray.size_append]
  exact validUtf8Fuel_append a b a.size 0 (Nat.le_refl _) (Nat.zero_le _) ha hb

theorem isValidUtf8_empty : isValidUtf8 ByteArray.empty = true := by decide

theorem isValidUtf8_singleton_ascii (c : UInt8) (hc : c < 0x80) :
    isValidUtf8 (ByteArray.mk #[c]) = true := by
  unfold isValidUtf8
  have hsz : (ByteArray.mk #[c]).size = 1 := rfl
  rw [hsz]
  simp only [validUtf8Fuel, hsz, Nat.zero_lt_one, ↓reduceIte]
  have hlen : utf8Length (ByteArray.mk #[c]) 0 = 1 := by
    unfold utf8Length byteAt
    have h0 : (ByteArray.mk #[c])[0] = c := rfl
    simp [hsz, h0, hc]
  simp [hlen]

theorem push_eq_append_singleton (a : ByteArray) (c : UInt8) :
    a.push c = a ++ ByteArray.mk #[c] := by
  apply ByteArray.ext
  simp [ByteArray.data_push, ByteArray.data_append]

theorem isValidUtf8_push_ascii (a : ByteArray) (c : UInt8)
    (ha : isValidUtf8 a = true) (hc : c < 0x80) : isValidUtf8 (a.push c) = true := by
  rw [push_eq_append_singleton]
  exact isValidUtf8_append a (ByteArray.mk #[c]) ha (isValidUtf8_singleton_ascii c hc)

theorem hexDigit_lt_80 (n : Nat) (hn : n < 16) : hexDigit n < 0x80 := by
  have hfin : ∀ k : Fin 16, hexDigit k.val < 0x80 := by decide
  exact hfin ⟨n, hn⟩

theorem isValidUtf8_pushU (a : ByteArray) (r : Nat) (ha : isValidUtf8 a = true) :
    isValidUtf8 (pushU a r) = true := by
  unfold pushU
  apply isValidUtf8_push_ascii _ _ _ (hexDigit_lt_80 _ (Nat.mod_lt _ (by decide)))
  apply isValidUtf8_push_ascii _ _ _ (hexDigit_lt_80 _ (Nat.mod_lt _ (by decide)))
  apply isValidUtf8_push_ascii _ _ _ (hexDigit_lt_80 _ (Nat.mod_lt _ (by decide)))
  apply isValidUtf8_push_ascii _ _ _ (hexDigit_lt_80 _ (Nat.mod_lt _ (by decide)))
  apply isValidUtf8_push_ascii _ _ _ (by decide)
  exact isValidUtf8_push_ascii _ _ ha (by decide)

theorem isValidUtf8_replacement_bytes :
    isValidUtf8 (ByteArray.mk #[0xef, 0xbf, 0xbd]) = true := by decide

theorem isValidUtf8_pushRune_replacement (a : ByteArray) (ha : isValidUtf8 a = true) :
    isValidUtf8 (pushRune a replacement) = true := by
  have heq : pushRune a replacement = a ++ ByteArray.mk #[0xef, 0xbf, 0xbd] := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [pushRune, replacement, ByteArray.data_append]
    change (((a.data.push 0xef).push 0xbf).push 0xbd).toList = (a.data ++ #[0xef, 0xbf, 0xbd]).toList
    simp [Array.toList_push, Array.toList_append, List.append_assoc]
  rw [heq]
  exact isValidUtf8_append a _ ha isValidUtf8_replacement_bytes

theorem isValidUtf8_extract_utf8 (b : ByteArray) (i : Nat)
    (hn : 0 < utf8Length b i) (hle : i + utf8Length b i ≤ b.size) :
    isValidUtf8 (b.extract i (i + utf8Length b i)) = true := by
  let n := utf8Length b i
  let seg := b.extract i (i + n)
  have hsz : seg.size = n := by
    have h1 : seg.size = min (i + n) b.size - i := ByteArray.size_extract
    omega
  have hlen : utf8Length seg 0 = n := by
    apply utf8Length_eq_of_prefix b seg i 0 (by omega)
    intro k hk
    rw [Nat.zero_add, byteAt_extract b i (i + n) k hle]
    have hlt : i + k < i + n := by omega
    simp [hlt]
  show isValidUtf8 seg = true
  unfold isValidUtf8
  rw [hsz]
  cases hn_eq : n with
  | zero => omega
  | succ m =>
    simp only [validUtf8Fuel, hsz, hn_eq, Nat.zero_lt_succ, ↓reduceIte, hlen]
    have hbad : (m + 1 == 0 || decide (0 + (m + 1) > m + 1)) = false := by simp
    rw [hbad]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    cases m <;> simp [validUtf8Fuel, hsz, hn_eq]

theorem isValidUtf8_pushCompactStep (b : ByteArray) (stop i : Nat) (inString : Bool)
    (out : ByteArray) (hout : isValidUtf8 out = true) :
    isValidUtf8 (pushCompactStep b stop i inString out).2.2 = true := by
  unfold pushCompactStep
  dsimp only
  split
  · exact isValidUtf8_pushU out _ hout
  · split
    · exact isValidUtf8_pushU out _ hout
    · split
      · split
        · rename_i h5c
          have hc5c : byteAt b i = 0x5c := by simpa using h5c
          have hlt5c : byteAt b i < 0x80 := by rw [hc5c]; decide
          split
          · rename_i hnext
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hnext
            exact isValidUtf8_push_ascii _ _ (isValidUtf8_push_ascii out _ hout hlt5c) hnext.2
          · exact isValidUtf8_push_ascii out _ hout hlt5c
        · split
          · rename_i hlt
            exact isValidUtf8_push_ascii out _ hout (by simpa using hlt)
          · split
            · rename_i hvalid
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
              rw [ByteArray.append_eq]
              exact isValidUtf8_append out _ hout (isValidUtf8_extract_utf8 b i hvalid.1.1 hvalid.2)
            · exact isValidUtf8_pushRune_replacement out hout
      · split
        · exact hout
        · split
          · rename_i hlt
            exact isValidUtf8_push_ascii out _ hout (by simpa using hlt)
          · split
            · rename_i hvalid
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
              rw [ByteArray.append_eq]
              exact isValidUtf8_append out _ hout (isValidUtf8_extract_utf8 b i hvalid.1.1 hvalid.2)
            · exact isValidUtf8_pushRune_replacement out hout

theorem isValidUtf8_pushCompact_go (b : ByteArray) (s : Span) :
    ∀ (k i : Nat) (inString : Bool) (out : ByteArray),
      s.stop - i = k → isValidUtf8 out = true →
      isValidUtf8 (pushCompact.go b s i inString out) = true := by
  intro k
  refine Nat.strongRecOn k fun k ih => ?_
  intro i inString out hk hout
  unfold pushCompact.go
  split
  · rename_i hlt
    have hgt := pushCompactStep_gt b s.stop i inString out
    have hstep := isValidUtf8_pushCompactStep b s.stop i inString out hout
    exact ih (s.stop - (pushCompactStep b s.stop i inString out).1) (by omega) _ _ _ rfl hstep
  · exact hout

/-- `pushCompact` preserves UTF-8 validity on any input bytes and span. -/
theorem isValidUtf8_pushCompact (out b : ByteArray) (s : Span)
    (hout : isValidUtf8 out = true) :
    isValidUtf8 (pushCompact out b s) = true :=
  isValidUtf8_pushCompact_go b s (s.stop - s.start) s.start false out rfl hout

theorem pushCompactLimit_go_valid (limit : Nat) (b : ByteArray) (s : Span) :
    ∀ (k i : Nat) (inString : Bool) (out res : ByteArray),
      s.stop - i = k → isValidUtf8 out = true → out.size ≤ limit →
      pushCompactLimit.go limit b s i inString out = some res →
      isValidUtf8 res = true ∧ res.size ≤ limit := by
  intro k
  refine Nat.strongRecOn k fun k ih => ?_
  intro i inString out res hk hout hsz h
  unfold pushCompactLimit.go at h
  split at h
  · rename_i hlt
    have hgt := pushCompactStep_gt b s.stop i inString out
    dsimp only at h
    split at h
    · simp at h
    · rename_i hle
      have hsz' : (pushCompactStep b s.stop i inString out).2.2.size ≤ limit := by omega
      have hstep := isValidUtf8_pushCompactStep b s.stop i inString out hout
      exact ih (s.stop - (pushCompactStep b s.stop i inString out).1) (by omega) _ _ _ _ rfl hstep hsz' h
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact ⟨hout, hsz⟩

/-- Whenever `pushCompactLimit` succeeds, its output is valid UTF-8 and at most `limit` bytes. -/
theorem pushCompactLimit_valid (limit : Nat) (out b : ByteArray) (s : Span) (res : ByteArray)
    (hout : isValidUtf8 out = true)
    (h : pushCompactLimit limit out b s = some res) :
    isValidUtf8 res = true ∧ res.size ≤ limit := by
  unfold pushCompactLimit at h
  split at h
  · simp at h
  · rename_i hle
    exact pushCompactLimit_go_valid limit b s (s.stop - s.start) s.start false out res rfl hout
      (by omega) h

/-- Byte order, as Go's `bytes.Compare`. -/
def compareBytes (a b : ByteArray) : Ordering :=
  let rec go (i : Nat) (fuel : Nat) : Ordering :=
    match fuel with
    | 0 => compare a.size b.size
    | fuel + 1 =>
      let x := byteAt a i
      let y := byteAt b i
      if x < y then .lt else if y < x then .gt else go (i + 1) fuel
  go 0 (min a.size b.size)

#guard (first? (String.ofList (List.replicate maxDepth '[' ++ List.replicate maxDepth ']')).toUTF8).isSome
#guard (first? (String.ofList (List.replicate (maxDepth + 1) '[' ++ List.replicate (maxDepth + 1) ']')).toUTF8).isNone
#guard
  let raw := "\"a".toUTF8 ++ ByteArray.mk #[0xff, 0xc0, 0xaf, 0xed, 0xa0, 0x80, 0xe2, 0x82]
    ++ "é€😀<\u2028\"".toUTF8
  let out := pushCompact ByteArray.empty raw ⟨0, raw.size⟩
  let fffds := String.ofList (List.replicate 8 '\ufffd')
  isValidUtf8 out && String.fromUTF8? out == some ("\"a" ++ fffds ++ "é€😀\\u003c\\u2028\"")
#guard
  let raw := "\"<<<\"".toUTF8
  (pushCompactLimit 10 ByteArray.empty raw ⟨0, raw.size⟩).isNone &&
    (pushCompactLimit 20 ByteArray.empty raw ⟨0, raw.size⟩).isSome

end PkgGuard.RawJson
