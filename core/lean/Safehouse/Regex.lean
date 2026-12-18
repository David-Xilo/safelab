module

namespace Safehouse.Regex

@[expose] public section

/-- The steps one match may take before it stops; `find` then answers `limit`. -/
def matchLimit : UInt32 := 10000000

opaque CodePointed : NonemptyType

/-- A compiled pattern; the C side frees it. -/
def Code : Type := CodePointed.type

instance : Nonempty Code := CodePointed.property

/-- One match attempt. `some` holds a start and an end byte offset per group; an unset
group's offsets are past the text's end. -/
inductive Found where
  | none
  | limit
  | some (offsets : Array Nat)
  deriving Inhabited

@[extern "safehouse_regex_compile"]
opaque compileRaw (pattern : @& String) : Except String Code

@[extern "safehouse_regex_find"]
opaque find (code : @& Code) (text : @& String) (start : USize) (limit : UInt32) : Found

@[extern "safehouse_ac_scan"]
opaque acScan (trans hasOut : @& ByteArray) (text : @& String) : Option (Array Nat)

@[extern "safehouse_ac_any"]
opaque acAny (trans hasOut : @& ByteArray) (text : @& String) : Bool

inductive Mode where
  | outside
  /-- Right after `[`: a `^` or a `]` here does not end anything. -/
  | classStart
  /-- Right after `[^`: a `]` here is a literal. -/
  | classCaret
  | inClass
  | posix

def escapeOf (inClass : Bool) (c : Char) : String :=
  match c, inClass with
  | 's', false => "[\\t\\n\\f\\r ]"
  | 'S', false => "[^\\t\\n\\f\\r ]"
  | 's', true => "\\t\\n\\f\\r "
  | 'S', true => "\\S\\x0B"
  | _, _ => "\\" ++ c.toString

def scan : Mode → List Char → String → String
  | _, [], out => out
  | .posix, ':' :: ']' :: rest, out => scan .inClass rest (out ++ ":]")
  | .posix, c :: rest, out => scan .posix rest (out.push c)
  | .outside, '\\' :: c :: rest, out => scan .outside rest (out ++ escapeOf false c)
  | _, '\\' :: c :: rest, out => scan .inClass rest (out ++ escapeOf true c)
  | .outside, '[' :: rest, out => scan .classStart rest (out.push '[')
  | .outside, c :: rest, out => scan .outside rest (out.push c)
  | .classStart, '^' :: rest, out => scan .classCaret rest (out.push '^')
  | .classStart, ']' :: rest, out => scan .inClass rest (out.push ']')
  | .classCaret, ']' :: rest, out => scan .inClass rest (out.push ']')
  | _, '[' :: ':' :: rest, out => scan .posix rest (out ++ "[:")
  | .inClass, ']' :: rest, out => scan .outside rest (out.push ']')
  | _, c :: rest, out => scan .inClass rest (out.push c)

/-- The rule files are RE2 syntax. PCRE2 in UTF mode without UCP reads it the same but for
two things the rules use: PCRE2's `\s` also holds the vertical tab while RE2's does not, and
gitleaks' multi-line `curl` rules nest `.` (which matches `\r` under LF newlines) with
`[\r\n]{1,2}`, causing catastrophic backtracking in PCRE2 unless the line body excludes
`\r` and `\n`. -/
def fromRe2 (pattern : String) : String :=
  let linear := pattern
    |>.replace "(?:.*?|.*?(?:[\\r\\n]{1,2}.*?){1,5})" "[^\\r\\n]*?(?:[\\r\\n]{1,2}[^\\r\\n]*?){0,5}"
    |>.replace "(?:.*|.*(?:[\\r\\n]{1,2}.*){1,5})" "[^\\r\\n]*(?:[\\r\\n]{1,2}[^\\r\\n]*){0,5}"
  scan .outside linear.toList ""

/-- Compiles a pattern in RE2 syntax. -/
def compile (pattern : String) : Except String Code := compileRaw (fromRe2 pattern)

/-- Bytes `start` to `stop` of `text`. PCRE2 in UTF mode gives offsets on character
boundaries. -/
def slice (text : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩

/-- A group of a match: its offsets, if it took part. -/
def group (offsets : Array Nat) (text : String) (index : Nat) : Option (Nat × Nat) :=
  match offsets[2 * index]?, offsets[2 * index + 1]? with
  | some s, some e => if s ≤ text.utf8ByteSize then some (s, e) else none
  | _, _ => none

/-- Every match, left to right; `none` if one of them hit the limit. The whole text goes to
each attempt, so that `\b` and `^` see what comes before `start`. After an empty match the
next attempt starts one character on. -/
def findAll (code : Code) (text : String) (limit : UInt32 := matchLimit) :
    Option (Array (Array Nat)) := Id.run do
  let size := text.utf8ByteSize
  let mut start := 0
  let mut out := #[]
  -- Each round moves `start` on by at least one byte.
  for _ in [:size + 2] do
    if start > size then break
    match find code text start.toUSize limit with
    | .none => break
    | .limit => return Option.none
    | .some offsets =>
      out := out.push offsets
      let s := offsets[0]!
      let e := offsets[1]!
      start := if e == s then (String.Pos.Raw.next text ⟨e⟩).byteIdx else e
  return Option.some out

/-- Whether the pattern matches. At the limit the answer is no, and every caller's safe
answer is the one a no gives: an allowlist does not allow. -/
def isMatch (code : Code) (text : String) (limit : UInt32 := matchLimit) : Bool :=
  match find code text 0 limit with
  | .some _ => true
  | _ => false

/-- One PCRE2 match: UTF-8 byte offsets `[start, stop)` of the full match and every group. -/
structure Match where
  start : Nat
  stop : Nat
  offsets : Array Nat
  deriving Repr, DecidableEq, Inhabited

/-- Full matched substring in `input`. -/
def Match.text (m : Match) (input : String) : String :=
  slice input m.start m.stop

/-- Byte offsets of capture group `index` (`0` is the full match), if it took part. -/
def Match.group? (m : Match) (input : String) (index : Nat) : Option (Nat × Nat) :=
  group m.offsets input index

/-- Substring of capture group `index`, if it took part. -/
def Match.groupText? (m : Match) (input : String) (index : Nat) : Option String :=
  (m.group? input index).map fun (s, e) => slice input s e

/-- Every match of `code` in `text`, left to right, as structured `Match` values; `none` if
any attempt hit the step, depth or heap limit. -/
def findMatches (code : Code) (text : String) (limit : UInt32 := matchLimit) :
    Option (Array Match) :=
  (findAll code text limit).map fun all =>
    all.map fun offsets =>
      { start := offsets.getD 0 0, stop := offsets.getD 1 0, offsets }

/-- Lower case by Unicode's one-to-one mapping, for search over ASCII words only: the two
characters whose lower case is ASCII and not ASCII themselves are U+212A and U+0130. -/
def lower (text : String) : String :=
  text.map fun c =>
    if c == 'K' then 'k' else if c == 'İ' then 'i' else c.toLower

/-- Compiled PCRE2 path filter: a path is allowed when it matches at least one `include_`
pattern (or `include_` is empty) and matches no `exclude` pattern. Pattern step limits
fail closed on `include_` (`false`) and fail safe on `exclude` (`false`, never hiding a
path due to a regex step limit). -/
structure PathFilter where
  include_ : Array Code
  exclude : Array Code

/-- Empty path filter: allows every path. -/
def PathFilter.empty : PathFilter := { include_ := #[], exclude := #[] }

/-- Constructs a `PathFilter` from already-compiled PCRE2 patterns. -/
def PathFilter.ofCodes (include_ exclude : Array Code) : PathFilter :=
  { include_, exclude }

/-- Compiles `includePatterns` and `excludePatterns` (RE2 syntax) into a `PathFilter`. -/
def PathFilter.compile (includePatterns excludePatterns : Array String) :
    Except String PathFilter := do
  let include_ ← includePatterns.mapM Regex.compile
  let exclude ← excludePatterns.mapM Regex.compile
  return { include_, exclude }

/-- Compiles an include-only path filter. -/
def PathFilter.ofInclude (patterns : Array String) : Except String PathFilter :=
  PathFilter.compile patterns #[]

/-- Compiles an exclude-only path filter. -/
def PathFilter.ofExclude (patterns : Array String) : Except String PathFilter :=
  PathFilter.compile #[] patterns

def PathFilter.includeCount (f : PathFilter) : Nat := f.include_.size

def PathFilter.excludeCount (f : PathFilter) : Nat := f.exclude.size

def PathFilter.matchesInclude (f : PathFilter) (path : String) (limit : UInt32 := matchLimit) : Bool :=
  f.include_.isEmpty || f.include_.any (isMatch · path limit)

def PathFilter.matchesExclude (f : PathFilter) (path : String) (limit : UInt32 := matchLimit) : Bool :=
  f.exclude.any (isMatch · path limit)

/-- Whether `path` passes the filter (`matchesInclude && !matchesExclude`). -/
def PathFilter.allows (f : PathFilter) (path : String) (limit : UInt32 := matchLimit) : Bool :=
  f.matchesInclude path limit && !f.matchesExclude path limit

/-- Tri-state match across `patterns`: `some true` if any pattern matches, `some false` if
every pattern cleanly misses, or `none` if none matched and at least one hit the step, depth
or heap limit. -/
def anyMatchLoop (patterns : Array Code) (text : String) (limit : UInt32)
    (i : Nat) (hitLimit : Bool) : Option Bool :=
  if h : i < patterns.size then
    match find patterns[i] text 0 limit with
    | .some _ => some true
    | .none => anyMatchLoop patterns text limit (i + 1) hitLimit
    | .limit => anyMatchLoop patterns text limit (i + 1) true
  else
    if hitLimit then none else some false
termination_by patterns.size - i

/-- Tri-state include check: `some true` when `include_` is empty or any include pattern
matches, `some false` when every include pattern cleanly misses, or `none` when no include
pattern matched and at least one hit the regex limit. -/
def PathFilter.matchesInclude? (f : PathFilter) (path : String) (limit : UInt32 := matchLimit) :
    Option Bool :=
  if f.include_.isEmpty then some true
  else anyMatchLoop f.include_ path limit 0 false

/-- Tri-state exclude check: `some true` when any exclude pattern matches, `some false` when
every exclude pattern cleanly misses, or `none` when no exclude pattern matched and at least
one hit the regex limit. -/
def PathFilter.matchesExclude? (f : PathFilter) (path : String) (limit : UInt32 := matchLimit) :
    Option Bool :=
  anyMatchLoop f.exclude path limit 0 false

/-- Tri-state path filter decision: `some true` when `path` passes, `some false` when
`path` is definitively not included or definitively excluded, or `none` when a regex limit
leaves the decision unresolved (so callers such as `Redactor.scanWith` fail closed). -/
def PathFilter.allows? (f : PathFilter) (path : String) (limit : UInt32 := matchLimit) :
    Option Bool :=
  match f.matchesInclude? path limit with
  | some false => some false
  | none => none
  | some true =>
    match f.matchesExclude? path limit with
    | some true => some false
    | some false => some true
    | none => none

theorem PathFilter.empty_allows (path : String) (limit : UInt32 := matchLimit) :
    PathFilter.empty.allows path limit = true := by
  simp [PathFilter.allows, PathFilter.matchesInclude, PathFilter.matchesExclude, PathFilter.empty]

theorem PathFilter.empty_allows? (path : String) (limit : UInt32 := matchLimit) :
    PathFilter.empty.allows? path limit = some true := by
  simp [PathFilter.allows?, PathFilter.matchesInclude?, PathFilter.matchesExclude?,
    PathFilter.empty, anyMatchLoop]

theorem PathFilter.allows_iff (f : PathFilter) (path : String) (limit : UInt32 := matchLimit) :
    f.allows path limit = true ↔
      f.matchesInclude path limit = true ∧ f.matchesExclude path limit = false := by
  simp [PathFilter.allows]

theorem PathFilter.allows?_eq_some_true_iff (f : PathFilter) (path : String)
    (limit : UInt32 := matchLimit) :
    f.allows? path limit = some true ↔
      f.matchesInclude? path limit = some true ∧ f.matchesExclude? path limit = some false := by
  unfold PathFilter.allows?
  cases hinc : f.matchesInclude? path limit with
  | none => simp
  | some b =>
    cases b with
    | false => simp
    | true =>
      cases hexc : f.matchesExclude? path limit with
      | none => simp
      | some e => cases e <;> simp

theorem PathFilter.allows?_include_limit (f : PathFilter) (path : String)
    (limit : UInt32 := matchLimit) (h : f.matchesInclude? path limit = none) :
    f.allows? path limit = none := by
  simp [PathFilter.allows?, h]

theorem PathFilter.allows?_exclude_limit (f : PathFilter) (path : String)
    (limit : UInt32 := matchLimit)
    (hinc : f.matchesInclude? path limit = some true)
    (hexc : f.matchesExclude? path limit = none) :
    f.allows? path limit = none := by
  simp [PathFilter.allows?, hinc, hexc]

theorem PathFilter.excluded_not_allowed (f : PathFilter) (path : String) (limit : UInt32 := matchLimit)
    (h : f.matchesExclude path limit = true) : f.allows path limit = false := by
  simp [PathFilter.allows, h]

end

public section

/-- Flat 16-bit ASCII Aho-Corasick DFA (128 byte columns per state, little-endian uint16 in
`ByteArray`), backed by `safehouse_ac_scan` and `safehouse_ac_any`. Case-insensitive over
ASCII plus U+212A (`K` -> `k`) and U+0130 (`İ` -> `i`). Immutable and safe to share across
tasks. -/
structure Ac where
  private mk ::
  private trans : ByteArray
  private hasOut : ByteArray
  private outputs : Array (Array Nat)

/-- An empty DFA that matches nothing. -/
def Ac.empty : Ac :=
  { trans := ByteArray.empty, hasOut := ByteArray.empty, outputs := #[] }

def Ac.isEmpty (dfa : Ac) : Bool := dfa.trans.isEmpty

def Ac.stateCount (dfa : Ac) : Nat := dfa.hasOut.size

/-- Whether `kw` is non-empty and purely ASCII (every byte `< 128`). -/
def Ac.isAsciiBytes (kw : ByteArray) : Bool := Id.run do
  if kw.isEmpty then return false
  for h : i in [:kw.size] do
    if (kw[i]'h.2.1).toNat ≥ 128 then return false
  return true

private def mergeTags (a b : Array Nat) : Array Nat := Id.run do
  let mut out := a
  for x in b do
    if !out.contains x then
      out := out.push x
  return out

private def setU16 (buf : ByteArray) (state byte target : Nat) : ByteArray :=
  let off := ((state <<< 7) ||| byte) <<< 1
  let buf := buf.set! off (target &&& 0xFF).toUInt8
  buf.set! (off + 1) ((target >>> 8) &&& 0xFF).toUInt8

private def getU16 (buf : ByteArray) (state byte : Nat) : Nat :=
  let off := ((state <<< 7) ||| byte) <<< 1
  (buf[off]!).toNat ||| ((buf[off + 1]!).toNat <<< 8)

private def foldAsciiByte (b : Nat) : Nat :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- Builds an ASCII Aho-Corasick DFA from `(keyword, tag)` byte pairs (folding ASCII uppercase
bytes to lowercase). Returns `some Ac.empty` on empty input, or `none` if any keyword is
empty/non-ASCII or the trie would exceed 65,535 states. -/
def Ac.compileBytes (pairs : Array (ByteArray × Nat)) : Option Ac := Id.run do
  if pairs.isEmpty then return some Ac.empty
  let mut children : Array (Array (Nat × Nat)) := #[#[]]
  let mut outputs : Array (Array Nat) := #[#[]]
  for (kw, tag) in pairs do
    if !Ac.isAsciiBytes kw then return none
    let mut st : Nat := 0
    for hk : j in [:kw.size] do
      let b := foldAsciiByte (kw[j]'hk.2.1).toNat
      let mut nxt? : Option Nat := none
      for (eb, es) in children[st]! do
        if eb == b then
          nxt? := some es
          break
      match nxt? with
      | some es => st := es
      | none =>
        let ns := children.size
        if ns ≥ 65536 then return none
        children := children.push #[]
        outputs := outputs.push #[]
        children := children.modify st (·.push (b, ns))
        st := ns
    if !outputs[st]!.contains tag then
      outputs := outputs.modify st (·.push tag)
  let numStates := children.size
  let mut trans : ByteArray := ByteArray.mk (Array.replicate (numStates * 256) 0)
  let mut fail : Array Nat := Array.replicate numStates 0
  let mut queue : Array Nat := Array.mkEmpty numStates
  for (b, v) in children[0]! do
    trans := setU16 trans 0 b v
    fail := fail.set! v 0
    queue := queue.push v
  let mut qHead : Nat := 0
  while qHead < queue.size do
    let u := queue[qHead]!
    qHead := qHead + 1
    let fu := fail[u]!
    if !outputs[fu]!.isEmpty then
      outputs := outputs.set! u (mergeTags outputs[u]! outputs[fu]!)
    trans := trans.copySlice (fu * 256) trans (u * 256) 256
    for (b, v) in children[u]! do
      let fv := getU16 trans fu b
      fail := fail.set! v fv
      trans := setU16 trans u b v
      queue := queue.push v
  let mut hasOut := ByteArray.mk (Array.replicate numStates 0)
  for s in [:numStates] do
    if !outputs[s]!.isEmpty then
      hasOut := hasOut.set! s 1
  return some { trans, hasOut, outputs }

/-- Builds an ASCII Aho-Corasick DFA from `(keyword, tag)` string pairs. -/
def Ac.compile (pairs : Array (String × Nat)) : Option Ac :=
  Ac.compileBytes (pairs.map fun (kw, tag) => ((lower kw).toUTF8, tag))

/-- Builds an ASCII Aho-Corasick DFA for a set of keywords (for `Ac.any` membership checks). -/
def Ac.compileWords (words : Array String) : Option Ac :=
  Ac.compile (words.map fun w => (w, 0))

/-- Single-pass C-accelerated Aho-Corasick scan returning deduplicated matching tags, or
`none` if the C scan could not allocate (caller fails closed to running all rules). -/
def Ac.scan (dfa : Ac) (text : String) : Option (Array Nat) := Id.run do
  if dfa.trans.isEmpty then return some #[]
  let some states := acScan dfa.trans dfa.hasOut text | return none
  if states.isEmpty then return some #[]
  let mut matched : Array Nat := #[]
  for st in states do
    for tag in dfa.outputs.getD st #[] do
      if !matched.contains tag then
        matched := matched.push tag
  return some matched

/-- Single-pass C-accelerated predicate: whether any compiled keyword occurs in `text`. -/
def Ac.any (dfa : Ac) (text : String) : Bool :=
  if dfa.trans.isEmpty then false
  else acAny dfa.trans dfa.hasOut text

theorem Ac.empty_isEmpty : Ac.empty.isEmpty = true := by
  unfold Ac.empty Ac.isEmpty
  rfl

theorem Ac.empty_scan (text : String) : Ac.empty.scan text = some #[] := by
  unfold Ac.empty Ac.scan
  rfl

theorem Ac.empty_any (text : String) : Ac.empty.any text = false := by
  unfold Ac.empty Ac.any
  rfl

end

end Safehouse.Regex
