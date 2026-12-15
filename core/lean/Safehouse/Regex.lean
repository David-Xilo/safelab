module

@[expose] public section

namespace Safehouse.Regex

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

end Safehouse.Regex
