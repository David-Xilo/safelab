/-!
JSON as the Rust daemon's `serde_json` reads and writes it, so a body is the same bytes: the
parser refuses what `serde_json` refuses, a number keeps its lexeme (every number stored is one
`serde_json` wrote), and `Json.sorted` is what a `serde_json::Value` does to its keys.
-/

namespace Hub

inductive Json where
  | null
  | bool (b : Bool)
  | num (lexeme : String)
  | str (s : String)
  | arr (xs : Array Json)
  | obj (kvs : Array (String × Json))
deriving Inhabited

namespace Json

def int (n : Int) : Json := .num (toString n)

def strOrNull : Option String → Json
  | some s => .str s
  | none => .null

def intOrNull : Option Int → Json
  | some n => .int n
  | none => .null

/-- A field's value; of duplicates the last, as `Value` keeps. -/
def get? (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => (kvs.findRev? (·.1 == key)).map (·.2)
  | _ => none

/-- A field read as a typed struct reads it: none if absent or given twice. -/
def one? (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs =>
    match kvs.filter (·.1 == key) with
    | #[kv] => some kv.2
    | _ => none
  | _ => none

def asStr? : Json → Option String
  | .str s => some s
  | _ => none

/-- `as_u64`: a number written as a whole one that fits. -/
def asU64? : Json → Option Nat
  | .num lexeme =>
    if lexeme.all Char.isDigit then
      lexeme.toNat?.bind fun n => if n < 2 ^ 64 then some n else none
    else none
  | _ => none

def asArr? : Json → Option (Array Json)
  | .arr xs => some xs
  | _ => none

def asBool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def isNull : Json → Bool
  | .null => true
  | _ => false

/-- `as_i64`: a number written as a whole one that fits; `-0` is a float to `serde_json`. -/
def asI64? : Json → Option Int
  | .num lexeme =>
    let negative := lexeme.startsWith "-"
    let digits := if negative then (lexeme.drop 1).toString else lexeme
    if digits.isEmpty || !digits.all Char.isDigit || lexeme == "-0" then none
    else
      digits.toNat?.bind fun n =>
        if negative then
          if n ≤ 2 ^ 63 then some (-(n : Int)) else none
        else if n < 2 ^ 63 then some n else none
  | _ => none

/-- `value[key]`: `null` if absent or not an object. -/
def field (j : Json) (key : String) : Json :=
  (j.get? key).getD .null

/-- `Value::pointer`, for pointers with no escapes. -/
def ptr? (j : Json) (pointer : String) : Option Json :=
  (pointer.splitOn "/").tail.foldl (init := some j) fun here token =>
    here.bind fun v =>
      match v with
      | .obj _ => v.get? token
      | .arr xs =>
        if token.isEmpty || !token.all Char.isDigit || (token.length > 1 && token.startsWith "0")
        then none
        else token.toNat?.bind (xs[·]?)
      | _ => none

/-- A string at `pointer`, empty or not. -/
def strAt? (j : Json) (pointer : String) : Option String :=
  (j.ptr? pointer).bind asStr?

/-- A string at `pointer`, not an empty one. -/
def text? (j : Json) (pointer : String) : Option String :=
  (j.strAt? pointer).bind fun s => if s.isEmpty then none else some s

def int? (j : Json) (pointer : String) : Option Int :=
  (j.ptr? pointer).bind asI64?

/-- The keys from `i` on rise: in byte order already, none given twice. -/
private def rising (kvs : Array (String × Json)) (i : Nat) : Bool :=
  if h : i + 1 < kvs.size then kvs[i].1 < kvs[i + 1].1 && rising kvs (i + 1) else true
termination_by kvs.size - i

/-- Keys in byte order, the last of duplicates kept, all the way down. -/
partial def sorted : Json → Json
  | .arr xs => .arr (xs.map sorted)
  | .obj kvs =>
    if rising kvs 0 then .obj (kvs.map fun kv => (kv.1, sorted kv.2)) else
    let tagged := kvs.mapIdx fun i kv => (i, kv.1, kv.2)
    let ordered := tagged.qsort fun a b => a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.1 < b.1)
    let kept := ordered.foldl (init := #[]) fun (out : Array (String × Json)) e =>
      if out.back?.any (·.1 == e.2.1) then out.pop.push (e.2.1, sorted e.2.2)
      else out.push (e.2.1, sorted e.2.2)
    .obj kept
  | j => j

/-! ## Writing -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- No byte of `s` from `i` on takes an escape. -/
private def plainFrom (s : ByteArray) (i : Nat) : Bool :=
  if h : i < s.size then
    let b := s[i]
    if b == 34 || b == 92 || b < 0x20 then false else plainFrom s (i + 1)
  else true
termination_by s.size - i

private def writeStr (out s : String) : String :=
  if plainFrom s.toUTF8 0 then ((out.push '"') ++ s).push '"' else
  let body := s.foldl (init := out.push '"') fun out c =>
    match c with
    | '"' => out ++ "\\\""
    | '\\' => out ++ "\\\\"
    | '\x08' => out ++ "\\b"
    | '\x0c' => out ++ "\\f"
    | '\n' => out ++ "\\n"
    | '\r' => out ++ "\\r"
    | '\t' => out ++ "\\t"
    | c =>
      if c.toNat < 0x20 then
        ((out ++ "\\u00").push (hexDigit (c.toNat / 16))).push (hexDigit (c.toNat % 16))
      else out.push c
  body.push '"'

private partial def write (out : String) : Json → String
  | .null => out ++ "null"
  | .bool b => out ++ (if b then "true" else "false")
  | .num lexeme => out ++ lexeme
  | .str s => writeStr out s
  | .arr xs =>
    let (body, _) := xs.foldl (init := (out.push '[', true)) fun (out, first) x =>
      (write (if first then out else out.push ',') x, false)
    body.push ']'
  | .obj kvs =>
    let (body, _) := kvs.foldl (init := (out.push '{', true)) fun (out, first) kv =>
      (write ((writeStr (if first then out else out.push ',') kv.1).push ':') kv.2, false)
    body.push '}'

def render (j : Json) : String := write "" j

/-! ## Floats, the shortest digits that read back, in `ryu`'s format -/

private def zeros (n : Nat) : String := "".pushn '0' n

/-- The shortest digits `d` and exponent `e` with `d · 10^e` inside `f`'s rounding interval, the
closest to `f` of that length: exact arithmetic on the IEEE bits. -/
private def shortest (f : Float) : String × Int := Id.run do
  let bits : Nat := f.toBits.toNat
  let biased : Nat := (bits / 2 ^ 52) % 2 ^ 11
  let frac : Nat := bits % 2 ^ 52
  let m : Nat := if biased == 0 then frac else frac + 2 ^ 52
  let e : Int := if biased == 0 then -1074 else (biased : Int) - 1075
  let even := m % 2 == 0
  -- In quarters of `2^e`: `f` is `4m`, its neighbours' midpoints `4m - 2` and `4m + 2`, nearer
  -- below at a power of two.
  let twoE := e - 2
  let up : Nat := if twoE ≥ 0 then 2 ^ twoE.toNat else 1
  let den : Nat := if twoE ≥ 0 then 1 else 2 ^ (-twoE).toNat
  let v : Nat := 4 * m * up
  let lo : Nat := (4 * m - (if frac == 0 && biased > 1 then 1 else 2)) * up
  let hi : Nat := (4 * m + 2) * up
  -- `k`, the first power of ten above `f`.
  let mut k : Int := 0
  if v ≥ den then
    while v ≥ 10 ^ k.toNat * den do
      k := k + 1
  else
    while v * 10 ^ (1 - k).toNat < den do
      k := k - 1
  for p in [1:18] do
    let sc : Int := (p : Int) - k
    let scale : Nat := if sc ≥ 0 then 10 ^ sc.toNat else 1
    let b : Nat := if sc ≥ 0 then den else den * 10 ^ (-sc).toNat
    let d : Nat := (2 * (v * scale) + b) / (2 * b)
    let at' := d * b
    let inside :=
      if even then lo * scale ≤ at' && at' ≤ hi * scale
      else lo * scale < at' && at' < hi * scale
    if inside then
      let mut digits := toString d
      let mut exp := -sc
      while digits.length > 1 && digits.endsWith "0" do
        digits := (digits.dropEnd 1).toString
        exp := exp + 1
      return (digits, exp)
  return (toString m, e)

/-- A finite float as `serde_json` writes it. -/
def float (f : Float) : Json :=
  let sign := if f.toBits.toNat ≥ 2 ^ 63 then "-" else ""
  if f == 0 then .num (sign ++ "0.0") else
  let (d, e) := shortest f
  let n : Int := d.length
  let kk := n + e
  let text :=
    if 0 ≤ e && kk ≤ 16 then d ++ zeros e.toNat ++ ".0"
    else if 0 < kk && kk ≤ 16 then
      (d.take kk.toNat).toString ++ "." ++ (d.drop kk.toNat).toString
    else if -5 < kk && kk ≤ 0 then "0." ++ zeros (-kk).toNat ++ d
    else if n == 1 then s!"{d}e{kk - 1}"
    else s!"{(d.take 1).toString}.{(d.drop 1).toString}e{kk - 1}"
  .num (sign ++ text)

/-- A number as `serde_json::Value` prints it after reading it: whole ones that fit a `u64` or an
`i64` as written, the rest as a float. -/
private def reprint (lexeme : String) : Json :=
  let negative := lexeme.startsWith "-"
  let body := if negative then (lexeme.drop 1).toString else lexeme
  let whole := body.all Char.isDigit
  let fits := whole && lexeme != "-0" &&
    match body.toNat? with
    | some n => if negative then n ≤ 2 ^ 63 else n < 2 ^ 64
    | none => false
  if fits then .num lexeme else
  let (mantissa, exponent) :=
    match (body.toLower.splitOn "e") with
    | [m, e] => (m, e)
    | _ => (body, "0")
  let (ints, fraction) :=
    match mantissa.splitOn "." with
    | [i, f] => (i, f)
    | _ => (mantissa, "")
  let expSign := exponent.startsWith "-"
  let expDigits :=
    if expSign || exponent.startsWith "+" then (exponent.drop 1).toString else exponent
  let e : Int := (if expSign then -1 else 1) * (expDigits.toNat?.getD 0 : Nat) - fraction.length
  let m := (ints ++ fraction).toNat?.getD 0
  let f := Float.ofScientific m (e < 0) e.natAbs
  float (if negative then -f else f)

/-- What `value.to_string()` prints: keys sorted, numbers as `serde_json` keeps them. -/
partial def serde : Json → Json
  | .num lexeme => reprint lexeme
  | .arr xs => .arr (xs.map serde)
  | .obj kvs => (Json.obj (kvs.map fun kv => (kv.1, serde kv.2))).sorted
  | j => j

/-! ## Parsing -/

/-- The byte at `i`, or 0 past the end. No token holds a 0 and a string refuses one, so the end
of the text reads as a byte that fits nowhere. -/
@[inline] private def byteAt (s : ByteArray) (i : Nat) : UInt8 :=
  if h : i < s.size then s[i] else 0

/-- The first index from `i` on that holds no white space. -/
private def ws (s : ByteArray) (i : Nat) : Nat :=
  if h : i < s.size then
    let b := s[i]
    if b == 32 || b == 9 || b == 10 || b == 13 then ws s (i + 1) else i
  else i
termination_by s.size - i

private def hexVal (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else none

private def hex4 (s : ByteArray) (i : Nat) : Option Nat := do
  let a ← hexVal (byteAt s i)
  let b ← hexVal (byteAt s (i + 1))
  let c ← hexVal (byteAt s (i + 2))
  let d ← hexVal (byteAt s (i + 3))
  return ((a * 16 + b) * 16 + c) * 16 + d

/-- The code point of the `\u` escape whose digits start at `i`, a surrogate pair as one, and the
bytes it took. -/
private def unicode (s : ByteArray) (i : Nat) : Option (Nat × Nat) := do
  let hi ← hex4 s i
  if 0xDC00 ≤ hi && hi ≤ 0xDFFF then none
  else if hi < 0xD800 || hi > 0xDBFF then some (hi, 4)
  else if byteAt s (i + 4) != 92 || byteAt s (i + 5) != 117 then none
  else
    let lo ← hex4 s (i + 6)
    if lo < 0xDC00 || lo > 0xDFFF then none
    else some (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00), 10)

/-- A string's bytes from `i`, past its opening quote, and the index past its closing one. -/
private def stringBody (s : ByteArray) (i : Nat) (out : ByteArray) : Option (ByteArray × Nat) :=
  if h : i < s.size then
    let b := s[i]
    if b == 34 then some (out, i + 1)
    else if b == 92 then
      let plain (c : UInt8) := stringBody s (i + 2) (out.push c)
      match byteAt s (i + 1) with
      | 34 => plain 34
      | 92 => plain 92
      | 47 => plain 47
      | 98 => plain 8
      | 102 => plain 12
      | 110 => plain 10
      | 114 => plain 13
      | 116 => plain 9
      | 117 =>
        match unicode s (i + 2) with
        | some (c, took) =>
          stringBody s (i + 2 + took) (out ++ (String.singleton (Char.ofNat c)).toUTF8)
        | none => none
      | _ => none
    else if b < 0x20 then none
    else stringBody s (i + 1) (out.push b)
  else none
termination_by s.size - i

private def string (s : ByteArray) (i : Nat) : Option (String × Nat) :=
  if byteAt s i != 34 then none else
  match stringBody s (i + 1) ByteArray.empty with
  | some (bytes, next) => (String.fromUTF8? bytes).map (·, next)
  | none => none

private def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- The first index from `i` on that holds no digit. -/
private def digitsEnd (s : ByteArray) (i : Nat) : Nat :=
  if h : i < s.size then
    if isDigit s[i] then digitsEnd s (i + 1) else i
  else i
termination_by s.size - i

/-- One digit or more from `i`: the index past them. -/
private def digits1 (s : ByteArray) (i : Nat) : Option Nat :=
  let j := digitsEnd s i
  if j == i then none else some j

private def number (s : ByteArray) (start : Nat) : Option (Json × Nat) := do
  let i := if byteAt s start == 45 then start + 1 else start
  let i ←
    if byteAt s i == 48 then
      if isDigit (byteAt s (i + 1)) then none else some (i + 1)
    else digits1 s i
  let i ← if byteAt s i == 46 then digits1 s (i + 1) else some i
  let i ←
    if byteAt s i == 101 || byteAt s i == 69 then
      let sign := byteAt s (i + 1)
      digits1 s (if sign == 43 || sign == 45 then i + 2 else i + 1)
    else some i
  (String.fromUTF8? (s.extract start i)).map (.num ·, i)

/-- `word`'s bytes at `i`: the index past them. -/
private def word (s : ByteArray) (i : Nat) (word : List UInt8) : Option Nat :=
  match word with
  | [] => some i
  | b :: rest => if byteAt s i == b then Json.word s (i + 1) rest else none

/-- `serde_json`'s limit: a 128th level of nesting is refused. -/
private def maxDepth : Nat := 127

mutual

private partial def value (s : ByteArray) (i depth : Nat) : Option (Json × Nat) :=
  let i := ws s i
  match byteAt s i with
  | 110 => (word s i [110, 117, 108, 108]).map (.null, ·)
  | 116 => (word s i [116, 114, 117, 101]).map (.bool true, ·)
  | 102 => (word s i [102, 97, 108, 115, 101]).map (.bool false, ·)
  | 34 => (string s i).map fun (text, next) => (.str text, next)
  | 91 =>
    if depth ≥ maxDepth then none else
    let i := ws s (i + 1)
    if byteAt s i == 93 then some (.arr #[], i + 1) else items s i depth #[]
  | 123 =>
    if depth ≥ maxDepth then none else
    let i := ws s (i + 1)
    if byteAt s i == 125 then some (.obj #[], i + 1) else fields s i depth #[]
  | _ => number s i

/-- An array's values from `i`, one or more, to its closing bracket. -/
private partial def items (s : ByteArray) (i depth : Nat) (xs : Array Json) : Option (Json × Nat) :=
  match value s i (depth + 1) with
  | none => none
  | some (x, i) =>
    let i := ws s i
    match byteAt s i with
    | 44 => items s (i + 1) depth (xs.push x)
    | 93 => some (.arr (xs.push x), i + 1)
    | _ => none

/-- An object's fields from `i`, one or more, to its closing brace. -/
private partial def fields (s : ByteArray) (i depth : Nat) (kvs : Array (String × Json)) :
    Option (Json × Nat) :=
  match string s (ws s i) with
  | none => none
  | some (key, i) =>
    let i := ws s i
    if byteAt s i != 58 then none else
    match value s (i + 1) (depth + 1) with
    | none => none
    | some (v, i) =>
      let i := ws s i
      match byteAt s i with
      | 44 => fields s (i + 1) depth (kvs.push (key, v))
      | 125 => some (.obj (kvs.push (key, v)), i + 1)
      | _ => none

end

/-- The whole of `text` as one value, or `none` where `serde_json` refuses it. -/
def parse? (text : String) : Option Json :=
  let s := text.toUTF8
  match value s 0 0 with
  | some (j, i) => if ws s i == s.size then some j else none
  | none => none

end Json

-- The format's edges and parser boundaries.
#guard [(0.0, "0.0"), (1.0, "1.0"), (0.5, "0.5"), (1.0 / 3.0, "0.3333333333333333"),
  (1e15, "1000000000000000.0"), (1e16, "1e16"), (1e-5, "0.00001"), (1e-6, "1e-6"),
  (5e-324, "5e-324"), (1.7976931348623157e308, "1.7976931348623157e308")].all fun (f, s) =>
  (Json.float f).render == s
#guard ((Json.parse? "{\"b\":1,\"a\":[1.50,\"\\u00e9\\n\"],\"b\":2}").map (·.sorted.render))
  == some "{\"a\":[1.50,\"é\\n\"],\"b\":2}"
  && ((Json.parse? "{\"b\":[1.50,1e3,-0,18446744073709551616,7],\"a\":null}").map (·.serde.render))
    == some "{\"a\":null,\"b\":[1.5,1000.0,-0.0,1.8446744073709552e19,7]}"
#guard ["[01]", "{\"a\":1,}", "\"\\ud800\"", "[1] x"].all fun s => (Json.parse? s).isNone
#guard (Json.parse? (String.ofList (List.replicate 127 '[') ++ String.ofList (List.replicate 127 ']'))).isSome
  && (Json.parse? (String.ofList (List.replicate 128 '[') ++ String.ofList (List.replicate 128 ']'))).isNone
#guard (Json.parse? "3.0").bind Json.asI64? == none
  && (Json.parse? "-9223372036854775808").bind Json.asI64? == some (-9223372036854775808)
  && (Json.parse? "9223372036854775808").bind Json.asI64? == none
#guard ((Json.parse? "{\"a\":[{\"b\":\"c\"}]}").bind (·.strAt? "/a/0/b")) == some "c"
  && (Json.str "\x7f\x01\"").render == "\"\x7f\\u0001\\\"\""

end Hub
