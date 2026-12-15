module

public import Safehouse.Contract
public import Safehouse.Redact.Rules
public import Safehouse.Regex
public import Lean.Data.Json.FromToJson.Basic
public import Std.Data.HashMap

/-!
Secret redaction in text over the shared rules in `contract/rules/`: gitleaks' matching
semantics of keyword prefilter, secret group, entropy threshold and allowlists, as
`contract/rules/README.md` states and `cases.json` checks in every language.
-/

public section

namespace Safehouse.Redact

open Safehouse.Regex (Code)

/-- Lower case by Unicode's one-to-one mapping, for search over ASCII words only: the two
characters whose lower case is ASCII and not ASCII themselves are U+212A and U+0130, and
every keyword and stopword is ASCII, which a test checks. -/
def lower (text : String) : String :=
  text.map fun c =>
    if c == 'K' then 'k' else if c == 'İ' then 'i' else c.toLower

/-- Whether `needle` occurs in `hay`. -/
def containsBytes (hay needle : ByteArray) : Bool := Id.run do
  if needle.size == 0 then return true
  if needle.size > hay.size then return false
  let first := needle[0]!
  for i in [:hay.size - needle.size + 1] do
    if hay[i]! == first then
      let mut same := true
      for j in [1:needle.size] do
        if hay[i + j]! != needle[j]! then
          same := false
          break
      if same then return true
  return false

/-- Shannon entropy as gitleaks computes it: character frequencies over the byte length.
Uses a 128-slot frequency array on the ASCII fast path (O(N)) and `HashMap` for non-ASCII. -/
def shannon (data : String) : Float := Id.run do
  let byteLen := data.utf8ByteSize
  if byteLen == 0 then return 0
  let bs := data.toUTF8
  let mut ascii : Array Nat := Array.replicate 128 0
  let mut allAscii := true
  for h : i in [:bs.size] do
    let b := (bs[i]'h.2.1).toNat
    if b < 128 then
      ascii := ascii.modify b (· + 1)
    else
      allAscii := false
      break
  let inverse := 1.0 / byteLen.toFloat
  if allAscii then
    let mut sum : Float := 0
    for n in ascii do
      if n > 0 then
        let p := n.toFloat * inverse
        sum := sum - p * Float.log2 p
    return sum
  let mut counts : Std.HashMap Char Nat := {}
  let mut i : Nat := 0
  while i < byteLen do
    let c := String.Pos.Raw.get data ⟨i⟩
    i := (String.Pos.Raw.next data ⟨i⟩).byteIdx
    counts := counts.insert c (counts.getD c 0 + 1)
  let mut sum : Float := 0
  for (_, n) in counts do
    let p := n.toFloat * inverse
    sum := sum - p * Float.log2 p
  return sum

/-- The line that holds bytes `start` to `stop`. -/
def lineAround (text : String) (start stop : Nat) : String := Id.run do
  let bytes := text.toUTF8
  let mut from_ := start
  while from_ > 0 && bytes[from_ - 1]! != 10 do
    from_ := from_ - 1
  let mut to_ := stop
  while to_ < bytes.size && bytes[to_]! != 10 do
    to_ := to_ + 1
  return Regex.slice text from_ to_

/-- Flat 16-bit ASCII Aho-Corasick DFA (128 byte columns per state, little-endian uint16 in
`ByteArray`), built once at `Redactor.load` for single-pass O(N) keyword and stopword prefiltering. -/
private structure AcDfa where
  /-- Flat transition table: `trans[(state * 128 + byte) * 2 .. +1]` is next state (uint16 LE). -/
  trans : ByteArray
  /-- `hasOut[state] != 0` iff `outputs[state]` is non-empty. -/
  hasOut : ByteArray
  /-- Deduplicated rule indices matched when entering `state`. -/
  outputs : Array (Array Nat)

private def mergeRuleIds (a b : Array Nat) : Array Nat := Id.run do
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

private def isAsciiKw (kw : ByteArray) : Bool := Id.run do
  if kw.isEmpty then return false
  for h : i in [:kw.size] do
    if (kw[i]'h.2.1).toNat ≥ 128 then return false
  return true

/-- Builds an ASCII Aho-Corasick DFA from `(keyword, tag)` pairs. Returns `none` if the trie
would exceed 65,535 states. -/
private def compileAcPairs (pairs : Array (ByteArray × Nat)) : Option AcDfa := Id.run do
  let mut children : Array (Array (Nat × Nat)) := #[#[]]
  let mut outputs : Array (Array Nat) := #[#[]]
  for (kw, tag) in pairs do
    let mut st : Nat := 0
    for hk : j in [:kw.size] do
      let b := (kw[j]'hk.2.1).toNat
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
      outputs := outputs.set! u (mergeRuleIds outputs[u]! outputs[fu]!)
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

private structure Allowlist where
  id : Nat
  regexes : Array Code
  target : Target
  stopwords : Array ByteArray
  stopwordDfa : Option AcDfa
  allMustMatch : Bool
  impossible : Bool

private structure Rule where
  id : String
  regex : Code
  keywords : Array ByteArray
  entropy : Option Float
  secretGroup : Nat
  allowlists : Array Allowlist
  /-- The global allowlist of the rule's own file. -/
  global : Array Allowlist

private def buildRuleAcDfa (rules : Array Rule) : AcDfa × Array Nat × Array Nat := Id.run do
  let mut alwaysRun : Array Nat := #[]
  let mut fallback : Array Nat := #[]
  let mut pairs : Array (ByteArray × Nat) := #[]
  for h : rIdx in [:rules.size] do
    let rule := rules[rIdx]
    if rule.keywords.isEmpty then
      alwaysRun := alwaysRun.push rIdx
    else if rule.keywords.any (!isAsciiKw ·) then
      fallback := fallback.push rIdx
    else
      for kw in rule.keywords do
        pairs := pairs.push (kw, rIdx)
  match compileAcPairs pairs with
  | some dfa => return (dfa, alwaysRun, fallback)
  | none =>
    let mut allFallback := fallback
    for h : rIdx in [:rules.size] do
      if !rules[rIdx].keywords.isEmpty && !allFallback.contains rIdx then
        allFallback := allFallback.push rIdx
    return ({ trans := ByteArray.empty, hasOut := ByteArray.empty, outputs := #[] }, alwaysRun, allFallback)

/-- Single-pass C-accelerated Aho-Corasick scan returning deduplicated matching rule indices,
or `none` if the C scan could not allocate (caller fails closed to all rules). -/
private def AcDfa.matchRules (dfa : AcDfa) (text : String) : Option (Array Nat) := Id.run do
  if dfa.trans.isEmpty then return some #[]
  let some states := Regex.acScan dfa.trans dfa.hasOut text | return none
  if states.isEmpty then return some #[]
  let mut matched : Array Nat := #[]
  for st in states do
    for rIdx in dfa.outputs[st]! do
      if !matched.contains rIdx then
        matched := matched.push rIdx
  return some matched

/-- The rules, compiled. Compile once at start; it is safe to share across tasks. -/
structure Redactor where
  private mk ::
  private rules : Array Rule
  private dfa : AcDfa
  private alwaysRun : Array Nat
  private fallback : Array Nat

/-- The rules loaded; pinned by tests so that a rules update shows every change. -/
def Redactor.ruleCount (r : Redactor) : Nat := r.rules.size

private def compileAllowlist (owner : String) (id : Nat) (def_ : AllowlistDef) :
    Except String Allowlist := do
  let regexes ← def_.regexes.mapM fun p =>
    match Regex.compile p with
    | .ok code => pure code
    | .error e => throw s!"{owner} allowlist: {e}"
  let stopwords := def_.stopwords.map fun w => (lower w).toUTF8
  let stopwordDfa :=
    if stopwords.size ≥ 4 && stopwords.all isAsciiKw then
      compileAcPairs (stopwords.map fun w => (w, 0))
    else none
  return {
    id, regexes, target := def_.target, allMustMatch := def_.allMustMatch,
    impossible := def_.allMustMatch && def_.hasPathOrCommit,
    stopwords, stopwordDfa }

/-- Compiles the rule files. Our command-line rules come first, so that their ids win when a
gitleaks rule finds the same span. Rules on file paths are skipped: command lines and events
have no file to match. A file's global allowlist applies to that file's rules only: gitleaks'
never exempts a secret that one of our rules finds. -/
def Redactor.load : Except String Redactor := do
  let mut rules := #[]
  let mut nextId : Nat := 0
  for file in [sniffFile, gitleaksFile] do
    let mut global : Array Allowlist := #[]
    for g in file.allowlist.toList do
      global := global.push (← compileAllowlist "global" nextId g)
      nextId := nextId + 1
    for def_ in file.rules do
      let some pattern := def_.regex | continue
      if def_.hasPath then continue
      let regex ← match Regex.compile pattern with
        | .ok code => pure code
        | .error e => throw s!"rule {def_.id}: {e}"
      let mut allowlists : Array Allowlist := #[]
      for a in def_.allowlists do
        allowlists := allowlists.push (← compileAllowlist def_.id nextId a)
        nextId := nextId + 1
      rules := rules.push {
        id := def_.id, regex, secretGroup := def_.secretGroup, global,
        keywords := def_.keywords.map fun k => (lower k).toUTF8
        entropy := if def_.entropyMilli > 0 then some (def_.entropyMilli.toFloat / 1000.0) else none
        allowlists }
  let (dfa, alwaysRun, fallback) := buildRuleAcDfa rules
  return { rules, dfa, alwaysRun, fallback }

/-- The ids of our command-line rules, `sniff.toml`, in file order. -/
def ids : Array String := sniffFile.rules.map (·.id)

private def Allowlist.hasStopword (a : Allowlist) (secret : String) : Bool :=
  if a.stopwords.isEmpty then false
  else match a.stopwordDfa with
    | some dfa => Regex.acAny dfa.trans dfa.hasOut secret
    | none =>
      let secretLower := (lower secret).toUTF8
      a.stopwords.any (containsBytes secretLower ·)

/-- Lazily computed newline offsets and per-line allowlist regex cache, avoiding O(N^2) line
rescanning when many matches fall on one long line. -/
private structure LineState where
  newlines? : Option (Array Nat) := none
  cache : Std.HashMap (Nat × Nat × Nat) Bool := {}

private def partitionPoint (arr : Array Nat) (target : Nat) : Nat := Id.run do
  let mut lo : Nat := 0
  let mut hi : Nat := arr.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if arr[mid]! < target then lo := mid + 1 else hi := mid
  return lo

private def LineState.lineBounds (st : LineState) (text : String) (ws we : Nat) :
    (Nat × Nat) × LineState :=
  let (nls, st) := match st.newlines? with
    | some arr => (arr, st)
    | none =>
      let arr := Id.run do
        let bs := text.toUTF8
        let mut out : Array Nat := #[]
        for h : i in [:bs.size] do
          if (bs[i]'h.2.1) == 10 then
            out := out.push i
        return out
      (arr, { st with newlines? := some arr })
  let si := partitionPoint nls ws
  let ls := if si == 0 then 0 else nls[si - 1]! + 1
  let ei := partitionPoint nls we
  let le := if ei == nls.size then text.utf8ByteSize else nls[ei]!
  ((ls, le), st)

private def Allowlist.allowsCached (a : Allowlist) (text secret whole : String) (ws we : Nat)
    (st : LineState) : Bool × LineState :=
  if a.impossible || (a.regexes.isEmpty && a.stopwords.isEmpty) then (false, st)
  else
    let stopDecided : Option Bool :=
      if a.stopwords.isEmpty then none
      else
        let hit := a.hasStopword secret
        if !a.allMustMatch && hit then some true
        else if a.allMustMatch && !hit then some false
        else none
    match stopDecided with
    | some b => (b, st)
    | none =>
      if a.regexes.isEmpty then (a.allMustMatch, st)
      else match a.target with
        | .secret => (a.regexes.any (Regex.isMatch · secret), st)
        | .whole => (a.regexes.any (Regex.isMatch · whole), st)
        | .line =>
          let ((ls, le), st) := st.lineBounds text ws we
          let key := (a.id, ls, le)
          match st.cache[key]? with
          | some hit => (hit, st)
          | none =>
            let line := Regex.slice text ls le
            let hit := a.regexes.any (Regex.isMatch · line)
            (hit, { st with cache := st.cache.insert key hit })

/-- gitleaks' semantics: the configured secret group, else the first non-empty group, else
the whole match. An empty secret is ignored. -/
private def secretRange (rule : Rule) (text : String) (offsets : Array Nat) (st : LineState) :
    Option (Nat × Nat) × LineState :=
  match Regex.group offsets text 0 with
  | none => (none, st)
  | some whole =>
    let mrange :=
      if rule.secretGroup > 0 then Regex.group offsets text rule.secretGroup
      else
        let groups := (List.range (offsets.size / 2)).drop 1
        let firstFull := groups.findSome? fun g =>
          match Regex.group offsets text g with
          | some (s, e) => if e > s then some (s, e) else none
          | none => none
        some (firstFull.getD whole)
    match mrange with
    | none => (none, st)
    | some range =>
      if range.2 ≤ range.1 then (none, st)
      else
        let secret := Regex.slice text range.1 range.2
        if rule.entropy.any (fun threshold => shannon secret ≤ threshold) then (none, st)
        else if rule.allowlists.isEmpty && rule.global.isEmpty then (some range, st)
        else Id.run do
          let wholeText := Regex.slice text whole.1 whole.2
          let mut cur := st
          for a in rule.allowlists do
            let (hit, next) := a.allowsCached text secret wholeText whole.1 whole.2 cur
            cur := next
            if hit then return (none, cur)
          for a in rule.global do
            let (hit, next) := a.allowsCached text secret wholeText whole.1 whole.2 cur
            cur := next
            if hit then return (none, cur)
          return (some range, cur)

/-- What takes the place of a text when a pattern ran out of steps on it. -/
def limitMarker : String := "[REDACTED:regex-limit]"

/-- Maximum input byte length scanned by `Redactor.textWith`; longer inputs fail closed with
`inputLimitMarker` without scanning. -/
def maxInputBytes : Nat := Safehouse.pageMaxBytes

/-- What takes the place of an input larger than `maxInputBytes`. -/
def inputLimitMarker : String := "[REDACTED:input-limit]"

/-- Replaces each detected secret with `[REDACTED:<rule-id>]`. A pattern that runs out of
steps fails closed: the whole text goes. Inputs over `maxInputBytes` fail closed with
`inputLimitMarker`. The limit is a parameter for the test. -/
def Redactor.textWith (r : Redactor) (limit : UInt32) (text : String) : String := Id.run do
  if text.utf8ByteSize > maxInputBytes then return inputLimitMarker
  let mut candidates : Array Nat :=
    match r.dfa.matchRules text with
    | some matched => matched
    | none => (List.range r.rules.size).toArray
  if candidates.size < r.rules.size then
    if !r.alwaysRun.isEmpty then
      for idx in r.alwaysRun do
        candidates := candidates.push idx
    if !r.fallback.isEmpty then
      let lowered := (lower text).toUTF8
      for idx in r.fallback do
        if let some rule := r.rules[idx]? then
          if rule.keywords.any (containsBytes lowered ·) then
            candidates := candidates.push idx
  if candidates.isEmpty then return text
  if candidates.size > 1 then
    candidates := candidates.qsort (· < ·)
  let mut spans : Array (Nat × Nat × Nat) := #[]
  let mut lineState : LineState := {}
  for index in candidates do
    let some rule := r.rules[index]? | continue
    let some found := Regex.findAll rule.regex text limit | return limitMarker
    for offsets in found do
      let (mrange, nextState) := secretRange rule text offsets lineState
      lineState := nextState
      if let some (s, e) := mrange then
        spans := spans.push (s, e, index)
  if spans.isEmpty then return text
  -- By start, the longest first, then the rule that comes first.
  let sorted := spans.qsort fun (s₁, e₁, i₁) (s₂, e₂, i₂) =>
    s₁ < s₂ || (s₁ == s₂ && (e₁ > e₂ || (e₁ == e₂ && i₁ < i₂)))
  let mut merged : Array (Nat × Nat × Nat) := #[]
  for (s, e, i) in sorted do
    match merged.back? with
    | some (ls, le, li) =>
      if s < le then merged := merged.pop.push (ls, max le e, li)
      else merged := merged.push (s, e, i)
    | none => merged := merged.push (s, e, i)
  let mut parts : Array String := Array.mkEmpty (merged.size * 4 + 1)
  let mut cursor := 0
  for (s, e, i) in merged do
    parts := parts.push (Regex.slice text cursor s)
    parts := parts.push "[REDACTED:"
    parts := parts.push ((r.rules[i]?.map (·.id)).getD "")
    parts := parts.push "]"
    cursor := e
  parts := parts.push (Regex.slice text cursor text.utf8ByteSize)
  return String.join parts.toList

/-- Replaces each detected secret with `[REDACTED:<rule-id>]`. -/
def Redactor.text (r : Redactor) (text : String) : String :=
  r.textWith Regex.matchLimit text

/-- Text that went through `redact`. The constructor is private: nothing else builds one. -/
structure Redacted where
  private mk ::
  private value : String

/-- The text, for a field that goes on the wire. -/
def Redacted.toString (x : Redacted) : String := x.value

instance : ToString Redacted := ⟨Redacted.toString⟩
instance : BEq Redacted := ⟨fun a b => a.toString == b.toString⟩
instance : Repr Redacted := ⟨fun x p => reprPrec x.toString p⟩
instance : Lean.ToJson Redacted := ⟨fun x => Lean.toJson x.toString⟩

/-- The one way to a `Redacted`. -/
def redact (r : Redactor) (text : String) : Redacted := ⟨r.text text⟩

theorem Redacted.toJson_eq (x : Redacted) :
    Lean.toJson x = Lean.toJson x.toString := rfl

end Safehouse.Redact
