module

public import Safehouse.Contract
public import Safehouse.Redact.Rules
public import Safehouse.Regex
public import Lean.Data.Json.FromToJson.Basic
public import Std.Data.HashMap

/-!
Secret redaction and match scanning over the shared rules in `contract/rules/`: gitleaks'
matching semantics of keyword prefilter, path filter, secret group, entropy threshold and
allowlists, as `contract/rules/README.md` states and `cases.json` checks in every language.
-/

public section

namespace Safehouse.Redact

open Safehouse.Regex (Code Ac PathFilter)

/-- Lower case by Unicode's one-to-one mapping, for search over ASCII words only: the two
characters whose lower case is ASCII and not ASCII themselves are U+212A and U+0130, and
every keyword and stopword is ASCII, which a test checks. -/
abbrev lower := Regex.lower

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

/-- Pure allowlist decision across the four optional criteria (`paths`, `commits`, `stopwords`,
`regexes`). Returns `false` when no criterion is present. Under `AND` (`allMustMatch = true`),
every present criterion must hold (and any `hasCommit` criterion fails since no commit is
present in text/file scans). Under `OR`, any holding criterion allows the match. -/
def allowlistEval (allMustMatch : Bool) (paths? : Option Bool) (hasCommit : Bool)
    (stopwords? : Option Bool) (regexes? : Option Bool) : Bool :=
  let criteria : List Bool :=
    (match paths? with | some b => [b] | none => []) ++
    (if hasCommit then [false] else []) ++
    (match stopwords? with | some b => [b] | none => []) ++
    (match regexes? with | some b => [b] | none => [])
  if criteria.isEmpty then false
  else if allMustMatch then criteria.all id
  else criteria.any id

theorem allowlistEval_empty (allMustMatch : Bool) :
    allowlistEval allMustMatch none false none none = false := by
  cases allMustMatch <;> rfl

theorem allowlistEval_and_commit (p? s? r? : Option Bool) :
    allowlistEval true p? true s? r? = false := by
  cases p? <;> cases s? <;> cases r? <;> simp [allowlistEval]

theorem allowlistEval_and_path_false (hc : Bool) (s? r? : Option Bool) :
    allowlistEval true (some false) hc s? r? = false := by
  cases hc <;> cases s? <;> cases r? <;> simp [allowlistEval]

theorem allowlistEval_or_path_true (hc : Bool) (s? r? : Option Bool) :
    allowlistEval false (some true) hc s? r? = true := by
  cases hc <;> cases s? <;> cases r? <;> simp [allowlistEval]

theorem allowlistEval_or_stopword_true (p? : Option Bool) (hc : Bool) (r? : Option Bool) :
    allowlistEval false p? hc (some true) r? = true := by
  cases p? <;> cases hc <;> cases r? <;> simp [allowlistEval]

private structure Allowlist where
  id : Nat
  regexes : Array Code
  target : Target
  stopwords : Array ByteArray
  stopwordDfa : Option Ac
  paths : Array Code
  allMustMatch : Bool
  hasCommit : Bool

private structure Rule where
  id : String
  regex : Option Code
  path : Option Code
  keywords : Array ByteArray
  entropy : Option Float
  secretGroup : Nat
  allowlists : Array Allowlist
  /-- Index into `Redactor.globals` for the rule's own file's global allowlists. -/
  globalIdx : Nat

private def buildRuleIndex (rules : Array Rule) :
    Ac × Array Nat × Array Nat × Array Nat := Id.run do
  let mut alwaysRun : Array Nat := #[]
  let mut fallback : Array Nat := #[]
  let mut pathOnly : Array Nat := #[]
  let mut pairs : Array (ByteArray × Nat) := #[]
  for h : rIdx in [:rules.size] do
    let rule := rules[rIdx]
    if rule.regex.isNone then
      if rule.path.isSome then
        pathOnly := pathOnly.push rIdx
    else if rule.keywords.isEmpty then
      alwaysRun := alwaysRun.push rIdx
    else if rule.keywords.any (!Ac.isAsciiBytes ·) then
      fallback := fallback.push rIdx
    else
      for kw in rule.keywords do
        pairs := pairs.push (kw, rIdx)
  match Ac.compileBytes pairs with
  | some dfa => return (dfa, alwaysRun, fallback, pathOnly)
  | none =>
    let mut allFallback := fallback
    for h : rIdx in [:rules.size] do
      let rule := rules[rIdx]
      if rule.regex.isSome && !rule.keywords.isEmpty && !allFallback.contains rIdx then
        allFallback := allFallback.push rIdx
    return (Ac.empty, alwaysRun, allFallback, pathOnly)

/-- The rules, compiled. Compile once at start; it is safe to share across tasks. -/
structure Redactor where
  private mk ::
  private rules : Array Rule
  private globals : Array (Array Allowlist)
  private dfa : Ac
  private alwaysRun : Array Nat
  private fallback : Array Nat
  private pathOnly : Array Nat
  private globalPaths : PathFilter

/-- The rules loaded; pinned by tests so that a rules update shows every change. -/
def Redactor.ruleCount (r : Redactor) : Nat := r.rules.size

/-- Compiled exclude-only path filter built from every loaded rule file's global
`[allowlist].paths` regexes that exempt a file by path alone (`OR` allowlists, or `AND`
allowlists with no other criteria; e.g. `gitleaks.toml`'s binary, vendor and lockfile
excludes). -/
def Redactor.globalPathFilter (r : Redactor) : PathFilter := r.globalPaths

/-- Whether `path` is not excluded by any path-only global `[allowlist].paths`. -/
def Redactor.pathAllowed (r : Redactor) (path : String) (limit : UInt32 := Regex.matchLimit) : Bool :=
  r.globalPaths.allows path limit

private def Allowlist.pathAloneExempts (a : Allowlist) : Bool :=
  !a.allMustMatch || (!a.hasCommit && a.stopwords.isEmpty && a.regexes.isEmpty)

private def compileAllowlist (owner : String) (id : Nat) (def_ : AllowlistDef) :
    Except String Allowlist := do
  let regexes ← def_.regexes.mapM fun p =>
    match Regex.compile p with
    | .ok code => pure code
    | .error e => throw s!"{owner} allowlist: {e}"
  let paths ← def_.paths.mapM fun p =>
    match Regex.compile p with
    | .ok code => pure code
    | .error e => throw s!"{owner} allowlist path: {e}"
  let stopwords := def_.stopwords.map fun w => (lower w).toUTF8
  let stopwordDfa :=
    if stopwords.size ≥ 4 && stopwords.all Ac.isAsciiBytes then
      Ac.compileBytes (stopwords.map fun w => (w, 0))
    else none
  let hasCommit := def_.hasCommit || (def_.hasPathOrCommit && def_.paths.isEmpty)
  return {
    id, regexes, target := def_.target, allMustMatch := def_.allMustMatch,
    paths, hasCommit, stopwords, stopwordDfa }

/-- Compiles `files` into a `Redactor`. When `includePathRules` is `false` (default), rules
carrying a file `path` regex are skipped; when `true`, both regex+path rules and path-only
rules are loaded and evaluated whenever `scan` / `scanWith` is given a file path. A file's
global allowlist applies to that file's rules only. -/
def Redactor.loadFiles (files : List RuleFile) (includePathRules : Bool := false) :
    Except String Redactor := do
  let mut rules : Array Rule := #[]
  let mut globals : Array (Array Allowlist) := #[]
  let mut allGlobalPathCodes : Array Code := #[]
  let mut nextId : Nat := 0
  for file in files do
    let gIdx := globals.size
    let mut global : Array Allowlist := #[]
    for g in file.allowlist.toList do
      let compiled ← compileAllowlist "global" nextId g
      if compiled.pathAloneExempts then
        allGlobalPathCodes := allGlobalPathCodes ++ compiled.paths
      global := global.push compiled
      nextId := nextId + 1
    globals := globals.push global
    for def_ in file.rules do
      let hasPath := def_.hasPath || def_.path.isSome
      if !includePathRules && hasPath then continue
      if def_.regex.isNone && def_.path.isNone then continue
      let regex ← match def_.regex with
        | none => pure none
        | some pattern =>
          match Regex.compile pattern with
          | .ok code => pure (some code)
          | .error e => throw s!"rule {def_.id}: {e}"
      let path ← match def_.path with
        | none => pure none
        | some pattern =>
          match Regex.compile pattern with
          | .ok code => pure (some code)
          | .error e => throw s!"rule {def_.id} path: {e}"
      let mut allowlists : Array Allowlist := #[]
      for a in def_.allowlists do
        allowlists := allowlists.push (← compileAllowlist def_.id nextId a)
        nextId := nextId + 1
      rules := rules.push {
        id := def_.id, regex, path, secretGroup := def_.secretGroup, globalIdx := gIdx,
        keywords := def_.keywords.map fun k => (lower k).toUTF8
        entropy := if def_.entropyMilli > 0 then some (def_.entropyMilli.toFloat / 1000.0) else none
        allowlists }
  let (dfa, alwaysRun, fallback, pathOnly) := buildRuleIndex rules
  return {
    rules, globals, dfa, alwaysRun, fallback, pathOnly,
    globalPaths := PathFilter.ofCodes #[] allGlobalPathCodes }

/-- Compiles the shared rule files for text/command-line redaction. Our command-line rules come
first, so that their ids win when a gitleaks rule finds the same span. Rules on file paths are
skipped: command lines and events have no file to match. A file's global allowlist applies to
that file's rules only: gitleaks' never exempts a secret that one of our rules finds. -/
def Redactor.load : Except String Redactor :=
  Redactor.loadFiles [sniffFile, gitleaksFile] false

/-- Compiles all shared rules, including file-path-gated and path-only rules (`path = ...` in
`gitleaks.toml`), for file and history scanning via `Redactor.scan` / `Redactor.scanWith`. -/
def Redactor.loadAll : Except String Redactor :=
  Redactor.loadFiles [sniffFile, gitleaksFile] true

/-- The ids of our command-line rules, `sniff.toml`, in file order. -/
def ids : Array String := sniffFile.rules.map (·.id)

private def Allowlist.hasStopword (a : Allowlist) (secret : String) : Bool :=
  if a.stopwords.isEmpty then false
  else match a.stopwordDfa with
    | some dfa => dfa.any secret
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

/-- 1-based line number of UTF-8 byte `pos` given newline byte offsets `nls`. -/
def lineAt (nls : Array Nat) (pos : Nat) : Nat :=
  partitionPoint nls pos + 1

theorem lineAt_pos (nls : Array Nat) (pos : Nat) : 1 ≤ lineAt nls pos := by
  simp [lineAt]

/-- 1-based `(startLine, endLine)` for a content match `[ws, we)` with secret at `secretStart`.
Leading `\r`/`\n` bytes before `secretStart` are skipped for `startLine` so patterns anchored
with `\s` attribute the finding to the line holding the match. -/
def lineSpan (nls : Array Nat) (bytes : ByteArray) (ws we secretStart : Nat) : Nat × Nat :=
  let startByte := Id.run do
    let mut i := ws
    let bound := min secretStart bytes.size
    while i < bound && (bytes[i]! == 10 || bytes[i]! == 13) do
      i := i + 1
    return i
  let sLine := lineAt nls startByte
  let endByte := if we > startByte then we - 1 else startByte
  let eLine := max sLine (lineAt nls endByte)
  (sLine, eLine)

theorem lineSpan_valid (nls : Array Nat) (bytes : ByteArray) (ws we secretStart : Nat) :
    let (s, e) := lineSpan nls bytes ws we secretStart
    1 ≤ s ∧ s ≤ e := by
  dsimp [lineSpan]
  exact ⟨lineAt_pos nls _, Nat.le_max_left _ _⟩

private def LineState.newlines (st : LineState) (text : String) : Array Nat × LineState :=
  match st.newlines? with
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

private def LineState.lineBounds (st : LineState) (text : String) (ws we : Nat) :
    (Nat × Nat) × LineState :=
  let (nls, st) := st.newlines text
  let si := partitionPoint nls ws
  let ls := if si == 0 then 0 else nls[si - 1]! + 1
  let ei := partitionPoint nls we
  let le := if ei == nls.size then text.utf8ByteSize else nls[ei]!
  ((ls, le), st)

private def Allowlist.pathMatched (a : Allowlist) (path : Option String)
    (limit : UInt32 := Regex.matchLimit) : Option Bool :=
  if a.paths.isEmpty then none
  else some (path.any fun p => a.paths.any (Regex.isMatch · p limit))

private def Allowlist.allowsPathOnly (a : Allowlist) (pathHit? : Option Bool) : Bool :=
  pathHit? == some true && a.pathAloneExempts

private def Allowlist.allowsCached (a : Allowlist) (pathHit? : Option Bool)
    (text secret whole : String) (ws we : Nat) (st : LineState) : Bool × LineState :=
  if a.allMustMatch && a.hasCommit then (false, st)
  else if pathHit?.isNone && !a.hasCommit && a.stopwords.isEmpty && a.regexes.isEmpty then (false, st)
  else
    let pathDecided : Option Bool :=
      match pathHit? with
      | some true => if !a.allMustMatch then some true else none
      | some false => if a.allMustMatch then some false else none
      | none => none
    match pathDecided with
    | some b => (b, st)
    | none =>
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
the whole match. An empty secret is ignored. Returns `((wholeRange, secretRange), lineState)`. -/
private def matchRange (rule : Rule) (global : Array Allowlist)
    (rulePathHits globalPathHits : Array (Option Bool))
    (text : String) (offsets : Array Nat) (st : LineState) :
    Option ((Nat × Nat) × (Nat × Nat)) × LineState :=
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
        else if rule.allowlists.isEmpty && global.isEmpty then (some (whole, range), st)
        else Id.run do
          let wholeText := Regex.slice text whole.1 whole.2
          let mut cur := st
          for h : i in [:rule.allowlists.size] do
            let a := rule.allowlists[i]
            let ph := rulePathHits.getD i none
            let (hit, next) := a.allowsCached ph text secret wholeText whole.1 whole.2 cur
            cur := next
            if hit then return (none, cur)
          for h : i in [:global.size] do
            let a := global[i]
            let ph := globalPathHits.getD i none
            let (hit, next) := a.allowsCached ph text secret wholeText whole.1 whole.2 cur
            cur := next
            if hit then return (none, cur)
          return (some (whole, range), cur)

/-- What takes the place of a text when a pattern ran out of steps on it. -/
def limitMarker : String := "[REDACTED:regex-limit]"

/-- Maximum input byte length scanned by `Redactor.textWith` and `Redactor.scan`; longer
inputs fail closed without scanning. -/
def maxInputBytes : Nat := Safehouse.pageMaxBytes

/-- What takes the place of an input larger than `maxInputBytes`. -/
def inputLimitMarker : String := "[REDACTED:input-limit]"

/-- Why a scan failed closed without returning matches. -/
inductive ScanError where
  | inputLimit
  | regexLimit
  deriving Repr, DecidableEq

/-- One match returned by `Redactor.scan` / `Redactor.scanWith`. Holds only rule identity,
UTF-8 byte offsets and 1-based line numbers—never copied secret bytes—so callers extract
`secretText` / `matchText` strictly at the point of hashing or redaction. For path-only
rules (no content regex), all offsets and line numbers are `0`. -/
structure Match where
  ruleId : String
  ruleIndex : Nat
  matchStart : Nat
  matchEnd : Nat
  secretStart : Nat
  secretEnd : Nat
  startLine : Nat
  endLine : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Whether `m` came from a path-only rule with no content span. -/
def Match.isPathOnly (m : Match) : Bool :=
  m.matchStart == 0 && m.matchEnd == 0 && m.secretStart == 0 && m.secretEnd == 0

/-- Full matched substring in `text`. -/
def Match.matchText (m : Match) (text : String) : String :=
  Regex.slice text m.matchStart m.matchEnd

/-- Extracted secret substring in `text`. -/
def Match.secretText (m : Match) (text : String) : String :=
  Regex.slice text m.secretStart m.secretEnd

/-- Scans `text` (and optional file `path`) returning every unmerged rule match that passes
optional `filter`, rule path regexes, keyword prefiltering, entropy thresholds and allowlists.
When `path` is `some p` and `filter` is `some pf`, evaluates `pf.allows? p limit`: returns
`.ok #[]` on `some false` and `.error .regexLimit` on `none`; when `path` is `none`,
`filter` is ignored and path-gated rules do not run. Fails closed with `.error .inputLimit`
if `text` or `path` exceeds `maxBytes`, or `.error .regexLimit` if any regex hits the step,
depth or heap limit. -/
def Redactor.scanWith (r : Redactor) (limit : UInt32) (text : String)
    (path : Option String := none) (filter : Option PathFilter := none)
    (maxBytes : Nat := maxInputBytes) : Except ScanError (Array Match) := Id.run do
  if text.utf8ByteSize > maxBytes then return .error .inputLimit
  if path.any (·.utf8ByteSize > maxBytes) then return .error .inputLimit
  if let some p := path then
    if let some pf := filter then
      match pf.allows? p limit with
      | some true => pure ()
      | some false => return .ok #[]
      | none => return .error .regexLimit
  let mut globalPathHits : Array (Array (Option Bool)) := Array.mkEmpty r.globals.size
  let mut globalSkipped : Array Bool := Array.mkEmpty r.globals.size
  for gs in r.globals do
    let hits := gs.map (·.pathMatched path limit)
    let mut skip := false
    for h : i in [:gs.size] do
      let a := gs[i]
      if a.allowsPathOnly hits[i]! then
        skip := true
        break
    globalPathHits := globalPathHits.push hits
    globalSkipped := globalSkipped.push skip
  let mut out : Array Match := #[]
  if let some p := path then
    for rIdx in r.pathOnly do
      let some rule := r.rules[rIdx]? | continue
      if globalSkipped.getD rule.globalIdx false then continue
      let some pCode := rule.path | continue
      match Regex.find pCode p 0 limit with
      | .none => continue
      | .limit => return .error .regexLimit
      | .some _ => pure ()
      let gs := r.globals.getD rule.globalIdx #[]
      let gHits := globalPathHits.getD rule.globalIdx #[]
      let mut allowed := false
      for h : i in [:gs.size] do
        if gs[i].allowsPathOnly (gHits.getD i none) then
          allowed := true
          break
      if !allowed then
        for a in rule.allowlists do
          if a.allowsPathOnly (a.pathMatched path limit) then
            allowed := true
            break
      if !allowed then
        out := out.push {
          ruleId := rule.id, ruleIndex := rIdx,
          matchStart := 0, matchEnd := 0, secretStart := 0, secretEnd := 0,
          startLine := 0, endLine := 0 }
  let (initCandidates, fellBack) : Array Nat × Bool :=
    match r.dfa.scan text with
    | some matched => (matched, false)
    | none => ((List.range r.rules.size).toArray, true)
  let mut candidates := initCandidates
  if !fellBack then
    if !r.alwaysRun.isEmpty then
      for idx in r.alwaysRun do
        candidates := candidates.push idx
    if !r.fallback.isEmpty then
      let lowered := (lower text).toUTF8
      for idx in r.fallback do
        if let some rule := r.rules[idx]? then
          if rule.keywords.any (containsBytes lowered ·) then
            candidates := candidates.push idx
  if candidates.isEmpty then return .ok out
  if candidates.size > 1 then
    candidates := candidates.qsort (· < ·)
  let mut lineState : LineState := {}
  let mut textBytes? : Option ByteArray := none
  for index in candidates do
    let some rule := r.rules[index]? | continue
    let some regex := rule.regex | continue
    if globalSkipped.getD rule.globalIdx false then continue
    if let some pCode := rule.path then
      match path with
      | none => continue
      | some p =>
        match Regex.find pCode p 0 limit with
        | .none => continue
        | .limit => return .error .regexLimit
        | .some _ => pure ()
    let rulePathHits := rule.allowlists.map (·.pathMatched path limit)
    let mut ruleSkipped := false
    for h : i in [:rule.allowlists.size] do
      let a := rule.allowlists[i]
      if a.allowsPathOnly rulePathHits[i]! then
        ruleSkipped := true
        break
    if ruleSkipped then continue
    let gs := r.globals.getD rule.globalIdx #[]
    let gHits := globalPathHits.getD rule.globalIdx #[]
    let some found := Regex.findAll regex text limit | return .error .regexLimit
    for offsets in found do
      let (mrange, nextState) := matchRange rule gs rulePathHits gHits text offsets lineState
      lineState := nextState
      if let some ((ws, we), (ss, se)) := mrange then
        let (nls, nextState2) := lineState.newlines text
        lineState := nextState2
        let bs : ByteArray ← match textBytes? with
          | some b => pure b
          | none =>
            let b := text.toUTF8
            textBytes? := some b
            pure b
        let (startLine, endLine) := lineSpan nls bs ws we ss
        out := out.push {
          ruleId := rule.id, ruleIndex := index,
          matchStart := ws, matchEnd := we,
          secretStart := ss, secretEnd := se,
          startLine, endLine }
  return .ok out

/-- Scans `text` (and optional file `path`) under `Regex.matchLimit` and `maxInputBytes`. -/
def Redactor.scan (r : Redactor) (text : String) (path : Option String := none)
    (filter : Option PathFilter := none) : Except ScanError (Array Match) :=
  r.scanWith Regex.matchLimit text path filter maxInputBytes

/-- Replaces each non-empty content match in `hits` with `[REDACTED:<ruleId>]`, merging
overlapping spans by earliest start, longest span, then earliest rule index. -/
def redactMatches (text : String) (hits : Array Match) : String :=
  let spans := hits.filter (fun m => !m.isPathOnly && m.secretStart < m.secretEnd)
  if spans.isEmpty then text
  else Id.run do
    let sorted := spans.qsort fun a b =>
      a.secretStart < b.secretStart ||
        (a.secretStart == b.secretStart &&
          (a.secretEnd > b.secretEnd ||
            (a.secretEnd == b.secretEnd && a.ruleIndex < b.ruleIndex)))
    let mut merged : Array (Nat × Nat × String) := #[]
    for m in sorted do
      match merged.back? with
      | some (ls, le, lid) =>
        if m.secretStart < le then merged := merged.pop.push (ls, max le m.secretEnd, lid)
        else merged := merged.push (m.secretStart, m.secretEnd, m.ruleId)
      | none => merged := merged.push (m.secretStart, m.secretEnd, m.ruleId)
    let mut parts : Array String := Array.mkEmpty (merged.size * 4 + 1)
    let mut cursor := 0
    for (s, e, id) in merged do
      parts := parts.push (Regex.slice text cursor s)
      parts := parts.push "[REDACTED:"
      parts := parts.push id
      parts := parts.push "]"
      cursor := e
    parts := parts.push (Regex.slice text cursor text.utf8ByteSize)
    return String.join parts.toList

/-- Replaces each detected secret with `[REDACTED:<rule-id>]`. A pattern that runs out of
steps fails closed: the whole text goes. Inputs over `maxInputBytes` fail closed with
`inputLimitMarker`. The limit is a parameter for the test. -/
def Redactor.textWith (r : Redactor) (limit : UInt32) (text : String) : String :=
  match r.scanWith limit text none none maxInputBytes with
  | .error .inputLimit => inputLimitMarker
  | .error .regexLimit => limitMarker
  | .ok hits => redactMatches text hits

theorem Redactor.textWith_inputLimit (r : Redactor) (limit : UInt32) (text : String)
    (h : r.scanWith limit text none none maxInputBytes = .error .inputLimit) :
    r.textWith limit text = inputLimitMarker := by
  simp [Redactor.textWith, h]

theorem Redactor.textWith_regexLimit (r : Redactor) (limit : UInt32) (text : String)
    (h : r.scanWith limit text none none maxInputBytes = .error .regexLimit) :
    r.textWith limit text = limitMarker := by
  simp [Redactor.textWith, h]

theorem Redactor.textWith_no_matches (r : Redactor) (limit : UInt32) (text : String)
    (h : r.scanWith limit text none none maxInputBytes = .ok #[]) :
    r.textWith limit text = text := by
  simp [Redactor.textWith, h, redactMatches]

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
