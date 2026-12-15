import PkgGuard.Lockfile
import PkgGuard.RawJson
import PkgGuard.Time
import PkgGuard.Version

/-!
# OSV records and the lines they give

The Lean `internal/osv` and `internal/index` of the Go code, byte for byte: a line this module
writes for npm, PyPI, crates.io or Go equals the Go one's. A field of the wrong type fails the
record, and the record fails the update, as a `json.Unmarshal` error does.

Ubuntu is new: its advisory lines are `ubuntu/<source package>`, one a package and record, only
for the host's release (the export holds every release and runs to 2.4 GB of lines). Its CVEs
are in `upstream` and its severity in `severity`, so a line's `advisory` takes them from there.
-/

namespace PkgGuard.Osv

open RawJson

/-- Why a fetch or a record failed, in the words the run record keeps. -/
abbrev Result := Except String

structure Affected where
  ecosystem : String := ""
  name : String := ""
  versions : Option Span := none
  ranges : Option Span := none
  deriving Inhabited

structure Record where
  id : String := ""
  aliases : Array String := #[]
  modified : Time := Time.zero
  withdrawn : Bool := false
  affected : Array Affected := #[]
  severity : String := ""
  ubuntuCves : Option Span := none
  ubuntuSeverity : Option Span := none
  deriving Inhabited

def Record.isMal (r : Record) : Bool := r.id.startsWith "MAL-"
def Record.malicious (r : Record) : Bool := r.isMal && !r.withdrawn
def Record.advisory (r : Record) : Bool := !r.isMal && !r.withdrawn

def stringOf (b : ByteArray) (what : String) (s : Span) : Result String :=
  if isNull b s then .ok ""
  else if isString b s then .ok (stringAt b s)
  else .error s!"{what}: not a string"

def stringsOf (b : ByteArray) (what : String) (s : Span) : Result (Array String) :=
  if isNull b s then .ok #[]
  else if isArray b s then (items b s).mapM (stringOf b what)
  else .error s!"{what}: not a list"

def objectOf (b : ByteArray) (what : String) (s : Span) : Result (Array (String × Span)) :=
  if isNull b s then .ok #[]
  else if isObject b s then .ok (fields b s)
  else .error s!"{what}: not an object"

def timeOf (b : ByteArray) (what : String) (s : Span) : Result Time :=
  if isString b s then
    match Time.parse? (stringAt b s) with
    | some t => .ok t
    | none => .error s!"{what}: not an RFC 3339 time"
  else .error s!"{what}: not a string"

def affectedOf (b : ByteArray) (s : Span) : Result Affected := do
  let fs ← objectOf b "affected" s
  let pkg ← match field? fs "package" with
    | some p => objectOf b "package" p
    | none => pure #[]
  let str (k : String) : Result String :=
    match field? pkg k with
    | some v => stringOf b k v
    | none => pure ""
  let ecosystem ← str "ecosystem"
  let versions := field? fs "versions"
  -- A Go `[]string`, kept for a line or not. An Ubuntu ecosystem is the Lean update's own, and
  -- the export holds gigabytes of its version lists that no line of this host keeps.
  if let some v := versions then
    if !ecosystem.startsWith Ecosystem.ubuntu.bucket && !(isNull b v || (isArray b v
        && (items b v).all fun x => isString b x || isNull b x)) then
      throw "versions: not a list of strings"
  return { ecosystem, name := ← str "name", versions, ranges := field? fs "ranges" }

/-- A record from a checked value. A list of versions is decoded only for a line that keeps it. -/
def recordOf (b : ByteArray) (s : Span) : Result Record := do
  let fs ← objectOf b "record" s
  let str (k : String) : Result String :=
    match field? fs k with
    | some v => stringOf b k v
    | none => pure ""
  let modified ← match field? fs "modified" with
    | some v => if isNull b v then pure Time.zero else timeOf b "modified" v
    | none => pure Time.zero
  let withdrawn ← match field? fs "withdrawn" with
    | some v => if isNull b v then pure false else do
      let _ ← timeOf b "withdrawn" v
      pure true
    | none => pure false
  let aliases ← match field? fs "aliases" with
    | some v => stringsOf b "aliases" v
    | none => pure #[]
  let affected ← match field? fs "affected" with
    | some v =>
      if isNull b v then pure #[]
      else if isArray b v then (items b v).mapM (affectedOf b)
      else .error "affected: not a list"
    | none => pure #[]
  let dbs ← match field? fs "database_specific" with
    | some v => objectOf b "database_specific" v
    | none => pure #[]
  let severity ← match field? dbs "severity" with
    | some v => stringOf b "severity" v
    | none => pure ""
  return {
    id := ← str "id", aliases, modified, withdrawn, affected, severity,
    ubuntuCves := field? fs "upstream", ubuntuSeverity := field? fs "severity" }

/-- As `json.Decoder.Decode` reads a zip member: what follows the first value is not read. -/
def memberOf (b : ByteArray) : Result Record :=
  match first? b with
  | some s => recordOf b s
  | none => .error "not JSON"

/-- As `json.Unmarshal` reads a record file: nothing but space follows the value. -/
def fileOf (b : ByteArray) : Result Record :=
  match whole? b with
  | some s => recordOf b s
  | none => .error "not JSON"

/-! ## Lines -/

/-- Maximum byte length of one TSV line (excluding `\n`), strictly below `c/file.c`'s
`TSV_MAX_LINE` (64 MiB) so `update` cannot emit a line that triggers `EFBIG` at lookup. -/
def maxLineBytes : Nat := 16 * 1024 * 1024

theorem maxLineBytes_lt_tsvMaxLine : maxLineBytes < 64 * 1024 * 1024 := by decide

structure Line where
  key : String
  id : String
  /-- The spec as JSON, as the line holds it. -/
  spec : ByteArray
  deriving Inhabited

/-- Exact on-disk byte length of one TSV line, excluding the trailing newline. -/
def Line.byteSize (l : Line) : Nat :=
  l.key.utf8ByteSize + 1 + l.id.utf8ByteSize + 1 + l.spec.size

def Line.compare (a b : Line) : Ordering :=
  (Ord.compare a.key b.key).then ((Ord.compare a.id b.id).then (compareBytes a.spec b.spec))

/-- Which ecosystem an OSV package of the record belongs to, and whether it counts: an Ubuntu
ecosystem (`Ubuntu:26.04:LTS`, `Ubuntu:Pro:26.04:LTS`) only for the host's release. -/
def ecosystemOf (release osv : String) : Option Ecosystem :=
  match osv.splitOn ":" with
  | [one] =>
    match Ecosystem.ofKey? (String.ofList (Ecosystem.lower one.toList)) with
    | some .ubuntu => none
    | e => e
  | first :: rest =>
    if first == Ecosystem.ubuntu.bucket && release != "" && rest.contains release then
      some .ubuntu
    else none
  | [] => none

/-- Whether the versions and ranges say every version: no list, and every event `introduced: 0`.
What fails to fit `[]struct{Events []map[string]string}` is false, as the Go code's failed
`Unmarshal` is; a repeated key takes its last value, as a Go map does. -/
def allVersions (b : ByteArray) (ranges : Option Span) : Bool :=
  match ranges with
  | none => true
  | some r =>
    if isNull b r then true
    else if !isArray b r then false
    else (items b r).all fun range =>
      if isNull b range then true
      else if !isObject b range then false
      else match field? (fields b range) "events" with
        | none => true
        | some evs =>
          if isNull b evs then true
          else if !isArray b evs then false
          else (items b evs).all fun ev =>
            if isNull b ev then true
            else if !isObject b ev then false
            else
              let fs := fields b ev
              fs.all fun (k, v) =>
                if !(isString b v || isNull b v) then false
                else match field? fs k with
                  | some last => k == "introduced" && isString b last && stringAt b last == "0"
                  | none => false

def lit (out : ByteArray) (s : String) : ByteArray := out.append s.toUTF8

def pushStringsBounded (limit : Nat) (out : ByteArray) (xs : Array String) : Option ByteArray := do
  let mut out := out.push 0x5b
  if out.size > limit then none
  let mut isFirst := true
  for x in xs do
    if !isFirst then out := out.push 0x2c
    isFirst := false
    if out.size + x.utf8ByteSize + 2 > limit then none
    out ← pushStringLimit limit out x
  out := out.push 0x5d
  if out.size > limit then none else some out

/-- A line's `advisory` field, starting with its comma, bounded to `limit` bytes. -/
def pushAdvisoryBounded (limit : Nat) (out : ByteArray) (aliases : Array String)
    (severity : String) : Option ByteArray := do
  let out := lit out ",\"advisory\":{"
  if out.size > limit then none
  let out ←
    if aliases.isEmpty then some out
    else pushStringsBounded limit (lit out "\"aliases\":") aliases
  let out ←
    if severity.isEmpty then some out
    else
      let out := if aliases.isEmpty then out else out.push 0x2c
      let out := lit out "\"severity\":"
      if out.size + severity.utf8ByteSize + 2 > limit then none
      pushStringLimit limit out severity
  let out := out.push 0x7d
  if out.size > limit then none else some out

/-- Compacts an OSV `ranges` value while stripping fields `Line.range?` ignores (such as
`database_specific` and `repo`) from range objects, keeping only `type` and `events` in order.
Non-array `ranges` and non-object items are compacted as written so `Line.spec?` retains its
exact unpinned/malformed semantics. Stops and returns `none` if `out` exceeds `limit`. -/
def pushRangesBounded (limit : Nat) (out : ByteArray) (b : ByteArray) (s : Span) :
    Option ByteArray := do
  if !isArray b s then
    pushCompactLimit limit out b s
  else
    let mut out := out.push 0x5b
    if out.size > limit then none
    let mut isFirst := true
    for item in items b s do
      if !isFirst then out := out.push 0x2c
      isFirst := false
      if out.size > limit then none
      if isObject b item then
        out := out.push 0x7b
        let mut firstField := true
        for (k, v) in fields b item do
          if k == "type" || k == "events" then
            if !firstField then out := out.push 0x2c
            firstField := false
            out := lit out ("\"" ++ k ++ "\":")
            if out.size > limit then none
            out ← pushCompactLimit limit out b v
        out := out.push 0x7d
      else
        out ← pushCompactLimit limit out b item
      if out.size > limit then none
    out := out.push 0x5d
    if out.size > limit then none else some out

/-- The spec: `json.Marshal` of the Go `index.Spec`, with unneeded range fields stripped and
total output bounded to `limit` bytes. -/
def specOfBounded (limit : Nat) (b : ByteArray) (versions : Array String) (ranges : Option Span)
    (advisory : Option (Array String × String)) : Option ByteArray := do
  let out := ByteArray.emptyWithCapacity 256
  let out ←
    if versions.isEmpty && allVersions b ranges then
      let out := lit out "{\"all\":true"
      if out.size > limit then none else some out
    else
      let out := out.push 0x7b
      if out.size > limit then none
      let out ←
        if versions.isEmpty then some out
        else pushStringsBounded limit (lit out "\"versions\":") versions
      match ranges with
      | none => some out
      | some r =>
        let out := if versions.isEmpty then out else out.push 0x2c
        let out := lit out "\"ranges\":"
        if out.size > limit then none
        pushRangesBounded limit out b r
  let out ← match advisory with
    | some (aliases, severity) => pushAdvisoryBounded limit out aliases severity
    | none => some out
  let out := out.push 0x7d
  if out.size > limit then none else some out

/-- Enforces every TSV output invariant on one line before it can reach `index.tsv` or
`advisories.tsv`: exact byte size ≤ `maxBytes` (below `c/file.c`'s `TSV_MAX_LINE`), valid UTF-8
spec (so `c/file.c` `is_valid_utf8` never returns `EILSEQ`), and JSON nesting depth ≤
`Lockfile.maxDepth` (so `Line.decode` and `Reads.lookupJson` never overflow). -/
def checkLine (maxBytes : Nat) (l : Line) : Result Line :=
  if l.byteSize > maxBytes then
    .error s!"index line larger than {maxBytes} bytes"
  else
    match String.fromUTF8? l.spec with
    | none => .error "spec: not valid UTF-8"
    | some specText =>
      match Lockfile.shallow specText with
      | .ok () => .ok l
      | .error e => .error e

theorem checkLine_ok (maxBytes : Nat) (l res : Line) (h : checkLine maxBytes l = .ok res) :
    res = l ∧ l.byteSize ≤ maxBytes ∧
      ∃ specText, String.fromUTF8? l.spec = some specText ∧
        Lockfile.nesting specText ≤ Lockfile.maxDepth := by
  unfold checkLine at h
  by_cases hsz : l.byteSize > maxBytes
  · simp [hsz] at h
  · simp only [hsz, ↓reduceIte] at h
    cases hu : String.fromUTF8? l.spec with
    | none => simp [hu] at h
    | some specText =>
      simp only [hu] at h
      unfold Lockfile.shallow at h
      by_cases hsh : Lockfile.nesting specText ≤ Lockfile.maxDepth
      · simp only [hsh, ↓reduceIte, Except.ok.injEq] at h
        exact ⟨h.symm, Nat.not_lt.mp hsz, specText, rfl, hsh⟩
      · simp [hsh] at h

def lowerAscii (s : String) : String := String.ofList (Ecosystem.lower s.toList)

/-- The CVEs of an Ubuntu record. It is not a Go field, so what does not read gives none. -/
def ubuntuCvesOf (b : ByteArray) (r : Record) : Array String :=
  match r.ubuntuCves with
  | some s => match stringsOf b "upstream" s with
    | .ok xs => xs
    | .error _ => #[]
  | none => #[]

/-- The score of the entry of `severity` whose type is `Ubuntu`, lower case. -/
def ubuntuSeverityOf (b : ByteArray) (r : Record) : String :=
  match r.ubuntuSeverity with
  | some s =>
    if !isArray b s then "" else
    let found := (items b s).findSome? fun item =>
      if !isObject b item then none else
      let fs := fields b item
      match field? fs "type", field? fs "score" with
      | some t, some score =>
        if isString b t && isString b score && stringAt b t == "Ubuntu" then
          some (lowerAscii (stringAt b score))
        else none
      | _, _ => none
    found.getD ""
  | none => ""

/-- The lines of one record: `advisory` set for the advisory index, unset for the
known-malicious one. Ubuntu lines are advisory lines only. -/
def linesOf (release : String) (b : ByteArray) (r : Record) (advisory : Bool)
    (maxBytes : Nat := maxLineBytes) : Result (Array Line) := do
  let mut out := #[]
  for a in r.affected do
    let some e := ecosystemOf release a.ecosystem | continue
    if a.name.isEmpty then continue
    let isUbuntu := match e with
      | .ubuntu => true
      | .npm | .pypi | .cratesIo | .go => false
    if isUbuntu && !advisory then continue
    let versions ← match a.versions with
      | some v => stringsOf b "versions" v
      | none => pure #[]
    let adv :=
      if !advisory then none
      else if isUbuntu then some (r.aliases ++ ubuntuCvesOf b r, ubuntuSeverityOf b r)
      else some (r.aliases, lowerAscii r.severity)
    let key := e.key a.name
    let overhead := key.utf8ByteSize + 1 + r.id.utf8ByteSize + 1
    if overhead > maxBytes then
      throw s!"index line larger than {maxBytes} bytes"
    let some spec := specOfBounded (maxBytes - overhead) b versions a.ranges adv
      | throw s!"index line larger than {maxBytes} bytes"
    let line ← checkLine maxBytes { key, id := r.id, spec }
    out := out.push line
  return out

/-- A record whose ID, severity, aliases, Ubuntu fields, package names or kept versions hold a
control or bidirectional character. -/
def Record.hostile (b : ByteArray) (release : String) (r : Record) : Bool :=
  !cleanText r.id || !cleanText r.severity || r.aliases.any (!cleanText ·) ||
    r.affected.any (!cleanText ·.name) ||
    (ubuntuCvesOf b r).any (!cleanText ·) || !cleanText (ubuntuSeverityOf b r) ||
    r.affected.any fun a =>
      if (ecosystemOf release a.ecosystem).isNone then false
      else match a.versions with
        | some v => match stringsOf b "versions" v with
          | .ok vs => vs.any (!cleanText ·)
          | .error _ => false
        | none => false

/-- The two sets of lines a record gives: known-malicious and advisory; none for a hostile one,
which `update` skips. -/
def linesOfRecord (release : String) (b : ByteArray) (r : Record) :
    Result (Array Line × Array Line) := do
  if r.hostile b release then return (#[], #[])
  let mal ← if r.malicious then linesOf release b r false else pure #[]
  let adv ← if r.advisory then linesOf release b r true else pure #[]
  return (mal, adv)

/-! ## `modified_id.csv` -/

structure Change where
  modified : Time
  id : String

/-- A safe OSV record ID for a delta URL path: ASCII `[A-Za-z0-9._-]`, no path traversal or URL
metacharacters. -/
def validChangeId (id : String) : Bool :=
  !id.isEmpty && id.length ≤ 128 && id != "." && id != ".." &&
    (id.splitOn "..").length == 1 &&
    id.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- The rows after `since`. The file is newest first, so it stops at the first older row. -/
def changesSince (csv : String) (since : Time) : Result (Array Change) := do
  let mut out := #[]
  for raw in csv.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    match line.splitOn "," with
    | ts :: rest =>
      if rest.isEmpty then throw s!"modified_id.csv: bad row"
      let some t := Time.parse? ts | throw "modified_id.csv: bad time"
      if !t.after since then break
      let id := ",".intercalate rest
      unless validChangeId id do throw "modified_id.csv: bad id"
      out := out.push { modified := t, id }
    | [] => throw "modified_id.csv: bad row"
  return out

end PkgGuard.Osv
