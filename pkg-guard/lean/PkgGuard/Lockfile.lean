import Lean.Data.Json.Parser
import Lake.Toml.Load
import PkgGuard.Version

/-!
# The lockfile readers

The Go code's `lockfile` package: the package versions a project pins in `package-lock.json`
(lockfile versions 2 and 3), `Cargo.lock`, `uv.lock`, `go.mod` and `requirements*.txt` (exact
`==` pins only). Only registry packages count: a path, git or workspace package is the
project's own code and has no advisories. JSON is `Lean.Json`, TOML is Lake's own reader.

A reader follows Go's decoders: a missing or `null` field is its zero value, a field of the
wrong type rejects the file, so the audit counts it unread instead of clean. Differences, none
on a file the tools write: Go matches JSON and TOML field names in any case, and reads a file
that is not UTF-8, which is unread here. The ecosystems are `Ecosystem`'s constructors:
no reader spells a raw ecosystem string.
-/

namespace PkgGuard

/-- A package version pinned in a lockfile or found on the host. -/
structure Pinned where
  eco : Ecosystem
  name : String
  version : String
  deriving DecidableEq, Repr

namespace Lockfile

open Lean (Json)

/-- Which reader takes a file, by its name. -/
inductive Kind where
  | npm
  | cargo
  | uv
  | goMod
  | requirements
  deriving DecidableEq, Repr

def kind? (name : String) : Option Kind :=
  if name == "package-lock.json" then some .npm
  else if name == "Cargo.lock" then some .cargo
  else if name == "uv.lock" then some .uv
  else if name == "go.mod" then some .goMod
  else if name.startsWith "requirements" && name.endsWith ".txt" then some .requirements
  else none

/-- Lockfiles of formats no reader takes: pnpm, yarn, bun, poetry, Pipfile, pdm, npm's
shrinkwrap, Bundler and Composer. The audit counts each one unread and unsupported, never
clean. -/
def unsupportedNames : List String :=
  ["pnpm-lock.yaml", "yarn.lock", "bun.lock", "bun.lockb", "poetry.lock", "Pipfile.lock",
   "pdm.lock", "npm-shrinkwrap.json", "Gemfile.lock", "composer.lock"]

def unsupported (name : String) : Bool := unsupportedNames.contains name

/-! ## package-lock.json -/

/-- A string field as `json.Unmarshal` reads it into a `string`. -/
def jsonStr (j : Json) (k : String) : Except String String :=
  match j.getObjValD k with
  | .null => .ok ""
  | .str s => .ok s
  | _ => .error s!"{k}: not a string"

def jsonBool (j : Json) (k : String) : Except String Bool :=
  match j.getObjValD k with
  | .null => .ok false
  | .bool b => .ok b
  | _ => .error s!"{k}: not a boolean"

/-- What follows the last `node_modules/` of a path, `none` when it has none: the project. -/
def afterNodeModules (path : String) : Option String :=
  match path.splitOn "node_modules/" with
  | [] | [_] => none
  | parts => parts.getLast?

/-- Parses `package-lock.json` once, returning both all pinned packages and top-level `node_modules`
entries. -/
def npmLockWithTopLevel (text : String) :
    Except String (List Pinned × List (String × String × String)) := do
  let j ← Json.parse text
  let version ← match j with
    | .obj _ => match j.getObjValD "lockfileVersion" with
      | .null => pure 0
      | v => match v.getInt? with
        | .ok n => pure n
        | .error _ => throw "lockfileVersion: not an integer"
    | .null => pure 0
    | _ => throw "not an object"
  if version < 2 then throw s!"package-lock.json version {version}: only versions 2 and 3 are read"
  let packages ← match j.getObjValD "packages" with
    | .null => pure []
    | .obj kv => pure kv.toList
    | _ => throw "packages: not an object"
  let (pins, top) ← packages.foldlM (init := ((#[] : Array Pinned), (#[] : Array (String × String × String))))
    fun (pins, top) (path, p) => do
      match p with
      | .null | .obj _ => pure ()
      | _ => throw s!"packages: an entry is not an object"
      let name ← jsonStr p "name"
      let v ← jsonStr p "version"
      let link ← jsonBool p "link"
      match afterNodeModules path with
      | none => pure (pins, top)
      | some last =>
        if link then pure (pins, top)
        else
          let resolvedName := if name.isEmpty then last else name
          let cleanV := if v.contains '/' || v.contains ':' then "" else v
          let pins := pins.push { eco := .npm, name := resolvedName, version := cleanV }
          let top :=
            if path == "node_modules/" ++ last then
              top.push (last, resolvedName, v)
            else top
          pure (pins, top)
  return (pins.toList, top.toList)

def npmLock (text : String) : Except String (List Pinned) :=
  (npmLockWithTopLevel text).map (·.1)

/-! ## Cargo.lock and uv.lock -/

open Lake.Toml in
/-- A TOML file's top table. Lake's reader builds an empty environment, so it runs in `IO`. -/
def tomlTable (text name : String) : BaseIO (Except String Table) := do
  let ictx := Lean.Parser.mkInputContext text name
  match ← (loadToml ictx).toBaseIO with
  | .ok t => return .ok t
  | .error _ => return .error "not TOML"

open Lake.Toml in
def tomlStr (t : Table) (k : String) : Except String String :=
  match t.find? (Lean.Name.mkSimple k) with
  | none => .ok ""
  | some (.string _ s) => .ok s
  | some _ => .error s!"{k}: not a string"

open Lake.Toml in
/-- The `[[package]]` tables. -/
def packageTables (t : Table) : Except String (List Table) :=
  match t.find? `package with
  | none => .ok []
  | some (.array _ xs) => xs.toList.mapM fun
    | .table _ p => .ok p
    | _ => .error "package: not a table"
  | some _ => .error "package: not a list of tables"

def cargoPackages (top : Lake.Toml.Table) : Except String (List Pinned) := do
  let tables ← packageTables top
  let out ← tables.foldlM (init := (#[] : Array Pinned)) fun out p => do
    let name ← tomlStr p "name"
    let version ← tomlStr p "version"
    let source ← tomlStr p "source"
    if source.startsWith "registry+" || source.startsWith "sparse+" then
      pure (out.push { eco := .cratesIo, name, version })
    else pure out
  return out.toList

open Lake.Toml in
def uvPackages (top : Table) : Except String (List Pinned) := do
  let tables ← packageTables top
  let out ← tables.foldlM (init := (#[] : Array Pinned)) fun out p => do
    let name ← tomlStr p "name"
    let version ← tomlStr p "version"
    let registry ← match p.find? `source with
      | none => pure false
      | some (.table _ s) => pure (s.find? `registry).isSome
      | some _ => throw "source: not a table"
    if registry && !version.isEmpty then pure (out.push { eco := .pypi, name, version })
    else pure out
  return out.toList

/-! ## go.mod and requirements*.txt, line formats -/

/-- Lines as Go's `bufio.Scanner` gives them: split at `\n`, a trailing `\r` dropped. -/
def scanLines (text : String) : List String :=
  let parts := text.splitOn "\n"
  let parts := if text.endsWith "\n" then parts.dropLast else parts
  parts.map fun l => if l.endsWith "\r" then (l.dropEnd 1).toString else l

def trim (s : String) : String := s.trimAscii.toString

def fields (s : String) : List String :=
  (s.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty)

/-- Before the first match of `sep`, `none` when there is none. -/
def before (s sep : String) : Option String :=
  match s.splitOn sep with
  | first :: _ :: _ => some first
  | _ => none

def goVersion (v : String) : String :=
  let v := if v.startsWith "v" then (v.drop 1).toString else v
  if v.endsWith "+incompatible" then (v.dropEnd "+incompatible".length).toString else v

def goMod (text : String) : List Pinned :=
  let step (acc : Array Pinned × Bool) (raw : String) : Array Pinned × Bool :=
    let (out, block) := acc
    let line := trim raw
    let line := match before line "//" with
      | some b => trim b
      | none => line
    let pin (line : String) : Array Pinned :=
      match fields line with
      | [path, v] => out.push { eco := .go, name := path, version := goVersion v }
      | _ => out
    if line == "require (" then (out, true)
    else if block && line == ")" then (out, false)
    else if line.startsWith "require " then (pin (trim (line.drop 8).toString), block)
    else if !block then (out, block)
    else (pin line, block)
  (((scanLines text).foldl step (#[], false)).1).toList

def requirements (text : String) : List Pinned :=
  (scanLines text).filterMap fun raw => do
    let line := ((raw.split (fun c => c == '#' || c == ';')).toList.headD "".toSlice).toString
    let (name, rest) ← match (trim line).splitOn "==" with
      | n :: r :: more => some (n, "==".intercalate (r :: more))
      | _ => none
    let name := trim name
    guard !(name.any (fun c => c == ' ' || c == '/' || c == ':' || c == '@') || name.startsWith "-")
    let name := (name.splitOn "[").headD name
    let v ← (fields rest).head?
    guard !(name.isEmpty || v.any (fun c => c == '*' || c == ',' || c == '='))
    some { eco := .pypi, name, version := v }

/-- A line that names a requirement: not blank, not a comment, not an option such as `-r`. -/
def requirementLine (raw : String) : Bool :=
  let line := trim ((raw.split (· == '#')).toList.headD "".toSlice).toString
  !line.isEmpty && !line.startsWith "-"

/-- A file the requirements reader takes whose requirements pin no exact version (`>=`, `~=`,
a URL): it holds requirements the audit cannot check, so it is unsupported, not clean. -/
def unpinnedOnly (k : Kind) (text : String) (pins : List Pinned) : Bool :=
  k == .requirements && pins.isEmpty && (scanLines text).any requirementLine

/-! ## Bounds on hostile input

A lockfile comes from a cloned repository. `Json.parse` and Lake's TOML reader recurse once per
nesting level, so a deeply nested file would overflow the stack and stop the whole audit; a huge
one would take the unit's memory. A file past either bound, or with a name or version that is
not `wellFormed`, is counted unread, never clean, so its project's findings stay open. -/

/-- The largest lockfile read: real ones are a few MiB. -/
def maxBytes : Nat := 32 * 1024 * 1024

/-- The deepest nesting read: `package-lock.json` nests 3 levels, `Cargo.lock` and `uv.lock` 4. -/
def maxDepth : Nat := 64

/-- The deepest nesting of `[` and `{` outside strings and comments in a JSON or TOML text, over
its bytes (every delimiter is ASCII). Strings are JSON's and TOML's: `"…"` with `\` escapes,
`'…'`, `"""…"""` with escapes and `'''…'''`, a run of three to five quotes closing a multi-line
one; a TOML comment runs from `#` to the line's end. A text neither format reads is rejected by
its parser at the first byte that breaks it, at no more depth than counted up to there. -/
def nesting (text : String) : Nat := Id.run do
  let b := text.toUTF8
  let n := b.size
  let at3 (i : Nat) (c : UInt8) : Bool := i + 2 < n && b[i]! == c && b[i+1]! == c && b[i+2]! == c
  let quote : UInt8 := 0x22
  let apos : UInt8 := 0x27
  let backslash : UInt8 := 0x5c
  -- 0 outside, 1 a basic string, 2 a literal one, 3 and 4 the multi-line ones, 5 a comment
  let mut mode : Nat := 0
  let mut i := 0
  let mut depth := 0
  let mut deepest := 0
  while i < n do
    let c := b[i]!
    if mode == 0 then
      if c == 0x5b || c == 0x7b then
        depth := depth + 1
        deepest := max deepest depth
      else if c == 0x5d || c == 0x7d then depth := depth - 1
      else if c == quote then
        if at3 i quote then mode := 3; i := i + 2 else mode := 1
      else if c == apos then
        if at3 i apos then mode := 4; i := i + 2 else mode := 2
      else if c == 0x23 then mode := 5
      i := i + 1
    else if mode == 1 then
      if c == backslash then i := i + 1
      else if c == quote then mode := 0
      i := i + 1
    else if mode == 2 then
      if c == apos then mode := 0
      i := i + 1
    else if mode == 5 then
      if c == 0x0a then mode := 0
      i := i + 1
    else
      let close := if mode == 3 then quote else apos
      if mode == 3 && c == backslash then i := i + 2
      else if at3 i close then
        while i < n && b[i]! == close do i := i + 1
        mode := 0
      else i := i + 1
  return deepest

#guard nesting "{\"a\": [1, {\"b\": \"[[[\"}]}" == 3
#guard nesting "a = \"\"\" \" \"\"\"\nb = [[1]] # [[[\n" == 2
#guard nesting "a = '''x''''\nb = [1]" == 1

/-- The packages, or an error when one holds a hostile name or version. -/
def checked (pkgs : List Pinned) : Except String (List Pinned) :=
  if pkgs.all fun p => wellFormed p.name p.version then .ok pkgs
  else .error "a name or version holds a control or bidirectional character, or is too long"

/-- A JSON or TOML text within `maxDepth`. -/
def shallow (text : String) : Except String Unit :=
  if nesting text ≤ maxDepth then .ok () else .error s!"nested deeper than {maxDepth}"

/-- A package at the top of `node_modules`: the folder, the package it holds (its `name`, or the
folder) and the version. A linked folder (`link`) holds no registry package. -/
def npmTopEntry (path : String) (p : Json) : Option (String × String × String) :=
  let key := (path.drop "node_modules/".length).toString
  let name := (jsonStr p "name").toOption.getD ""
  let link := (jsonBool p "link").toOption.getD false
  if path.startsWith "node_modules/" && afterNodeModules path == some key && !link then
    some (key, if name.isEmpty then key else name, (jsonStr p "version").toOption.getD "")
  else none

/-- The packages at the top of `node_modules`. The text is checked for depth first, as `parse`
does: `Json.parse` recurses once per level. -/
def npmTopLevel (text : String) : Except String (List (String × String × String)) := do
  shallow text
  match (← Json.parse text).getObjValD "packages" with
  | .obj kv => return kv.toList.filterMap fun (path, p) => npmTopEntry path p
  | _ => return []

/-- Single-pass `package-lock.json` parse for the npm shim, checking size, nesting, and hostility
once and returning both pinned packages and top-level `node_modules` entries. -/
def parseNpmWithTopLevel (text : String) :
    Except String (List Pinned × List (String × String × String)) := do
  if text.utf8ByteSize > maxBytes then throw s!"larger than {maxBytes} bytes"
  shallow text
  let (pins, top) ← npmLockWithTopLevel text
  let pins ← checked pins
  return (pins, top)

#guard match parseNpmWithTopLevel "{\"lockfileVersion\":3,\"packages\":{\"\":{},\"node_modules/a\":{\"version\":\"1.0.0\"},\"node_modules/a/node_modules/b\":{\"version\":\"2.0.0\"},\"node_modules/@s/c\":{},\"node_modules/l\":{\"version\":\"1.0.0\",\"link\":true},\"node_modules/al\":{\"name\":\"b\",\"version\":\"3.0.0\"}}}" with
  | .ok (pins, top) =>
    pins.length == 4 && top == [("@s/c", "@s/c", ""), ("a", "a", "1.0.0"), ("al", "b", "3.0.0")]
  | .error _ => false

/-- One lockfile's packages, in file order; an error is a file the audit counts unread. -/
def parse (k : Kind) (text : String) : BaseIO (Except String (List Pinned)) := do
  if text.utf8ByteSize > maxBytes then return .error s!"larger than {maxBytes} bytes"
  let pkgs ← match k, shallow text with
    | .npm, .ok _ => pure (npmLock text)
    | .cargo, .ok _ => pure ((← tomlTable text "Cargo.lock") >>= cargoPackages)
    | .uv, .ok _ => pure ((← tomlTable text "uv.lock") >>= uvPackages)
    | .npm, .error e | .cargo, .error e | .uv, .error e => pure (.error e)
    | .goMod, _ => pure (.ok (goMod text))
    | .requirements, _ => pure (.ok (requirements text))
  return pkgs >>= checked

end Lockfile

end PkgGuard
