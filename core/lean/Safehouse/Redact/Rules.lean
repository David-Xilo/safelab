module

public import Safehouse.Redact.Def
public meta import Safehouse.Redact.Def
meta import Lean.Elab.Command
meta import Lake.Toml.Load
meta import Lake.Toml.Data.Value

/-!
The rule files, read once at compile time as Rust's `include_str!` does, so a binary needs
no `contract/` directory and no TOML parser. Lake's parser runs inside the compiler; its code
is not linked into anything that imports this module.
-/

open Lean Elab Command Lake.Toml

namespace Safehouse.Redact

private meta def field? (t : Table) (key : Name) : Option Value :=
  t.find? key

private meta def str? (t : Table) (key : Name) : Except String (Option String) :=
  match field? t key with
  | none => pure none
  | some (.string _ s) => pure (some s)
  | some _ => throw s!"{key}: not a string"

private meta def strs (t : Table) (key : Name) : Except String (Array String) :=
  match field? t key with
  | none => pure #[]
  | some (.array _ xs) => xs.mapM fun
    | .string _ s => pure s
    | _ => throw s!"{key}: not a list of strings"
  | some _ => throw s!"{key}: not a list"

private meta def allowlistOf (t : Table) : Except String AllowlistDef := do
  let target ← str? t `regexTarget
  let condition ← str? t `condition
  let paths ← strs t `paths
  let commits ← strs t `commits
  return {
    regexes := ← strs t `regexes
    target := match target with
      | some "match" => .whole
      | some "line" => .line
      | _ => .secret
    stopwords := ← strs t `stopwords
    allMustMatch := condition.any (·.toLower == "and")
    hasPathOrCommit := !paths.isEmpty || !commits.isEmpty
    paths
    hasCommit := !commits.isEmpty
  }

/-- A table's fields. A dotted key in TOML nests, so a list of tables reads the same. -/
private meta def tableOf : Value → Except String Table
  | .table' _ t => pure t
  | _ => throw "not a table"

private meta def tablesOf (t : Table) (key : Name) : Except String (Array Table) :=
  match field? t key with
  | none => pure #[]
  | some (.array _ xs) => xs.mapM tableOf
  | some _ => throw s!"{key}: not a list of tables"

private meta def milliOf : Option Value → Except String Nat
  | none => pure 0
  | some (.integer _ n) => pure (n.toNat * 1000)
  | some (.float _ x) => pure (x * 1000).round.toUInt64.toNat
  | some _ => throw "entropy: not a number"

private meta def ruleOf (t : Table) : Except String RuleDef := do
  let some id ← str? t `id | throw "a rule without an id"
  let secretGroup ← match field? t `secretGroup with
    | none => pure 0
    | some (.integer _ n) => pure n.toNat
    | some _ => throw s!"{id}: secretGroup is not a number"
  let path ← str? t `path
  return {
    id
    regex := ← str? t `regex
    keywords := ← strs t `keywords
    entropyMilli := ← milliOf (field? t `entropy)
    secretGroup
    hasPath := path.isSome
    allowlists := ← (← tablesOf t `allowlists).mapM allowlistOf
    path
  }

private meta def fileOf (t : Table) : Except String RuleFile := do
  let allowlist ← match field? t `allowlist with
    | none => pure none
    | some v => some <$> (allowlistOf (← tableOf v))
  return { allowlist, rules := ← (← tablesOf t `rules).mapM ruleOf }

private meta def loadFile (path : System.FilePath) : CommandElabM RuleFile := do
  let text ← IO.FS.readFile path
  let ictx := Parser.mkInputContext text path.toString
  let table ← match ← (loadToml ictx).toBaseIO with
    | .ok table => pure table
    | .error log =>
      let messages ← log.toList.mapM (·.toString)
      throwError "{path}: {messages}"
  match fileOf table with
  | .ok file => pure file
  | .error e => throwError "{path}: {e}"

private meta instance : Quote Target where
  quote
    | .secret => mkCIdent ``Target.secret
    | .whole => mkCIdent ``Target.whole
    | .line => mkCIdent ``Target.line

private meta instance : Quote AllowlistDef where
  quote a := Syntax.mkCApp ``AllowlistDef.mk
    #[quote a.regexes, quote a.target, quote a.stopwords, quote a.allMustMatch,
      quote a.hasPathOrCommit, quote a.paths, quote a.hasCommit]

private meta instance : Quote RuleDef where
  quote r := Syntax.mkCApp ``RuleDef.mk
    #[quote r.id, quote r.regex, quote r.keywords, quote r.entropyMilli, quote r.secretGroup,
      quote r.hasPath, quote r.allowlists, quote r.path]

private meta instance : Quote RuleFile where
  quote f := Syntax.mkCApp ``RuleFile.mk #[quote f.allowlist, quote f.rules]

/-- Defines `name` as the parsed contents of a rule file, a path from this file's directory. -/
private meta def defineFile (name : Name) (path : String) : CommandElabM Unit := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file ← loadFile (dir / path)
  elabCommand (← `(public def $(mkIdent name) : RuleFile := $(quote file)))

set_option maxRecDepth 100000

run_cmd defineFile `sniffFile "../../../contract/rules/sniff.toml"
run_cmd defineFile `gitleaksFile "../../../contract/rules/gitleaks.toml"

end Safehouse.Redact
