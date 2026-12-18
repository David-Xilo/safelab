module

/-!
The rule files as data, before anything is compiled: the shape of a rule in
`contract/rules/`, in gitleaks' format. Fields a loader does not read (`title`,
`description`, `minVersion`) are not kept.
-/

public section

namespace Safehouse.Redact

/-- What an allowlist's regexes read. -/
inductive Target where
  | secret
  | whole
  | line
  deriving Repr, DecidableEq

structure AllowlistDef where
  regexes : Array String
  target : Target
  stopwords : Array String
  allMustMatch : Bool
  /-- Whether the allowlist also constrains `paths` or `commits` (never present on text). -/
  hasPathOrCommit : Bool := false
  /-- File-path allowlist regexes (`paths = [...]` in gitleaks format). -/
  paths : Array String := #[]
  /-- Whether the allowlist constrains git commits (`commits = [...]`). -/
  hasCommit : Bool := false
  deriving Repr

structure RuleDef where
  id : String
  regex : Option String
  keywords : Array String
  /-- The entropy threshold in thousandths; `0` is no threshold, as in gitleaks. -/
  entropyMilli : Nat
  secretGroup : Nat
  /-- A rule on file paths: command lines and events have no file. -/
  hasPath : Bool
  allowlists : Array AllowlistDef
  /-- Optional file-path regex (`path = "..."` in gitleaks format). -/
  path : Option String := none
  deriving Repr

structure RuleFile where
  allowlist : Option AllowlistDef
  rules : Array RuleDef
  deriving Repr

end Safehouse.Redact
