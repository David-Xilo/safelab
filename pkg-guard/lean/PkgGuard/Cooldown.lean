import PkgGuard.Time

/-!
# Release-age cooldown

Each install shim can inject the underlying package manager's own release-age cutoff
environment variable before handing off via `execve`, so newly published versions are
refused without `pkg-guard` sending package names or making network requests:

- `npm`: `npm_config_before` (RFC 3339 UTC timestamp)
- `pip`, `pip3`: `PIP_UPLOADED_PRIOR_TO` (RFC 3339 UTC timestamp; enforced by pip >= 26.0,
  ignored by older pip)
- `uv` (`uv pip …` and `uv tool …` only): `UV_EXCLUDE_NEWER` (RFC 3339 UTC timestamp;
  `uv add`/`run`/`sync`/`lock` are excluded so `uv.lock` `[options].exclude-newer` never
  churns or breaks `--locked`)
- `cargo`: none on stable (Cargo's `min-publish-age` is nightly-only `-Z min-publish-age`)

Default floor: 72 hours. Configurable via `$XDG_CONFIG_HOME/pkg-guard/cooldown` (or
`~/.config/pkg-guard/cooldown`), skipped for offline/custom-index commands (`--no-index`,
`--find-links`/`-f`, custom index/registry flags or env vars), and disabled with `0`/`off`,
`PKG_GUARD_NO_COOLDOWN=1`, or an explicit user/project cutoff flag, env var, or config file.
-/

namespace PkgGuard.Cooldown

/-- Default release-age floor in hours. -/
def defaultHours : Nat := 72

/-- Upper bound on configured cooldown hours (365 days), avoiding clock underflow. -/
def maxHours : Nat := 8760

/-- Environment variable that disables shim cooldown injection when set to `1`. -/
def overrideEnv : String := "PKG_GUARD_NO_COOLDOWN"

inductive Tool where
  | npm
  | pip
  | pip3
  | uv
  | cargo
  deriving DecidableEq, Repr

def Tool.ofName? : String → Option Tool
  | "npm" => some .npm
  | "pip" => some .pip
  | "pip3" => some .pip3
  | "uv" => some .uv
  | "cargo" => some .cargo
  | _ => none

/-- The native cutoff environment variable injected for each tool; `none` for `cargo` because
stable Cargo has no stable release-age setting (`-Z min-publish-age` is nightly-only). -/
def Tool.envVar : Tool → Option String
  | .npm => some "npm_config_before"
  | .pip | .pip3 => some "PIP_UPLOADED_PRIOR_TO"
  | .uv => some "UV_EXCLUDE_NEWER"
  | .cargo => none

/-- Environment variables that count as an explicit user-supplied cutoff for each tool. -/
def Tool.userEnvVars : Tool → List String
  | .npm => ["npm_config_before", "NPM_CONFIG_BEFORE"]
  | .pip | .pip3 => ["PIP_UPLOADED_PRIOR_TO"]
  | .uv => ["UV_EXCLUDE_NEWER"]
  | .cargo => []

/-- Non-empty URL/path environment variables that select a non-default or local package index. -/
def Tool.nonDefaultIndexEnvVars : Tool → List String
  | .npm => ["npm_config_registry", "NPM_CONFIG_REGISTRY"]
  | .pip | .pip3 => ["PIP_FIND_LINKS", "PIP_INDEX_URL", "PIP_EXTRA_INDEX_URL"]
  | .uv => ["UV_FIND_LINKS", "UV_INDEX_URL", "UV_EXTRA_INDEX_URL", "UV_DEFAULT_INDEX", "UV_INDEX"]
  | .cargo => []

/-- Boolean environment variable that disables index lookups (`--no-index`). -/
def Tool.noIndexEnvVar : Tool → Option String
  | .pip | .pip3 => some "PIP_NO_INDEX"
  | .uv => some "UV_NO_INDEX"
  | .npm | .cargo => none

/-- True only when `PKG_GUARD_NO_COOLDOWN` is set to exact `"1"`. -/
def isDisabledOverride : Option String → Bool
  | some "1" => true
  | _ => false

/-- True when a boolean environment variable is set to a truthy value (non-empty and not
`0`/`false`/`no`/`off`). -/
def isTruthyFlag : Option String → Bool
  | none => false
  | some raw =>
    let v := raw.trimAscii.toString.toLower
    !v.isEmpty && v != "0" && v != "false" && v != "no" && v != "off"

private def parseDigits (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none else s.toNat?

private def parseToken (raw : String) : Except String Nat :=
  let v := raw.toLower
  if v == "off" then .ok 0
  else
    let parsed : Option Nat :=
      if v.endsWith "h" && 1 < v.length then parseDigits (v.dropEnd 1).toString
      else if v.endsWith "d" && 1 < v.length then (parseDigits (v.dropEnd 1).toString).map (· * 24)
      else parseDigits v
    match parsed with
    | none => .error "expected hours (e.g. 72, 72h, 3d, 0, off)"
    | some h =>
      if h ≤ maxHours then .ok h
      else .error s!"exceeds maximum {maxHours}h"

/-- Parses `~/.config/pkg-guard/cooldown`: blank lines and `#` comments are ignored; an empty
file uses `defaultHours`; a single value accepts `N`, `Nh`, `Nd`, `0`, or `off` up to
`maxHours`. -/
def parseConfig (text : String) : Except String Nat :=
  let cleaned := (text.splitOn "\n").filterMap fun line =>
    let body := ((line.splitOn "#").headD line).trimAscii.toString
    if body.isEmpty then none else some body
  match cleaned with
  | [] => .ok defaultHours
  | [token] => parseToken token
  | _ :: _ :: _ => .error "expected a single value"

/-- Cutoff instant `now - hours`, truncated to whole seconds in UTC so `Time.format` emits
`YYYY-MM-DDTHH:MM:SSZ`, accepted by `npm`, `pip` >= 26.0, and `uv`. -/
def cutoff (now : Time) (hours : Nat) : Time :=
  { secs := now.secs - (hours : Int) * 3600, nanos := 0, offset := 0 }

/-- Scans `args` up to `--` for any flag in `flags` (`--flag`, `--flag=...`, or joined short
`-fval`), skipping values of flags listed in `takesValue` so `--tag --before` is not mistaken for
`--before`. -/
def hasFlag (takesValue flags : List String) : List String → Bool
  | [] => false
  | a :: rest =>
    if a == "--" then false
    else if flags.any fun f =>
        a == f ||
        (f.startsWith "--" && a.startsWith (f ++ "=")) ||
        (f.startsWith "-" && !f.startsWith "--" && f.length == 2 && a.startsWith f && 2 < a.length)
      then true
    else if takesValue.contains a then
      match rest with
      | [] => false
      | _ :: r => hasFlag takesValue flags r
    else hasFlag takesValue flags rest

private def stripComment (markers : List Char) (line : String) : String :=
  let rec go : List Char → List Char
    | [] => []
    | c :: rest => if markers.contains c then [] else c :: go rest
  (String.ofList (go line.toList)).trimAscii.toString

private def unquote (s : String) : String :=
  let s := s.trimAscii.toString
  if 2 ≤ s.length && ((s.startsWith "\"" && s.endsWith "\"") || (s.startsWith "'" && s.endsWith "'")) then
    ((s.drop 1).dropEnd 1).toString.trimAscii.toString
  else s

private def splitKeyVal (seps : List Char) (line : String) : Option (String × String) :=
  let (k, rest) := line.toList.span fun c => !seps.contains c
  match rest with
  | [] => none
  | _ :: v =>
    let key := (String.ofList k).trimAscii.toString
    let val := unquote (String.ofList v)
    if key.isEmpty || val.isEmpty then none else some (key, val)

/-- True when an `.npmrc` file sets a non-empty, non-`null` `before` key. -/
def hasNpmrcBefore (text : String) : Bool :=
  (text.splitOn "\n").any fun raw =>
    match splitKeyVal ['='] (stripComment ['#', ';'] raw) with
    | some (k, v) => k.toLower == "before" && v.toLower != "null"
    | none => false

/-- True when a `pip.conf` INI file sets a non-empty `uploaded-prior-to` (or `uploaded_prior_to`)
key in `[global]` or `[cmd]` (where `cmd` is `"install"`, `"download"`, or `"wheel"`). -/
def hasPipConfCutoff (cmd text : String) : Bool :=
  let target := cmd.toLower
  let rec go (sec : String) : List String → Bool
    | [] => false
    | raw :: rest =>
      let line := stripComment ['#', ';'] raw
      if line.isEmpty then go sec rest
      else if line.startsWith "[" && line.endsWith "]" then
        let inner := ((line.drop 1).dropEnd 1).trimAscii.toString.toLower
        go inner rest
      else
        let inScope := sec == "global" || (!target.isEmpty && sec == target)
        let hit :=
          if !inScope then false
          else match splitKeyVal ['=', ':'] line with
            | some (k, _) =>
              let kl := k.toLower
              kl == "uploaded-prior-to" || kl == "uploaded_prior_to"
            | none => false
        hit || go sec rest
  go "" (text.splitOn "\n")

structure Input where
  tool : Tool
  eligible : Bool
  hours : Nat
  now : Time
  overrideDisabled : Bool
  userFlagSet : Bool
  userEnvSet : Bool
  userConfigSet : Bool := false
  nonDefaultIndex : Bool := false
  deriving Repr

inductive Action where
  | none
  | setEnv (name value : String)
  deriving DecidableEq, Repr

def decide (inp : Input) : Action :=
  if !inp.eligible then .none
  else if inp.nonDefaultIndex then .none
  else if inp.hours == 0 then .none
  else if inp.overrideDisabled then .none
  else if inp.userFlagSet || inp.userEnvSet || inp.userConfigSet then .none
  else if inp.now.secs < (inp.hours : Int) * 3600 then .none
  else
    match inp.tool.envVar with
    | none => .none
    | some var => .setEnv var (cutoff inp.now inp.hours).format

/-! ## Theorems -/

theorem cutoff_secs (now : Time) (h : Nat) :
    (cutoff now h).secs = now.secs - (h : Int) * 3600 := rfl

theorem cutoff_utc (now : Time) (h : Nat) :
    (cutoff now h).nanos = 0 ∧ (cutoff now h).offset = 0 := ⟨rfl, rfl⟩

theorem cutoff_le_now (now : Time) (h : Nat) :
    (cutoff now h).secs ≤ now.secs := by
  simp only [cutoff]
  omega

theorem cutoff_lt_now_of_pos (now : Time) (h : Nat) (hp : 0 < h) :
    (cutoff now h).secs < now.secs := by
  simp only [cutoff]
  omega

theorem cutoff_zero_secs (now : Time) :
    (cutoff now 0).secs = now.secs := by
  simp [cutoff]

theorem hasFlag_double_dash (takesValue flags after : List String) :
    hasFlag takesValue flags ("--" :: after) = false := by
  unfold hasFlag
  simp

private theorem parseToken_bounded (raw : String) (h : Nat) (hok : parseToken raw = .ok h) :
    h ≤ maxHours := by
  unfold parseToken at hok
  dsimp only at hok
  split at hok
  · cases hok; exact Nat.zero_le _
  · split at hok
    · cases hok
    · split at hok
      · cases hok; assumption
      · cases hok

theorem parseConfig_bounded (text : String) (h : Nat) (hok : parseConfig text = .ok h) :
    h ≤ maxHours := by
  unfold parseConfig at hok
  dsimp only at hok
  split at hok
  · cases hok; decide
  · exact parseToken_bounded _ _ hok
  · cases hok

theorem decide_none_of_not_eligible (inp : Input) (h : inp.eligible = false) :
    decide inp = .none := by
  simp [decide, h]

theorem decide_none_of_non_default_index (inp : Input) (h : inp.nonDefaultIndex = true) :
    decide inp = .none := by
  simp [decide, h]

theorem decide_none_of_zero_hours (inp : Input) (h : inp.hours = 0) :
    decide inp = .none := by
  simp [decide, h]

theorem decide_none_of_override (inp : Input) (h : inp.overrideDisabled = true) :
    decide inp = .none := by
  simp [decide, h]

theorem decide_none_of_user_flag (inp : Input) (h : inp.userFlagSet = true) :
    decide inp = .none := by
  simp [decide, h]

theorem decide_none_of_user_env (inp : Input) (h : inp.userEnvSet = true) :
    decide inp = .none := by
  simp [decide, h]

theorem decide_none_of_user_config (inp : Input) (h : inp.userConfigSet = true) :
    decide inp = .none := by
  simp [decide, h]

theorem decide_none_of_cargo (inp : Input) (h : inp.tool = .cargo) :
    decide inp = .none := by
  simp [decide, h, Tool.envVar]

theorem decide_setEnv_iff (inp : Input) (var val : String) :
    decide inp = .setEnv var val ↔
      inp.eligible = true ∧ inp.nonDefaultIndex = false ∧ inp.hours ≠ 0 ∧
        inp.overrideDisabled = false ∧ inp.userFlagSet = false ∧
        inp.userEnvSet = false ∧ inp.userConfigSet = false ∧
        ¬(inp.now.secs < (inp.hours : Int) * 3600) ∧
        inp.tool.envVar = some var ∧ val = (cutoff inp.now inp.hours).format := by
  unfold decide
  by_cases he : inp.eligible = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hni : inp.nonDefaultIndex = true
    · simp [hni]
    · have hnif : inp.nonDefaultIndex = false := Bool.eq_false_iff.mpr hni
      simp only [hnif, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases hh : inp.hours = 0
      · simp [hh]
      · simp only [beq_iff_eq, hh, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        by_cases ho : inp.overrideDisabled = true
        · simp [ho]
        · have hof : inp.overrideDisabled = false := Bool.eq_false_iff.mpr ho
          simp only [hof, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hf : inp.userFlagSet = true
          · simp [hf]
          · have hff : inp.userFlagSet = false := Bool.eq_false_iff.mpr hf
            simp only [hff, Bool.false_or, true_and]
            by_cases hu : inp.userEnvSet = true
            · simp [hu]
            · have huf : inp.userEnvSet = false := Bool.eq_false_iff.mpr hu
              simp only [huf, Bool.false_or, true_and]
              by_cases hg : inp.userConfigSet = true
              · simp [hg]
              · have hgf : inp.userConfigSet = false := Bool.eq_false_iff.mpr hg
                simp only [hgf, Bool.false_eq_true, ↓reduceIte, true_and]
                by_cases hc : inp.now.secs < (inp.hours : Int) * 3600
                · simp [hc]
                · simp only [hc, ↓reduceIte, not_false_eq_true, true_and]
                  cases hv : inp.tool.envVar with
                  | none => simp
                  | some v => simp [eq_comm]
  · have hef : inp.eligible = false := Bool.eq_false_iff.mpr he
    simp [hef]

/-! ## Vectors -/

#guard (parseConfig "").toOption == some 72 && (parseConfig "# default cooldown\n  \n").toOption == some 72
#guard (parseConfig "0h").toOption == some 0 && (parseConfig "0d").toOption == some 0 &&
  (parseConfig "OFF # disabled\n").toOption == some 0
#guard (parseConfig "3d").toOption == some 72 && (parseConfig "7d\r\n").toOption == some 168 &&
  (parseConfig "8760h").toOption == some 8760
#guard ["8761", "-1", "72m", "h", "72\n24\n"].all fun s => !(parseConfig s).isOk

#guard ((Time.parse? "2099-01-05T12:34:56.789+02:00").map fun t => (cutoff t 72).format) ==
  some "2099-01-02T10:34:56Z"
#guard ((Time.parse? "2099-01-02T00:00:00Z").map fun t => (cutoff t 72).format) ==
  some "2098-12-30T00:00:00Z"

#guard isTruthyFlag (some "true") && isTruthyFlag (some "YES") &&
  !isTruthyFlag (some "false") && !isTruthyFlag (some "no") && !isTruthyFlag (some "off") &&
  !isTruthyFlag (some "") && !isTruthyFlag none

#guard hasNpmrcBefore "before=\"2099-01-01T00:00:00Z\"\n" &&
  !hasNpmrcBefore "; before = 2099-01-01\nbefore =\nbefore = \"\"\n"

#guard hasPipConfCutoff "install" "[install]\nuploaded_prior_to: P7D\n" &&
  hasPipConfCutoff "download" "[download]\nuploaded-prior-to = \"P3D\"\n"
#guard !hasPipConfCutoff "install" "uploaded-prior-to = P7D\n" &&
  !hasPipConfCutoff "install" "[global]\n# uploaded-prior-to = P7D\nuploaded-prior-to = \"\"\n"

end PkgGuard.Cooldown
