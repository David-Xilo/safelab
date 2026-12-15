import PkgGuard.Cooldown
import PkgGuard.Events
import PkgGuard.Lookup

/-!
# The shims

`npm`, `pip`, `pip3`, `uv` and `cargo` are symlinks to `pkg-guard`, first on `PATH`: the
binary reads which one it is from `argv[0]`, reads the install's package requests from the
command line (the README's grammar), and blocks one that matches the index before the real tool
runs. Otherwise it hands over to the next tool of that name on `PATH` with `execv`.

- **Fail open.** No data directory, no index, or an index that cannot be read: a warning,
  and the real tool runs (`exec_without_index`).
- **The `test` label.** It comes from a marker only an acceptance harness writes:
  `test-records` in the data directory lists synthetic record IDs, and a block whose records are
  all listed is labelled `test`. No environment variable labels anything.
-/

namespace PkgGuard.Shim

open Lean (Json ToJson toJson)
open System (FilePath)
open Std (HashMap HashSet)

def tools : List String := ["npm", "pip", "pip3", "uv", "cargo"]

/-! ## The command line -/

/-- The first argument that is not a flag, and what follows it; a flag that takes a value skips
it. `--` ends the search. -/
def subcommand (takesValue : List String) : List String → Option (String × List String)
  | [] => none
  | a :: rest =>
    if a == "--" then none
    else if a.startsWith "-" then
      if takesValue.contains a then
        match rest with
        | [] => none
        | _ :: r => subcommand takesValue r
      else subcommand takesValue rest
    else some (a, rest)

/-- The arguments that are not flags or their values; everything after `--`. -/
def positionals (takesValue : List String) : List String → List String
  | [] => []
  | a :: rest =>
    if a == "--" then rest
    else if a.startsWith "-" && 1 < a.length then
      if takesValue.contains a then
        match rest with
        | [] => []
        | _ :: r => positionals takesValue r
      else positionals takesValue rest
    else a :: positionals takesValue rest

def hasSub (s sub : String) : Bool := 1 < (s.splitOn sub).length

def archive (s : String) : Bool :=
  [".tgz", ".tar.gz", ".tar", ".whl", ".zip", ".crate", ".tar.bz2", ".tar.xz", ".tbz2", ".txz"].any
    (s.endsWith ·)

def remote (s : String) : Bool :=
  (hasSub s "://" && !s.startsWith "file:") ||
    ["git+", "git:", "github:", "gitlab:", "bitbucket:", "gist:", "http:", "https:"].any (s.startsWith ·)

def remoteOrArchive (s : String) : Bool := remote s || archive s

/-- A path, a URL, a git or file source, or an archive: not a name in the registry. -/
def notRegistryName (s : String) : Bool :=
  s.startsWith "." || s.startsWith "/" || s.startsWith "~" || hasSub s "://" ||
    ["file:", "git+", "git:", "github:", "gitlab:", "bitbucket:", "gist:", "http:", "https:",
      "link:", "workspace:"].any (s.startsWith ·) ||
    archive s

def identChar (c : Char) : Bool := c.isAlphanum || c == '.' || c == '-'

/-- One or more ASCII digits, then the rest. -/
def digits1 (cs : List Char) : Option (List Char) :=
  match cs.span Char.isDigit with
  | ([], _) => none
  | (_, rest) => some rest

/-- An optional `mark` and a run of identifier characters, then the rest. -/
def optIdent (mark : Char) (cs : List Char) : Option (List Char) :=
  match cs with
  | c :: r =>
    if c == mark then
      match r.span identChar with
      | ([], _) => none
      | (_, rest) => some rest
    else some cs
  | [] => some cs

/-- `^=?v?\d+\.\d+\.\d+(-[0-9A-Za-z.-]+)?(\+[0-9A-Za-z.-]+)?$`: a version that names one
release. -/
def exactSemver (v : String) : Bool :=
  let cs := v.toList
  let cs := match cs with | '=' :: r => r | _ => cs
  let cs := match cs with | 'v' :: r => r | _ => cs
  (do
    let r ← digits1 cs
    let '.' :: r := r | none
    let r ← digits1 r
    let '.' :: r := r | none
    let r ← digits1 r
    let r ← optIdent '-' r
    let r ← optIdent '+' r
    if r.isEmpty then some () else none).isSome

#guard exactSemver "1.2.3" && exactSemver "=v1.2.3-rc.1+b5" && exactSemver "v0.0.1"
#guard !exactSemver "^1.2.3" && !exactSemver "1.2" && !exactSemver "1.2.3-" && !exactSemver "latest"

def trimExact (v : String) : String :=
  let v := if v.startsWith "=" then (v.drop 1).toString else v
  if v.startsWith "v" then (v.drop 1).toString else v

def indexOf (cs pat : List Char) : Option Nat :=
  let rec go (cs : List Char) (i : Nat) : Option Nat :=
    if pat.isPrefixOf cs then some i
    else match cs with
      | [] => none
      | _ :: r => go r (i + 1)
  go cs 0

def scpGit (s : String) : Bool :=
  match s.splitOn ":" with
  | pre :: rest@(_ :: _) =>
    match pre.splitOn "@", rest with
    | [user, host], _ :: _ =>
      match host.splitOn "." with
      | first :: _ :: _ =>
        !user.isEmpty && !first.isEmpty && first.length + 1 < host.length && rest != [""]
      | _ => false
    | _, _ => false
  | _ => false

/-- A version text carrying a URL, git/scp reference, archive, or path/scheme separator:
stripped before lookup and never kept in findings. -/
def remoteSpecifier (v : String) : Bool :=
  if v.isEmpty then false
  else remoteOrArchive v || scpGit v || v.contains '/' || v.contains ':' || v.contains '@'

def npmSpec (s : String) : Option Request := do
  if scpGit s then none
  let cs := s.toList
  let cs := match indexOf cs "@npm:".toList with
    | some at_ =>
      if 0 < at_ && !notRegistryName (String.ofList (cs.take at_)) then cs.drop (at_ + 5) else cs
    | none => cs
  let from_ := if cs.head? == some '@' then 1 else 0
  let (name, version) := match indexOf (cs.drop from_) ['@'] with
    | some i => (cs.take (from_ + i), cs.drop (from_ + i + 1))
    | none => (cs, [])
  let name := String.ofList name
  if name.isEmpty || notRegistryName name || (from_ == 0 && name.contains '/') || name.contains '#' then
    none
  let version := String.ofList version
  if remoteSpecifier version then
    return { eco := Ecosystem.npm.keyPrefix, name, version := "", exact := false }
  let exact := exactSemver version
  return { eco := Ecosystem.npm.keyPrefix, name,
           version := if exact then trimExact version else version, exact }

def npmLocal (s : String) : Bool :=
  ["file:", "link:", "workspace:", ".", "/", "~"].any (s.startsWith ·)

def githubShorthand (s : String) : Bool :=
  let base := (s.splitOn "#").headD s
  !base.startsWith "@" && !npmLocal base && !base.contains ':' &&
    match base.splitOn "/" with
    | [u, r] => !u.isEmpty && !r.isEmpty
    | _ => false

def npmUnchecked (args : List String) : Nat :=
  (args.filter fun s => (remoteOrArchive s || githubShorthand s || scpGit s) && (npmSpec s).isNone).length

/-- A `package.json` spec npm resolves in the registry: a version, a range, a tag or an `npm:`
alias. Anything else is a URL, git, archive or path source. -/
def npmRegistryRange (s : String) : Bool :=
  s.startsWith "npm:" || !(s.contains '/' || s.contains ':' || archive s)

#guard ["^1.2.3", "1.0.0", "latest", "", "npm:@s/b@^1"].all npmRegistryRange
#guard !(["https://h.invalid/x.tgz", "github:u/r", "u/r#semver:^1", "git@h.invalid:u/r.git",
  "file:x.tgz", "x-1.0.0.tgz"].any npmRegistryRange)

def space (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

def dropSpace (cs : List Char) : List Char := cs.dropWhile space

def trimSpace (cs : List Char) : List Char := (dropSpace (dropSpace cs).reverse).reverse

def nameChar (c : Char) : Bool := c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- `\(?\s*(===?)\s*([^\s,;*()]+)\s*\)?`, the whole text: the pinned version, if any. -/
def pep440Exact (cs : List Char) : Option String := do
  let cs := match cs with | '(' :: r => r | _ => cs
  let cs := dropSpace cs
  let '=' :: '=' :: cs := cs | none
  let cs := match cs with | '=' :: r => r | _ => cs
  let cs := dropSpace cs
  let (v, cs) := cs.span fun c => !(space c || c == ',' || c == ';' || c == '*' || c == '(' || c == ')')
  if v.isEmpty then none
  let cs := dropSpace cs
  let cs := match cs with | ')' :: r => r | _ => cs
  if cs.isEmpty then some (String.ofList v) else none

def pep508 (s : String) : Option Request := do
  if s.contains '\n' then none
  let req := String.ofList (trimSpace ((s.splitOn ";").headD s).toList)
  let (req, url) := match req.splitOn "@" with
    | head :: _ :: _ => (String.ofList (trimSpace head.toList), true)
    | _ => (req, false)
  if req.isEmpty || notRegistryName req || req.contains '/' then none
  let cs := req.toList
  let c :: _ := cs | none
  if !c.isAlphanum then none
  let (run, after) := cs.span nameChar
  -- The name ends on a letter or digit: what follows it goes back to the rest.
  let name := (run.reverse.dropWhile (!·.isAlphanum)).reverse
  let rest := run.drop name.length ++ after
  let rest := dropSpace rest
  let rest := match rest with
    | '[' :: r =>
      match r.span (· != ']') with
      | (_, ']' :: r) => r
      | _ => rest
    | _ => rest
  let rest := trimSpace rest
  if url then return { eco := Ecosystem.pypi.keyPrefix, name := String.ofList name, version := "", exact := false }
  let pinned := pep440Exact rest
  return { eco := Ecosystem.pypi.keyPrefix, name := String.ofList name,
           version := pinned.getD (String.ofList rest), exact := pinned.isSome }

def pipUnchecked (args : List String) : Nat :=
  (args.filter fun s => remoteOrArchive s && (pep508 s).isNone).length

def shape (r : Request) : String × String × Bool := (r.name, r.version, r.exact)

#guard (pep508 "pkg[x] @ https://t:k@h/pkg.whl").map shape == some ("pkg", "", false)
#guard (npmSpec "@s/pkg.js@npm:pkg@1.0.0").map shape == some ("pkg", "1.0.0", true)
#guard ["pkg@git@h.invalid:u/r.git", "pkg@u/r#v1", "pkg@file:../pkg.tgz"].all fun s =>
  (npmSpec s).map shape == some ("pkg", "", false)
#guard (npmSpec "a.b@github:u/r").map shape == some ("a.b", "", false)
#guard npmUnchecked ["https://h/x.tgz", "git+https://h/r.git", "github:u/r", "u/r", "./x.tgz",
  "git@h.invalid:u/r.git", "pkg@https://h/x.tgz", "./dir", "pkg", "@s/pkg"] == 6
#guard pipUnchecked ["https://h/x.whl", "./dist/x-1.0-py3-none-any.whl", "git+https://h/r",
  "x @ https://h/x.whl", ".", "x"] == 3

def npmInstall : List String :=
  ["install", "i", "in", "ins", "inst", "insta", "instal", "isnt", "isnta", "isntal", "isntall",
    "add", "install-test", "it"]

def npmCi : List String :=
  ["ci", "clean-install", "ic", "install-clean", "isntall-clean", "install-ci-test", "cit"]

def npmExec : List String := ["exec", "x"]

def npmCreate : List String := ["create", "init"]

def npmUpdate : List String := ["update", "up", "upgrade", "udpate"]

def npmKnownSubcommands : List String := npmInstall ++ npmCi ++ npmExec ++ npmCreate ++ npmUpdate

def npmBoolFlags : List String :=
  ["--global", "--yes", "--silent", "--verbose", "--dry-run", "--offline", "--prefer-offline",
    "--prefer-online", "--save", "--save-dev", "--save-prod", "--save-optional", "--save-exact",
    "--save-bundle", "--save-peer", "--ignore-scripts", "--legacy-peer-deps", "--force", "--json",
    "--long", "--parseable", "--version", "--help", "--workspaces", "--include-workspace-root",
    "--fund", "--audit", "--color", "--timing", "--unicode"]

def npmValue : List String :=
  ["--prefix", "--registry", "--cache", "--userconfig", "--globalconfig", "-C", "-w",
    "--workspace", "--tag", "--loglevel", "--save-prefix", "--omit", "--include",
    "--install-strategy", "--before", "--otp", "--scope", "--location", "--script-shell",
    "--fetch-retries", "--fetch-retry-mintimeout", "--fetch-retry-maxtimeout", "--fetch-timeout",
    "--maxsockets", "--proxy", "--https-proxy", "--noproxy", "--cafile", "--key", "--cert",
    "--umask", "--cpu", "--os", "--libc", "--package", "-p", "--call", "-c"]

/-- Finds the npm subcommand even when an unknown valued `--flag <val>` precedes it. -/
def npmSubcommand (args : List String) : Option (String × List String) :=
  go false args
where
  go (afterUnknownFlag : Bool) : List String → Option (String × List String)
    | [] => none
    | a :: rest =>
      if a == "--" then none
      else if a.startsWith "-" then
        if npmValue.contains a then
          match rest with
          | [] => none
          | _ :: r => go false r
        else if a.startsWith "--" && !a.contains '=' && !a.startsWith "--no-" &&
            !npmBoolFlags.contains a then
          go true rest
        else
          go false rest
      else if npmKnownSubcommands.contains a then
        some (a, rest)
      else if afterUnknownFlag then
        go false rest
      else
        some (a, rest)

/-- `npm create <init>` / `npm init <init>` resolves `<init>` to `create-<init>`, `@scope/create`
or `@scope/create-<pkg>`. An `@npm:` alias delegates to `npmSpec` on the real alias target package.
A named git, hosted, archive, or URL specifier returns `none` and is counted as an unchecked source
so npm's git/tarball fetch is warned rather than misread as a registry `create-<name>` lookup. -/
def npmCreateSpec (s : String) : Option Request := do
  if scpGit s then none
  let cs := s.toList
  if let some at_ := indexOf cs "@npm:".toList then
    if 0 < at_ && !notRegistryName (String.ofList (cs.take at_)) then
      return ← npmSpec (String.ofList (cs.drop (at_ + 5)))
  let from_ := if cs.head? == some '@' then 1 else 0
  let (nameCs, versionCs) := match indexOf (cs.drop from_) ['@'] with
    | some i => (cs.take (from_ + i), cs.drop (from_ + i + 1))
    | none => (cs, [])
  let nameStr := String.ofList nameCs
  if nameStr.isEmpty || notRegistryName nameStr || nameStr.contains '#' || nameStr.contains ':' then none
  let pkgName ←
    if from_ == 1 then
      match nameStr.splitOn "/" with
      | [scope] => if scope.length ≤ 1 then none else some (scope ++ "/create")
      | [scope, pkg] =>
        if scope.length ≤ 1 || pkg.isEmpty then none else some (scope ++ "/create-" ++ pkg)
      | _ => none
    else
      if nameStr.contains '/' then none else some ("create-" ++ nameStr)
  let version := String.ofList versionCs
  if remoteSpecifier version then none
  let exact := exactSemver version
  return { eco := Ecosystem.npm.keyPrefix, name := pkgName,
           version := if exact then trimExact version else version, exact }

/-- True when `s` is a remote, git, archive, or shorthand source, or attaches a non-local,
non-`npm:` remote/git/archive version specifier to a name. -/
def hasRemoteTarget (s : String) : Bool :=
  if remoteOrArchive s || githubShorthand s || scpGit s then true
  else
    let cs := s.toList
    let from_ := if cs.head? == some '@' then 1 else 0
    match indexOf (cs.drop from_) ['@'] with
    | some i =>
      let v := String.ofList (cs.drop (from_ + i + 1))
      !v.startsWith "npm:" && !npmLocal v && remoteSpecifier v
    | none => false

def npmCreateUnchecked (args : List String) : Nat :=
  (args.filter fun s => hasRemoteTarget s && (npmCreateSpec s).isNone).length

/-- `npm exec` / `npm x`: explicit `-p`/`--package` specs if present, otherwise the first
positional package (before or after `--`). -/
def npmExecSpecs (args : List String) : List String :=
  let rec scan (pkgs : List String) (firstPos : Option String) : List String → List String × Option String
    | [] => (pkgs, firstPos)
    | "--" :: rest => (pkgs, firstPos.orElse fun _ => rest.head?)
    | a :: rest =>
      if a == "-p" || a == "--package" then
        match rest with
        | [] => (pkgs, firstPos)
        | v :: r => scan (pkgs ++ [v]) firstPos r
      else if a.startsWith "--package=" then
        scan (pkgs ++ [(a.drop 10).toString]) firstPos rest
      else if a.startsWith "-p=" then
        scan (pkgs ++ [(a.drop 3).toString]) firstPos rest
      else if a.startsWith "-" && 1 < a.length then
        if npmValue.contains a then
          match rest with
          | [] => (pkgs, firstPos)
          | _ :: r => scan pkgs firstPos r
        else scan pkgs firstPos rest
      else
        match firstPos with
        | none => (pkgs, some a)
        | some _ => (pkgs, firstPos)
  let (pkgs, firstPos) := scan [] none args
  if !pkgs.isEmpty then pkgs else firstPos.toList

def pipValue : List String :=
  ["-r", "--requirement", "-c", "--constraint", "-e", "--editable", "-t", "--target",
    "--platform", "--python-version", "--implementation", "--abi", "--root", "--prefix", "--src",
    "--upgrade-strategy", "-C", "--config-settings", "--global-option", "-i", "--index-url",
    "--extra-index-url", "-f", "--find-links", "--no-binary", "--only-binary", "--progress-bar",
    "--root-user-action", "--report", "--group", "--python", "--log", "--log-file", "--local-log",
    "--proxy", "--retries", "--timeout", "--exists-action", "--trusted-host", "--cert",
    "--client-cert", "--cache-dir", "--keyring-provider", "--use-feature", "--use-deprecated",
    "--resume-retries", "--uploaded-prior-to"]

def uvValue : List String :=
  ["-r", "--requirements", "--requirement", "-c", "--constraints", "--constraint", "--override",
    "--overrides", "-e", "--editable", "--extra", "-i", "--index-url", "--extra-index-url", "-f",
    "--find-links", "--index", "--default-index", "-p", "--python", "--target", "--prefix",
    "--python-version", "--python-platform", "--resolution", "--prerelease", "--index-strategy",
    "--keyring-provider", "--exclude-newer", "--exclude-newer-package", "--link-mode", "-C", "--config-settings",
    "--no-binary", "--only-binary", "--no-binary-package", "--no-build-package",
    "--reinstall-package", "-P", "--upgrade-package", "--refresh-package", "--group",
    "--optional", "--package", "-m", "--marker", "--rev", "--tag", "--branch", "--script",
    "--bounds", "--with", "-w", "--from", "--with-editable", "--with-requirements",
    "--torch-backend", "--cache-dir", "--config-file", "--directory", "--project", "--color",
    "--allow-insecure-host"]

/-- Extracts `--with`/`-w` (and optionally `--from`) package specs from `uv` arguments. When
`stopAtPositional` is true (e.g. `uv run`), stops at the first command positional or `--`. -/
def uvExtraSpecs (stopAtPositional captureFrom : Bool) (args : List String) : List String :=
  go args
where
  go : List String → List String
    | [] => []
    | "--" :: _ => []
    | a :: rest =>
      if a == "--with" || a == "-w" then
        match rest with
        | [] => []
        | v :: r => v :: go r
      else if a.startsWith "--with=" then
        (a.drop 7).toString :: go rest
      else if a.startsWith "-w=" then
        (a.drop 3).toString :: go rest
      else if captureFrom && a == "--from" then
        match rest with
        | [] => []
        | v :: r => v :: go r
      else if captureFrom && a.startsWith "--from=" then
        (a.drop 7).toString :: go rest
      else if a.startsWith "-" && 1 < a.length then
        if uvValue.contains a then
          match rest with
          | [] => []
          | _ :: r => go r
        else go rest
      else
        if stopAtPositional then [] else go rest

def cargoValue : List String :=
  ["--version", "--vers", "--git", "--branch", "--tag", "--rev", "--path", "--root", "--index",
    "--registry", "-F", "--features", "--target", "--target-dir", "--profile", "--bin",
    "--example", "-j", "--jobs", "--config", "-Z", "--color", "--message-format", "--rename",
    "-p", "--package", "--manifest-path", "--lockfile-path", "-C"]

/-- True when a `--index` URL points at crates.io itself (not a private index). -/
def isCratesIoIndex (url : String) : Bool :=
  let u := (url.trimAscii.toString.dropEndWhile (· == '/')).toString
  let u := if u.endsWith ".git" then (u.dropEnd 4).toString else u
  u == "https://github.com/rust-lang/crates.io-index" ||
    u == "sparse+https://index.crates.io" || u == "https://index.crates.io"

/-- True when `cargo` targets a git, local path, or non-crates.io registry/index. Explicitly
naming `--registry crates-io` or the crates.io index still checks against crates.io. -/
def cargoNonCratesSource : List String → Bool
  | [] => false
  | "--" :: _ => false
  | a :: rest =>
    if a == "--git" || a == "--path" || a.startsWith "--git=" || a.startsWith "--path=" then
      true
    else if a == "--registry" then
      match rest with
      | [] => false
      | v :: r => if v == "crates-io" then cargoNonCratesSource r else true
    else if a.startsWith "--registry=" then
      if (a.drop 11).toString == "crates-io" then cargoNonCratesSource rest else true
    else if a == "--index" then
      match rest with
      | [] => false
      | v :: r => if isCratesIoIndex v then cargoNonCratesSource r else true
    else if a.startsWith "--index=" then
      if isCratesIoIndex (a.drop 8).toString then cargoNonCratesSource rest else true
    else
      cargoNonCratesSource rest

/-- `cargo install` and `cargo add`: a crate from a git, path or other registry source is not
checked; `--version` pins every crate named. `cargo add` pins only with `=`. -/
def cargoRequests (cmd : String) (args : List String) : List Request :=
  if cargoNonCratesSource args then []
  else
    let version := (args.zip (args.drop 1 ++ [""])).foldl (fun v (a, next) =>
      if (a == "--version" || a == "--vers") && !(args.getLast? == some a && next.isEmpty) then
        next
      else if a.startsWith "--version=" then (a.drop 10).toString
      else v) ""
    (positionals cargoValue args).filterMap fun s => do
      let cs := s.toList
      let (name, v) := match indexOf cs ['@'] with
        | some i => (String.ofList (cs.take i), String.ofList (cs.drop (i + 1)))
        | none => (s, version)
      if name.isEmpty || notRegistryName name then none
      if remoteSpecifier v then
        return { eco := Ecosystem.cratesIo.keyPrefix, name, version := "", exact := false }
      let exact := exactSemver v && !v.startsWith "v" && (cmd != "add" || v.startsWith "=")
      return { eco := Ecosystem.cratesIo.keyPrefix, name,
               version := if exact then trimExact v else v, exact }

/-- The values the flags `names` take, up to `--`: `-r v`, `-rv`, `--requirement=v`. With `clap`
(uv's parser), `-r=v` is `v`; pip's reads `=v`. -/
def flagValues (names args : List String) (clap : Bool := false) : List String :=
  match args with
  | [] => []
  | a :: rest =>
    if a == "--" then []
    else if names.contains a then
      match rest with
      | [] => []
      | v :: r => v :: flagValues names r clap
    else
      let joined (n : String) : Bool :=
        if n.startsWith "--" then a.startsWith (n ++ "=") else n.length == 2 && a.startsWith n && 2 < a.length
      match names.find? joined with
      | some n =>
        let v := (a.drop (if n.startsWith "--" then n.length + 1 else 2)).toString
        let v := if clap && !n.startsWith "--" && v.startsWith "=" then (v.drop 1).toString else v
        v :: flagValues names rest clap
      | none => flagValues names rest clap

def beforeCommand (takesValue : List String) : List String → List String
  | [] => []
  | a :: rest =>
    if a == "--" || !(a.startsWith "-" && 1 < a.length) then []
    else if takesValue.contains a then
      match rest with
      | [] => [a]
      | v :: r => a :: v :: beforeCommand takesValue r
    else a :: beforeCommand takesValue rest

#guard flagValues ["-r", "--requirement"] ["-r", "a", "-rb", "--requirement=c", "--requirement", "d",
  "-e", "x", "--", "-r", "e"] == ["a", "b", "c", "d"]

def cargoGit (args : List String) : Bool :=
  (args.takeWhile (· != "--")).any fun a => a == "--git" || a.startsWith "--git="

def uvRequirementFlags : List String := ["-r", "--requirements", "--requirement"]

/-- uv's own arguments: for `uv run` and `uv tool run`, those before the command it runs, whose own
flags (a `--directory` of `make`'s) are not uv's. -/
def uvOwn (args : List String) : List String :=
  let upTo (rest : List String) := args.take (args.length - rest.length) ++ beforeCommand uvValue rest
  match subcommand uvValue args with
  | some ("run", rest) => upTo rest
  | some ("tool", rest) =>
    match subcommand uvValue rest with
    | some ("run", rest) => upTo rest
    | _ => args
  | _ => args

structure Parsed where
  command : String := ""
  requests : List Request := []
  requirementFiles : List String := []
  readsNpmProject : Bool := false
  baseDir : Option String := none
  uncheckedSources : Nat := 0

def parseAll (tool : String) (args : List String) : Parsed :=
  if tool == "npm" then
    match npmSubcommand args with
    | some (cmd, rest) =>
      if npmInstall.contains cmd || npmCi.contains cmd then
        let pos := positionals npmValue rest
        { command := cmd, requests := pos.filterMap npmSpec, uncheckedSources := npmUnchecked pos,
          readsNpmProject := npmCi.contains cmd || pos.isEmpty,
          baseDir := (flagValues ["--prefix", "-C"] args).getLast? }
      else if npmExec.contains cmd then
        let specs := npmExecSpecs rest
        { command := cmd, requests := specs.filterMap npmSpec, uncheckedSources := npmUnchecked specs }
      else if npmCreate.contains cmd then
        let specs := (positionals npmValue rest).take 1
        { command := cmd, requests := specs.filterMap npmCreateSpec,
          uncheckedSources := npmCreateUnchecked specs }
      else {}
    | none => {}
  else if tool == "pip" || tool == "pip3" then
    match subcommand pipValue args with
    | some ("install", rest) =>
      let pos := positionals pipValue rest
      { command := "install", requests := pos.filterMap pep508,
        requirementFiles := flagValues ["-r", "--requirement"] rest,
        uncheckedSources := pipUnchecked (pos ++ flagValues ["-e", "--editable"] rest) }
    | _ => {}
  else if tool == "uv" then
    let p : Parsed := match subcommand uvValue args with
      | some ("add", rest) =>
        let specs := positionals uvValue rest ++ uvExtraSpecs false false rest
        { command := "add", requests := specs.filterMap pep508,
          requirementFiles := flagValues uvRequirementFlags rest true, uncheckedSources := pipUnchecked specs }
      | some ("run", rest) =>
        let specs := uvExtraSpecs true false rest
        { command := "run", requests := specs.filterMap pep508,
          requirementFiles := flagValues ["--with-requirements"] (beforeCommand uvValue rest),
          uncheckedSources := pipUnchecked specs }
      | some ("pip", rest) =>
        match subcommand uvValue rest with
        | some ("install", rest) =>
          let pos := positionals uvValue rest
          { command := "pip install", requests := pos.filterMap pep508,
            requirementFiles := flagValues uvRequirementFlags rest true,
            uncheckedSources := pipUnchecked (pos ++ flagValues ["-e", "--editable"] rest true) }
        | some ("sync", rest) => { command := "pip sync", requirementFiles := positionals uvValue rest }
        | _ => {}
      | some ("tool", rest) =>
        match subcommand uvValue rest with
        | some ("install", rest) =>
          let specs := positionals uvValue rest ++ uvExtraSpecs false true rest
          { command := "tool install", requests := specs.filterMap pep508,
            requirementFiles := flagValues ["--with-requirements"] rest, uncheckedSources := pipUnchecked specs }
        | some ("run", rest) =>
          let specs := uvExtraSpecs true true rest ++ (positionals uvValue rest).take 1
          { command := "tool run", requests := specs.filterMap pep508,
            requirementFiles := flagValues ["--with-requirements"] (beforeCommand uvValue rest),
            uncheckedSources := pipUnchecked specs }
        | _ => {}
      | _ => {}
    { p with baseDir := (flagValues ["--directory"] (uvOwn args) true).getLast? }
  else if tool == "cargo" then
    let args := match args with
      | a :: rest => if a.startsWith "+" then rest else args
      | [] => []
    match subcommand cargoValue args with
    | some (cmd, rest) =>
      if cmd == "install" || cmd == "add" then
        { command := cmd, requests := cargoRequests cmd rest,
          uncheckedSources := if cargoGit rest then max 1 (positionals cargoValue rest).length else 0 }
      else {}
    | none => {}
  else {}

/-- A request the shim checks: a registry name with no control or bidirectional character.
The index holds no such name, so none of these could match. -/
def checkable (r : Request) : Bool := !notRegistryName r.name && cleanText r.name

/-- A version text the readers would not keep (a control or bidirectional character, longer
than `maxVersionLength`, or a git/remote/archive specifier) reads as no pin: the name is still
looked up, so padding or attaching a remote specifier never turns a match into no check, and
the raw specifier is never stored in findings. -/
def pinned (r : Request) : Request :=
  if wellFormed r.name r.version && !remoteSpecifier r.version then r
  else { r with version := "", exact := false }

def clean (rs : List Request) : List Request := (rs.filter checkable).map pinned

def parse (tool : String) (args : List String) : String × List Request :=
  let r := parseAll tool args
  (r.command, clean r.requests)

theorem clean_registry (rs : List Request) : ∀ r ∈ clean rs, notRegistryName r.name = false := by
  intro r hr
  simp only [clean] at hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  have := (List.mem_filter.1 hr').2
  simp only [checkable, Bool.and_eq_true, Bool.not_eq_true'] at this
  have hn : (pinned r').name = r'.name := by unfold pinned; split <;> rfl
  rw [hn]; exact this.1

theorem parse_registry (tool : String) (args : List String) :
    ∀ r ∈ (parse tool args).2, notRegistryName r.name = false :=
  clean_registry _

theorem clean_no_remote_version (rs : List Request) :
    ∀ r ∈ clean rs, remoteSpecifier r.version = false := by
  intro r hr
  simp only [clean] at hr
  obtain ⟨r', _, rfl⟩ := List.mem_map.1 hr
  unfold pinned
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  · rfl

theorem parse_no_remote_version (tool : String) (args : List String) :
    ∀ r ∈ (parse tool args).2, remoteSpecifier r.version = false :=
  clean_no_remote_version _

-- A padded or hostile version keeps the request, as no pin.
#guard (parse "pip" ["install", "flask>=0" ++ String.ofList (List.replicate 300 '0')]).2.map
  (fun r => (r.name, r.version, r.exact)) == [("flask", "", false)]
#guard (parse "npm" ["install", "left-pad@1.0\u202e"]).2.map (fun r => (r.name, r.version)) ==
  [("left-pad", "")]

#guard (parseAll "pip" ["install", "-e", "git+https://h/r", "https://h/x.whl"]).uncheckedSources == 2
#guard (parseAll "uv" ["pip", "sync", "a.txt", "b.txt"]).requirementFiles == ["a.txt", "b.txt"]
#guard (parseAll "uv" ["run", "--with-requirements", "a.txt", "app", "--with-requirements", "b"]).requirementFiles
  == ["a.txt"]
#guard (parseAll "uv" ["--directory", "d", "tool", "run", "--with-requirements", "r.txt", "t", "--directory", "b"]).baseDir
  == some "d"
#guard (parseAll "pip" ["install", "-r=a.txt"]).requirementFiles == ["=a.txt"]
#guard ["install", "ci", "i", "clean-install"].all fun c => (parseAll "npm" [c]).readsNpmProject
#guard !(parseAll "npm" ["install", "x"]).readsNpmProject && (parseAll "npm" ["ci", "--prefix", "p"]).baseDir == some "p"
#guard (parseAll "cargo" ["install", "--git", "https://h/r"]).uncheckedSources == 1
#guard ["https://h.invalid/x.tgz", "git+https://h.invalid/r.git", "github:u/r", "u/r",
  "u/r#semver:^1", "./x.tgz", "git@h.invalid:u/r.git", "https://t:k@h.invalid/x.tgz",
  "https://u@npm:p@h.invalid/x.tgz", "evil@github:u/r", "evil@u/r", "evil@u/r#semver:^1",
  "evil@https://t:k@h.invalid/x.tgz", "evil@git@h.invalid:u/r.git", "@scope/evil@github:u/r"].all fun s =>
  (parseAll "npm" ["create", s]).uncheckedSources == 1 && (parse "npm" ["create", s]).2.isEmpty
#guard (parseAll "npm" ["install", "u/r#semver:^1"]).uncheckedSources == 1
#guard (parseAll "npm" ["create", "x@npm:evil@1.0.0"]).uncheckedSources == 0
#guard (parseAll "npm" ["create", "evil@1.0.0", "https://h.invalid/arg"]).uncheckedSources == 0

/-- The Go parser's table (`internal/shim/parse_test.go`), kept when Go left: the subcommand and
each request as `eco/name@version`, `!` on an exact version. -/
def render (tool : String) (args : List String) : String × String :=
  let (cmd, reqs) := parse tool args
  (cmd, " ".intercalate (reqs.map fun r => s!"{r.eco}/{r.name}@{r.version}" ++ if r.exact then "!" else ""))

def parseVectors : List (String × List String × String × String) := [
  ("npm", ["i", "-D", "evil@1.2.3", "other@^2"], "i", "npm/evil@1.2.3! npm/other@^2"),
  ("npm", ["--prefix", "/tmp/x", "install", "evil"], "install", "npm/evil@"),
  ("npm", ["add", "@scope/evil@v1.0.0", "@scope/plain"], "add", "npm/@scope/evil@1.0.0! npm/@scope/plain@"),
  ("npm", ["install", "myalias@npm:evil@1.0.0"], "install", "npm/evil@1.0.0!"),
  ("npm", ["install", "evil@latest", "--registry", "https://example.invalid"], "install", "npm/evil@latest"),
  ("npm", ["install", "./local", "../x.tgz", "user/repo", "git+https://h/r.git", "github:u/r", "file:x"], "install", ""),
  ("npm", ["install"], "install", ""),
  ("npm", ["run", "build"], "", ""),
  ("npm", ["--version"], "", ""),
  ("pip3", ["install", "Evil_Pkg[extra]==1.0", "other>=2; python_version>\"3.8\""], "install", "pypi/Evil_Pkg@1.0! pypi/other@>=2"),
  ("pip", ["install", "evil===1.0", "evil==1.*"], "install", "pypi/evil@1.0! pypi/evil@==1.*"),
  ("pip", ["--proxy", "http://p:1", "install", "-r", "req.txt", "-e", ".", "-i", "https://x/simple", "evil"], "install", "pypi/evil@"),
  ("pip", ["install", "evil @ https://x/evil.whl", "./dist/evil-1.0-py3-none-any.whl"], "install", "pypi/evil@"),
  ("npm", ["install", "evil@https://x/evil.tgz", "evil2@git+https://h/r.git", "evil3@github:u/r"], "install",
    "npm/evil@ npm/evil2@ npm/evil3@"),
  ("pip", ["download", "evil"], "", ""),
  ("uv", ["pip", "install", "evil==2.0"], "pip install", "pypi/evil@2.0!"),
  ("uv", ["add", "--group", "dev", "evil", "other~=1.2"], "add", "pypi/evil@ pypi/other@~=1.2"),
  ("uv", ["tool", "install", "evil"], "tool install", "pypi/evil@"),
  ("uv", ["--directory", "/x", "add", "evil"], "add", "pypi/evil@"),
  ("uv", ["run", "evil"], "", ""),
  ("cargo", ["install", "evil@1.2.3"], "install", "crates.io/evil@1.2.3!"),
  ("cargo", ["install", "evil", "--version", "1.2.3"], "install", "crates.io/evil@1.2.3!"),
  ("cargo", ["install", "evil", "--version", "~1.2"], "install", "crates.io/evil@~1.2"),
  ("cargo", ["+nightly", "install", "--locked", "evil"], "install", "crates.io/evil@"),
  ("cargo", ["add", "evil@1.2.3", "other@=0.1.0", "-F", "derive"], "add", "crates.io/evil@1.2.3 crates.io/other@0.1.0!"),
  ("cargo", ["install", "--git", "https://h/r", "evil"], "install", ""),
  ("cargo", ["install", "--path", "."], "install", ""),
  ("cargo", ["build", "--release"], "", ""),
  -- A name with a control or bidirectional character is not a request.
  ("npm", ["install", "evil\u202e@1.0.0", "evil\tx"], "install", ""),
  -- Additional shim subcommands and flags.
  ("uv", ["tool", "install", "benign", "--with", "evil"], "tool install", "pypi/benign@ pypi/evil@"),
  ("uv", ["tool", "install", "--with=evil==1.0", "benign"], "tool install", "pypi/benign@ pypi/evil@1.0!"),
  ("uv", ["tool", "install", "--from", "evil", "cli"], "tool install", "pypi/cli@ pypi/evil@"),
  ("uv", ["run", "--with", "evil", "python", "-c", "1"], "run", "pypi/evil@"),
  ("uv", ["run", "--with=evil==1.0", "script.py"], "run", "pypi/evil@1.0!"),
  ("uv", ["run", "-w", "evil", "pytest"], "run", "pypi/evil@"),
  ("uv", ["run", "python", "--with", "evil"], "", ""),
  ("pip", ["install", "evil==1.0; os_name != '/'"], "install", "pypi/evil@1.0!"),
  ("cargo", ["install", "--registry", "crates-io", "evil"], "install", "crates.io/evil@"),
  ("cargo", ["install", "--registry=crates-io", "evil@1.0.0"], "install", "crates.io/evil@1.0.0!"),
  ("cargo", ["install", "--registry", "private", "evil"], "install", ""),
  ("cargo", ["install", "--index", "sparse+https://index.crates.io/", "evil"], "install", "crates.io/evil@"),
  ("npm", ["--fetch-retries", "1", "install", "evil"], "install", "npm/evil@"),
  ("npm", ["--unknown-opt", "val", "install", "evil"], "install", "npm/evil@"),
  ("npm", ["exec", "evil@1.0.0"], "exec", "npm/evil@1.0.0!"),
  ("npm", ["exec", "--package=evil", "--", "cmd"], "exec", "npm/evil@"),
  ("npm", ["exec", "-p", "evil1", "-p", "evil2@2.0.0", "cmd"], "exec", "npm/evil1@ npm/evil2@2.0.0!"),
  ("npm", ["x", "--", "evil", "arg"], "x", "npm/evil@"),
  ("npm", ["create", "evil@1.0.0"], "create", "npm/create-evil@1.0.0!"),
  ("npm", ["create", "@scope/evil@2.0.0"], "create", "npm/@scope/create-evil@2.0.0!"),
  ("npm", ["create", "@scope@1.0.0"], "create", "npm/@scope/create@1.0.0!"),
  ("npm", ["create", "x@npm:evil@1.0.0"], "create", "npm/evil@1.0.0!"),
  ("npm", ["create", "@scope@npm:evil"], "create", "npm/evil@"),
  ("npm", ["create", "@scope/x@npm:@scope/evil@2.0.0"], "create", "npm/@scope/evil@2.0.0!"),
  ("npm", ["create", "x@npm:evil@https://t:k@h.invalid/x.tgz"], "create", "npm/evil@"),
  ("npm", ["create", "evil@https://t:k@h.invalid/x.tgz"], "create", ""),
  ("npm", ["create", "@scope/evil@github:u/r"], "create", ""),
  ("npm", ["create", "evil@git@h.invalid:u/r.git"], "create", ""),
  ("npm", ["create", "git@h.invalid:u/r.git"], "create", ""),
  ("npm", ["create", "u/r#semver:^1"], "create", ""),
  ("cargo", ["install", "evil@https://t:k@h.invalid/x"], "install", "crates.io/evil@"),
  ("npm", ["init", "-y"], "init", "")]

#guard parseVectors.all fun (tool, args, cmd, want) =>
  let (c, got) := render tool args
  if want.isEmpty then got.isEmpty else c == cmd && got == want

/-! ## The decision -/

inductive Decision where
  | exec
  | block (hits : List (Request × Hit))

def Decision.isBlock : Decision → Bool
  | .exec => false
  | .block _ => true

/-- `look` gives the index lines of a request's key; `none` when there is no index to read. -/
def decision (look : Option (Request → List Entry)) (reqs : List Request) : Decision :=
  match look with
  | none => .exec
  | some look =>
    match reqs.filterMap fun r => (hit r (look r)).map ((r, ·)) with
    | [] => .exec
    | hs => .block hs

/-- **Fail open:** with no index the real tool runs. -/
theorem exec_without_index (reqs : List Request) : decision none reqs = .exec := rfl

/-- **The shim blocks exactly on a match:** when one of the requests has a hit in the index. -/
theorem decision_block_iff (look : Request → List Entry) (reqs : List Request) :
    (decision (some look) reqs).isBlock = true ↔ ∃ r ∈ reqs, (hit r (look r)).isSome = true := by
  simp only [decision]
  split
  · next h =>
    simp only [Decision.isBlock, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro r hr hs
    rw [List.filterMap_eq_nil_iff] at h
    have := h r hr
    simp only [Option.map_eq_none_iff] at this
    simp [this] at hs
  · next hs h =>
    simp only [Decision.isBlock, true_iff]
    match hm : (reqs.filterMap fun r => (hit r (look r)).map ((r, ·))) with
    | [] => exact absurd hm h
    | (r, x) :: _ =>
      have hmem : (r, x) ∈ reqs.filterMap fun r => (hit r (look r)).map ((r, ·)) := by
        rw [hm]; exact List.mem_cons_self
      rw [List.mem_filterMap] at hmem
      obtain ⟨r', hr', hmap⟩ := hmem
      refine ⟨r', hr', ?_⟩
      cases hh : hit r' (look r') with
      | none => simp [hh] at hmap
      | some _ => rfl

/-- **Block exactly on a registry package that matches**: over any requests once cleaned, from
the command line or the files an install reads. -/
theorem blocks_iff_clean (look : Request → List Entry) (rs : List Request) :
    (decision (some look) (clean rs)).isBlock = true ↔
      ∃ r ∈ clean rs, notRegistryName r.name = false ∧ (hit r (look r)).isSome = true := by
  rw [decision_block_iff]
  constructor
  · rintro ⟨r, hr, hs⟩
    exact ⟨r, hr, clean_registry rs r hr, hs⟩
  · rintro ⟨r, hr, -, hs⟩
    exact ⟨r, hr, hs⟩

theorem blocks_iff (look : Request → List Entry) (tool : String) (args : List String) :
    (decision (some look) (parse tool args).2).isBlock = true ↔
      ∃ r ∈ (parse tool args).2, notRegistryName r.name = false ∧ (hit r (look r)).isSome = true :=
  blocks_iff_clean look _

/-! ## The finding -/

/-- The Go `ocsf.Pkg`: what the event's `unmapped.pkg` holds. -/
structure Pkg where
  tool : String
  command : String
  eco : Ecosystem
  name : String
  requested : String
  kind : MatchKind
  malIds : List String

def Pkg.toJson (p : Pkg) : Json :=
  Json.mkObj
    [ ("tool", Json.str p.tool), ("command", Json.str p.command),
      ("ecosystem", Json.str p.eco.keyPrefix), ("name", Json.str p.name),
      ("requested", Json.str p.requested), ("match", Json.str p.kind.toWire),
      ("mal_ids", Json.arr (p.malIds.map Json.str).toArray), ("action", Json.str "blocked") ]

/-- The Go `ocsf.FindingUID` of a blocked install. -/
def Pkg.uid (p : Pkg) : String := uidOf ([p.eco.key p.name, p.requested] ++ p.malIds)

/-- The next step: fixed words, by the match kind, with no package, path or uid. -/
def nextStep : MatchKind → String
  | .unpinned => "Pin a version outside the affected ones, or run the real tool on purpose"
  | .all | .version | .miss => "Do not install it; check where the package name came from"

/-- Each rule's remediation words name no package, path or id: no `/`, `@` or digit. -/
def fixedWords (s : String) : Bool := !s.any fun c => c == '/' || c == '@' || c.isDigit

#guard [MatchKind.miss, .all, .version, .unpinned].all (fixedWords ∘ nextStep)
#guard fixedWords Audit.nextStep

/-- The shim's own process, for the event's `actor.process`. -/
structure Self where
  pid : Nat
  /-- The core's `process_uid`; `none` when `/proc` does not give it. -/
  processUid : Option String
  hostname : String

def blockedFinding (self : Self) (metadataUid : String) (p : Pkg) (now : Time) (test : Bool) :
    Safehouse.Ocsf.Finding :=
  let unpinned := p.kind == .unpinned
  let eco := p.eco.keyPrefix
  { header := {
      metadata := Audit.metadata metadataUid now (if test then some #[Safehouse.Ocsf.Label.test] else none)
      activityId := some Events.activityCreate, categoryUid := some 2,
      typeUid := some (Safehouse.Ocsf.typeUid Safehouse.Ocsf.detectionFinding Events.activityCreate),
      severity := some (if unpinned then .medium else .high),
      time := some (Audit.millis now), timeDt := some now.format,
      message := some (match p.kind with
        | .unpinned => s!"Blocked {p.tool} {p.command} of {eco} package {p.name} without a pinned version: some versions are known-malicious"
        | .all | .version | .miss => s!"Blocked {p.tool} {p.command} of known-malicious {eco} package {p.name}"),
      device := some { typeId := 2, hostname := some self.hostname },
      actor := some { process := some { pid := some self.pid, uid := self.processUid, name := some p.tool } } }
    info := {
      analytic := { typeId := 1, uid := Audit.ruleMalicious, name := some "Known-malicious package" },
      uid := some p.uid, title := some s!"Known-malicious {eco} package blocked: {p.name}",
      types := some #["malicious-package"] }
    status := some .new
    isAlert := some true
    remediation := some { desc := some (nextStep p.kind) }
    extra :=
      [("malware", Json.arr (p.malIds.map fun id => Json.mkObj
          [ ("uid", Json.str id), ("name", Json.str (eco ++ "/" ++ p.name)),
            ("classification_ids", Json.arr #[toJson (0 : Nat)]),
            ("provider", Json.str "OSV (ossf/malicious-packages)") ]).toArray),
       ("unmapped", Json.mkObj [("pkg", p.toJson)])] }

def blocked (self : Self) (metadataUid : String) (p : Pkg) (now : Time) (test : Bool) : Json :=
  toJson (blockedFinding self metadataUid p now test)

/-! ## Running -/

/-- Text from the command line or the index, as the terminal shows it: a control or
bidirectional character becomes `\u{…}`. -/
def escape (s : String) : String :=
  String.join (s.toList.map fun c =>
    if hostileChar c then s!"\\u\{{String.ofList (Nat.toDigits 16 c.val.toNat)}}" else c.toString)

#guard escape "a\u202eb\tc" == "a\\u{202e}b\\u{9}c"

/-- What a record covers, for the message of a block on a version not pinned. -/
def affected (s : Spec) : String :=
  let vs := if s.versions.isEmpty then [] else
    let more := if 10 < s.versions.length then s!" and {s.versions.length - 10} more" else ""
    ["versions " ++ ", ".intercalate (s.versions.take 10) ++ more]
  let rs := (s.ranges.getD []).map fun r => ", ".intercalate (r.events.map fun (k, v) => k ++ " " ++ v)
  match vs ++ rs with
  | [] => "every version"
  | parts => "; ".intercalate parts

def report (real : String) (p : Pkg) (entries : List Entry) : List String :=
  let name := if p.requested.isEmpty then p.name else p.name ++ " " ++ p.requested
  let body := match p.kind with
    | .unpinned =>
      [s!"pkg-guard: blocked {p.tool} {p.command}: {name} has known-malicious versions and the version to install is not pinned."]
      ++ entries.map (fun e => s!"  {e.id}: {affected e.spec}")
      ++ [s!"pkg-guard: pin a version outside these, or run the real tool on purpose: {real}"]
    | .all | .version | .miss =>
      [s!"pkg-guard: blocked {p.tool} {p.command}: {name} is a known-malicious {p.eco.keyPrefix} package ({", ".intercalate p.malIds})."]
  (body ++ [s!"pkg-guard: finding {p.uid}"]).map escape

/-- The synthetic record IDs an acceptance harness listed. -/
def testRecordsPath (dir : FilePath) : FilePath := dir / "test-records"

def readTestRecords (dir : FilePath) : IO (HashSet String) := do
  let p := testRecordsPath dir
  unless ← p.pathExists do return {}
  return (Lockfile.fields (← IO.FS.readFile p)).foldl (·.insert ·) {}

/-- `test` when every record of the block is a listed synthetic one, or when the finding already
carries the label (later attempts keep it). -/
def isTest (listed : HashSet String) (malIds : List String) (previous : Option String) : Bool :=
  (!malIds.isEmpty && malIds.all listed.contains) || previous == some Safehouse.Ocsf.Label.test

/-- The `test` label comes strictly from the harness's `test-records` file
(all MAL IDs of a non-empty block listed) or from a finding that already carried the `test`
label; no environment variable is an input or can set it. -/
theorem test_label_only_from_harness (listed : HashSet String) (malIds : List String)
    (previous : Option String) :
    isTest listed malIds previous = true ↔
      (malIds ≠ [] ∧ ∀ id ∈ malIds, listed.contains id = true) ∨
        previous = some Safehouse.Ocsf.Label.test := by
  unfold isTest
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq]

/-- With no harness `test-records` file (empty set) and no prior `test` label, `isTest` is
always `false`. -/
theorem no_test_label_without_harness_records (malIds : List String) (previous : Option String)
    (hprev : previous ≠ some Safehouse.Ocsf.Label.test) :
    isTest {} malIds previous = false := by
  cases h : isTest {} malIds previous with
  | false => rfl
  | true =>
    rcases (test_label_only_from_harness {} malIds previous).1 h with ⟨hne, hall⟩ | hp
    · cases malIds with
      | nil => exact absurd rfl hne
      | cons id _ =>
        have hc := hall id List.mem_cons_self
        simp at hc
    · exact absurd hp hprev

/-- Wired into `blockedFinding`: the emitted OCSF finding carries the `test` label iff the
harness `test-records` condition (or prior `test` label) holds, and carries `none` otherwise. -/
theorem blockedFinding_test_label_iff (self : Self) (metadataUid : String) (p : Pkg) (now : Time)
    (listed : HashSet String) (previous : Option String) :
    (blockedFinding self metadataUid p now (isTest listed p.malIds previous)).header.metadata.labels =
        some #[Safehouse.Ocsf.Label.test] ↔
      (p.malIds ≠ [] ∧ ∀ id ∈ p.malIds, listed.contains id = true) ∨
        previous = some Safehouse.Ocsf.Label.test := by
  rw [← test_label_only_from_harness]
  simp only [blockedFinding, Audit.metadata]
  cases isTest listed p.malIds previous <;> simp

/-- The core's `process_uid` of this process: the boot ID, the pid and its start time in clock
ticks from `/proc/self/stat`. -/
def processUid (pid : Nat) : IO (Option String) := do
  try
    let boot := Lockfile.trim (← IO.FS.readFile "/proc/sys/kernel/random/boot_id")
    let stat ← IO.FS.readFile "/proc/self/stat"
    -- Field 22, `starttime`; the fields after the command name's `)` start at field 3.
    let after := (stat.splitOn ")").getLast!
    let some ticks := (Lockfile.fields after)[19]? |>.bind String.toNat? | return none
    return some (Safehouse.Id.processUid boot pid.toUInt32 ticks.toUInt64)
  catch _ => return none

def staleSecs : Int := 7 * 86400

def warn (msg : String) : IO Unit := IO.eprintln (escape msg)

structure Files where
  requests : Array Request := #[]
  uncheckedSources : Nat := 0
  unreadNames : Array String := #[]

def maxNesting : Nat := 10

def readRegular (path : FilePath) : IO String := do
  let chunk : Nat := 4 * 1024 * 1024
  let file ← Net.openRegular path.toString
  let mut out := ByteArray.empty
  repeat
    let b ← Net.readAt file out.size.toUInt64 chunk.toUSize
    if Lockfile.maxBytes < out.size + b.size then throw (IO.userError "too large")
    out := out.append b
    if b.size < chunk then break
  match String.fromUTF8? out with
  | some s => return if s.startsWith "\uFEFF" then (s.drop 1).toString else s
  | none => throw (IO.userError "not UTF-8")

/-- Python's `str.isspace`, the `\s` of pip's comment rule and its `strip`; Rust's
`char::is_whitespace`, which uv trims with, is the same set but for `\x1c`–`\x1f`. -/
def pySpace (c : Char) : Bool :=
  c == ' ' || ('\t' ≤ c && c ≤ '\r') || ('\x1c' ≤ c && c ≤ '\x1f') || c == '\x85' || c == '\xa0' ||
    c == '\u1680' || ('\u2000' ≤ c && c ≤ '\u200a') || c == '\u2028' || c == '\u2029' ||
    c == '\u202f' || c == '\u205f' || c == '\u3000'

def pyTrim (s : String) : String := String.ofList ((s.toList.dropWhile pySpace).reverse.dropWhile pySpace).reverse

def uncomment : Char → List Char → List Char
  | _, [] => []
  | prev, c :: r => if c == '#' && pySpace prev then [] else c :: uncomment c r

/-- The breaks of Python's `str.splitlines`, which pip splits a requirements file on; uv's (`\n`,
`\r`, `\r\n`) are among them. -/
def lineBreak (c : Char) : Bool :=
  c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' || c == '\x1c' || c == '\x1d' || c == '\x1e' ||
    c == '\x85' || c == '\u2028' || c == '\u2029'

def physicalLines (text : String) : List String :=
  let rec go : List Char → List Char → Array String → Array String
    | [], cur, out => out.push (String.ofList cur.reverse)
    | '\r' :: '\n' :: r, cur, out => go r [] (out.push (String.ofList cur.reverse))
    | c :: r, cur, out => if lineBreak c then go r [] (out.push (String.ofList cur.reverse)) else go r (c :: cur) out
  (go text.toList [] #[]).toList

/-- Python's `strip("\\")`. -/
def stripBackslashes (l : String) : String :=
  let cs := (l.toList.dropWhile (· == '\\')).reverse.dropWhile (· == '\\')
  String.ofList cs.reverse

/-- pip's `join_lines` then `ignore_comments`: a line ending in `\` joins the next unless it is
a comment line, then a comment runs to the end of the joined line. -/
def pipLines (lines : List String) : List String :=
  let comment (l : String) : Bool := (pyTrim l).startsWith "#"
  let (out, cur) := lines.foldl (init := ((#[] : Array String), (none : Option String))) fun (out, cur) l =>
    if !l.endsWith "\\" || comment l then
      (out.push (cur.getD "" ++ (if comment l then " " ++ l else l)), none)
    else (out, some (cur.getD "" ++ stripBackslashes l))
  (out ++ cur.toList).toList.map fun l => String.ofList (uncomment ' ' l.toList)

/-- uv's reading: a comment ends at its line break, and only then does a `\` join the next line. -/
def uvLines (lines : List String) : List String :=
  let lines := lines.map fun l => String.ofList (uncomment ' ' l.toList)
  let (out, cur) := lines.foldl (init := ((#[] : Array String), (none : Option String))) fun (out, cur) l =>
    if (pyTrim l).endsWith "\\" then (out, some (cur.getD "" ++ stripBackslashes (pyTrim l)))
    else (out.push (cur.getD "" ++ l), none)
  (out ++ cur.toList).toList

/-- The logical lines of a requirements file as pip reads them, then those uv reads that pip does
not: checking both covers either tool. -/
def requirementLines (text : String) : List String :=
  let lines := physicalLines text
  ((pipLines lines ++ uvLines lines).filterMap fun l =>
    let l := pyTrim l
    if l.isEmpty then none else some l).eraseDups

inductive Quoting where
  | plain
  | escape
  | single
  | double
  | doubleEscape

/-- Shell quoting. `split`: Python's `shlex.split` (POSIX, no comments), as pip splits an option
line; `none` where it raises. Otherwise uv's `unquote` of one option value: one word, whitespace
kept, a trailing `\` dropped, `none` for an open quote. -/
def shellWords (split : Bool) (s : String) : Option (List String) :=
  go s.toList .plain none #[]
where
  word (cur : Option (List Char)) (out : Array String) : Array String :=
    match cur with
    | some cs => out.push (String.ofList cs.reverse)
    | none => out
  go : List Char → Quoting → Option (List Char) → Array String → Option (List String)
    | [], .plain, cur, out => some (word cur out).toList
    | [], .escape, cur, out => if split then none else some (word cur out).toList
    | [], _, _, _ => none
    | c :: r, .plain, cur, out =>
      if split && (c == ' ' || c == '\t' || c == '\r' || c == '\n') then go r .plain none (word cur out)
      else if c == '\\' then go r .escape (some (cur.getD [])) out
      else if c == '\'' then go r .single (some (cur.getD [])) out
      else if c == '"' then go r .double (some (cur.getD [])) out
      else go r .plain (some (c :: cur.getD [])) out
    | c :: r, .escape, cur, out =>
      go r .plain (some (if !split && c == '\n' then cur.getD [] else c :: cur.getD [])) out
    | c :: r, .single, cur, out =>
      if c == '\'' then go r .plain cur out else go r .single (some (c :: cur.getD [])) out
    | c :: r, .double, cur, out =>
      if c == '"' then go r .plain cur out
      else if c == '\\' then go r .doubleEscape cur out
      else go r .double (some (c :: cur.getD [])) out
    | c :: r, .doubleEscape, cur, out =>
      let kept := c == '"' || c == '\\' || (!split && (c == '`' || c == '$' || c == '\n'))
      go r .double (some (if kept then c :: cur.getD [] else c :: '\\' :: cur.getD [])) out

#guard shellWords true "-r \"a" == none && shellWords true "-r a\\" == none &&
  shellWords true "-r ''" == some ["-r", ""] && shellWords true "\"a\\\"b\\c\"" == some ["a\"b\\c"] &&
  shellWords false "a b\\" == some ["a b"]

/-- The file a `-r` or `--requirement` line names as uv reads it: after `=` or whitespace, the rest
of the line up to a `#`, unquoted, or as written when its quotes do not close. -/
def uvRequirementFile (line : String) : Option String := do
  let rest ← if line.startsWith "--requirement" then some (line.drop 13).toString
    else if line.startsWith "-r" then some (line.drop 2).toString else none
  let value ← match rest.toList with
    | '=' :: r => some r
    | c :: r => if pySpace c then some (r.dropWhile pySpace) else none
    | [] => none
  let v := String.ofList ((value.takeWhile (· != '#')).reverse.dropWhile pySpace).reverse
  if v.isEmpty then none else some (((shellWords false v).bind List.head?).getD v)

#guard uvRequirementFile "-rx" == none && uvRequirementFile "--requirements x" == none &&
  uvRequirementFile "-r a#b.txt" == some "a"

inductive RequirementLine where
  | request (r : Request)
  | files (paths : List String)
  | unchecked
  | other

def pipFileOptions : List String :=
  ["--index-url", "--pypi-url", "--extra-index-url", "--no-index", "--constraint", "--requirement",
    "--editable", "--find-links", "--no-binary", "--only-binary", "--prefer-binary",
    "--require-hashes", "--pre", "--trusted-host", "--use-feature", "--global-option", "--hash",
    "--config-settings"]

def pipLongOption (word : String) : String :=
  if !word.startsWith "--" then word else
  let (opt, value) := match word.splitOn "=" with
    | o :: v@(_ :: _) => (o, "=" ++ "=".intercalate v)
    | _ => (word, "")
  if pipFileOptions.contains opt then word else
  match pipFileOptions.filter (·.startsWith opt) with
  | [full] => full ++ value
  | _ => word

#guard pipLongOption "--pre" == "--pre" && pipLongOption "--ed" == "--editable"

def pipLocal (s : String) : Bool := ["file:", ".", "/", "~"].any (s.startsWith ·)

/-- A line's nested files are the one pip reads, its words split as `shlex` does, and the one uv
reads; either tool's is checked. -/
def requirementLine (line : String) : RequirementLine :=
  if line.startsWith "-" then
    let words := ((shellWords true line).getD (Lockfile.fields line)).map pipLongOption
    match ((flagValues ["-r", "--requirement"] words).head?.toList ++ (uvRequirementFile line).toList).eraseDups with
    | [] =>
      match (flagValues ["-e", "--editable"] words).head? with
      | some v => if remoteOrArchive v then .unchecked else .other
      | none => .other
    | fs => .files fs
  else
    -- pip's split: the requirement ends at the first word that is an option, `--hash=…`.
    let spec := " ".intercalate ((line.splitOn " ").takeWhile (!·.startsWith "-"))
    match pep508 spec with
    | some r => .request r
    | none => if pipLocal spec && !remoteOrArchive spec then .other else .unchecked

def filesOf : RequirementLine → List String
  | .files fs => fs
  | _ => []

#guard match requirementLine "-e git+https://h/r.git#egg=x" with | .unchecked => true | _ => false
#guard requirementLines "a==1 \\\n# c \\\nc==2\n" == ["a==1", "c==2"]
#guard match requirementLine "--require more.txt" with | .other => true | _ => false
#guard match requirementLine "./pkg" with | .other => true | _ => false
#guard match requirementLine "%% x" with | .unchecked => true | _ => false
#guard requirementLines "-r a.txt # n \\\n-r b.txt\n" == ["-r a.txt", "-r b.txt"]
#guard requirementLines "x==1\u2028y==2" == ["x==1", "y==2"]
#guard filesOf (requirementLine "-r my reqs.txt") == ["my", "my reqs.txt"] &&
  filesOf (requirementLine "-r=evil.txt") == ["=evil.txt", "evil.txt"]
-- pip's `\s` takes a no-break space: a comment after one is a comment, and `strip` drops one.
#guard requirementLines "\u00a0# c \\\nevil==1.0\n\u00a0bad==2.0\u00a0\nok==1 \u00a0# c\n" == ["evil==1.0", "bad==2.0", "ok==1"]

open Lake.Toml in
def pyprojectDeps (text : String) : BaseIO (Except String (List String)) := do
  if let .error e := Lockfile.shallow text then return .error e
  match ← Lockfile.tomlTable text "pyproject.toml" with
  | .error e => return .error e
  | .ok t =>
    match t.find? `project with
    | none => return .ok []
    | some (.table _ p) =>
      match p.find? `dependencies with
      | none => return .ok []
      | some (.array _ xs) => return .ok (xs.toList.filterMap fun | .string _ s => some s | _ => none)
      | some _ => return .error "dependencies: not a list"
    | some _ => return .error "project: not a table"

def shortName (named : String) : String := (FilePath.mk named).fileName.getD named

def lexical (absolute : FilePath) : FilePath :=
  let parts := (absolute.toString.splitOn "/").foldl (init := ([] : List String)) fun acc c =>
    if c.isEmpty || c == "." then acc else if c == ".." then acc.drop 1 else c :: acc
  ⟨"/" ++ "/".intercalate parts.reverse⟩

#guard lexical "/a/link/../b/./c.txt" == "/a/b/c.txt" && lexical "/../x" == "/x"

structure RequirementFile where
  joined : FilePath
  named : String
  depth : Nat

/-- The folder its nested `-r` paths start from: the folder of the path as named, not of its
target. -/
def RequirementFile.here (f : RequirementFile) : FilePath := f.joined.parent.getD f.joined

def requirementsIn (f : RequirementFile) (text : String) : BaseIO (Files × List RequirementFile) := do
  if f.named.endsWith ".toml" then
    return match ← pyprojectDeps text with
      | .error _ => ({ unreadNames := #[shortName f.named] }, [])
      | .ok deps => ({ requests := (deps.filterMap pep508).toArray, uncheckedSources := pipUnchecked deps }, [])
  return (requirementLines text).foldl (init := (({} : Files), ([] : List RequirementFile))) fun (acc, more) l =>
    match requirementLine l with
    | .request r => ({ acc with requests := acc.requests.push r }, more)
    | .files ns => (acc, more ++ ns.map fun n => { joined := f.here / n, named := n, depth := f.depth + 1 })
    | .unchecked => ({ acc with uncheckedSources := acc.uncheckedSources + 1 }, more)
    | .other => (acc, more)

def Files.add (a b : Files) : Files :=
  { requests := a.requests ++ b.requests, uncheckedSources := a.uncheckedSources + b.uncheckedSources,
    unreadNames := a.unreadNames ++ b.unreadNames }

/-- At most this many files are read for one command; the rest are reported not read. -/
def maxRequirementFiles : Nat := 256

/-- A file is read once for each folder it is named from and each way it is read (TOML or
lines): what it nests depends on both. -/
partial def readRequirementsFrom (todo : List RequirementFile) (seen : HashSet String) (reads : Nat)
    (acc : Files) : IO Files := do
  match todo with
  | [] => return acc
  | f :: rest =>
    let unread := { acc with unreadNames := acc.unreadNames.push (shortName f.named) }
    if remote f.named then
      return ← readRequirementsFrom rest seen reads { acc with uncheckedSources := acc.uncheckedSources + 1 }
    if maxNesting < f.depth then return ← readRequirementsFrom rest seen reads unread
    let reals ← [lexical f.joined, f.joined].filterMapM fun p =>
      try some <$> IO.FS.realPath p catch _ => pure none
    if reals.isEmpty then return ← readRequirementsFrom rest seen reads unread
    let mut acc := acc
    let mut seen := seen
    let mut reads := reads
    let mut more : List RequirementFile := []
    for real in reals.eraseDups do
      let key := s!"{f.here}\x00{real}\x00{f.named.endsWith ".toml"}"
      if seen.contains key then continue
      if maxRequirementFiles ≤ reads then
        acc := { acc with unreadNames := acc.unreadNames.push (shortName f.named) }
        continue
      seen := seen.insert key
      reads := reads + 1
      match ← (try some <$> readRegular real catch _ => pure none) with
      | none => acc := { acc with unreadNames := acc.unreadNames.push (shortName f.named) }
      | some text =>
        let (found, nested) ← requirementsIn f text
        acc := acc.add found
        more := more ++ nested
    readRequirementsFrom (more ++ rest) seen reads acc

def readRequirements (base : FilePath) (paths : List String) : IO Files := do
  let some start ← (try some <$> IO.FS.realPath base catch _ => pure none)
    | return { unreadNames := (paths.map shortName).toArray }
  readRequirementsFrom (paths.map fun (n : String) => { joined := start / n, named := n, depth := 0 }) {} 0 {}

def packageDeps (text : String) : Except String (List (String × String)) := do
  Lockfile.shallow text
  let j ← Json.parse text
  ["dependencies", "devDependencies", "optionalDependencies", "peerDependencies"].foldlM (init := [])
    fun out g =>
      match j.getObjValD g with
      | .null => pure out
      | .obj kv => pure (out ++ kv.toList.filterMap fun (k, v) => match v with
          | .str s => some (k, s)
          | _ => none)
      | _ => throw s!"{g}: not an object"

partial def npmRoot (dir : FilePath) : IO (Option FilePath) := do
  if ← (dir / "package.json").pathExists then return some dir
  if ← (dir / "node_modules").isDir then return none
  match dir.parent with
  | some p => if p == dir then return none else npmRoot p
  | none => return none

def readNpmProject (dir : Option String) : IO Files := do
  let some start ← (try some <$> IO.FS.realPath (dir.getD ".") catch _ => pure none) | return {}
  let root ← if dir.isSome then
      pure (if ← (start / "package.json").pathExists then some start else none)
    else npmRoot start
  let some root := root | return {}
  let mut files : Files := {}
  let mut top : HashMap String (String × String) := {}
  let lockName := if ← (root / "npm-shrinkwrap.json").pathExists then "npm-shrinkwrap.json"
    else "package-lock.json"
  if ← (root / lockName).pathExists then
    match ← (try some <$> readRegular (root / lockName) catch _ => pure none) with
    | none => files := { files with unreadNames := files.unreadNames.push lockName }
    | some text =>
      match Lockfile.parseNpmWithTopLevel text with
      | .ok (pins, entries) =>
        files := { files with requests := files.requests ++ (pins.map Audit.request).toArray }
        top := entries.foldl (fun m (k, n, v) => m.insert k (n, v)) {}
      | .error _ => files := { files with unreadNames := files.unreadNames.push lockName }
  let deps ← match ← (try some <$> readRegular (root / "package.json") catch _ => pure none) with
    | some text => pure (packageDeps text)
    | none => pure (.error "not read")
  match deps with
  | .error _ => return { files with unreadNames := files.unreadNames.push "package.json" }
  | .ok deps =>
    let installs (k s : String) : Bool :=
      match top.get? k, npmSpec (k ++ "@" ++ s) with
      | some (name, v), some r => r.name != name || !npmRegistryRange s || (r.exact && r.version != v)
      | _, _ => true
    let specs := deps.filterMap fun (k, s) => if installs k s then some (k ++ "@" ++ s) else none
    return { files with requests := files.requests ++ (specs.filterMap npmSpec).toArray,
                        uncheckedSources := files.uncheckedSources + npmUnchecked specs }

def dedupe (rs : List Request) : List Request :=
  (rs.foldl (init := ((#[] : Array Request), ({} : HashSet String))) fun (out, seen) r =>
    let k := s!"{r.eco}\x00{r.name}\x00{r.version}\x00{r.exact}"
    if seen.contains k then (out, seen) else (out.push r, seen.insert k)).1.toList

/-- Whether the shim blocks: it writes the findings and the messages. A failure to check is a
warning and no block. -/
def blocks (real tool : String) (args : List String) : IO Bool := do
  let p := parseAll tool args
  let command := p.command
  if p.requests.isEmpty && p.requirementFiles.isEmpty && !p.readsNpmProject && p.uncheckedSources == 0 then
    return false
  let notChecked (why : String) : IO Bool := do
    warn s!"pkg-guard: {why}; {tool} {command} not checked"
    return false
  let dir ← match ← Store.defaultDir with
    | .ok d => pure d
    | .error e => return ← notChecked e
  let index := Store.indexPath dir
  unless ← index.pathExists do return ← notChecked "no malicious-package index (run pkg-guard update)"
  let fromReqs ← readRequirements (p.baseDir.getD ".") p.requirementFiles
  let fromProject ← if p.readsNpmProject then readNpmProject p.baseDir else pure {}
  let unchecked := p.uncheckedSources + fromReqs.uncheckedSources + fromProject.uncheckedSources
  if 0 < unchecked then
    warn s!"pkg-guard: {tool} {command}: {unchecked} source(s) not checked: a URL, git or archive source, or a requirement line it cannot read; pkg-guard checks registry package names only"
  for name in (fromReqs.unreadNames ++ fromProject.unreadNames).toList.eraseDups do
    warn s!"pkg-guard: {name} was not read; {tool} {command} does not check its packages"
  let reqs := clean (dedupe (p.requests ++ fromReqs.requests.toList ++ fromProject.requests.toList))
  if reqs.isEmpty then return false
  let now ← Time.now
  if let .ok m ← Store.loadMeta dir then
    if staleSecs < now.secs - m.updated.secs then
      warn "pkg-guard: the malicious-package index is older than 7 days (run pkg-guard update)"
  let keyOf (r : Request) : String :=
    match Ecosystem.ofKey? r.eco with
    | some e => e.key r.name
    | none => ""
  let entries ← try
      Lookup.entriesFor index (reqs.foldl (fun s r => s.insert (keyOf r)) {})
    catch e => return ← notChecked (toString e)
  match decision (some fun r => entries.getD (keyOf r) []) reqs with
  | .exec => return false
  | .block hits =>
    let listed ← readTestRecords dir
    let log := Events.eventsPath dir
    let previous ← try Events.foldLog log catch _ => pure {}
    let pid := (← IO.Process.getPID).toNat
    let self : Self := { pid, processUid := ← processUid pid, hostname := ← Audit.hostname }
    for (r, h) in hits do
      let some eco := Ecosystem.ofKey? r.eco | continue
      let p : Pkg := { tool, command, eco, name := r.name, requested := r.version, kind := h.kind,
                       malIds := h.entries.map (·.id) }
      for line in report real p h.entries do IO.eprintln line
      let test := isTest listed p.malIds ((previous.get? p.uid).map (·.label))
      try
        Events.append log [blocked self (← Audit.uuid7 (Audit.millis now)) p now test]
      catch e => warn s!"pkg-guard: the finding was not recorded: {e}"
    IO.eprintln s!"pkg-guard: {tool} was not run; nothing was downloaded."
    return true

/-! ## Release-age cooldown -/

/-- Whether the caller names a non-default or offline index (`--no-index`, `--find-links`,
custom index/registry URL) where native release-age cutoffs can reject local wheels or private
mirrors that lack upload-time metadata. -/
def hasNonDefaultIndexFlag (tool : String) (args : List String) : Bool :=
  match Cooldown.Tool.ofName? tool with
  | some .npm => Cooldown.hasFlag npmValue ["--registry"] args
  | some .pip | some .pip3 =>
    Cooldown.hasFlag pipValue ["--no-index", "--find-links", "-f", "--index-url", "-i", "--extra-index-url"] args
  | some .uv =>
    Cooldown.hasFlag uvValue
      ["--no-index", "--find-links", "-f", "--index-url", "-i", "--extra-index-url", "--default-index", "--index"]
      (uvOwn args)
  | some .cargo | none => false

/-- Whether a shim invocation resolves or installs registry packages and therefore receives a
native release-age cutoff environment variable (Option A, root row 72). `uv` project/lock
commands (`add`, `run`, `sync`, `lock`) are excluded because `UV_EXCLUDE_NEWER` is recorded in
`uv.lock`'s `[options]` and a changing timestamp invalidates lockfiles and breaks `--locked`. -/
def cooldownEligible (tool : String) (args : List String) : Bool :=
  match Cooldown.Tool.ofName? tool with
  | some .npm =>
    match npmSubcommand args with
    | some (cmd, _) => npmKnownSubcommands.contains cmd
    | none => false
  | some .pip | some .pip3 =>
    match subcommand pipValue args with
    | some (cmd, _) => cmd == "install" || cmd == "download" || cmd == "wheel"
    | none => false
  | some .uv =>
    match subcommand uvValue args with
    | some ("pip", rest) =>
      match subcommand uvValue rest with
      | some ("install", _) | some ("sync", _) | some ("compile", _) => true
      | _ => false
    | some ("tool", rest) =>
      match subcommand uvValue rest with
      | some ("install", _) | some ("run", _) | some ("upgrade", _) => true
      | _ => false
    | _ => false
  | some .cargo | none => false

/-- Whether the caller explicitly supplied the tool's own release-age cutoff flag on the command
line (before `--`, and for `uv tool run` before the wrapped command). -/
def hasUserCutoffFlag (tool : String) (args : List String) : Bool :=
  match Cooldown.Tool.ofName? tool with
  | some .npm => Cooldown.hasFlag npmValue ["--before", "--no-before"] args
  | some .pip | some .pip3 => Cooldown.hasFlag pipValue ["--uploaded-prior-to"] args
  | some .uv => Cooldown.hasFlag uvValue ["--exclude-newer"] (uvOwn args)
  | some .cargo | none => false

/-- Pure cooldown decision for a shim invocation, wiring CLI grammar into `Cooldown.decide`. -/
def cooldownAction (tool : String) (args : List String) (hours : Nat) (now : Time)
    (overrideDisabled userEnvSet : Bool) (userConfigSet nonDefaultIndexEnv : Bool := false) :
    Cooldown.Action :=
  match Cooldown.Tool.ofName? tool with
  | none => .none
  | some t =>
    Cooldown.decide {
      tool := t,
      eligible := cooldownEligible tool args,
      hours,
      now,
      overrideDisabled,
      userFlagSet := hasUserCutoffFlag tool args,
      userEnvSet,
      userConfigSet,
      nonDefaultIndex := hasNonDefaultIndexFlag tool args || nonDefaultIndexEnv }

theorem cooldownAction_override (tool : String) (args : List String) (hours : Nat) (now : Time)
    (userEnvSet userConfigSet nonDefaultIndexEnv : Bool) :
    cooldownAction tool args hours now true userEnvSet userConfigSet nonDefaultIndexEnv = .none := by
  unfold cooldownAction
  split
  · rfl
  · exact Cooldown.decide_none_of_override _ rfl

theorem cooldownAction_userEnv (tool : String) (args : List String) (hours : Nat) (now : Time)
    (overrideDisabled userConfigSet nonDefaultIndexEnv : Bool) :
    cooldownAction tool args hours now overrideDisabled true userConfigSet nonDefaultIndexEnv = .none := by
  unfold cooldownAction
  split
  · rfl
  · exact Cooldown.decide_none_of_user_env _ rfl

theorem cooldownAction_userConfig (tool : String) (args : List String) (hours : Nat) (now : Time)
    (overrideDisabled userEnvSet nonDefaultIndexEnv : Bool) :
    cooldownAction tool args hours now overrideDisabled userEnvSet true nonDefaultIndexEnv = .none := by
  unfold cooldownAction
  split
  · rfl
  · exact Cooldown.decide_none_of_user_config _ rfl

theorem cooldownAction_userFlag (tool : String) (args : List String) (hours : Nat) (now : Time)
    (overrideDisabled userEnvSet userConfigSet nonDefaultIndexEnv : Bool)
    (hf : hasUserCutoffFlag tool args = true) :
    cooldownAction tool args hours now overrideDisabled userEnvSet userConfigSet nonDefaultIndexEnv = .none := by
  unfold cooldownAction
  split
  · rfl
  · exact Cooldown.decide_none_of_user_flag _ hf

theorem cooldownAction_nonDefaultIndex (tool : String) (args : List String) (hours : Nat) (now : Time)
    (overrideDisabled userEnvSet userConfigSet nonDefaultIndexEnv : Bool)
    (hni : hasNonDefaultIndexFlag tool args = true ∨ nonDefaultIndexEnv = true) :
    cooldownAction tool args hours now overrideDisabled userEnvSet userConfigSet nonDefaultIndexEnv = .none := by
  unfold cooldownAction
  split
  · rfl
  · apply Cooldown.decide_none_of_non_default_index
    rcases hni with h | h <;> simp [h]

theorem cooldownAction_cargo (args : List String) (hours : Nat) (now : Time)
    (overrideDisabled userEnvSet userConfigSet nonDefaultIndexEnv : Bool) :
    cooldownAction "cargo" args hours now overrideDisabled userEnvSet userConfigSet nonDefaultIndexEnv = .none := by
  exact Cooldown.decide_none_of_cargo _ rfl

theorem cooldownEligible_uv_project (args : List String) (cmd : String) (rest : List String)
    (hs : subcommand uvValue args = some (cmd, rest))
    (hc : cmd = "add" ∨ cmd = "run" ∨ cmd = "sync" ∨ cmd = "lock") :
    cooldownEligible "uv" args = false := by
  simp only [cooldownEligible, Cooldown.Tool.ofName?, hs]
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

#guard cooldownEligible "npm" ["ci"] && !cooldownEligible "npm" ["--version"] &&
  cooldownEligible "pip" ["wheel", "flask"] && !cooldownEligible "uv" ["--version"]
#guard cooldownEligible "uv" ["pip", "sync", "req.txt"] &&
  cooldownEligible "uv" ["pip", "compile", "req.in"] &&
  cooldownEligible "uv" ["tool", "upgrade", "ruff"]
#guard hasNonDefaultIndexFlag "npm" ["install", "--registry=https://mirror.example", "left-pad"] &&
  hasNonDefaultIndexFlag "pip" ["install", "--extra-index-url=https://mirror.example/simple", "flask"] &&
  hasNonDefaultIndexFlag "uv" ["pip", "install", "--index=https://mirror.example/simple", "flask"]
#guard hasUserCutoffFlag "npm" ["--before=2099-01-01", "install", "a"] &&
  !hasUserCutoffFlag "pip" ["install", "-t", "--uploaded-prior-to", "a"] &&
  hasUserCutoffFlag "uv" ["--exclude-newer=2099-01-01", "tool", "run", "ruff"]

/-- `$XDG_CONFIG_HOME/pkg-guard/cooldown` when absolute, else `$HOME/.config/pkg-guard/cooldown`. -/
def cooldownConfigPath : IO (Except String FilePath) := do
  let absolute (name value : String) (ok : FilePath → FilePath) : Except String FilePath :=
    if (value : FilePath).isAbsolute then .ok (ok value)
    else .error s!"{name} is not an absolute path"
  match ← IO.getEnv "XDG_CONFIG_HOME" with
  | some d =>
    if !d.isEmpty then return absolute "XDG_CONFIG_HOME" d (· / "pkg-guard" / "cooldown")
    homeDir absolute
  | none => homeDir absolute
where
  homeDir (absolute : String → String → (FilePath → FilePath) → Except String FilePath) :
      IO (Except String FilePath) := do
    match ← IO.getEnv "HOME" with
    | some h =>
      if h.isEmpty then return .error "$HOME is not defined"
      return absolute "HOME" h (· / ".config" / "pkg-guard" / "cooldown")
    | none => return .error "$HOME is not defined"

def readCooldownHours : IO Nat := do
  let path ← match ← cooldownConfigPath with
    | .ok p => pure p
    | .error e =>
      warn s!"pkg-guard: cooldown config not located ({e}); using default {Cooldown.defaultHours}h"
      return Cooldown.defaultHours
  unless ← Net.lexists path.toString do
    return Cooldown.defaultHours
  match ← (try some <$> readRegular path catch _ => pure none) with
  | none =>
    warn s!"pkg-guard: cooldown config could not be read; using default {Cooldown.defaultHours}h"
    return Cooldown.defaultHours
  | some text =>
    match Cooldown.parseConfig text with
    | .ok h => return h
    | .error e =>
      warn s!"pkg-guard: cooldown config invalid ({e}); using default {Cooldown.defaultHours}h"
      return Cooldown.defaultHours

private def ancestorDirs (start : FilePath) (stop? : Option FilePath) : Nat → List FilePath
  | 0 => []
  | n + 1 =>
    if stop? == some start then [start]
    else
      match start.parent with
      | some p => if p == start then [start] else start :: ancestorDirs p stop? n
      | none => [start]

/-- Reads a user/project config file safely: checks existence with one stat before resolving a
dotfiles symlink (`realPath`), then opens the target once with `O_NOFOLLOW | O_NONBLOCK`. -/
private def readConfigText (path : FilePath) : IO (Option String) := do
  try
    unless ← path.pathExists do return none
    let real ← IO.FS.realPath path
    some <$> readRegular real
  catch _ => return none

open Lake.Toml in
private def tomlHasCutoffValue : Value → Bool
  | .string _ s => !s.trimAscii.toString.isEmpty
  | .boolean _ _ => true
  | .dateTime _ _ => true
  | _ => false

open Lake.Toml in
private def tableHasUvCutoff (isPip : Bool) (t : Table) : Bool :=
  let direct := match t.find? (Lean.Name.mkSimple "exclude-newer") with
    | some v => tomlHasCutoffValue v
    | none => false
  let pipLevel :=
    if !isPip then false
    else match t.find? `pip with
      | some (.table _ p) =>
        match p.find? (Lean.Name.mkSimple "exclude-newer") with
        | some v => tomlHasCutoffValue v
        | none => false
      | _ => false
  direct || pipLevel

/-- True when a `uv.toml` text sets `exclude-newer` (or `[pip] exclude-newer` for `uv pip`). -/
def uvTomlHasCutoff (isPip : Bool) (text : String) : BaseIO Bool := do
  if let .error _ := Lockfile.shallow text then return false
  match ← Lockfile.tomlTable text "uv.toml" with
  | .ok t => return tableHasUvCutoff isPip t
  | .error _ => return false

/-- True when a `pyproject.toml` text sets `[tool.uv] exclude-newer` (or `[tool.uv.pip]
exclude-newer` for `uv pip`). -/
def pyprojectUvHasCutoff (isPip : Bool) (text : String) : BaseIO Bool := do
  if let .error _ := Lockfile.shallow text then return false
  match ← Lockfile.tomlTable text "pyproject.toml" with
  | .ok t =>
    match t.find? `tool with
    | some (.table _ toolTbl) =>
      match toolTbl.find? `uv with
      | some (.table _ uvTbl) => return tableHasUvCutoff isPip uvTbl
      | _ => return false
    | _ => return false
  | .error _ => return false

private def pipSubcommand (args : List String) : String :=
  match subcommand pipValue args with
  | some (cmd, _) => cmd
  | none => ""

private def isUvPip (args : List String) : Bool :=
  match subcommand uvValue args with
  | some ("pip", _) => true
  | _ => false

/-- True when a user or project configuration file for `tool` already defines a release-age
cutoff (which an injected env var would silently outrank and weaken). -/
def hasUserConfigCutoff (tool : Cooldown.Tool) (args : List String) : IO Bool := do
  let xdg? := (← IO.getEnv "XDG_CONFIG_HOME").filter (!·.isEmpty)
  let home? := (← IO.getEnv "HOME").filter (!·.isEmpty)
  match tool with
  | .npm =>
    let mut paths : List FilePath := []
    for v in flagValues ["--userconfig", "--globalconfig"] args do
      paths := paths ++ [(v : FilePath)]
    for name in ["npm_config_userconfig", "NPM_CONFIG_USERCONFIG",
                 "npm_config_globalconfig", "NPM_CONFIG_GLOBALCONFIG"] do
      if let some u := (← IO.getEnv name).filter (!·.isEmpty) then
        paths := paths ++ [(u : FilePath)]
    if let some h := home? then
      paths := paths ++ [(h : FilePath) / ".npmrc"]
    let base := (flagValues ["--prefix", "-C"] args).getLastD "."
    let homeReal? ← match home? with
      | some h => try some <$> IO.FS.realPath h catch _ => pure none
      | none => pure none
    if let some start ← (try some <$> IO.FS.realPath base catch _ => pure none) then
      for dir in ancestorDirs start homeReal? 32 do
        paths := paths ++ [dir / ".npmrc"]
    for p in paths do
      if let some text ← readConfigText p then
        if Cooldown.hasNpmrcBefore text then return true
    return false
  | .pip | .pip3 =>
    let cmd := pipSubcommand args
    let mut paths : List FilePath := []
    if let some cfg := (← IO.getEnv "PIP_CONFIG_FILE").filter (!·.isEmpty) then
      paths := [(cfg : FilePath)]
    else
      if let some ve := (← IO.getEnv "VIRTUAL_ENV").filter (!·.isEmpty) then
        paths := paths ++ [(ve : FilePath) / "pip.conf"]
      if let some x := xdg? then
        paths := paths ++ [(x : FilePath) / "pip" / "pip.conf"]
      if let some h := home? then
        paths := paths ++ [(h : FilePath) / ".config" / "pip" / "pip.conf", (h : FilePath) / ".pip" / "pip.conf"]
      paths := paths ++ [("/etc/pip.conf" : FilePath)]
    for p in paths do
      if let some text ← readConfigText p then
        if Cooldown.hasPipConfCutoff cmd text then return true
    return false
  | .uv =>
    let own := uvOwn args
    if Cooldown.hasFlag uvValue ["--no-config"] own ||
        Cooldown.isTruthyFlag (← IO.getEnv "UV_NO_CONFIG") then
      return false
    let isPip := isUvPip args
    let mut uvTomls : List FilePath := []
    for v in flagValues ["--config-file"] own (clap := true) do
      uvTomls := uvTomls ++ [(v : FilePath)]
    if let some cfg := (← IO.getEnv "UV_CONFIG_FILE").filter (!·.isEmpty) then
      uvTomls := uvTomls ++ [(cfg : FilePath)]
    if let some x := xdg? then
      uvTomls := uvTomls ++ [(x : FilePath) / "uv" / "uv.toml"]
    if let some h := home? then
      uvTomls := uvTomls ++ [(h : FilePath) / ".config" / "uv" / "uv.toml"]
    uvTomls := uvTomls ++ [("/etc/uv/uv.toml" : FilePath)]
    let base := (flagValues ["--directory", "--project"] own (clap := true)).getLastD "."
    let homeReal? ← match home? with
      | some h => try some <$> IO.FS.realPath h catch _ => pure none
      | none => pure none
    let mut pyprojects : List FilePath := []
    if let some start ← (try some <$> IO.FS.realPath base catch _ => pure none) then
      for dir in ancestorDirs start homeReal? 32 do
        uvTomls := uvTomls ++ [dir / "uv.toml"]
        pyprojects := pyprojects ++ [dir / "pyproject.toml"]
    for p in uvTomls do
      if let some text ← readConfigText p then
        if ← uvTomlHasCutoff isPip text then return true
    for p in pyprojects do
      if let some text ← readConfigText p then
        if ← pyprojectUvHasCutoff isPip text then return true
    return false
  | .cargo => return false

private def hasNonDefaultIndexEnv (tool : Cooldown.Tool) : IO Bool := do
  if let some noIdx := tool.noIndexEnvVar then
    if Cooldown.isTruthyFlag (← IO.getEnv noIdx) then return true
  for name in tool.nonDefaultIndexEnvVars do
    if ((← IO.getEnv name).any (!·.isEmpty)) then return true
  return false

/-- Extra `KEY=VALUE` environment variables to inject into the real package manager on `execve`. -/
def cooldownEnv (tool : String) (args : List String) : IO (Array String) := do
  let some t := Cooldown.Tool.ofName? tool | return #[]
  if t.envVar.isNone || !cooldownEligible tool args then return #[]
  if hasNonDefaultIndexFlag tool args || (← hasNonDefaultIndexEnv t) then return #[]
  let overrideDisabled := Cooldown.isDisabledOverride (← IO.getEnv Cooldown.overrideEnv)
  if overrideDisabled || hasUserCutoffFlag tool args then return #[]
  let mut userEnvSet := false
  for name in t.userEnvVars do
    if ((← IO.getEnv name).any (!·.isEmpty)) then
      userEnvSet := true
  if userEnvSet then return #[]
  if ← hasUserConfigCutoff t args then return #[]
  let hours ← readCooldownHours
  let now ← Time.now
  match cooldownAction tool args hours now false false false false with
  | .none => return #[]
  | .setEnv k v => return #[s!"{k}={v}"]

/-- Whether `path` is pkg-guard: it resolves to a file named `pkg-guard`. -/
def isPkgGuard (path : FilePath) : IO Bool := do
  try return (← IO.FS.realPath path).fileName == some "pkg-guard" catch _ => return false

/-- The real tool: the first `tool` on `PATH` that is executable and is not pkg-guard. -/
def findReal (tool : String) : IO (Except String FilePath) := do
  let self ← IO.FS.realPath (← IO.appPath)
  let path := (← IO.getEnv "PATH").getD ""
  let dirs := if path.isEmpty then [] else path.splitOn ":"
  for dir in dirs do
    let cand : FilePath := (if dir.isEmpty then "." else dir : FilePath) / tool
    unless ← Net.executable cand.toString do continue
    let real? ← try some <$> IO.FS.realPath cand catch _ => pure none
    if real? == some self then continue
    if real?.bind FilePath.fileName == some "pkg-guard" then continue
    return .ok cand
  return .error s!"no {tool} found on PATH after the pkg-guard shims"

/-- The shim: 127 with no real tool, 1 on a block, 126 when `execv` fails; else it is the real
tool. -/
def main (argv0 tool : String) (args : List String) : IO UInt32 := do
  match ← findReal tool with
  | .error e =>
    IO.eprintln s!"pkg-guard: {e}"
    return 127
  | .ok real =>
    if ← blocks real.toString tool args then return 1
    let extraEnv ← cooldownEnv tool args
    (← IO.getStdout).flush
    (← IO.getStderr).flush
    try
      Net.execv real.toString (#[argv0] ++ args.toArray) extraEnv
      return 126
    catch e =>
      warn s!"pkg-guard: run {real}: {e}"
      return 126

end PkgGuard.Shim
