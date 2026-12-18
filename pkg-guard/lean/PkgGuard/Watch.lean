import Safehouse.Token
import Safehouse.UnixPeer
import PkgGuard.Observe

/-!
# Split-UID `User=safehouse` shim-bypass watcher

Runs as `User=safehouse` (`ProtectHome=yes`, `RestrictAddressFamilies=AF_UNIX`) every 15 minutes
via `pkg-guard-watch.timer`. It:

1. Loads `/etc/safehouse/write.token` via `Safehouse.Token.WriteToken.load` (verifying `O_NOFOLLOW`,
   regular file, caller UID ownership, and mode `<= 0600`).
2. Connects to `/run/safehouse/sniff-api.sock` via `Safehouse.UnixPeer.connectVerified` (pinning
   the `<= 0750` directory and `<= 0660` socket inode without following symlinks and verifying
   kernel `SO_PEERCRED` before sending any byte or credential) and pages `GET /processes` launches
   since `cursor - 10m` (or `now - 15m` on first run).
3. Parses each launch's command line strictly in memory (`toolArgs` + `Shim.parse`), verifies via
   `GET /processes/{uid}` whether the immediately preceding launch of the same process ran a
   trusted `pkg-guard` shim (failing closed on untrusted, non-adjacent, truncated, or relative
   paths), and extracts validated `(process_uid, observed_at, tool, command, package, version,
   origin, pid)` candidates with **zero** command lines or URLs.
4. If any unshimmed candidate exists, obtains a stateless paired session on
   `/run/safehouse/gateway.sock` (`POST /pair` + `GET /pair/{code}`, `SO_PEERCRED`-verified) and
   submits bounded `POST /m/pkg-guard/commands/observe` calls routed by the gateway over
   `safehouse-batch.socket` to the user-session `pkg-guard observe` handler.
5. Atomically persists the clamped cursor (`<= now`), saving an exact resume point whenever a cap
   or time budget stops a pass after forward progress (and never advancing past a failed
   submission), so backlogs drain cleanly across passes without livelock.
-/

namespace PkgGuard.Watch

open Lean (Json ToJson toJson)
open System (FilePath)
open Std (HashMap HashSet)
open Safehouse.UnixPeer
open Safehouse.Token

/-! ## Defaults and bounds -/

def defaultSnifferSocket : String := "/run/safehouse/sniff-api.sock"
def defaultGatewaySocket : String := "/run/safehouse/gateway.sock"
def defaultTokenPath : String := "/etc/safehouse/write.token"
def defaultStatePath : String := "/var/lib/pkg-guard-watch/cursor.json"

/-- 10-minute lookback overlap to cover slightly out-of-order sniffer writes. -/
def overlapSecs : Int := 10 * 60
/-- 15-minute initial lookback on the first run before a cursor exists. -/
def initialLookbackSecs : Int := 15 * 60

def maxHeadBytes : Nat := 64 * 1024
def maxBodyBytes : Nat := 8 * 1024 * 1024
def maxCursorFileBytes : Nat := 4096
def pageLimit : Nat := 500
def defaultMaxPages : Nat := 50
def hardMaxPages : Nat := 200
def defaultMaxLookups : Nat := 128
def hardMaxLookups : Nat := 512
def defaultMaxSubmits : Nat := 64
def hardMaxSubmits : Nat := 256
def defaultBudgetSecs : Nat := 120
def hardBudgetSecs : Nat := 150
def perRequestTimeoutMs : Nat := 30000

structure Config where
  snifferSocket : String := defaultSnifferSocket
  gatewaySocket : String := defaultGatewaySocket
  tokenPath : String := defaultTokenPath
  statePath : String := defaultStatePath
  shimRoot : Option String := none
  peerUid : Option Nat := none
  peerGid : Option Nat := none
  maxPages : Nat := defaultMaxPages
  maxLookups : Nat := defaultMaxLookups
  maxSubmits : Nat := defaultMaxSubmits
  budgetSecs : Nat := defaultBudgetSecs

/-! ## Pure `argv` unwrapping & shim detection -/

private def baseName (path : String) : String :=
  match (path.splitOn "/").reverse with
  | "" :: rest => rest.headD ""
  | b :: _ => b
  | [] => ""

private def isPipName (base : String) : Option String :=
  if base == "pip" then some "pip"
  else if base == "pip3" then some "pip3"
  else if base.startsWith "pip3." then
    let rest := (base.drop 5).toString
    if !rest.isEmpty && rest.all Char.isDigit then some "pip3" else none
  else none

private def isPythonName (base : String) : Bool :=
  let checkTail (tail : String) : Bool :=
    if tail.isEmpty then true
    else match tail.splitOn "." with
      | [a] => !a.isEmpty && a.all Char.isDigit
      | [a, b] => !a.isEmpty && a.all Char.isDigit && !b.isEmpty && b.all Char.isDigit
      | _ => false
  if base.startsWith "python" then checkTail (base.drop 6).toString
  else if base.startsWith "pypy" then checkTail (base.drop 4).toString
  else false

private def toolOfBase (base : String) : Option (String × List String) :=
  if base == "npm" || base == "npm-cli.js" then some ("npm", [])
  else if base == "npx" || base == "npx-cli.js" then some ("npm", ["exec"])
  else if let some p := isPipName base then some (p, [])
  else if base == "uv" || base == "cargo" then some (base, [])
  else none

private def sudoValued : List String :=
  ["-u", "-g", "-C", "-D", "-h", "-p", "-r", "-t", "-U", "-T"]

private def envValued : List String :=
  ["-u", "--unset", "-C", "--chdir", "-S", "--split-string"]

/-- Unwraps common wrappers (`env`, `sudo`, `doas`, `node`/`nodejs`, `python`/`pypy -m pip`)
to recover `(tool, args)` from a process launch's `argv`. Shells (`sh -c "..."`) are not
unwrapped because their child exec is captured directly. -/
partial def toolArgs (argv : List String) : Option (String × List String) :=
  go argv
where
  skipEnv : List String → List String
    | [] => []
    | "--" :: r => r
    | a :: r =>
      if envValued.contains a then
        match r with
        | [] => []
        | _ :: r2 => skipEnv r2
      else if a.startsWith "-" || a.contains '=' then skipEnv r
      else a :: r
  skipSudo : List String → List String
    | [] => []
    | "--" :: r => r
    | a :: r =>
      if a.startsWith "-" then
        if sudoValued.contains a then
          match r with
          | [] => []
          | _ :: r2 => skipSudo r2
        else skipSudo r
      else a :: r
  skipNode : List String → Option (List String)
    | [] => none
    | a :: r =>
      if a.startsWith "-" then
        if a == "-e" || a == "--eval" || a == "-p" || a == "--print" then none
        else skipNode r
      else some (a :: r)
  scanPython : List String → Option (String × List String)
    | [] => none
    | a :: r =>
      if a.startsWith "-" then
        if a == "-m" then
          match r with
          | mod :: rest =>
            match toolOfBase mod with
            | some (t, pre) => some (t, pre ++ rest)
            | none => none
          | [] => none
        else if a == "-c" then none
        else if a == "-X" || a == "-W" then
          match r with
          | [] => none
          | _ :: r2 => scanPython r2
        else scanPython r
      else go (a :: r)
  go : List String → Option (String × List String)
    | [] => none
    | a :: rest =>
      let b := baseName a
      if b == "env" then go (skipEnv rest)
      else if b == "sudo" || b == "doas" then go (skipSudo rest)
      else if b == "node" || b == "nodejs" then
        match skipNode rest with
        | some r => go r
        | none => none
      else if isPythonName b then scanPython rest
      else match toolOfBase b with
        | some (t, pre) => some (t, pre ++ rest)
        | none => none

/-- Single safe path component (non-empty, not `.` or `..`, ASCII filename chars only). -/
def isSafePathSegment (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && s.length ≤ 128 &&
    s.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.'

/-- Validates an explicit `--shim-root` home directory (normalized absolute path, not `/`, no
trailing `/`, no `.` or `..` segments). -/
def validShimRoot (s : String) : Bool :=
  s.startsWith "/" && s != "/" && !s.endsWith "/" &&
    match s.splitOn "/" with
    | "" :: segs@(_ :: _) => segs.all isSafePathSegment
    | _ => false

/-- Default trusted shim path segments (under `/usr/local/libexec/pkg-guard` or
`/home/<single-segment>/.local/{bin/pkg-guard,lib/pkg-guard/bin/<tool>}`). -/
def isTrustedShimSegments : List String → Bool
  | ["", "usr", "local", "libexec", "pkg-guard"] => true
  | ["", "home", user, ".local", "bin", "pkg-guard"] => isSafePathSegment user
  | ["", "home", user, ".local", "lib", "pkg-guard", "bin", tool] =>
    isSafePathSegment user && Shim.tools.contains tool
  | _ => false

theorem isTrustedShimSegments_not_tmp (rest : List String) :
    isTrustedShimSegments ("" :: "tmp" :: rest) = false := by
  cases rest <;> rfl

theorem isTrustedShimSegments_not_relative (first : String) (rest : List String) (hne : first ≠ "") :
    isTrustedShimSegments (first :: rest) = false := by
  unfold isTrustedShimSegments
  split <;> simp_all

theorem isTrustedShimSegments_no_dotdot (segs : List String) (h : ".." ∈ segs) :
    isTrustedShimSegments segs = false := by
  unfold isTrustedShimSegments
  split
  · simp_all
  · next user =>
    have hu : user = ".." := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h <;> first | exact h.symm | contradiction
    subst hu
    decide
  · next user tool =>
    have hcases : user = ".." ∨ tool = ".." := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h <;>
        first | exact Or.inl h.symm | exact Or.inr h.symm | contradiction
    rcases hcases with rfl | rfl
    · have hseg : isSafePathSegment ".." = false := by decide
      simp [hseg]
    · have htool : ".." ∉ Shim.tools := by decide
      simp [htool]
  · rfl

/-- True only when `exePath` points at a real trusted `pkg-guard` install location:
- `/usr/local/libexec/pkg-guard`
- `<root>/.local/bin/pkg-guard`
- `<root>/.local/lib/pkg-guard/bin/<tool>` for a known tool in `Shim.tools`
where `<root>` is the configured valid `shimRoot?` or `/home/<single-segment>` by default.
Strictly rejects relative paths, `/tmp/...`, `..` traversal, extra segments, and unknown tools. -/
def isShimPathWith (shimRoot? : Option String) (exePath : String) : Bool :=
  match shimRoot? with
  | some root =>
    if exePath == "/usr/local/libexec/pkg-guard" then true
    else if !validShimRoot root then false
    else
      exePath == root ++ "/.local/bin/pkg-guard" ||
        Shim.tools.any fun t => exePath == root ++ "/.local/lib/pkg-guard/bin/" ++ t
  | none =>
    isTrustedShimSegments (exePath.splitOn "/")

/-- Default trusted shim path predicate (`shimRoot? = none`). -/
def isShimPath (exePath : String) : Bool :=
  isShimPathWith none exePath

private def isAbsentOrFalse (j : Json) : Bool :=
  j == .null || j == .bool false

/-- Minimal per-launch metadata extracted from a sniffer ProcessActivity launch event. -/
structure LaunchEvent where
  exePath : String
  timeDt : String := ""
  cmdLine : String := ""
  pathClean : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Extracts a `LaunchEvent` from one sniffer ProcessActivity launch event (`activity_id == 1`). -/
def launchEventOf (ev : Json) : Option LaunchEvent :=
  if Events.nat ev ["activity_id"] != 1 then none
  else
    let pathClean :=
      isAbsentOrFalse (Events.field ev ["process", "path_truncated"]) &&
      isAbsentOrFalse (Events.field ev ["process", "path_relative"]) &&
      isAbsentOrFalse (Events.field ev ["process", "file", "path_truncated"]) &&
      isAbsentOrFalse (Events.field ev ["process", "file", "path_relative"])
    some {
      exePath := Events.str ev ["process", "file", "path"],
      timeDt := Events.str ev ["time_dt"],
      cmdLine := Events.str ev ["process", "cmd_line"],
      pathClean
    }

/-- Extracts the chronological launch sequence (`activity_id == 1`) from a `GET /processes/{uid}`
response. Malformed JSON yields `#[]` (failing closed). -/
def parseLaunchEvents (doc : Json) : Array LaunchEvent :=
  match doc.getObjValD "events" with
  | .arr evs => evs.filterMap launchEventOf
  | _ => #[]

/-- True when a launch in `/processes/{uid}` matches the target install launch from `/processes`. -/
def LaunchEvent.matchesTarget (target l : LaunchEvent) : Bool :=
  !target.exePath.isEmpty && l.exePath == target.exePath &&
    (l.timeDt.isEmpty || target.timeDt.isEmpty || l.timeDt == target.timeDt) &&
    (l.cmdLine.isEmpty || target.cmdLine.isEmpty || l.cmdLine == target.cmdLine)

/-- True iff `target` appears in `launches` and every matching entry in `launches` is
**immediately preceded** (`i - 1`) by a clean (`!path_truncated && !path_relative`) launch of a
trusted `pkg-guard` shim path. Fails closed (`false`) on empty, missing, non-adjacent, untrusted,
or truncated/relative launches. -/
def isPrecededByTrustedShim (launches : Array LaunchEvent) (target : LaunchEvent)
    (shimRoot? : Option String := none) : Bool :=
  let idxs := (List.range launches.size).filter fun i =>
    launches[i]!.matchesTarget target
  !idxs.isEmpty && idxs.all fun i =>
    i > 0 &&
      let prev := launches[i - 1]!
      prev.pathClean && isShimPathWith shimRoot? prev.exePath

theorem isPrecededByTrustedShim_empty (target : LaunchEvent) (shimRoot? : Option String) :
    isPrecededByTrustedShim #[] target shimRoot? = false := by
  simp [isPrecededByTrustedShim]

theorem isPrecededByTrustedShim_singleton (l target : LaunchEvent) (shimRoot? : Option String) :
    isPrecededByTrustedShim #[l] target shimRoot? = false := by
  unfold isPrecededByTrustedShim
  simp [List.range, List.range.loop]

/-- Checks a `GET /processes/{uid}` response to determine whether `target` was immediately
preceded by a trusted `pkg-guard` shim launch. Fails closed (`false`) on malformed JSON,
non-adjacent earlier shim launches, untrusted paths, or truncated/relative executable paths. -/
def launchListViaShim (doc : Json) (target : LaunchEvent) (shimRoot? : Option String := none) : Bool :=
  isPrecededByTrustedShim (parseLaunchEvents doc) target shimRoot?

/-- One unshimmed install candidate extracted strictly from a sniffer launch event. Holds only
the validated fields required by `[commands.observe]` — never a command line, URL, or path. -/
structure Candidate where
  processUid : String
  observedAt : String
  tool : String
  command : String
  eco : Ecosystem
  name : String
  versionParam : String
  origin : Observe.Origin
  pid : Nat
  deriving DecidableEq, Repr

def Candidate.dedupKey (c : Candidate) : String :=
  s!"{c.processUid}\x00{c.eco.keyPrefix}\x00{c.name}\x00{c.versionParam}"

def Candidate.paramsJson (c : Candidate) : Json :=
  Json.mkObj
    [ ("params", Json.mkObj
        [ ("command", Json.str c.command),
          ("observed_at", Json.str c.observedAt),
          ("origin", Json.str c.origin.toWire),
          ("package", Json.str (Observe.formatPackageParam c.eco c.name)),
          ("pid", Json.str (toString c.pid)),
          ("process_uid", Json.str c.processUid),
          ("tool", Json.str c.tool),
          ("version", Json.str c.versionParam) ]) ]

/-- Splits a sniffer `cmd_line` into argv words (respecting shell quotes where balanced, else
splitting on whitespace) and returns `(tool, command, requests)` when it is a package install. -/
def parseLaunchInstall (exePath cmdLine : String) (shimRoot? : Option String := none) :
    Option (String × String × List Request) := do
  if isShimPathWith shimRoot? exePath then none
  let words := (Shim.shellWords true cmdLine).getD (Lockfile.fields cmdLine)
  let (tool, args) ← toolArgs words
  let (command, reqs) := Shim.parse tool args
  if reqs.isEmpty then none
  return (tool, command, reqs)

/-- Extracts validated `Candidate`s from a single sniffer ProcessActivity launch JSON event. -/
def extractCandidates (ev : Json) (shimRoot? : Option String := none) : List Candidate :=
  if Events.nat ev ["activity_id"] != 1 then []
  else
    let processUid := Events.str ev ["process", "uid"]
    let observedAt := Events.str ev ["time_dt"]
    let exePath := Events.str ev ["process", "file", "path"]
    let cmdLine := Events.str ev ["process", "cmd_line"]
    let pid := Events.nat ev ["process", "pid"]
    let origin := (Observe.Origin.ofWire? (Events.str ev ["unmapped", "sniff", "origin"])).getD .unknown
    if !Observe.validUuid processUid || !observedAt.endsWith "Z" || (Time.parse? observedAt).isNone then []
    else match parseLaunchInstall exePath cmdLine shimRoot? with
      | none => []
      | some (tool, command, reqs) =>
        if !Observe.validTool tool || !Observe.validCommand command then []
        else reqs.filterMap fun r => do
          let eco ← Observe.observeEcosystem? r.eco
          guard (Observe.validPackageName eco r.name)
          let versionParam := Observe.formatVersionParam r
          return { processUid, observedAt, tool, command, eco, name := r.name,
                   versionParam, origin, pid }

/-- Every candidate produced by `extractCandidates` satisfies all contract field invariants
(valid UUID, UTC timestamp, allowlisted tool/command, supported ecosystem, valid registry
package name, and `none` or valid `pin:` version token with zero URLs/paths/command lines). -/
theorem extractCandidates_fields_valid (ev : Json) (shimRoot? : Option String) (c : Candidate)
    (hm : c ∈ extractCandidates ev shimRoot?) :
    Observe.validUuid c.processUid = true ∧
    c.observedAt.endsWith "Z" = true ∧
    (Time.parse? c.observedAt).isSome = true ∧
    Observe.validTool c.tool = true ∧
    Observe.validCommand c.command = true ∧
    (c.eco = .npm ∨ c.eco = .pypi ∨ c.eco = .cratesIo) ∧
    Observe.validPackageName c.eco c.name = true ∧
    (c.versionParam = "none" ∨ ∃ v, c.versionParam = "pin:" ++ v ∧ Observe.validVersionToken v = true) := by
  unfold extractCandidates at hm
  split at hm
  · simp at hm
  · dsimp only at hm
    split at hm
    · simp at hm
    · next _ hvalid =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, not_or] at hvalid
      rcases hvalid with ⟨⟨huuid, hz⟩, htime⟩
      have huuid' : Observe.validUuid (Events.str ev ["process", "uid"]) = true := by
        cases h : Observe.validUuid (Events.str ev ["process", "uid"]) <;> simp_all
      have hz' : (Events.str ev ["time_dt"]).endsWith "Z" = true := by
        cases h : (Events.str ev ["time_dt"]).endsWith "Z" <;> simp_all
      have htime' : (Time.parse? (Events.str ev ["time_dt"])).isSome = true := by
        cases h : Time.parse? (Events.str ev ["time_dt"]) <;> simp_all
      cases hp : parseLaunchInstall (Events.str ev ["process", "file", "path"])
          (Events.str ev ["process", "cmd_line"]) shimRoot? with
      | none => simp [hp] at hm
      | some tcr =>
        rcases tcr with ⟨tool, command, reqs⟩
        simp only [hp] at hm
        split at hm
        · simp at hm
        · next htc =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at htc
          have htool : Observe.validTool tool = true := by
            cases h : Observe.validTool tool <;> simp_all
          have hcmd : Observe.validCommand command = true := by
            cases h : Observe.validCommand command <;> simp_all
          rw [List.mem_filterMap] at hm
          rcases hm with ⟨r, _, hreq⟩
          cases heco : Observe.observeEcosystem? r.eco with
          | none => simp [heco] at hreq
          | some eco =>
            have heco3 : eco = .npm ∨ eco = .pypi ∨ eco = .cratesIo := by
              unfold Observe.observeEcosystem? at heco
              split at heco <;> simp_all
            simp only [heco, Option.bind_eq_bind, Option.bind_some] at hreq
            by_cases hname : Observe.validPackageName eco r.name = true
            · simp only [guard, hname, ↓reduceIte, Option.bind_some, pure, Option.some.injEq] at hreq
              rw [← hreq]
              refine ⟨huuid', hz', htime', htool, hcmd, heco3, hname, ?_⟩
              unfold Observe.formatVersionParam
              split
              · next hv => exact .inr ⟨r.version, rfl, hv⟩
              · exact .inl rfl
            · simp only [guard, hname, ↓reduceIte, failure, Option.bind_none, reduceCtorEq] at hreq

/-! ## Cursor clamping and partial-progress state -/

/-- Clamps a candidate timestamp to `<= now` so a clock-skewed sniffer can never push the watch
cursor into the future and skip real installs. -/
def clampTime (t now : Time) : Time :=
  Time.clamp t now

def maxTime (a? b? : Option Time) : Option Time :=
  match a?, b? with
  | none, x => x
  | x, none => x
  | some a, some b => some (if Time.after b a then b else a)

/-- Computes the new cursor timestamp, advancing only when `newest` (clamped to `<= now`) is
strictly newer than `prev`. -/
def nextCursor (prev? newest? : Option Time) (now : Time) : Option Time :=
  match newest? with
  | none => none
  | some n =>
    let clamped := clampTime n now
    match prev? with
    | none => some clamped
    | some prev => if Time.after clamped prev then some clamped else none

theorem nextCursor_not_after_now (prev? newest? : Option Time) (now t : Time)
    (h : nextCursor prev? newest? now = some t) :
    Time.after t now = false := by
  unfold nextCursor at h
  cases newest? with
  | none => simp at h
  | some n =>
    dsimp only at h
    have hc : Time.after (clampTime n now) now = false := Time.clamp_not_after n now
    cases prev? with
    | none =>
      simp only [Option.some.injEq] at h
      rw [← h]
      exact hc
    | some prev =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      rw [← h.2]
      exact hc

/-- Exact position inside a paged `GET /processes?order=asc&since=...` sweep. -/
structure StreamPos where
  pageCursor : Option String := none
  skipItems : Nat := 0
  skipCands : Nat := 0
  deriving DecidableEq, Repr

/-- Saved mid-sweep resume checkpoint so a capped or timed-out pass drains monotonically across
passes without livelocking or skipping same-millisecond events. -/
structure ResumeState where
  since : String
  pos : StreamPos := {}
  highWater : Option Time := none
  deriving BEq, Repr

/-- Persistent cursor file (`cursor.json`), backward-compatible with `{"last_time": "..."}`. -/
structure CursorState where
  lastTime : Option Time := none
  resume : Option ResumeState := none
  deriving BEq, Repr

/-- Computes the next `CursorState` when a sweep finishes cleanly (clearing any `resume`).
Returns `none` only when no write is needed (`lastTime` unchanged and no `resume` to clear). -/
def completeCursorState (prev : CursorState) (watermark? : Option Time) (now : Time) :
    Option CursorState :=
  match nextCursor prev.lastTime watermark? now, prev.resume with
  | some next, _ => some { lastTime := some next, resume := none }
  | none, some _ => some { lastTime := prev.lastTime, resume := none }
  | none, none => none

/-- Computes the next `CursorState` after forward progress up to `pos` (every event strictly before
`pos` has been fully processed and submitted). Never advances `lastTime` past `now` or past
`watermark?`. -/
def partialCursorState (prev : CursorState) (querySince : String) (pos : StreamPos)
    (watermark? : Option Time) (now : Time) : CursorState :=
  let clampedWater? := watermark?.map (clampTime · now)
  let nextLast? := match nextCursor prev.lastTime clampedWater? now with
    | some next => some next
    | none => prev.lastTime
  { lastTime := nextLast?,
    resume := some { since := querySince, pos, highWater := clampedWater? } }

theorem completeCursorState_clears_resume (prev : CursorState) (watermark? : Option Time)
    (now : Time) (st : CursorState) (h : completeCursorState prev watermark? now = some st) :
    st.resume = none := by
  unfold completeCursorState at h
  cases hnc : nextCursor prev.lastTime watermark? now <;> cases hr : prev.resume <;>
    simp only [hnc, hr, Option.some.injEq, reduceCtorEq] at h
  · rw [← h]
  · rw [← h]
  · rw [← h]

theorem completeCursorState_not_after_now (prev : CursorState) (watermark? : Option Time)
    (now : Time) (st : CursorState) (t : Time)
    (hprev : ∀ p, prev.lastTime = some p → Time.after p now = false)
    (h : completeCursorState prev watermark? now = some st)
    (hl : st.lastTime = some t) :
    Time.after t now = false := by
  unfold completeCursorState at h
  cases hnc : nextCursor prev.lastTime watermark? now with
  | some next =>
    simp only [hnc, Option.some.injEq] at h
    rw [← h] at hl
    simp only [Option.some.injEq] at hl
    rw [← hl]
    exact nextCursor_not_after_now prev.lastTime watermark? now next hnc
  | none =>
    cases hr : prev.resume with
    | none => simp [hnc, hr] at h
    | some _ =>
      simp only [hnc, hr, Option.some.injEq] at h
      rw [← h] at hl
      exact hprev t hl

theorem partialCursorState_not_after_now (prev : CursorState) (querySince : String)
    (pos : StreamPos) (watermark? : Option Time) (now t : Time)
    (hprev : ∀ p, prev.lastTime = some p → Time.after p now = false)
    (hl : (partialCursorState prev querySince pos watermark? now).lastTime = some t) :
    Time.after t now = false := by
  unfold partialCursorState at hl
  dsimp only at hl
  cases hnc : nextCursor prev.lastTime (watermark?.map (clampTime · now)) now with
  | some next =>
    simp only [hnc, Option.some.injEq] at hl
    rw [← hl]
    exact nextCursor_not_after_now _ _ _ _ hnc
  | none =>
    simp only [hnc] at hl
    exact hprev t hl

theorem partialCursorState_highWater_not_after_now (prev : CursorState) (querySince : String)
    (pos : StreamPos) (watermark? : Option Time) (now hw : Time) (r : ResumeState)
    (hr : (partialCursorState prev querySince pos watermark? now).resume = some r)
    (hhw : r.highWater = some hw) :
    Time.after hw now = false := by
  unfold partialCursorState at hr
  simp only [Option.some.injEq] at hr
  rw [← hr] at hhw
  cases watermark? with
  | none => simp at hhw
  | some w =>
    simp only [Option.map_some, Option.some.injEq] at hhw
    rw [← hhw]
    exact Time.clamp_not_after w now

/-! ## Verified `AF_UNIX` HTTP/1.1 client -/

private def safePath (path : String) : Bool :=
  path.toUTF8.toList.all fun b => 0x20 < b && b < 0x7f

private def safeHeader (value : String) : Bool :=
  value.toUTF8.toList.all fun b => b == 9 || (0x20 ≤ b && b < 0x7f)

private def isHex64 (s : String) : Bool :=
  s.length == 64 && s.all Observe.isLowerHex

private def isCookieVal (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 512 &&
    s.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- Percent-encodes query parameters (RFC 3986 unreserved characters stay). -/
def urlEncode (text : String) : String :=
  text.toUTF8.foldl (init := "") fun out b =>
    if (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
        || b == 45 || b == 46 || b == 95 || b == 126 then
      out.push (Char.ofNat b.toNat)
    else
      let digit (n : UInt8) := Char.ofNat (if n < 10 then 48 + n.toNat else 55 + n.toNat)
      (out.push '%').push (digit (b >>> 4)) |>.push (digit (b &&& 15))

private partial def indexOfCrlfCrlf (s : ByteArray) (i : Nat := 0) : Option Nat :=
  if i + 4 > s.size then none
  else if s[i]! == 13 && s[i + 1]! == 10 && s[i + 2]! == 13 && s[i + 3]! == 10 then some i
  else indexOfCrlfCrlf s (i + 1)

private partial def indexOfCrlf (s : ByteArray) (i : Nat) : Option Nat :=
  if i + 2 > s.size then none
  else if s[i]! == 13 && s[i + 1]! == 10 then some i
  else indexOfCrlf s (i + 1)

private def hexVal (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48).toNat
  else if 97 ≤ b && b ≤ 102 then some (b - 87).toNat
  else if 65 ≤ b && b ≤ 70 then some (b - 55).toNat
  else none

private partial def unchunk (s : ByteArray) (i : Nat) (out : ByteArray := .empty) :
    Except String ByteArray := do
  let some end' := indexOfCrlf s i | throw "chunked body truncated"
  let mut size := 0
  let mut seen := false
  for j in [i:end'] do
    match hexVal s[j]! with
    | some v =>
      size := size * 16 + v
      seen := true
      if size > maxBodyBytes then throw "HTTP response body exceeds cap"
    | none =>
      if s[j]! == 59 || s[j]! == 32 then break
      throw "malformed chunk size"
  if !seen then throw "malformed chunk size"
  let start := end' + 2
  if size == 0 then
    if start + 2 ≤ s.size && s[start]! == 13 && s[start + 1]! == 10 then
      return out
    else if (indexOfCrlfCrlf s end').isSome then
      return out
    else
      throw "chunked body truncated"
  if out.size + size > maxBodyBytes then throw "HTTP response body exceeds cap"
  if start + size + 2 > s.size then throw "chunked body truncated"
  if s[start + size]! != 13 || s[start + size + 1]! != 10 then
    throw "chunk missing trailing CRLF"
  unchunk s (start + size + 2) (s.copySlice start out out.size size)

structure HttpResponse where
  status : Nat
  headers : List (String × String)
  body : ByteArray

def parseHttpResponse (raw : ByteArray) : Except String HttpResponse := do
  let some headEnd := indexOfCrlfCrlf raw | throw "no HTTP header terminator"
  if headEnd > maxHeadBytes then throw "HTTP response headers exceed cap"
  let some head := String.fromUTF8? (raw.extract 0 headEnd) | throw "HTTP headers are not UTF-8"
  let lines := head.splitOn "\r\n"
  let statusLine := lines.headD ""
  if !statusLine.startsWith "HTTP/1." then throw "malformed HTTP status line"
  let some status := (statusLine.splitOn " ").getD 1 "" |>.toNat? | throw "missing HTTP status code"
  let headers : List (String × String) := (lines.drop 1).filterMap fun line =>
    match line.splitOn ":" with
    | key :: rest@(_ :: _) =>
      some (key.trimAscii.toString.toLower, (":".intercalate rest).trimAscii.toString)
    | _ => none
  let headerVal (name : String) : Option String :=
    (headers.find? (·.1 == name)).map (·.2)
  let start := headEnd + 4
  let body ←
    if (headerVal "transfer-encoding").any (·.toLower == "chunked") then
      unchunk raw start
    else match headerVal "content-length" with
      | some text =>
        let some sz := text.toNat? | throw "invalid Content-Length"
        if sz > maxBodyBytes then throw "HTTP response body exceeds cap"
        if start + sz > raw.size then throw "HTTP body truncated"
        pure (raw.extract start (start + sz))
      | none =>
        let rest := raw.extract start raw.size
        if rest.size > maxBodyBytes then throw "HTTP response body exceeds cap"
        pure rest
  return { status, headers, body }

private def concatBytes (chunks : Array ByteArray) (total : Nat) : ByteArray := Id.run do
  if chunks.size == 0 then return ByteArray.empty
  if chunks.size == 1 then return chunks[0]!
  let mut out := ByteArray.emptyWithCapacity total
  for c in chunks do
    out := c.copySlice 0 out out.size c.size
  return out

private def withConn {α : Type} (c : Conn) (k : UInt32 → IO α) : IO α := do
  try
    match ← c.fd with
    | none => throw (IO.userError "unix socket: connection closed")
    | some fd => k fd
  finally
    c.close

private structure Endpoint where
  path : String
  uid : Nat
  gid : Nat

/-- Performs one HTTP/1.1 request over a pinned, `SO_PEERCRED`-verified `AF_UNIX` socket. -/
private def unixHttpRequest (ep : Endpoint) (method path : String)
    (headers : List (String × String)) (body? : Option ByteArray) (deadlineMs : Nat) :
    IO HttpResponse := do
  unless safePath path do throw (IO.userError "invalid HTTP request path")
  for (k, v) in headers do
    unless safeHeader k && safeHeader v do throw (IO.userError "invalid HTTP header")
  let nowMs ← IO.monoMsNow
  if nowMs ≥ deadlineMs then throw (IO.userError "watch time budget exceeded")
  let conn ← match ← Safehouse.UnixPeer.connectVerified ep.path ep.uid ep.gid ep.uid ep.gid
      (.ofUidGid ep.uid ep.gid) with
    | .ok (c, _) => pure c
    | .error err => throw (IO.userError (toString err))
  withConn conn fun fd => do
    let payload := body?.getD ByteArray.empty
    let mut head := s!"{method} {path} HTTP/1.1\r\nHost: localhost\r\nAccept: application/json\r\nUser-Agent: pkg-guard-watch\r\nConnection: close\r\n"
    for (k, v) in headers do
      head := head ++ s!"{k}: {v}\r\n"
    if body?.isSome then
      head := head ++ s!"Content-Length: {payload.size}\r\n"
    head := head ++ "\r\n"
    let reqBytes := head.toUTF8 ++ payload
    let leftMs : IO UInt32 := do
      let cur ← IO.monoMsNow
      if cur ≥ deadlineMs then throw (IO.userError "watch time budget exceeded")
      let rem := min perRequestTimeoutMs (deadlineMs - cur)
      return (max 1 rem).toUInt32
    Net.fdWrite fd reqBytes (← leftMs)
    let mut chunks : Array ByteArray := #[]
    let mut totalBytes : Nat := 0
    repeat do
      let bytes ← Net.fdRead fd 65536 (← leftMs)
      if bytes.isEmpty then break
      if totalBytes + bytes.size > maxHeadBytes + maxBodyBytes then
        throw (IO.userError "HTTP response exceeds size cap")
      chunks := chunks.push bytes
      totalBytes := totalBytes + bytes.size
    let raw := concatBytes chunks totalBytes
    IO.ofExcept ((parseHttpResponse raw).mapError IO.userError)

private def parseJsonBounded (label : String) (bytes : ByteArray) : IO Json := do
  let some text := String.fromUTF8? bytes
    | throw (IO.userError s!"{label}: response body is not UTF-8")
  match Lockfile.shallow text with
  | .error _ => throw (IO.userError s!"{label}: response JSON exceeds depth limit")
  | .ok () =>
    match Json.parse text with
    | .ok j => return j
    | .error _ => throw (IO.userError s!"{label}: response body is not valid JSON")

/-! ## Gateway pairing & observe submission -/

/-- Extracts `safehouse_session=...` cookie and `X-Safehouse-Proof` from a `GET /pair/{code}`
303 response, refusing missing or duplicate headers. -/
def parsePairRedirect (headers : List (String × String)) : Except String (String × String) := do
  let mut cookie? : Option String := none
  let mut proof? : Option String := none
  for (k, v) in headers do
    if k == "set-cookie" then
      let first := (v.splitOn ";").headD "" |>.trimAscii.toString
      if first.startsWith (Safehouse.Token.sessionCookie ++ "=") then
        if cookie?.isSome then throw "gateway: duplicate session cookie in pairing response"
        let val := (first.drop (Safehouse.Token.sessionCookie.length + 1)).toString
        if isCookieVal val then cookie? := some first
    else if k == "location" then
      if proof?.isSome then throw "gateway: duplicate Location in pairing response"
      let loc := v.trimAscii.toString
      if loc.startsWith "/#proof=" then
        let hex := (loc.drop 8).toString
        if isHex64 hex then proof? := some hex
  match cookie?, proof? with
  | some c, some p => return (c, p)
  | _, _ => throw "gateway: pairing response missing session cookie or proof"

private def pairGateway (gw : Endpoint) (token : WriteToken) (deadlineMs : Nat) :
    IO (String × String) := do
  let r1 ← unixHttpRequest gw "POST" "/pair" [("Authorization", token.bearer)] none deadlineMs
  if r1.status != 200 then
    throw (IO.userError s!"gateway: POST /pair returned HTTP {r1.status}")
  let doc ← parseJsonBounded "gateway" r1.body
  let code := Events.str doc ["code"]
  unless isHex64 code do
    throw (IO.userError "gateway: invalid pairing code")
  let r2 ← unixHttpRequest gw "GET" s!"/pair/{code}" [] none deadlineMs
  if r2.status != 303 then
    throw (IO.userError s!"gateway: GET /pair/<code> returned HTTP {r2.status}")
  IO.ofExcept ((parsePairRedirect r2.headers).mapError IO.userError)

private def submitCandidate (gw : Endpoint) (cookie proof : String) (c : Candidate)
    (deadlineMs : Nat) : IO Unit := do
  let body := c.paramsJson.compress.toUTF8
  let headers := [
    ("Content-Type", "application/json"),
    ("Cookie", cookie),
    (Safehouse.Token.sessionProofHeader, proof)
  ]
  let r ← unixHttpRequest gw "POST" "/m/pkg-guard/commands/observe" headers (some body) deadlineMs
  if r.status != 200 then
    throw (IO.userError s!"gateway: POST /m/pkg-guard/commands/observe returned HTTP {r.status}")

/-! ## Cursor state persistence -/

def CursorState.toJson (st : CursorState) : Json :=
  let lastField := match st.lastTime with
    | some t => [("last_time", Json.str ({ t with offset := 0 } : Time).format)]
    | none => []
  let resumeField := match st.resume with
    | none => []
    | some r =>
      let pcField := match r.pos.pageCursor with
        | some pc => [("page_cursor", Json.str pc)]
        | none => []
      let hwField := match r.highWater with
        | some hw => [("high_water", Json.str ({ hw with offset := 0 } : Time).format)]
        | none => []
      [("resume", Json.mkObj (
        [("since", Json.str r.since)] ++
        pcField ++
        [("skip_items", Lean.toJson r.pos.skipItems),
         ("skip_cands", Lean.toJson r.pos.skipCands)] ++
        hwField))]
  Json.mkObj (lastField ++ resumeField)

def parseCursorState (text : String) : Except String CursorState := do
  let _ ← Lockfile.shallow text
  let j ← match Json.parse text with
    | .ok j => .ok j
    | .error _ => .error "cursor file is not JSON"
  let ts := Events.str j ["last_time"]
  let lastTime ←
    if ts.isEmpty then .ok none
    else match Time.parse? ts with
      | some t => .ok (some t)
      | none => .error "cursor file has invalid last_time"
  let resume ←
    match j.getObjValD "resume" with
    | .null => .ok none
    | rj@(.obj _) =>
      let since := Events.str rj ["since"]
      unless since.endsWith "Z" && (Time.parse? since).isSome do
        throw "cursor file has invalid resume.since"
      let pcStr := Events.str rj ["page_cursor"]
      let pageCursor ←
        if pcStr.isEmpty then .ok none
        else if pcStr.length ≤ 1024 && safePath pcStr then .ok (some pcStr)
        else .error "cursor file has invalid resume.page_cursor"
      let skipItems := Events.nat rj ["skip_items"]
      let skipCands := Events.nat rj ["skip_cands"]
      let hwStr := Events.str rj ["high_water"]
      let highWater ←
        if hwStr.isEmpty then .ok none
        else match Time.parse? hwStr with
          | some t => .ok (some t)
          | none => .error "cursor file has invalid resume.high_water"
      .ok (some { since, pos := { pageCursor, skipItems, skipCands }, highWater })
    | _ => .error "cursor file has invalid resume"
  return { lastTime, resume }

private def loadCursorState (path : FilePath) : IO CursorState := do
  unless ← path.pathExists do return {}
  let raw ← Store.readBinFileCapped path maxCursorFileBytes
  let some text := String.fromUTF8? raw | throw (IO.userError "cursor file is not UTF-8")
  IO.ofExcept ((parseCursorState text).mapError IO.userError)

private def saveCursorState (path : FilePath) (st : CursorState) : IO Unit := do
  if let some parent := path.parent then
    Store.makeDirs parent
  Net.writeAtomic path.toString (st.toJson.compress ++ "\n").toUTF8

/-! ## One watch pass -/

structure PassSummary where
  events : Nat := 0
  candidates : Nat := 0
  submitted : Nat := 0
  partialReason : Option String := none
  deriving DecidableEq, Repr

private structure Queued where
  cand : Candidate
  posBefore : StreamPos
  posAfter : StreamPos
  watermarkBefore : Option Time
  watermarkAfter : Option Time

private def isBudgetError (err : IO.Error) (nowMs deadlineMs : Nat) : Bool :=
  nowMs ≥ deadlineMs || toString err == "watch time budget exceeded"

/-- Executes one split-UID watch pass: polls `sniff-api.sock`, filters out installs immediately
preceded by a trusted `pkg-guard` shim launch, submits unshimmed package installs via `gateway.sock`
(`[commands.observe]`), and atomically persists either the final clamped cursor or an exact
partial-progress resume checkpoint when a cap or time budget is hit (never advancing past a failed
submission). -/
def run (cfg : Config) : IO PassSummary := do
  unless Safehouse.UnixPeer.validateSocketPath cfg.snifferSocket do
    throw (IO.userError "invalid sniffer socket path")
  unless Safehouse.UnixPeer.validateSocketPath cfg.gatewaySocket do
    throw (IO.userError "invalid gateway socket path")
  if let some r := cfg.shimRoot then
    unless validShimRoot r do
      throw (IO.userError "invalid shim root path")
  let token ← match ← Safehouse.Token.WriteToken.load cfg.tokenPath with
    | .ok t => pure t
    | .error err => throw (IO.userError (toString err))
  let peerUid ← match cfg.peerUid with | some u => pure u | none => Safehouse.UnixPeer.ownUid
  let peerGid ← match cfg.peerGid with | some g => pure g | none => Safehouse.UnixPeer.ownGid
  let sniffer : Endpoint := { path := cfg.snifferSocket, uid := peerUid, gid := peerGid }
  let gateway : Endpoint := { path := cfg.gatewaySocket, uid := peerUid, gid := peerGid }
  let maxPages := min (max 1 cfg.maxPages) hardMaxPages
  let maxLookups := min (max 1 cfg.maxLookups) hardMaxLookups
  let maxSubmits := min (max 1 cfg.maxSubmits) hardMaxSubmits
  let budgetSecs := min (max 1 cfg.budgetSecs) hardBudgetSecs
  let startedMs ← IO.monoMsNow
  let deadlineMs := startedMs + budgetSecs * 1000
  let scanDeadlineMs := min deadlineMs (startedMs + max 500 (budgetSecs * 800))
  let now ← Time.now
  let prevState ← loadCursorState cfg.statePath
  let (querySince, startPos, initWatermark) : String × StreamPos × Option Time :=
    match prevState.resume with
    | some r =>
      (r.since, r.pos, maxTime prevState.lastTime r.highWater)
    | none =>
      let sinceTime : Time := match prevState.lastTime with
        | some prev => { prev with secs := prev.secs - overlapSecs, offset := 0 }
        | none => { now with secs := now.secs - initialLookbackSecs, offset := 0 }
      (sinceTime.format, {}, prevState.lastTime)

  let auth := [("Authorization", token.bearer)]
  let mut curPageCursor? : Option String := startPos.pageCursor
  let mut curSkipItems : Nat := startPos.skipItems
  let mut curSkipCands : Nat := startPos.skipCands
  let mut seenCursors : HashSet String := {}
  if let some pc := curPageCursor? then
    seenCursors := seenCursors.insert pc
  let mut scanPos : StreamPos := startPos
  let mut scanWatermark : Option Time := initWatermark
  let mut procLaunches : HashMap String (Array LaunchEvent) := {}
  let mut seenKeys : HashSet String := {}
  let mut toSubmit : Array Queued := #[]
  let mut events : Nat := 0
  let mut lookups : Nat := 0
  let mut pages : Nat := 0
  let mut stoppedReason : Option String := none

  repeat do
    if pages ≥ maxPages then
      stoppedReason := some "max_pages"
      break
    let scanCutoff := if toSubmit.isEmpty then deadlineMs else scanDeadlineMs
    if (← IO.monoMsNow) ≥ scanCutoff then
      stoppedReason := some "budget"
      break
    pages := pages + 1
    let pageCursorForThisPage := curPageCursor?
    let q := match pageCursorForThisPage with
      | some c => s!"order=asc&limit={pageLimit}&since={urlEncode querySince}&cursor={urlEncode c}"
      | none => s!"order=asc&limit={pageLimit}&since={urlEncode querySince}"
    let resp? ←
      try
        let r ← unixHttpRequest sniffer "GET" s!"/processes?{q}" auth none scanCutoff
        pure (some r)
      catch err =>
        if isBudgetError err (← IO.monoMsNow) scanCutoff then
          stoppedReason := some "budget"
          pure none
        else
          throw err
    let some resp := resp? | break
    if resp.status != 200 then
      throw (IO.userError s!"sniffer: GET /processes returned HTTP {resp.status}")
    let doc ← parseJsonBounded "sniffer" resp.body
    let items := match doc.getObjValD "items" with | .arr xs => xs | _ => #[]
    for i in [curSkipItems : items.size] do
      let ev := items[i]!
      let itemSkipCands := if i == curSkipItems then curSkipCands else 0
      events := events + 1
      let itemTime? := (Time.parse? (Events.str ev ["time_dt"])).map (clampTime · now)
      let afterItemPos : StreamPos :=
        { pageCursor := pageCursorForThisPage, skipItems := i + 1, skipCands := 0 }
      let afterItemWater := maxTime scanWatermark itemTime?
      let cands := extractCandidates ev cfg.shimRoot
      let remCands := cands.drop itemSkipCands
      if remCands.isEmpty then
        scanPos := afterItemPos
        scanWatermark := afterItemWater
        continue
      let puid := Events.str ev ["process", "uid"]
      let launches? ← match procLaunches.get? puid with
        | some ls => pure (some ls)
        | none =>
          if lookups ≥ maxLookups then
            stoppedReason := some "max_lookups"
            pure none
          else
            let lookupCutoff := if toSubmit.isEmpty then deadlineMs else scanDeadlineMs
            if (← IO.monoMsNow) ≥ lookupCutoff then
              stoppedReason := some "budget"
              pure none
            else
              lookups := lookups + 1
              try
                let pr ← unixHttpRequest sniffer "GET" s!"/processes/{urlEncode puid}" auth none lookupCutoff
                if pr.status == 404 then
                  procLaunches := procLaunches.insert puid #[]
                  pure (some #[])
                else if pr.status != 200 then
                  throw (IO.userError s!"sniffer: GET /processes/{puid} returned HTTP {pr.status}")
                else
                  let pdoc ← parseJsonBounded "sniffer" pr.body
                  let ls := parseLaunchEvents pdoc
                  procLaunches := procLaunches.insert puid ls
                  pure (some ls)
              catch err =>
                if isBudgetError err (← IO.monoMsNow) lookupCutoff then
                  stoppedReason := some "budget"
                  pure none
                else
                  throw err
      let some launches := launches? | break
      let target : LaunchEvent := {
        exePath := Events.str ev ["process", "file", "path"],
        timeDt := Events.str ev ["time_dt"],
        cmdLine := Events.str ev ["process", "cmd_line"],
        pathClean := true
      }
      if isPrecededByTrustedShim launches target cfg.shimRoot then
        scanPos := afterItemPos
        scanWatermark := afterItemWater
        continue
      let totalCands := cands.length
      let mut itemStopped := false
      let mut candIdx := itemSkipCands
      for c in remCands do
        let isLastCand := candIdx + 1 == totalCands
        let posBefore : StreamPos :=
          { pageCursor := pageCursorForThisPage, skipItems := i, skipCands := candIdx }
        let posAfter : StreamPos :=
          if isLastCand then afterItemPos
          else { pageCursor := pageCursorForThisPage, skipItems := i, skipCands := candIdx + 1 }
        let k := c.dedupKey
        if seenKeys.contains k then
          scanPos := posAfter
          if isLastCand then scanWatermark := afterItemWater
          candIdx := candIdx + 1
          continue
        if toSubmit.size ≥ maxSubmits then
          stoppedReason := some "max_submits"
          itemStopped := true
          break
        let wmBefore := scanWatermark
        let wmAfter := if isLastCand then afterItemWater else scanWatermark
        seenKeys := seenKeys.insert k
        toSubmit := toSubmit.push {
          cand := c, posBefore, posAfter,
          watermarkBefore := wmBefore, watermarkAfter := wmAfter
        }
        scanPos := posAfter
        scanWatermark := wmAfter
        candIdx := candIdx + 1
      if itemStopped then break
    if stoppedReason.isSome then break
    match doc.getObjValD "next_cursor" with
    | .str nxt =>
      if nxt.isEmpty || seenCursors.contains nxt then break
      let nextPagePos : StreamPos := { pageCursor := some nxt, skipItems := 0, skipCands := 0 }
      seenCursors := seenCursors.insert nxt
      curPageCursor? := some nxt
      curSkipItems := 0
      curSkipCands := 0
      scanPos := nextPagePos
      if h : toSubmit.size > 0 then
        let lastIdx := toSubmit.size - 1
        let lastQ := toSubmit[lastIdx]
        if lastQ.posAfter == { pageCursor := pageCursorForThisPage, skipItems := items.size, skipCands := 0 } then
          toSubmit := toSubmit.set lastIdx { lastQ with posAfter := nextPagePos }
    | _ => break

  let mut submitted : Nat := 0
  if hnonempty : toSubmit.size > 0 then
    let pairRes ←
      try
        let pair ← pairGateway gateway token deadlineMs
        pure (Except.ok pair)
      catch err =>
        pure (Except.error err)
    match pairRes with
    | .error err =>
      let first := toSubmit[0]
      let firstPos := first.posBefore
      let firstWater := first.watermarkBefore
      if isBudgetError err (← IO.monoMsNow) deadlineMs then
        if firstPos != startPos then
          saveCursorState cfg.statePath
            (partialCursorState prevState querySince firstPos firstWater now)
          return { events, candidates := toSubmit.size, submitted := 0, partialReason := some "budget" }
      throw err
    | .ok (cookie, proof) =>
      for q in toSubmit do
        let subRes ←
          try
            if (← IO.monoMsNow) ≥ deadlineMs then
              throw (IO.userError "watch time budget exceeded")
            submitCandidate gateway cookie proof q.cand deadlineMs
            pure (Except.ok ())
          catch err =>
            pure (Except.error err)
        match subRes with
        | .ok () =>
          submitted := submitted + 1
        | .error err =>
          if isBudgetError err (← IO.monoMsNow) deadlineMs then
            if submitted > 0 || q.posBefore != startPos then
              saveCursorState cfg.statePath
                (partialCursorState prevState querySince q.posBefore q.watermarkBefore now)
              return { events, candidates := toSubmit.size, submitted, partialReason := some "budget" }
            throw err
          else
            if submitted > 0 then
              saveCursorState cfg.statePath
                (partialCursorState prevState querySince q.posBefore q.watermarkBefore now)
            throw err

  match stoppedReason with
  | some reason =>
    if scanPos != startPos || submitted > 0 then
      saveCursorState cfg.statePath
        (partialCursorState prevState querySince scanPos scanWatermark now)
      return { events, candidates := toSubmit.size, submitted, partialReason := some reason }
    else
      throw (IO.userError s!"watch: {reason} reached with no progress")
  | none =>
    if let some nextState := completeCursorState prevState scanWatermark now then
      saveCursorState cfg.statePath nextState
    return { events, candidates := toSubmit.size, submitted, partialReason := none }

/-! ## Pure self-checks -/

#guard toolArgs ["/usr/bin/npm", "install", "evil@1.0.0"] == some ("npm", ["install", "evil@1.0.0"])
#guard toolArgs ["/usr/bin/env", "NODE_ENV=prod", "node", "/usr/lib/npm/bin/npm-cli.js", "i", "evil"] ==
  some ("npm", ["i", "evil"])
#guard toolArgs ["/usr/bin/python3", "-m", "pip", "install", "evil==1.0.0"] ==
  some ("pip", ["install", "evil==1.0.0"])
#guard toolArgs ["sudo", "-u", "alice", "/usr/bin/pip3", "install", "evil"] ==
  some ("pip3", ["install", "evil"])
#guard toolArgs ["npx", "-y", "evil@1.0.0"] == some ("npm", ["exec", "-y", "evil@1.0.0"])
#guard toolArgs ["python3", "-c", "import pip"] == none
#guard toolArgs ["node", "-e", "require('npm')"] == none
#guard isShimPath "/usr/local/libexec/pkg-guard" &&
  isShimPath "/home/u/.local/lib/pkg-guard/bin/npm" &&
  isShimPath "/home/u/.local/bin/pkg-guard" &&
  !isShimPath "/usr/bin/npm" &&
  !isShimPath "pkg-guard" &&
  !isShimPath "/tmp/x/pkg-guard" &&
  !isShimPath "/tmp/x/pkg-guard/bin/npm" &&
  !isShimPath "/home/u/tmp/pkg-guard/bin/npm" &&
  !isShimPath "/home/../tmp/pkg-guard" &&
  !isShimPath "/home/u/.local/lib/pkg-guard/bin/evil" &&
  !isShimPath "/home/u/.local/lib/pkg-guard/bin/npm/extra" &&
  isShimPathWith (some "/opt/alice") "/opt/alice/.local/bin/pkg-guard" &&
  isShimPathWith (some "/opt/alice") "/opt/alice/.local/lib/pkg-guard/bin/pip3" &&
  !isShimPathWith (some "/opt/alice") "/home/u/.local/bin/pkg-guard" &&
  !isShimPathWith (some "/opt/alice") "/tmp/x/pkg-guard"
#guard isPrecededByTrustedShim
    #[{ exePath := "/home/u/.local/lib/pkg-guard/bin/npm" }, { exePath := "/usr/bin/npm" }]
    { exePath := "/usr/bin/npm" } &&
  !isPrecededByTrustedShim
    #[{ exePath := "/tmp/x/pkg-guard" }, { exePath := "/usr/bin/npm" }]
    { exePath := "/usr/bin/npm" } &&
  !isPrecededByTrustedShim
    #[{ exePath := "/home/u/.local/lib/pkg-guard/bin/npm" }, { exePath := "/usr/bin/env" },
      { exePath := "/usr/bin/npm" }]
    { exePath := "/usr/bin/npm" } &&
  !isPrecededByTrustedShim
    #[{ exePath := "/home/u/.local/lib/pkg-guard/bin/npm", pathClean := false },
      { exePath := "/usr/bin/npm" }]
    { exePath := "/usr/bin/npm" }

end PkgGuard.Watch
