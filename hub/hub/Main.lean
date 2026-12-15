import Hub
import Safehouse.UnixPeer

/-!
The hub's daemon: `run` serves the API over an `AF_UNIX` socket with `SO_PEERCRED` and runs a
pass every 30 seconds, `ingest` one pass and done, `check` a day's evaluation against the budgets,
`notify-daemon` the desktop-session notification bridge, and `openapi` and `routes` print what the
checks compare. `--state-dir` has no default, so nothing here can open a live store without being
told to.
-/

open Hub Hub.Sqlite Safehouse.UnixPeer

private def defaultListen : String := "/run/safehouse/hub.sock"
private def defaultGateway : String := "/run/safehouse/gateway.sock"
private def defaultBackend : String := "/usr/bin/notify-send"

private def usage : String :=
  "usage: safehouse-hub-lean run --state-dir <dir> [--listen <socket>] [--gateway <socket>] " ++
  "[--write-token <file>] [--notifier <absolute path> | --notify-socket <socket> " ++
  "[--notify-user <user|uid>] [--notify-group <group|gid>]]\n" ++
  "       safehouse-hub-lean ingest --state-dir <dir> [--gateway <socket>] [--write-token <file>]\n" ++
  "       safehouse-hub-lean check --state-dir <dir> [--day <day> | --from <day> --to <day>] " ++
  "[--json] [--reread-days <n>] [--gateway <socket>] [--write-token <file>] [--high-a-day <n>] " ++
  "[--medium-a-day <n>] " ++
  "[--low-open <n>] [--alone-precision <x>] [--alone-labels <n>]\n" ++
  "       safehouse-hub-lean notify-daemon [--socket <socket>] [--socket-group <group|gid>] " ++
  "--allow-user <user|uid> [--allow-group <group|gid>] [--backend <absolute path>]\n" ++
  "       safehouse-hub-lean openapi\n" ++
  "       safehouse-hub-lean routes"

private structure Flags where
  stateDir : Option String := none
  listen : String := defaultListen
  gateway : String := defaultGateway
  writeToken : Option String := none
  notifier : Option String := none
  notifySocket : Option String := none
  notifyUser : Option String := none
  notifyGroup : Option String := none

private def parseFlags (args : List String) (flags : Flags := {}) : Option Flags :=
  match args with
  | [] => some flags
  | "--state-dir" :: v :: rest => parseFlags rest { flags with stateDir := some v }
  | "--listen" :: v :: rest => parseFlags rest { flags with listen := v }
  | "--gateway" :: v :: rest => parseFlags rest { flags with gateway := v }
  | "--write-token" :: v :: rest => parseFlags rest { flags with writeToken := some v }
  | "--notifier" :: v :: rest => parseFlags rest { flags with notifier := some v }
  | "--notify-socket" :: v :: rest => parseFlags rest { flags with notifySocket := some v }
  | "--notify-user" :: v :: rest => parseFlags rest { flags with notifyUser := some v }
  | "--notify-group" :: v :: rest => parseFlags rest { flags with notifyGroup := some v }
  | _ => none

private structure NotifyFlags where
  socket : Option String := none
  socketGroup : Option String := none
  allowUser : Option String := none
  allowGroup : Option String := none
  backend : String := defaultBackend

private def parseNotifyFlags (args : List String) (flags : NotifyFlags := {}) : Option NotifyFlags :=
  match args with
  | [] => some flags
  | "--socket" :: v :: rest => parseNotifyFlags rest { flags with socket := some v }
  | "--socket-group" :: v :: rest => parseNotifyFlags rest { flags with socketGroup := some v }
  | "--allow-user" :: v :: rest => parseNotifyFlags rest { flags with allowUser := some v }
  | "--allow-group" :: v :: rest => parseNotifyFlags rest { flags with allowGroup := some v }
  | "--backend" :: v :: rest => parseNotifyFlags rest { flags with backend := v }
  | _ => none

/-- The folder is mode 0700 after every start, also one found wider; `createDirAll` refuses a file,
so only a folder is restricted. `Store.open` does the same for the store and the journal. -/
private def openStore (dir : System.FilePath) : IO (Sqlite.Db × System.FilePath) := do
  if !(← dir.isDir) then
    try IO.FS.createDirAll dir
    catch e => throw (.userError s!"create the state directory: {e}")
  try IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
  catch e => throw (.userError s!"restrict the state directory: {e}")
  let dbPath := dir / "hub.db"
  return (← Store.open dbPath, dbPath)

private def listenSocketOf (text : String) : IO String := do
  if Safehouse.UnixPeer.validateSocketPath text then
    return text
  throw (.userError s!"listen on {text}: only an absolute AF_UNIX socket path is allowed")

private def gatewayOf (flags : Flags) : IO Gateway :=
  match Gateway.parse? flags.gateway with
  | some g => return g
  | none => throw (.userError
    s!"gateway {flags.gateway}: only an absolute AF_UNIX socket path is read")

/-- `--write-token`, or `/etc/safehouse/write.token`: the writes check against it and every
gateway read sends it (plan D42). -/
private def tokenFile (flag : Option String) : IO String :=
  match flag with
  | some path => pure path
  | none => Writes.defaultPath

/-- The gateway with the token file its reads send; `ingest` and `check` say once why it is refused,
as `run` says `writes off`. -/
private def readingGateway (flags : Flags) (say : Bool) : IO Gateway := do
  let gateway ← gatewayOf flags
  let file ← tokenFile flags.writeToken
  if say then
    if let .error why ← Writes.load file then
      IO.eprintln s!"safehouse-hub: reads without the write token: {why}"
  return { gateway with token := some file }

private def resolveNotifyTarget (flags : Flags) : IO (Option Desktop.Target) := do
  if let some program := flags.notifier then
    if !program.startsWith "/" then
      throw (.userError s!"--notifier {program}: only an absolute path is run")
    return some (.program program)
  if let some sock := flags.notifySocket then
    if !Safehouse.UnixPeer.validateSocketPath sock then
      throw (.userError s!"--notify-socket {sock}: only an absolute AF_UNIX socket path is allowed")
    let ownU ← Safehouse.UnixPeer.ownUid
    let ownG ← Safehouse.UnixPeer.ownGid
    let targetUid ← match flags.notifyUser with
      | some u => Hub.Unix.lookupUid u
      | none => pure ownU
    let targetGid ← match flags.notifyGroup with
      | some g => Hub.Unix.lookupGid g
      | none => pure ownG
    return some (.socket sock targetUid targetGid targetUid targetGid targetUid)
  return none

private def say (r : Ingest.Report) : IO Unit := do
  match r.gateway with
  | some e =>
    if r.noModules then IO.eprintln s!"safehouse-hub: {e}"
    else IO.eprintln s!"safehouse-hub: gateway unreachable: {e}"
  | none =>
    IO.eprintln
      s!"safehouse-hub: ingest: {r.reads} reads, {r.changed} members changed, {r.closed} closed, {r.drops} dropped"
  for f in r.failed do
    IO.eprintln s!"safehouse-hub: read failed: {f}"
  for f in r.unrated do
    IO.eprintln s!"safehouse-hub: rule keys and labels not read, kept as they were: {f}"
  if let some e := r.anchors then
    IO.eprintln s!"safehouse-hub: anchor lookup failed, asked again next pass: {e}"
  if let some e := r.incidents then
    IO.eprintln s!"safehouse-hub: incidents failed: {e}"
  if r.deadline then
    IO.eprintln s!"safehouse-hub: the pass reached its deadline of {Ingest.passDeadline} s; the rest is read next pass"
  for name in r.dropping do
    IO.eprintln s!"safehouse-hub: findings left out of {name}'s read: some did not read, or past {Ingest.pageCap} pages"
  for name in r.unmapped do
    IO.eprintln s!"safehouse-hub: {name} declares findings the hub has no reader for"

private def sayLeft (r : Ingest.Report) : IO Unit := do
  if r.left > 0 then
    IO.eprintln s!"safehouse-hub: {r.left} members closed: their module left the registry"

/-- What a keeping step did, and a failure once until it changes. -/
private def outcome (what done : String) (result : IO (Array String))
    (failed : IO.Ref (Option String)) : IO Unit := do
  try
    for id in ← result do
      IO.eprintln s!"safehouse-hub: {what} {id} {done}"
    failed.set none
  catch e =>
    let text := toString e
    if (← failed.get) != some text then
      IO.eprintln s!"safehouse-hub: {what} failed, tried again next pass: {text}"
    failed.set (some text)

/-- The pass, every 30 seconds after the last. -/
private partial def poll (ingest : Ingest.Ingest) (app : Api.App) (digests : Digest.Digests)
    (digestFailed fillFailed evaluationFailed replayFailed : IO.Ref (Option String))
    (last : Option (Option String × Array String × Array String × Option String × Option String × Bool
      × Array String × Array String) := none)
    (notifyFailed : Bool := false) (desktop : Option Desktop.Notifier := none) :
    IO Unit := do
  let report ← ingest.pass
  let now ← Time.wholeNow
  let refused ← app.writes.takeUnsaved
  if refused > 0 then
    IO.eprintln s!"safehouse-hub: {refused} writes refused without the write token"
    try
      app.db.atomically do Store.addRefused (← get) now refused
    catch e =>
      IO.eprintln s!"safehouse-hub: refused writes not stored, tried again next pass: {e}"
      app.writes.keepUnsaved refused
  let answered := report.everyRead
  -- Before the digest, which reads the week's kept days (plan D37); from then on it finds nothing.
  outcome "evaluation" "kept"
    (app.db.atomically do Evaluate.fillSinceTheSwap (← get) answered now) fillFailed
  outcome "digest" "written" ((·.toArray) <$> Option.toList <$> digests.pass report now) digestFailed
  outcome "evaluation" "kept"
    ((·.toArray) <$> Option.toList <$> app.db.atomically do Evaluate.pass (← get) answered now)
    evaluationFailed
  let kept : Health.Kept := {
    evaluation := (← fillFailed.get).isSome || (← evaluationFailed.get).isSome
    digest := (← digestFailed.get).isSome }
  -- The weekly replay's count in the newest kept evaluation, for its items (plan D45).
  let test ← IO.mkRef none
  outcome "weekly test count" "read"
    (do test.set (some (← app.db.atomically do Evaluate.latestReplay (← get))); pure #[]) replayFailed
  app.health.modify (Health.after · report kept now (← test.get))
  -- The watchdog's ping, at the pass's end as `/status`'s `last_pass_age` counts it (plan D40).
  let failed ← Notify.alive
  if failed && !notifyFailed then
    IO.eprintln "safehouse-hub: the watchdog's notify was not sent; the unit restarts the hub if none is"
  -- The desktop notification, after the ping: a notifier that hangs holds the pass 5 s at most (D41).
  if let some d := desktop then
    d.pass app.db app.health now
  let seen := (report.gateway, report.failed, report.unrated, report.anchors, report.incidents,
    report.deadline, report.dropping, report.unmapped)
  if last != some seen then say report
  sayLeft report
  let l := report.linking
  if l != {} then
    IO.eprintln
      s!"safehouse-hub: incidents: {l.opened} opened, {l.joined} joined, {l.moved} moved, {l.resolved} resolved"
  IO.sleep 30000
  poll ingest app digests digestFailed fillFailed evaluationFailed replayFailed (some seen) failed desktop

private def run (flags : Flags) (dir : System.FilePath) : IO UInt32 := do
  let socketPath ← listenSocketOf flags.listen
  let gateway ← readingGateway flags (say := false)
  let notifyTarget ← resolveNotifyTarget flags
  let (db, dbPath) ← openStore dir
  let writes ← Writes.Writes.load (← tokenFile flags.writeToken)
  if let some why ← writes.off then
    IO.eprintln s!"safehouse-hub: writes off: {why}"
  let journal ← Store.Journal.open db dbPath
  let desktop ← notifyTarget.mapM fun target =>
    Desktop.Notifier.start target dir db
  let reads := Health.seed (← Store.cursors db)
  let store ← Std.Mutex.new db
  let app : Api.App := {
    db := store, dbPath, since := (← Time.now).show, openapi := openapiCompact, writes, journal,
    health := ← IO.mkRef { reads, started := some (← Time.wholeNow) } }
  let ingest : Ingest.Ingest := {
    gateway, store, journal, counted := ← IO.mkRef {}, unrated := ← IO.mkRef {} }
  let digests : Digest.Digests := {
    gateway, store, zone := ← Time.localZone, firstTry := ← IO.mkRef none }
  let digestFailed ← IO.mkRef none
  let fillFailed ← IO.mkRef none
  let evaluationFailed ← IO.mkRef none
  let replayFailed ← IO.mkRef none
  -- Bind the AF_UNIX socket before spawning background poll work so any bind/mode/symlink refusal
  -- exits immediately without leaving a running poll thread behind.
  let listener ← Hub.Unix.listen socketPath 0o660
  try
    -- A pass that stops ends the daemon and its unit starts it again, so the endpoints never report
    -- on work that stopped.
    discard <| IO.asTask (prio := .dedicated) do
      try
        poll ingest app digests digestFailed fillFailed evaluationFailed replayFailed (desktop := desktop)
      catch e =>
        IO.eprintln s!"safehouse-hub: the ingest stopped: {e}"
        IO.Process.exit 1
    Hub.Server.serve app listener socketPath
  catch e =>
    IO.eprintln s!"safehouse-hub: the api stopped: {e}"
    listener.close
    IO.Process.exit 1
  finally
    listener.close
  return 0

private def ingestOnce (flags : Flags) (dir : System.FilePath) : IO UInt32 := do
  let gateway ← readingGateway flags (say := true)
  let (db, dbPath) ← openStore dir
  try
    let journal ← Store.Journal.open db dbPath
    let store ← Std.Mutex.new db
    let ingest : Ingest.Ingest := {
      gateway, store, journal, counted := ← IO.mkRef {}, unrated := ← IO.mkRef {} }
    let r ← ingest.pass
    if r.gateway.isSome || !r.failed.isEmpty then
      say r
      throw (.userError "the ingest did not read everything")
    if let some e := r.incidents then
      throw (.userError s!"the incidents were not linked: {e}")
    sayLeft r
    if let some e := r.anchors then
      IO.eprintln s!"safehouse-hub: anchor lookup failed, asked again next pass: {e}"
    for f in r.unrated do
      IO.eprintln s!"safehouse-hub: rule keys and labels not read, kept as they were: {f}"
    let (members, opened) ← store.atomically do
      let db ← get
      let count (sql : String) : IO Int := do return (← row? db sql #[] (·.int 0)).getD 0
      return (← count "SELECT count(*) FROM members",
        ← count s!"SELECT count(*) FROM incidents WHERE status_id IN {Ocsf.openStatuses}")
    let l := r.linking
    IO.println
      (s!"{r.reads} reads, {r.changed} members changed, {r.closed} closed, {r.drops} dropped; " ++
       s!"{members} members; incidents: {l.opened} opened, {l.joined} joined, {l.moved} moved, " ++
       s!"{l.resolved} resolved, {opened} open")
    return 0
  finally
    db.close

private def runNotifyDaemon (flags : NotifyFlags) : IO UInt32 := do
  let some allowUser := flags.allowUser
    | IO.eprintln usage
      return 2
  if !flags.backend.startsWith "/" then
    throw (.userError s!"--backend {flags.backend}: only an absolute path is run")
  let allowUid ← Hub.Unix.lookupUid allowUser
  let allowGid ← flags.allowGroup.mapM Hub.Unix.lookupGid
  let policy : Policy := { uid := allowUid, gid := allowGid }
  let listener ← match ← Hub.Unix.listenInherited with
    | some l => pure l
    | none =>
      let some sock := flags.socket
        | IO.eprintln usage
          return 2
      let sockGid ← flags.socketGroup.mapM Hub.Unix.lookupGid
      Hub.Unix.listen sock 0o660 sockGid
  try
    Desktop.serveDaemon listener policy flags.backend
    return 0
  finally
    listener.close

/-! ## `check` -/

private structure CheckFlags where
  day : Option String := none
  from' : Option String := none
  to : Option String := none
  rereadDays : Option Int := none
  json : Bool := false
  stateDir : Option String := none
  gateway : Option String := none
  writeToken : Option String := none
  highADay : Option Nat := none
  mediumADay : Option Nat := none
  lowOpen : Option Nat := none
  alonePrecision : Option Float := none
  aloneLabels : Option Nat := none

private def plusless (text : String) : String :=
  if text.startsWith "+" then (text.drop 1).toString else text

/-- A `u64` flag: what Rust's `parse` takes. -/
private def countFlag (text : String) : Option Nat := do
  let digits := plusless text
  if digits.isEmpty || !digits.all Char.isDigit then none
  let n ← digits.toNat?
  if n < 2 ^ 64 then some n else none

/-- An `i64` flag. -/
private def wholeFlag (text : String) : Option Int :=
  let negative := text.startsWith "-"
  let digits := if negative then (text.drop 1).toString else plusless text
  if digits.isEmpty || !digits.all Char.isDigit then none else
  digits.toNat?.bind fun n =>
    if negative then (if n ≤ 2 ^ 63 then some (-(n : Int)) else none)
    else if n < 2 ^ 63 then some n else none

/-- An `f64` flag: decimal digits, an exponent, `nan`, `inf` or `infinity`. -/
private def floatFlag (text : String) : Option Float :=
  let negative := text.startsWith "-"
  let body := if negative then (text.drop 1).toString else plusless text
  let signed (f : Float) := if negative then -f else f
  match body.toLower with
  | "nan" => some (0.0 / 0.0)
  | "inf" | "infinity" => some (signed (1.0 / 0.0))
  | lower =>
    let (mantissa, exponent?) :=
      match lower.splitOn "e" with
      | [m] => (m, some 0)
      | [m, e] => (m, wholeFlag e)
      | _ => ("", none)
    let (ints, fraction) :=
      match mantissa.splitOn "." with
      | [i] => (i, "")
      | [i, f] => (i, f)
      | _ => ("", "")
    if (ints ++ fraction).isEmpty || !(ints ++ fraction).all Char.isDigit then none else
    exponent?.bind fun exponent =>
      (ints ++ fraction).toNat?.map fun m =>
        let e := exponent - fraction.length
        signed (Float.ofScientific m (e < 0) e.natAbs)

/-- One flag's value into `flags`, `none` where it is given twice or does not read. -/
private def setCheck (flags : CheckFlags) (name value : String) : Option CheckFlags := do
  let once {α} (held : Option α) (read : Option α) : Option (Option α) := do
    if held.isSome then none
    return some (← read)
  match name with
  | "--day" => return { flags with day := ← once flags.day (some value) }
  | "--from" => return { flags with from' := ← once flags.from' (some value) }
  | "--to" => return { flags with to := ← once flags.to (some value) }
  | "--reread-days" => return { flags with rereadDays := ← once flags.rereadDays (wholeFlag value) }
  | "--state-dir" => return { flags with stateDir := ← once flags.stateDir (some value) }
  | "--gateway" => return { flags with gateway := ← once flags.gateway (some value) }
  | "--write-token" => return { flags with writeToken := ← once flags.writeToken (some value) }
  | "--high-a-day" => return { flags with highADay := ← once flags.highADay (countFlag value) }
  | "--medium-a-day" => return { flags with mediumADay := ← once flags.mediumADay (countFlag value) }
  | "--low-open" => return { flags with lowOpen := ← once flags.lowOpen (countFlag value) }
  | "--alone-precision" =>
    return { flags with alonePrecision := ← once flags.alonePrecision (floatFlag value) }
  | "--alone-labels" => return { flags with aloneLabels := ← once flags.aloneLabels (countFlag value) }
  | _ => none

/-- As `clap` reads them: `--flag value` or `--flag=value`, a value with a leading `-` only in the
second form. `--day` conflicts with `--from` and `--to`, each of those needs the other. -/
private def parseCheck (args : List String) (flags : CheckFlags := {}) : Option CheckFlags :=
  match args with
  | [] =>
    if (flags.day.isSome && (flags.from'.isSome || flags.to.isSome))
        || flags.from'.isSome != flags.to.isSome then none
    else some flags
  | "--json" :: rest => if flags.json then none else parseCheck rest { flags with json := true }
  | arg :: rest =>
    match arg.splitOn "=" with
    | name :: first :: more =>
      (setCheck flags name ("=".intercalate (first :: more))).bind (parseCheck rest ·)
    | _ =>
      match rest with
      | value :: rest =>
        if value.startsWith "-" then none
        else (setCheck flags arg value).bind (parseCheck rest ·)
      | [] => none

private def check (flags : CheckFlags) (dir : System.FilePath) : IO UInt32 := do
  let budgets : Documents.Budgets := {
    highADay := flags.highADay.getD 1, mediumADay := flags.mediumADay.getD 3
    lowOpen := flags.lowOpen.getD 0, alonePrecision := flags.alonePrecision.getD 0.5
    aloneLabels := flags.aloneLabels.getD 10 }
  let day (text : String) : IO Time.Day :=
    match Time.Day.parse? text with
    | some d => return d
    | none => throw (.userError s!"{text} is not a day, YYYY-MM-DD")
  let now ← Time.wholeNow
  let (first, last) ←
    match flags.day, flags.from', flags.to with
    | some d, _, _ => pure (← day d, ← day d)
    | none, some from', some to => pure (← day from', ← day to)
    | _, _, _ =>
      match now.day.add (-1) with
      | some yesterday => pure (yesterday, yesterday)
      | none => throw (.userError "the day before is out of range")
  if first.days > last.days then
    throw (.userError "--from is after --to")
  let (db, dbPath) ← openStore dir
  try
    if let some days := flags.rereadDays then
      let gateway ← readingGateway
        { gateway := flags.gateway.getD ({} : Flags).gateway, writeToken := flags.writeToken }
        (say := true)
      let store ← Std.Mutex.new db
      let ingest : Ingest.Ingest := {
        gateway, store, journal := ← Store.Journal.open db dbPath, counted := ← IO.mkRef {},
        unrated := ← IO.mkRef {} }
      let r ← ingest.reread days
      if r.gateway.isSome || !r.failed.isEmpty || r.incidents.isSome then
        say r
        throw (.userError "the reread did not read everything")
      IO.eprintln s!"safehouse-hub: reread: {r.reads} reads, {r.changed} members changed"
      for f in r.unrated do
        IO.eprintln s!"safehouse-hub: reread: rule keys and labels not read: {f}"
    let mut over := 0
    for offset in [:(last.days - first.days + 1).toNat] do
      let some d := first.add offset | throw (.userError "the day after is out of range")
      let e ← Evaluate.evaluate db d budgets now
      over := over + e.overBudget
      if flags.json then
        IO.println e.json.render
      else
        let raised := e.rules.foldl (init := 0) (· + ·.raised)
        let opened := e.rules.foldl (init := 0) (· + ·.incidentsOpened)
        IO.println
          (s!"{e.day}: {e.overBudget} of {e.rules.size} rules over budget; " ++
           s!"{raised + e.unrated} findings, {e.unrated} without a rule key; " ++
           s!"{opened} incidents opened")
        for r in e.rules do
          if !r.over.isEmpty then
            IO.println s!"  {Evaluate.line r budgets}"
        if let some replay := e.replay then
          for line in Evaluate.replayLines replay do
            IO.println s!"  {line}"
    if over > 0 then
      throw (.userError s!"{over} rule-days over budget")
    return 0
  finally
    db.close

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["openapi"] =>
      IO.print openapiText
      return 0
    | ["routes"] =>
      IO.println Api.routesJson.render
      return 0
    | "notify-daemon" :: rest =>
      let some flags := parseNotifyFlags rest
        | IO.eprintln usage
          return 2
      runNotifyDaemon flags
    | "check" :: rest =>
      let some flags := parseCheck rest
        | IO.eprintln usage
          return 2
      let some dir := flags.stateDir
        | IO.eprintln usage
          return 2
      check flags dir
    | command :: rest =>
      let some flags := parseFlags rest
        | IO.eprintln usage
          return 2
      let some dir := flags.stateDir
        | IO.eprintln usage
          return 2
      match command with
      | "run" =>
        if (flags.notifier.isSome && flags.notifySocket.isSome) ||
           ((flags.notifyUser.isSome || flags.notifyGroup.isSome) && flags.notifySocket.isNone) then
          IO.eprintln usage
          return 2
        run flags dir
      | "ingest" =>
        if flags.notifier.isSome || flags.notifySocket.isSome ||
           flags.notifyUser.isSome || flags.notifyGroup.isSome then
          IO.eprintln usage
          return 2
        ingestOnce flags dir
      | _ =>
        IO.eprintln usage
        return 2
    | [] =>
      IO.eprintln usage
      return 2
  catch e =>
    IO.eprintln s!"safehouse-hub: {e}"
    return 1
