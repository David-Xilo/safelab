import Hub.Health
import Hub.Unix
import Safehouse.UnixPeer

/-!
The local desktop notification: after a pass, one notification for what is new since the last,
carrying only a severity enum and counts, at normal urgency. New is an open incident at High or
above the hub has not notified, and an Attention health item that was not on the page in the 24
hours before. An incident whose members at High or above are all anchored on an agent session's
process is not counted (plan D43): it is on Attention, and it is new the pass a High member from
anywhere else joins it. What was notified is kept in `notified.json` beside the store, so a restart
says nothing twice.

Delivery runs either via:
- `--notify-socket`: an `AF_UNIX` bridge (`safehouse-notify` in the desktop session, plan D47)
  connected non-blockingly with a bounded timeout over a pinned directory/socket inode and verified
  with `SO_PEERCRED`, carrying only the closed wire payload
  `v1 <incidents> <none|high|critical|fatal> <health>\n` (at most 64 bytes) so the desktop-session
  bridge formats all fixed prose itself and verifies `SO_PEERCRED` before reading any byte; or
- `--notifier`: a pluggable executable by absolute path (for tests and local runs), invoked with
  a cleared environment (`DBUS_SESSION_BUS_ADDRESS` and `XDG_RUNTIME_DIR` only) and killed after 5 s.
-/

namespace Hub.Desktop

open Hub.Time Hub.Sqlite Safehouse.UnixPeer

/-- What was notified: each incident still open, and each health item with the last pass it was on
the page. Ids only. -/
structure Record where
  incidents : Array String := #[]
  health : Array (String × Ts) := #[]
deriving BEq, Inhabited

/-- How long a health item that went must stay away before it is new again. -/
def healthAgain : Int := 86400

/-- How long the notifier backend may run before it is killed and counted as failed. -/
def timeoutMs : Nat := 5000

/-- Upper bound for one notification count and one wire line. -/
def maxCount : Nat := 999999
def maxLineBytes : Nat := 64

/-- Closed severity enum carried over the `safehouse-notify` wire protocol. -/
inductive Severity where
  | high
  | critical
  | fatal
deriving BEq, DecidableEq, Repr

def Severity.wire : Severity → String
  | .high => "high"
  | .critical => "critical"
  | .fatal => "fatal"

def Severity.label : Severity → String
  | .high => "High"
  | .critical => "Critical"
  | .fatal => "Fatal"

def Severity.parse? : String → Option Severity
  | "high" => some .high
  | "critical" => some .critical
  | "fatal" => some .fatal
  | _ => none

def Severity.ofOcsf (s : Int) : Severity :=
  if s ≥ Ocsf.severityFatal then .fatal
  else if s == Ocsf.severityCritical then .critical
  else .high

/-- Strictly typed notification payload: counts and closed severity enum only, zero free text. -/
structure Payload where
  incidents : Nat := 0
  severity : Option Severity := none
  health : Nat := 0
deriving BEq, DecidableEq, Repr

def Payload.valid (p : Payload) : Bool :=
  p.incidents ≤ maxCount && p.health ≤ maxCount &&
    (p.incidents > 0 || p.health > 0) &&
    (p.incidents == 0) == p.severity.isNone

def Payload.encode (p : Payload) : String :=
  let sev := match p.severity with | none => "none" | some s => s.wire
  s!"v1 {p.incidents} {sev} {p.health}\n"

private def parseCount? (text : String) : Option Nat :=
  if text.isEmpty || text.length > 6 || !text.all Char.isDigit then none
  else if text.length > 1 && text.startsWith "0" then none
  else
    text.toNat?.bind fun n => if n ≤ maxCount then some n else none

/-- Strictly parses a single newline-terminated wire line `v1 <incidents> <sev> <health>\n`. -/
def Payload.parse? (raw : String) : Option Payload := do
  if raw.toUTF8.size > maxLineBytes || !raw.endsWith "\n" then none
  let body := (raw.dropEnd 1).toString
  if body.any fun c => c == '\r' || c == '\n' || c == '\t' || c.toNat == 0 then none
  match body.splitOn " " with
  | ["v1", incStr, sevStr, healthStr] =>
    let incidents ← parseCount? incStr
    let health ← parseCount? healthStr
    let severity ←
      if sevStr == "none" then some none
      else (Severity.parse? sevStr).map some
    let p : Payload := { incidents, severity, health }
    if p.valid then some p else none
  | _ => none

def Record.json (r : Record) : Json :=
  .obj #[
    ("incidents", .arr (r.incidents.map .str)),
    ("health", .arr (r.health.map fun (uid, at') => .obj #[("uid", .str uid), ("seen", .str at'.show)]))]

def Record.parse? (text : String) : Option Record := do
  let j ← Json.parse? text
  let incidents ← (← j.get? "incidents").asArr?
  let health ← (← j.get? "health").asArr?
  return {
    incidents := ← incidents.mapM (·.asStr?)
    health := ← health.mapM fun h => do
      return (← (← h.get? "uid").asStr?, ← Ts.parse? (← (← h.get? "seen").asStr?)) }

def file (dir : System.FilePath) : System.FilePath := dir / "notified.json"

/-- The record, mode 0600, whole: written beside it and renamed over it. -/
def save (dir : System.FilePath) (r : Record) : IO Unit := do
  let next := dir / "notified.json.next"
  IO.FS.withFile next .write fun h => do
    IO.setAccessRights next { user := { read := true, write := true } }
    h.putStr (r.json.render ++ "\n")
    h.flush
  IO.FS.rename next (file dir)

def highOrAbove (severity : Int) : Bool :=
  Ocsf.severityHigh ≤ severity && severity ≤ Ocsf.severityFatal

/-- An open incident as the notifier reads it. -/
structure Open where
  uid : String
  severity : Int
  /-- It holds a member at High or above, and each of them is anchored on an agent session's
  process: the agent's own activity, which raises no notification (plan D43). A High member with
  no anchor, or anchored on a kernel session, makes it false. -/
  agent : Bool := false
deriving BEq

/-- What a notification is for: High or above, and not an agent session's own. -/
def Open.counts (o : Open) : Bool := highOrAbove o.severity && !o.agent

/-- The open incidents. An agent's process is the only anchor of kind `process` (`Anchors.anchor`). -/
def openIncidents (db : Db) : IO (Array Open) :=
  let high := s!"FROM links l JOIN members m ON m.module = l.module AND m.uid = l.uid
       WHERE l.incident = i.uid AND m.severity_id BETWEEN {Ocsf.severityHigh} AND {Ocsf.severityFatal}"
  rows db
    s!"SELECT i.uid, i.severity_id, (SELECT count(*) {high}),
         (SELECT count(*) {high}
            AND l.anchor IN (SELECT key FROM anchors WHERE kind = '{Anchors.agentKind}'))
       FROM incidents i WHERE i.status_id IN {Ocsf.openStatuses}" #[]
    fun st => do
      let (high, agent) := (← st.int 2, ← st.int 3)
      return { uid := ← st.text 0, severity := ← st.int 1, agent := high > 0 && agent == high }

/-- The record a start reads, and whether it read one. Without a readable one, the open incidents
a notification is for are taken as notified, so the first start does not call old incidents new. -/
def load (dir : System.FilePath) (db : Db) : IO (Record × Bool) := do
  let read? : IO (Option Record) := do
    if !(← (file dir).pathExists) then return none
    return Record.parse? (← IO.FS.readFile (file dir))
  match ← (try read? catch _ => pure none) with
  | some r => return (r, true)
  | none =>
    let held := (← openIncidents db).filterMap fun o => if o.counts then some o.uid else none
    return ({ incidents := held }, false)

/-- What a pass found new: the severity of each new incident, and the uid of each new health item. -/
structure News where
  incidents : Array Int := #[]
  health : Array String := #[]
deriving BEq

def News.none (n : News) : Bool := n.incidents.isEmpty && n.health.isEmpty

def Payload.ofNews (n : News) : Option Payload :=
  if n.none then none
  else
    let inc := min n.incidents.size maxCount
    let hlth := min n.health.size maxCount
    let sev := if inc == 0 then none else some (Severity.ofOcsf (n.incidents.foldl max 0))
    some { incidents := inc, severity := sev, health := hlth }

/-- A health item that went more than a day ago is forgotten. -/
def Record.fresh (r : Record) (now : Ts) : Record :=
  { r with health := r.health.filter fun (_, at') => now.sec < at'.sec + healthAgain }

def Record.news (r : Record) (incidents : Array Open) (health : Array String) : News :=
  { incidents := incidents.filterMap fun o =>
      if o.counts && !r.incidents.contains o.uid then some o.severity else none
    health := health.filter fun uid => !r.health.any (·.1 == uid) }

/-- The record after a pass: incidents that closed leave it, the items on the page are seen now,
and what was delivered joins it. -/
def Record.after (r : Record) (incidents : Array Open) (health : Array String)
    (delivered : Bool) (now : Ts) : Record :=
  let open' := incidents.map (·.uid)
  let kept := r.incidents.filter open'.contains
  let added :=
    if !delivered then #[] else
    incidents.filterMap fun o => if o.counts && !kept.contains o.uid then some o.uid else none
  let seen := r.health.map fun (uid, at') => (uid, if health.contains uid then now else at')
  let new := if !delivered then #[] else
    (health.filter fun uid => !r.health.any (·.1 == uid)).map (·, now)
  { incidents := kept ++ added, health := seen ++ new }

private def counted (n : Nat) (one : String) : String :=
  s!"{n} new {one}{if n == 1 then "" else "s"}"

/-- Fixed summary and body generated strictly from a typed `Payload`. -/
def formatText (p : Payload) : String × String :=
  let incidents :=
    match p.severity with
    | some sev => if p.incidents > 0 then [s!"{counted p.incidents "incident"} at {sev.label}"] else []
    | none => []
  let health :=
    if p.health > 0 then [s!"{counted p.health "health item"} at Medium"] else []
  ("safehouse: " ++ "; ".intercalate (incidents ++ health), "Open the console's Attention page.")

def notifySendArgs (p : Payload) : Array String :=
  let (summary, body) := formatText p
  #["--app-name=safehouse", "--urgency=normal", "--", summary, body]

def isBusctl (program : String) : Bool :=
  program == "busctl" || program.endsWith "/busctl"

/-- Arguments for `busctl --user` calling `org.freedesktop.Notifications.Notify` at urgency 1 (normal). -/
def busctlArgs (p : Payload) : Array String :=
  let (summary, body) := formatText p
  #["--user", "--timeout=5", "--", "call",
    "org.freedesktop.Notifications", "/org/freedesktop/Notifications",
    "org.freedesktop.Notifications", "Notify", "susssasa{sv}i",
    "safehouse", "0", "", summary, body, "0", "1", "urgency", "y", "1", "-1"]

def backendArgs (program : String) (p : Payload) : Array String :=
  if isBusctl program then busctlArgs p else notifySendArgs p

/-- The notifier's arguments for a `News` value: fixed words, severity and counts, normal urgency. -/
def message (n : News) : Array String :=
  match Payload.ofNews n with
  | some p => notifySendArgs p
  | none => notifySendArgs { incidents := 0, severity := none, health := 0 }

/-- The only variables the notifier backend gets: where the session's message bus is. -/
def passed : Array String := #["DBUS_SESSION_BUS_ADDRESS", "XDG_RUNTIME_DIR"]

/-- Kills the whole process group of a child spawned with `setsid := true` (`c/notify.c`). -/
@[extern "hub_kill_pgrp"] private opaque killPgrp (pid : UInt32) : IO Unit

/-- The child's end, polled; the whole process group is killed and the child reaped once
`timeoutMs` has passed. -/
private partial def waitFor {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (start : Nat) : IO (Option String) := do
  match ← child.tryWait with
  | some 0 => return none
  | some code => return some s!"it exited with {code}"
  | none =>
    if (← IO.monoMsNow) - start ≥ timeoutMs then
      killPgrp child.pid
      try child.kill catch _ => pure ()
      discard child.wait
      return some s!"it did not end within {timeoutMs / 1000} s and was stopped"
    IO.sleep 20
    waitFor child start

/-- One run of `program`: `none` when it exited 0 within the time, else why not. -/
def run (program : String) (args : Array String) : IO (Option String) := do
  let env ← passed.filterMapM fun name => do
    return (← IO.getEnv name).map fun v => (name, some v)
  try
    let child ← IO.Process.spawn {
      cmd := program, args, env, inheritEnv := false, cwd := some "/", setsid := true
      stdin := .null, stdout := .null, stderr := .null }
    waitFor child (← IO.monoMsNow)
  catch e =>
    return some s!"it did not start: {e}"

/-- Timeout for connecting to the desktop-session `safehouse-notify` `AF_UNIX` socket. -/
def connectTimeoutMs : UInt32 := 2000

/-- Pins the socket directory (no ancestor/leaf symlinks, `<= 0750`) and socket inode (`<= 0660`),
then performs a non-blocking `connect()` bounded by `timeoutMs` (`c/unix.c`). -/
@[extern "hub_unix_connect_verified"]
private opaque connectVerifiedRaw (dir : @& String) (name : @& String)
    (dirUid dirGid sockUid sockGid timeoutMs : UInt32) : IO Hub.Unix.Stream

/-- Sends a closed `Payload` over an `AF_UNIX` `safehouse-notify` socket after pinning the socket
directory/inode, connecting non-blockingly within `connectTimeoutMs`, and verifying `SO_PEERCRED`. -/
def sendSocket (path : String) (dirUid dirGid sockUid sockGid peerUid : Nat) (p : Payload) :
    IO (Option String) := do
  let some (dir, name) := Hub.Unix.splitSocketPath path
    | return some (toString Safehouse.UnixPeer.Error.invalidPath)
  if dirUid ≥ 2 ^ 32 || dirGid ≥ 2 ^ 32 || sockUid ≥ 2 ^ 32 || sockGid ≥ 2 ^ 32 then
    return some (toString Safehouse.UnixPeer.Error.invalidPath)
  try
    let stream ← connectVerifiedRaw dir name
      dirUid.toUInt32 dirGid.toUInt32 sockUid.toUInt32 sockGid.toUInt32 connectTimeoutMs
    Hub.Unix.withStream stream fun fd => do
      match ← Safehouse.UnixPeer.checkPeerUidFd fd peerUid with
      | .error err => return some (toString err)
      | .ok _ => pure ()
      Hub.Unix.fdWrite fd p.encode.toUTF8 2000
      match ← Hub.Unix.readLine fd maxLineBytes 7000 with
      | some "ok\n" => return none
      | some _ => return some "the notification bridge reported failure"
      | none => return some "the notification bridge closed without replying"
  catch e =>
    return some s!"notification socket failed: {e}"

/-- Delivery target for the hub's desktop notifications: pluggable binary or `AF_UNIX` bridge. -/
inductive Target where
  | program (path : String)
  | socket (path : String) (dirUid dirGid sockUid sockGid peerUid : Nat)

/-- The notifier of `run`, with what it delivered. -/
structure Notifier where
  target : Target
  dir : System.FilePath
  record : IO.Ref Record
  /-- The last failure the log said, so it says each once until it changes. -/
  said : IO.Ref (Option String)

private def Notifier.say (n : Notifier) (failure : Option String) : IO Unit := do
  if (← n.said.get) != failure then
    if let some why := failure then
      IO.eprintln s!"safehouse-hub: {why}"
  n.said.set failure

/-- The record a start reads, written at once when there was none. -/
def Notifier.start (target : Target) (dir : System.FilePath) (db : Db) : IO Notifier := do
  let (record, found) ← load dir db
  if !found then
    IO.eprintln
      s!"safehouse-hub: notifications: open incidents at High or above taken as notified: {record.incidents.size}"
    try save dir record
    catch e => IO.eprintln s!"safehouse-hub: notifications: the record was not saved: {e}"
  return { target, dir, record := ← IO.mkRef record, said := ← IO.mkRef none }

private def deliver (target : Target) (p : Payload) : IO (Option String) :=
  match target with
  | .program path => run path (backendArgs path p)
  | .socket path dirUid dirGid sockUid sockGid peerUid =>
    sendSocket path dirUid dirGid sockUid sockGid peerUid p

/-- After a pass: one notification for what is new, its outcome on `/status` and `/attention`,
and the record. Nothing new sends nothing and leaves the notifier's item as the last run left it. -/
def Notifier.pass (n : Notifier) (store : Std.Mutex Db) (health : IO.Ref Health.State) (now : Ts) :
    IO Unit := do
  let mut incidents := #[]
  try
    incidents ← store.atomically do openIncidents (← get)
  catch e =>
    n.say (some s!"notifications: the open incidents were not read, tried again next pass: {e}")
    return
  let record := (← n.record.get).fresh now
  let items := (← health.get).notifiable
  let news := record.news incidents items
  let failure ← match Payload.ofNews news with
    | none => pure none
    | some payload => deliver n.target payload
  if !news.none then
    health.modify (·.notified failure.isSome now)
  n.say (failure.map (s!"the desktop notifier failed, tried again next pass: {·}"))
  let next := record.after incidents items failure.isNone now
  if next != (← n.record.get) then
    n.record.set next
    try save n.dir next
    catch e => n.say (some s!"notifications: the record was not saved: {e}")

private def replyLine (fd : UInt32) (line : String) : IO Unit := do
  try Hub.Unix.fdWrite fd line.toUTF8 1000 catch _ => pure ()

/-- Serves the desktop-session `safehouse-notify` bridge on `listener`: checks `SO_PEERCRED`
against `policy` before reading any byte, parses only closed `Payload` lines, and invokes
`backend` with fixed words and normal urgency in a cleared environment. -/
def serveDaemon (listener : Hub.Unix.Listener) (policy : Policy) (backend : String) : IO Unit := do
  IO.eprintln "safehouse-notify: ready"
  repeat
    let stream ← listener.accept
    try
      Hub.Unix.withStream stream fun fd => do
        match ← Safehouse.UnixPeer.checkPeerAnyFd fd [policy] with
        | .error err =>
          IO.eprintln s!"safehouse-notify: {err}"
          return ()
        | .ok _ => pure ()
        let line ← try Hub.Unix.readLine fd maxLineBytes 2000 catch _ => pure none
        match line.bind Payload.parse? with
        | none =>
          replyLine fd "err invalid\n"
        | some payload =>
          match ← run backend (backendArgs backend payload) with
          | none => replyLine fd "ok\n"
          | some why =>
            IO.eprintln s!"safehouse-notify: backend failed: {why}"
            replyLine fd "err backend\n"
    catch _ =>
      pure ()

#guard Payload.parse? (Payload.encode { incidents := 2, severity := some .critical, health := 1 }) ==
    some { incidents := 2, severity := some .critical, health := 1 }
  && Payload.parse? (Payload.encode { incidents := 0, severity := none, health := 3 }) ==
    some { incidents := 0, severity := none, health := 3 }
  && ["v1 0 none 0\n", "v1 1 high 0", "v1 1 high 0\r\n", "v1 01 high 0\n",
    "v1 1000000 high 0\n"].all fun s => (Payload.parse? s).isNone
#guard ({ incidents := #["a"] } : Record).news
      #[⟨"a", 4, false⟩, ⟨"b", 3, false⟩, ⟨"c", 5, false⟩, ⟨"d", 99, false⟩, ⟨"e", 6, true⟩] #[] ==
    { incidents := #[5] }
  && (({} : Record).after #[⟨"e", 4, true⟩] #[] true ⟨100, 0⟩).incidents == #[]
  && Record.parse? ({ incidents := #["a"], health := #[("h", ⟨100, 0⟩)] } : Record).json.render ==
    some { incidents := #["a"], health := #[("h", ⟨100, 0⟩)] }

end Hub.Desktop
