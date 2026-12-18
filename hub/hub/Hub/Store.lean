import Hub.Member
import Hub.Ocsf
import Hub.Recall
import Hub.Replay
import Hub.Sqlite
import Hub.Time
import Safehouse.Contract
import Std.Data.HashSet

/-!
The store as `Store.open` leaves it, the event log beside it, and the writes of
the hub's own records. Each function takes the connection; whoever calls it holds the store.
-/

namespace Hub.Store

open Hub.Sqlite

/-- The migrations, in their order, so a store the Rust daemon built opens as it was;
then the Lean daemon's own. -/
def migrations : Array String := #[
  "CREATE TABLE members (
        module TEXT NOT NULL,
        uid TEXT NOT NULL,
        severity_id INTEGER,
        status_id INTEGER NOT NULL,
        first_seen TEXT NOT NULL,
        last_seen TEXT NOT NULL,
        count INTEGER,
        entities TEXT NOT NULL DEFAULT '[]',
        PRIMARY KEY (module, uid)
    );",
  "CREATE TABLE cursors (
        module TEXT PRIMARY KEY,
        status TEXT NOT NULL,
        read_at TEXT NOT NULL,
        complete INTEGER NOT NULL
    );",
  "CREATE TABLE incidents (
        uid TEXT PRIMARY KEY,
        status_id INTEGER NOT NULL,
        severity_id INTEGER NOT NULL,
        title TEXT NOT NULL,
        first_seen TEXT NOT NULL,
        last_seen TEXT NOT NULL,
        count INTEGER NOT NULL,
        opened_at TEXT NOT NULL,
        changed_at TEXT NOT NULL,
        quiet_since TEXT
    );
    CREATE TABLE links (
        module TEXT NOT NULL,
        uid TEXT NOT NULL,
        incident TEXT NOT NULL REFERENCES incidents (uid),
        reason TEXT NOT NULL,
        kind TEXT,
        id TEXT,
        anchor TEXT,
        PRIMARY KEY (module, uid)
    );
    CREATE INDEX links_incident ON links (incident);
    CREATE TABLE anchors (
        key TEXT PRIMARY KEY,
        kind TEXT NOT NULL,
        id TEXT NOT NULL,
        name TEXT,
        process TEXT
    );
    CREATE TABLE process_anchors (
        process TEXT PRIMARY KEY,
        anchor TEXT,
        checked_at TEXT NOT NULL
    );
    CREATE TABLE event_processes (
        event TEXT PRIMARY KEY,
        process TEXT,
        checked_at TEXT NOT NULL
    );
    CREATE TABLE events (
        seq INTEGER PRIMARY KEY,
        uid TEXT NOT NULL UNIQUE,
        incident TEXT NOT NULL,
        time TEXT NOT NULL,
        kind TEXT NOT NULL,
        member TEXT,
        reason TEXT,
        event TEXT NOT NULL,
        journaled INTEGER NOT NULL DEFAULT 0
    );
    CREATE INDEX events_incident ON events (incident, seq);
    CREATE TABLE waits (
        module TEXT NOT NULL,
        uid TEXT NOT NULL,
        since TEXT NOT NULL,
        PRIMARY KEY (module, uid)
    );",
  "CREATE TABLE alerts (
        seq INTEGER PRIMARY KEY,
        time TEXT NOT NULL,
        rule TEXT NOT NULL,
        subject TEXT NOT NULL,
        state TEXT NOT NULL,
        sent_at TEXT,
        title TEXT NOT NULL,
        priority INTEGER NOT NULL,
        message TEXT NOT NULL,
        view TEXT NOT NULL
    );
    CREATE INDEX alerts_subject ON alerts (rule, subject);
    CREATE INDEX alerts_state ON alerts (state);
    CREATE TABLE outages (
        subject TEXT PRIMARY KEY,
        since TEXT NOT NULL,
        seen TEXT NOT NULL,
        pushed INTEGER NOT NULL
    );",
  "ALTER TABLE members ADD COLUMN closed_at TEXT;
    UPDATE members SET closed_at = last_seen WHERE status_id NOT IN (1, 2);
    CREATE TABLE downtime (
        seq INTEGER PRIMARY KEY,
        subject TEXT NOT NULL,
        since TEXT NOT NULL,
        until TEXT NOT NULL,
        open INTEGER NOT NULL
    );
    CREATE INDEX downtime_subject ON downtime (subject, open);
    CREATE TABLE digests (
        id TEXT PRIMARY KEY,
        week_start TEXT NOT NULL,
        generated_at TEXT NOT NULL,
        doc TEXT NOT NULL
    );",
  "CREATE TABLE alert_processes (
        uid TEXT PRIMARY KEY,
        processes TEXT NOT NULL,
        last_seen TEXT,
        count INTEGER
    );",
  "CREATE TABLE explanations (
        incident TEXT PRIMARY KEY REFERENCES incidents (uid),
        model TEXT NOT NULL,
        mode TEXT NOT NULL,
        time TEXT NOT NULL,
        answer TEXT NOT NULL
    );",
  "ALTER TABLE members ADD COLUMN kind TEXT;",
  "ALTER TABLE members ADD COLUMN rule TEXT;
    ALTER TABLE members ADD COLUMN label TEXT;
    ALTER TABLE members ADD COLUMN read_at TEXT;
    ALTER TABLE members ADD COLUMN late INTEGER NOT NULL DEFAULT 0;
    CREATE INDEX members_first_seen ON members (first_seen);
    CREATE TABLE evaluations (
        day TEXT PRIMARY KEY,
        generated_at TEXT NOT NULL,
        doc TEXT NOT NULL
    );",
  "CREATE TABLE refused_writes (
        minute TEXT PRIMARY KEY,
        count INTEGER NOT NULL
    );",
  "CREATE INDEX members_status ON members (status_id);"
]

def schemaVersion : Int := migrations.size

private def version (db : Db) : IO Int := do
  match ← row? db "PRAGMA user_version" #[] (·.int 0) with
  | some v => return v
  | none => throw (.userError "the store has no schema version")

private def refuseUnknown (v : Int) : IO Unit := do
  if v < 0 || v > schemaVersion then
    throw (.userError
      s!"the store's schema {v} is not one this build knows (0 to {schemaVersion})")

private def migrate (db : Db) : IO Unit := do
  let v ← version db
  refuseUnknown v
  for h : i in [v.toNat:migrations.size] do
    db.exec s!"BEGIN IMMEDIATE; {migrations[i]'h.2.1} PRAGMA user_version = {i + 1}; COMMIT;"

/-- `path` exists, mode 0600. Created empty, so no moment shows anything to anyone else. -/
private def «private» (path : System.FilePath) : IO Unit := do
  (← IO.FS.Handle.mk path .append).flush
  IO.setAccessRights path { user := { read := true, write := true } }

/-- The store and the event log beside it, each mode 0600 from the moment it exists; a newer store
is refused (D2), an older one migrated. WAL mode lets readers run beside writes (row 46e). -/
def «open» (path : System.FilePath) : IO Db := do
  try «private» path
  catch e => throw (.userError s!"create the store: {e}")
  try «private» (path.withFileName "events.jsonl")
  catch e => throw (.userError s!"create the event log: {e}")
  let db ← Db.open path.toString (write := true)
  try
    db.exec "PRAGMA journal_mode = WAL"
    db.exec "PRAGMA foreign_keys = ON"
    migrate db
    return db
  catch e =>
    db.close
    throw (.userError s!"migrate the store: {e}")

/-- A separate read-only connection on the WAL store, never waiting on the writer's mutex. -/
def openRead (path : System.FilePath) : IO Db := do
  let db ← Db.open path.toString (write := false)
  try
    db.exec "PRAGMA query_only = ON"
    return db
  catch e =>
    db.close
    throw e

/-! ## The event log -/

/-- `events.jsonl`, read past a high-water mark held in memory (D33): the `events` rows after
`mark`, not every row, and the mark moves only past what the append wrote. A partial index would
need schema 11, and the undo's binary refuses a newer store (D2). Rotated at `Safehouse.logCapBytes`
keeping `Safehouse.logKeepFiles` files (row 46e). -/
structure Journal where
  path : System.FilePath
  mark : IO.Ref Int

/-- Every row is read once at the start, for what the last process left unwritten. -/
def Journal.open (db : Db) (dbPath : System.FilePath) : IO Journal := do
  let start ← row? db
    "SELECT coalesce((SELECT min(seq) - 1 FROM events WHERE journaled = 0),
                     (SELECT max(seq) FROM events), 0)"
    #[] (·.int 0)
  return { path := dbPath.withFileName "events.jsonl", mark := ← IO.mkRef (start.getD 0) }

private def rotatedPath (path : System.FilePath) (n : Nat) : System.FilePath :=
  if n == 0 then path else System.FilePath.mk s!"{path}.{n}"

private def rotateLog (path : System.FilePath) : IO Unit := do
  let keep := Safehouse.logKeepFiles
  let oldest := rotatedPath path keep
  if ← oldest.pathExists then
    IO.FS.removeFile oldest
  for offset in [:keep] do
    let k := keep - 1 - offset
    let src := rotatedPath path k
    if ← src.pathExists then
      IO.FS.rename src (rotatedPath path (k + 1))
  «private» path

def Journal.append (j : Journal) (db : Db) : IO Unit := do
  let pending ← (try
      rows db "SELECT seq, event FROM events WHERE seq > ?1 AND journaled = 0 ORDER BY seq"
        #[.ofInt (← j.mark.get)] fun st => do return (← st.int 0, ← st.text 1)
    catch e => throw (.userError s!"read the events: {e}"))
  let some (last, _) := pending.back? | return
  try
    let mut lines : Array String := #[]
    for (_, event) in pending do
      let some parsed := Json.parse? event
        | throw (.userError "an event is not JSON")
      lines := lines.push (parsed.serde.render ++ "\n")
    «private» j.path
    let mut curSize := (← j.path.metadata).byteSize.toNat
    let mut handle : Option IO.FS.Handle := none
    for line in lines do
      let lineBytes := line.utf8ByteSize
      if curSize > 0 && curSize + lineBytes > Safehouse.logCapBytes then
        if let some h := handle then
          h.flush
          handle := none
        rotateLog j.path
        curSize := 0
      let h ← match handle with
        | some h => pure h
        | none =>
          let h ← IO.FS.Handle.mk j.path .append
          handle := some h
          pure h
      h.putStr line
      curSize := curSize + lineBytes
    if let some h := handle then
      h.flush
  catch e => throw (.userError s!"append to the event log: {e}")
  j.mark.set last
  try
    execute db "UPDATE events SET journaled = 1 WHERE journaled = 0 AND seq <= ?1" #[.ofInt last]
  catch e => throw (.userError s!"mark the events: {e}")

/-! ## Members -/

structure Cursor where
  status : String
  readAt : String
  complete : Bool

private def rate (db : Db) (module uid : String) (r : Rated) : IO Unit :=
  execute db
    "UPDATE members SET rule = ?3, label = ?4
     WHERE module = ?1 AND uid = ?2 AND (rule IS NOT ?3 OR label IS NOT ?4)"
    #[.text module, .text uid, .text? r.rule, .text? r.label]

private def closedAt (held : Option Int) (status : Int) (last now : String)
    (heldClosed : Option String) : Option String :=
  if Ocsf.isOpen status then none
  else
    match held with
    | none => some last
    | some h =>
      if Ocsf.isOpen h then some now
      else heldClosed.orElse fun _ => some now

private structure Held where
  severity : Option Int
  status : Int
  first : String
  last : String
  count : Option Int
  entities : String
  closed : Option String
  kind : Option String

/-- Members as they read now; how many changed. `carry` is the replay's case whose mark this read
cannot give: a member held with it keeps it while its times are its run's (root row 67). -/
def upsert (db : Db) (members : Array Member) (now : String)
    (carry : Option Replay.Case := none) : IO Nat :=
  db.transaction (immediate := true) do
    let mut changed := 0
    for m in members do
      let held ← row? db
        "SELECT severity_id, status_id, first_seen, last_seen, count, entities, closed_at, kind
         FROM members WHERE module = ?1 AND uid = ?2"
        #[.text m.module, .text m.uid] fun st => do
          return ({ severity := ← st.int? 0, status := ← st.int 1, first := ← st.text 2,
                    last := ← st.text 3, count := ← st.int? 4, entities := ← st.text 5,
                    closed := ← st.text? 6, kind := ← st.text? 7 } : Held)
      let first := (m.firstSeen.orElse fun _ => held.map (·.first)).getD now
      let last := (m.lastSeen.orElse fun _ => held.map (·.last)).getD now
      let kept : Option (String × Replay.Case) := do
        let (run, case) ← Replay.held? (Entity.parseAll (← held).entities)
        if some case == carry && (Replay.held? m.entities).isNone
            && Replay.keeps run (some first) (some last) then some (run, case) else none
      let listed :=
        match kept with
        | some (run, case) => Replay.marked m.entities run case
        | none => m.entities
      let entities := (Json.arr (listed.map Entity.json)).render
      let same := held.any fun h =>
        h.severity == m.severity && h.status == m.status && h.first == first && h.last == last
          && h.count == m.count && h.entities == entities
      if same then
        if (held.bind (·.kind)) != m.kind then
          execute db "UPDATE members SET kind = ?3 WHERE module = ?1 AND uid = ?2"
            #[.text m.module, .text m.uid, .text? m.kind]
      else
        let closed := closedAt (held.map (·.status)) m.status last now (held.bind (·.closed))
        if held.isSome then
          execute db
            "UPDATE members SET severity_id = ?3, status_id = ?4, first_seen = ?5,
             last_seen = ?6, count = ?7, entities = ?8, closed_at = ?9, kind = ?10
             WHERE module = ?1 AND uid = ?2"
            #[.text m.module, .text m.uid, .int? m.severity, .ofInt m.status, .text first,
              .text last, .int? m.count, .text entities, .text? closed, .text? m.kind]
        else
          execute db
            "INSERT INTO members
             (module, uid, severity_id, status_id, first_seen, last_seen, count,
              entities, closed_at, kind, read_at)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11)"
            #[.text m.module, .text m.uid, .int? m.severity, .ofInt m.status, .text first,
              .text last, .int? m.count, .text entities, .text? closed, .text? m.kind, .text now]
        changed := changed + 1
      if let some r := m.rated then
        rate db m.module m.uid r
    return changed

def rateMembers (db : Db) (module : String) (rated : Array (String × Rated)) : IO Unit :=
  db.transaction (immediate := true) do
    for (uid, r) in rated do
      rate db module uid r

def closeMember (db : Db) (module uid at' : String) : IO Unit :=
  execute db
    s!"UPDATE members SET status_id = {Ocsf.statusResolved}, closed_at = ?3
       WHERE module = ?1 AND uid = ?2"
    #[.text module, .text uid, .text at']

/-- Open members a complete read no longer lists are closed; how many. -/
def closeMissing (db : Db) (module : String) (listed : Std.HashSet String) (now : String) :
    IO Nat :=
  db.transaction (immediate := true) do
    let opened ← rows db
      s!"SELECT uid FROM members WHERE module = ?1 AND status_id IN {Ocsf.openStatuses}"
      #[.text module] (·.text 0)
    let mut closed := 0
    for uid in opened do
      if !listed.contains uid then
        closeMember db module uid now
        closed := closed + 1
    return closed

/-- The sniffer's attention read, the processes each of its alerts names: how many are members
here, and how many of those changed. -/
def keepAlertProcesses (db : Db) (items : Array Member) : IO (Nat × Nat) :=
  db.transaction (immediate := true) do
    let mut held := 0
    let mut changed := 0
    for m in items do
      let member ← row? db "SELECT 1 FROM members WHERE module = ?1 AND uid = ?2"
        #[.text m.module, .text m.uid] (·.int 0)
      if member.isNone then continue
      held := held + 1
      let processes := (Json.arr ((Entity.ids m.entities "process").map .str)).render
      let kept ← row? db
        "SELECT processes, last_seen, count FROM alert_processes WHERE uid = ?1"
        #[.text m.uid] fun st => do return (← st.text 0, ← st.text? 1, ← st.int? 2)
      if kept == some (processes, m.lastSeen, m.count) then continue
      execute db
        "INSERT OR REPLACE INTO alert_processes (uid, processes, last_seen, count)
         VALUES (?1, ?2, ?3, ?4)"
        #[.text m.uid, .text processes, .text? m.lastSeen, .int? m.count]
      changed := changed + 1
    return (held, changed)

/-- Refused writes by the minute; a year and a bit is kept. -/
def addRefused (db : Db) (at' : Time.Ts) (n : Nat) : IO Unit :=
  let minute : Time.Ts := { sec := at'.sec - at'.sec % 60 }
  let forget := minute.addSeconds (-(400 * 86400))
  db.transaction (immediate := true) do
    execute db
      "INSERT INTO refused_writes (minute, count) VALUES (?1, ?2)
       ON CONFLICT (minute) DO UPDATE SET count = count + excluded.count"
      #[.text minute.show, .ofNat n]
    execute db "DELETE FROM refused_writes WHERE minute < ?1" #[.text forget.show]

def cursor (db : Db) (module : String) : IO (Option Cursor) :=
  row? db "SELECT status, read_at, complete FROM cursors WHERE module = ?1" #[.text module]
    fun st => do
      return { status := ← st.text 0, readAt := ← st.text 1, complete := (← st.int 2) != 0 }

/-- Every cursor: its key, the time of its read and whether that read finished. -/
def cursors (db : Db) : IO (Array (String × String × Bool)) :=
  rows db "SELECT module, read_at, complete FROM cursors" #[]
    fun st => do return (← st.text 0, ← st.text 1, (← st.int 2) != 0)

def clearCursors (db : Db) : IO Unit :=
  execute db "DELETE FROM cursors" #[]

def setCursor (db : Db) (module : String) (c : Cursor) : IO Unit :=
  execute db
    "INSERT OR REPLACE INTO cursors (module, status, read_at, complete)
     VALUES (?1, ?2, ?3, ?4)"
    #[.text module, .text c.status, .text c.readAt, .ofNat (if c.complete then 1 else 0)]

/-- Prefix in `cursors` for per-module synthetic fixture recall rows (`recall/<module>`), kept
alongside `departing/<module>` so restarts and one-shot `ingest` / `check` runs share recall state
without bumping SQLite schema version 11. `Health.seed` ignores keys containing `/`. -/
def recallPrefix : String := "recall/"

/-- Persists validated `fixture_recall` rows for `module` under `cursors` (`recall/<module>`),
clearing any stored row when absent, empty, or invalid (fail-closed). Writes only on change. -/
def setRecall (db : Db) (module : String) (rows : Option (Array Recall.Entry)) (now : String) :
    IO Unit := do
  if module.isEmpty || module.contains '/' then return
  let key := recallPrefix ++ module
  let held ← row? db "SELECT status FROM cursors WHERE module = ?1" #[.text key] (·.text 0)
  match rows with
  | some entries =>
    if entries.isEmpty then
      if held.isSome then
        execute db "DELETE FROM cursors WHERE module = ?1" #[.text key]
    else
      let encoded := Recall.render entries
      if held != some encoded then
        execute db
          "INSERT OR REPLACE INTO cursors (module, status, read_at, complete)
           VALUES (?1, ?2, ?3, 1)"
          #[.text key, .text encoded, .text now]
  | none =>
    if held.isSome then
      execute db "DELETE FROM cursors WHERE module = ?1" #[.text key]

def deleteRecall (db : Db) (module : String) : IO Unit := do
  if module.isEmpty || module.contains '/' then return
  execute db "DELETE FROM cursors WHERE module = ?1" #[.text (recallPrefix ++ module)]

/-- All stored `(module, json)` fixture-recall rows from `cursors`. -/
def recalls (db : Db) : IO (Array (String × String)) := do
  let found ← rows db "SELECT module, status FROM cursors WHERE module GLOB 'recall/*'" #[]
    fun st => do return (← st.text 0, ← st.text 1)
  return found.map fun (key, status) => ((key.drop recallPrefix.length).toString, status)

/-- Module names that currently hold a stored `recall/<module>` row in `cursors`. -/
def recallModules (db : Db) : IO (Array String) := do
  let found ← rows db "SELECT module FROM cursors WHERE module GLOB 'recall/*' ORDER BY module" #[]
    (·.text 0)
  return found.map fun key => (key.drop recallPrefix.length).toString

end Hub.Store
