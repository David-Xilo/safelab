import Hub.Json
import Hub.Ocsf
import Hub.Sqlite
import Hub.Time

/-!
An incident's change as an OCSF Incident Finding (2005) event, the row it is kept
in, and the event log's uids. The event's text is what `serde_json` prints: keys sorted.
-/

namespace Hub.Events

open Hub.Sqlite Hub.Time

private def hexDigit (n : UInt8) : Char :=
  Char.ofNat (if n < 10 then 48 + n.toNat else 87 + n.toNat)

private def hex (bytes : List UInt8) : String :=
  String.ofList (bytes.flatMap fun (b : UInt8) => [hexDigit (b >>> 4), hexDigit (b &&& 15)])

@[extern "hub_random_bytes"] private opaque randomBytes (n : UInt32) : IO ByteArray

/-- A UUIDv7, the 32 digits only: the time in milliseconds, then random bits. -/
private def uuid7Digits (at' : Ts) : IO String := do
  let ms := at'.millis.toNat
  let random := (← randomBytes 10).toList
  let stamp : List UInt8 := (List.range 6).reverse.map fun i => (ms >>> (8 * i)).toUInt8
  let tail : List UInt8 := random.mapIdx fun i (b : UInt8) =>
    if i == 0 then (b &&& 0x0f) ||| 0x70
    else if i == 2 then (b &&& 0x3f) ||| 0x80
    else b
  return hex (stamp ++ tail)

private def dashed (digits : String) : String :=
  let part (from' to : Nat) := String.ofList ((digits.toList.drop from').take (to - from'))
  s!"{part 0 8}-{part 8 12}-{part 12 16}-{part 16 20}-{part 20 32}"

def newEventUid (at' : Ts) : IO String := do
  return dashed (← uuid7Digits at')

/-- `inc-` and the UUID's last 16 digits, as the Rust's. -/
def newIncidentUid (at' : Ts) : IO String := do
  let digits ← uuid7Digits at'
  return s!"inc-{String.ofList (digits.toList.drop 16)}"

/-! ## This machine, as core's `Device::this_host` -/

private def readTrimmed (path : String) : IO (Option String) := do
  try
    let text := (← IO.FS.readFile path).trimAscii.toString
    return if text.isEmpty then none else some text
  catch _ =>
    return none

private initialize cachedDevice : IO.Ref (Option Json) ← IO.mkRef none

def device : IO Json := do
  if let some d ← cachedDevice.get then return d
  let host := (← readTrimmed "/proc/sys/kernel/hostname").getD ""
  let optional (key : String) (v : Option String) : Array (String × Json) :=
    match v with
    | some text => #[(key, .str text)]
    | none => #[]
  let d : Json := .obj (#[("type_id", .int 0), ("hostname", .str host)]
    ++ optional "uid" (← readTrimmed "/etc/machine-id")
    ++ optional "boot_uid" (← readTrimmed "/proc/sys/kernel/random/boot_id"))
  cachedDevice.set (some d)
  return d

/-! ## The event -/

structure Snapshot where
  uid : String
  status : Int
  severity : Int
  title : String
  firstSeen : String
  lastSeen : String
  members : Array (String × String)

def Snapshot.load (db : Db) (uid : String) : IO Snapshot := do
  let members ← rows db "SELECT module, uid FROM links WHERE incident = ?1 ORDER BY rowid"
    #[.text uid] fun st => do return (← st.text 0, ← st.text 1)
  let some row ← row? db
      "SELECT status_id, severity_id, title, first_seen, last_seen FROM incidents WHERE uid = ?1"
      #[.text uid] (fun st => do
        return (← st.int 0, ← st.int 1, ← st.text 2, ← st.text 3, ← st.text 4))
    | throw (.userError "an incident's event names no incident")
  let (status, severity, title, firstSeen, lastSeen) := row
  return { uid, status, severity, title, firstSeen, lastSeen, members }

private def millisOf (text : String) : Int :=
  match Ts.parse? text with
  | some t => t.millis
  | none => 0

/-- The event, and its `metadata.uid`, the row's `uid`. `device` is `Events.device`'s answer. -/
def incident (activity : Int) (i : Snapshot) (change : String) (member reason : Option String)
    (now : Ts) (device : Json) : IO (Json × String) := do
  let eventUid ← newEventUid now
  let optional (key : String) (v : Option String) : Array (String × Json) :=
    match v with
    | some text => #[(key, .str text)]
    | none => #[]
  let hub : Json := .obj (#[("change", .str change)] ++ optional "member" member
    ++ optional "reason" reason)
  let product : Json := .obj #[
    ("name", .str "safehouse-hub"), ("vendor_name", .str "safehouse-hub"),
    ("version", .str "0.1.0")]
  let event : Json := .obj (#[
    ("activity_id", .int activity),
    ("category_uid", .int Ocsf.categoryFindings),
    ("class_uid", .int Ocsf.classIncident),
    ("type_uid", .int (Ocsf.classIncident * 100 + activity)),
    ("severity_id", .int i.severity),
    ("status_id", .int i.status),
    ("time", .int now.millis),
    ("time_dt", .str now.show),
    ("message", .str i.title),
    ("assignee_group", .obj #[("name", .str "operator")]),
    ("count", .int i.members.size),
    ("start_time", .int (millisOf i.firstSeen)),
    ("start_time_dt", .str i.firstSeen),
    ("end_time", .int (millisOf i.lastSeen)),
    ("end_time_dt", .str i.lastSeen),
    ("finding_info_list", .arr (i.members.map fun (module, uid) =>
      .obj #[("uid", .str uid), ("product", .obj #[("name", .str module)])])),
    ("metadata", .obj #[
      ("uid", .str eventUid),
      ("version", .str "1.9.0"),
      ("product", product),
      ("profiles", .arr #[.str "datetime", .str "host"]),
      ("correlation_uid", .str i.uid)]),
    ("device", device),
    ("unmapped", .obj #[("hub", hub)])]
    ++ (if change == "resolved" then optional "status_detail" reason else #[]))
  return (Json.sorted event, eventUid)

end Hub.Events
