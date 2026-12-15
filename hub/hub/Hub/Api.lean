import Hub.Digest
import Hub.Health
import Hub.Incidents
import Hub.OpenApi
import Hub.Reads
import Hub.Routes
import Hub.Writes
import Safehouse.Contract
import Std.Http

/-!
The guard, the write token, the route table, the error words.
-/

namespace Hub.Api

open Hub.Sqlite Std.Http

@[extern "hub_build_version"] private opaque buildVersion : BaseIO String

structure App where
  db : Std.Mutex Db
  dbPath : System.FilePath
  /-- This process's start, what `/status` calls `since`. -/
  since : String
  /-- Built at the start, so the first `/openapi.json` costs nothing more than the rest. -/
  openapi : String
  writes : Writes.Writes
  journal : Store.Journal
  /-- What the last pass said; `none` before the first. -/
  health : IO.Ref Health.State

structure Reply where
  status : Status
  contentType : String
  body : String
  /-- What a refused method's answer says the route takes. -/
  allow : Option String := none
  /-- A refused write's `WWW-Authenticate: Bearer`. -/
  bearer : Bool := false

private def jsonType : String := "application/json"

private def json (status : Status) (j : Json) : Reply :=
  { status, contentType := jsonType, body := j.render }

private def error (status : Status) (message : String) : Reply :=
  json status (.obj #[("error", .str message)])

/-- The store's error goes to the log; the caller gets the same words as any store error. -/
private def reading (app : App) (k : Db → IO Reply) : IO Reply := do
  try
    app.db.atomically (do k (← get))
  catch e =>
    IO.eprintln s!"safehouse-hub-lean: read: {e}"
    return error .serviceUnavailable "the store is unavailable"

private def found (app : App) (k : Db → IO (Option Json)) (missing : String) : IO Reply :=
  reading app fun db => do
    match ← k db with
    | some doc => return json .ok doc
    | none => return error .notFound missing

private def refusable (app : App) (k : Db → IO (Except String Json)) : IO Reply :=
  reading app fun db => do
    match ← k db with
    | .ok doc => return json .ok doc
    | .error why => return error .badRequest why

/-! ## `/healthz`, `/status`, `/metrics` -/

private def members (db : Db) : IO Int := do
  return (← row? db "SELECT count(*) FROM members" #[] (·.int 0)).getD 0

private def openIncidents (db : Db) : IO Int := do
  return (← row? db s!"SELECT count(*) FROM incidents WHERE status_id IN {Ocsf.openStatuses}" #[] (·.int 0)).getD 0

private def events (db : Db) : IO (Int × Option String) := do
  let row ← row? db
    "SELECT count(*), (SELECT time FROM events ORDER BY seq DESC LIMIT 1) FROM events" #[]
    fun st => do return (← st.int 0, ← st.text? 1)
  return row.getD (0, none)

private def attempt {α} (k : IO α) : IO (Option α) := do
  try
    return some (← k)
  catch _ =>
    return none

private def storeBytes (app : App) : IO (Option Nat) :=
  attempt do return (← app.dbPath.metadata).byteSize.toNat

/-- 200 while the store reads, whatever the pass's age: `coverage` carries it, as `/status` does,
for a reader that holds no token. Uses a dedicated read-only WAL connection so `/healthz`
never blocks behind `app.db` during a write pass (row 46e). -/
private def healthz (app : App) : IO Reply := do
  let answers ← attempt do
    let db ← Store.openRead app.dbPath
    try
      discard <| (row? db "SELECT 1 FROM members LIMIT 1" #[] (·.int 0) : IO _)
    finally
      db.close
  let coverage := ("coverage", (← app.health.get).coverage (← Hub.Time.wholeNow))
  if answers.isSome then
    return json .ok (.obj #[("status", .str "ok"), coverage])
  return json .serviceUnavailable
    (.obj #[("status", .str "down"), ("reason", .str "store unreadable"), coverage])

private def status (app : App) : IO Reply := do
  let (held, opened, logged) ← app.db.atomically do
    let db ← get
    return (← attempt (members db), ← attempt (openIncidents db), ← attempt (events db))
  let bytes ← storeBytes app
  let health ← app.health.get
  let now ← Hub.Time.wholeNow
  let off ← app.writes.off
  let reasons : List String :=
    (if held.isNone then ["store unreadable"]
     else if health.noModules then ["gateway listed no modules"]
     else if health.gateway.isSome then ["gateway unreachable"]
     else [])
    ++ health.reasons now
    ++ (off.map (s!"writes off: {·}")).toList
  let reason : Array (String × Json) :=
    if reasons.isEmpty then #[] else #[("reason", .str ("; ".intercalate reasons))]
  return json .ok (.obj (#[
    ("contract_version", .str Safehouse.contractVersion), ("module", .str "safehouse-hub"),
    ("version", .str (← buildVersion)), ("state", .str (if reasons.isEmpty then "ok" else "degraded"))]
    ++ reason ++ #[
    ("since", .str app.since), ("last_event_time", .strOrNull (logged.bind (·.2))),
    ("counts", .obj #[("incidents_open", .intOrNull opened), ("members", .intOrNull held)]),
    ("drops", .intOrNull (health.drops.map Int.ofNat)), ("queue_depth", .null),
    ("store", .obj #[
      ("bytes", .intOrNull (bytes.map Int.ofNat)), ("events", .intOrNull (logged.map (·.1)))]),
    ("ai", .obj #[("mode", .str "off"), ("provider_state", .null), ("budget", .null)]),
    -- Last, where the core's `DaemonStatus` puts it; the Rust daemon has none (plan D40).
    ("coverage", health.coverage now)]))

private def metric (name kind help : String) (sample : Option String) : String :=
  s!"# HELP {name} {help}\n# TYPE {name} {kind}\n"
    ++ (match sample with | some s => s ++ "\n" | none => "")

private def metrics (app : App) : IO Reply := do
  let logged ← attempt <| app.db.atomically do events (← get)
  let bytes ← storeBytes app
  let refused := "\n".intercalate ((← app.writes.refused).map fun (why, n) =>
    s!"hub_writes_refused_total\{reason=\"{why.label}\"} {n}")
  let drops := (← app.health.get).drops
  let body :=
    metric "hub_build_info" "gauge" "Build information."
      (some s!"hub_build_info\{version=\"{← buildVersion}\",contract_version=\"{Safehouse.contractVersion}\"} 1")
    ++ metric "hub_events_total" "counter" "OCSF Incident Finding (2005) events written."
      (logged.map fun l => s!"hub_events_total\{class_uid=\"2005\"} {l.1}")
    ++ metric "hub_drops_total" "counter"
      "Module findings the ingest could not read; no sample before its first pass."
      (drops.map fun n => s!"hub_drops_total {n}")
    ++ metric "hub_writes_refused_total" "counter"
      "Writes refused without the write token since the start, by reason." (some refused)
    ++ metric "hub_store_bytes" "gauge" "Size of the store."
      (bytes.map fun b => s!"hub_store_bytes {b}")
  return { status := .ok, contentType := "text/plain; version=0.0.4", body }

/-! ## The request's text: percent-decoding and the query, as `form_urlencoded` reads it -/

private def hexVal (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else none

/-- `%XX` decoded where both digits are hex, left as it is elsewhere; `+` a space if `plus`. -/
private def percentDecode (text : String) (plus : Bool) : ByteArray := Id.run do
  let s := text.toUTF8
  let mut out := ByteArray.empty
  let mut i := 0
  while i < s.size do
    let b := s[i]!
    if b == 37 then
      match s[i + 1]?.bind hexVal, s[i + 2]?.bind hexVal with
      | some hi, some lo =>
        out := out.push (hi * 16 + lo)
        i := i + 3
        continue
      | _, _ => pure ()
    out := out.push (if plus && b == 43 then 32 else b)
    i := i + 1
  return out

/-- Lossy, as the Rust's query; a replaced byte reads as one no parameter accepts. -/
private def queryText (text : String) : String :=
  (String.fromUTF8? (percentDecode text true)).getD "\uFFFD"

private def queryPairs (query : String) : List (String × String) :=
  (query.splitOn "&").filterMap fun part =>
    if part.isEmpty then none else
    match part.splitOn "=" with
    | key :: rest => some (queryText key, queryText ("=".intercalate rest))
    | [] => none

/-- `str::parse::<u32>`. -/
private def parseU32 (text : String) : Option Nat :=
  let digits := if text.startsWith "+" then (text.drop 1).toString else text
  if digits.isEmpty || !digits.all Char.isDigit then none
  else digits.toNat?.bind fun n => if n < 2 ^ 32 then some n else none

private def parseList (pairs : List (String × String)) : Option Reads.ListQuery := do
  let mut q : Reads.ListQuery := {}
  let mut status := false
  for (key, value) in pairs do
    match key with
    | "status" =>
      if status then none
      status := true
      if value == "all" then q := { q with all := true }
      else if value != "open" then none
    | "since" =>
      if q.since.isSome then none
      q := { q with since := some value }
    | "cursor" =>
      if q.cursor.isSome then none
      q := { q with cursor := some value }
    | "limit" =>
      if q.limit.isSome then none
      q := { q with limit := some (← parseU32 value) }
    | _ => none
  return q

private def parsePage (pairs : List (String × String)) : Option Reads.PageQuery := do
  let mut q : Reads.PageQuery := {}
  for (key, value) in pairs do
    match key with
    | "cursor" =>
      if q.cursor.isSome then none
      q := { q with cursor := some value }
    | "limit" =>
      if q.limit.isSome then none
      q := { q with limit := some (← parseU32 value) }
    | _ => none
  return q

private def badQuery : Reply :=
  error .badRequest "an unknown or malformed query parameter"

/-- A path parameter, or axum's own refusal of one that is not UTF-8. -/
private def withParam (key raw : String) (k : String → IO Reply) : IO Reply :=
  match String.fromUTF8? (percentDecode raw false) with
  | some value => k value
  | none => return {
      status := .badRequest, contentType := "text/plain; charset=utf-8",
      body := s!"Invalid URL: Invalid UTF-8 in `{key}`" }

/-! ## Routes -/

private def validPort (p : String) : Bool :=
  !p.isEmpty && p.length ≤ 5 && p.all Char.isDigit &&
    (p.toNat?.any fun n => 1 ≤ n && n ≤ 65535 && toString n == p)

private def loopback (host : String) : Bool :=
  if host.startsWith "[" then
    match host.dropPrefix? "[::1]" with
    | some rest =>
      let tail := rest.toString
      tail.isEmpty || (tail.startsWith ":" && validPort (tail.drop 1).toString)
    | none => false
  else
    match host.splitOn ":" with
    | [name] => name == "127.0.0.1" || name == "localhost"
    | [name, port] => (name == "127.0.0.1" || name == "localhost") && validPort port
    | _ => false

#guard ["127.0.0.1", "127.0.0.1:7805", "localhost", "localhost:7805", "[::1]", "[::1]:7805"].all loopback
#guard !(["", "evil.example", "evil.example:7805", "127.0.0.2:7805", "[::1].evil.com",
  "[::1].evil.com:7805", "[::1]:evil", "[::1]:", "[::1]:70000", "[::1]:0", "[::1]:07805",
  "localhost:evil", "localhost:", "localhost:70000", "localhost:0", "127.0.0.1:evil",
  "127.0.0.1:7805:80", "::1", "::1:7805", "[::1]foo"].any loopback)

private def visible (c : Char) : Bool :=
  c == '\t' || (32 ≤ c.toNat && c.toNat ≤ 126)

private def isRead : Method → Bool
  | .get | .head => true
  | _ => false

/-! ## The decisions -/

private def decide (app : App) (uid : String) (decision : Incidents.Decision) : IO Reply := do
  try
    -- The clock once it holds the store.
    let outcome ← app.db.atomically do
      let now ← Time.wholeNow
      Incidents.decide (← get) app.journal uid decision now
    match outcome with
    | .ok status =>
      return json .ok (.obj #[("uid", .str uid), ("status_id", .int status)])
    | .error .notFound => return error .notFound "no such incident"
    | .error (.conflict why) => return error .conflict why
  catch e =>
    IO.eprintln s!"safehouse-hub: decision: {e}"
    return error .serviceUnavailable "the store is unavailable"

/-- One printable line of at most 200 characters, not an option and not a path's dot. -/
private def reasonOk (reason : String) : Bool :=
  let breaks (c : Char) :=
    c.toNat ≤ 0x1f || c.toNat == 0x7f || c.toNat == 0x85 || c.toNat == 0x2028 || c.toNat == 0x2029
  let n := reason.length
  1 ≤ n && n ≤ 200 && !reason.startsWith "-" && reason != "." && reason != ".."
    && !reason.any breaks

#guard ["fixed it", "é", "a-b", "...", ".x", "".pushn 'x' 200].all reasonOk
  && !(["", "-x", "a\nb", "tab\there", "del\x7f", "a\u0085b", "a\u2028b", ".", "..",
    "".pushn 'x' 201].any reasonOk)

/-! ## The route table (D33)

The router below, `safehouse-hub-lean routes`, and through it `scripts/check-routes.py`'s reading
of the API document, the manifest and the README, all read this one table. -/

abbrev Handler := App → Array String → String → IO Reply

private def param (params : Array String) (i : Nat) (key : String) (k : String → IO Reply) :
    IO Reply :=
  withParam key params[i]! k

def table : Array (Routes.Route Handler) := #[
  { verb := .get, path := "/healthz", operation := some "healthz",
    handler := fun app _ _ => healthz app },
  { verb := .get, path := "/status", operation := some "status",
    handler := fun app _ _ => status app },
  { verb := .get, path := "/metrics", operation := some "metrics",
    handler := fun app _ _ => metrics app },
  { verb := .get, path := "/openapi.json", operation := none,
    handler := fun app _ _ =>
      return { status := .ok, contentType := jsonType, body := app.openapi } },
  { verb := .get, path := "/incidents", operation := some "incidents", mcp := true,
    handler := fun app _ query =>
      match parseList (queryPairs query) with
      | none => return badQuery
      | some q => refusable app (Reads.incidents · q) },
  { verb := .get, path := "/incidents/{uid}", operation := some "incident", mcp := true,
    handler := fun app params _ =>
      param params 0 "uid" fun uid => found app (Reads.incident · uid) "no such incident" },
  { verb := .get, path := "/attention", operation := some "attention",
    handler := fun app _ query =>
      match parsePage (queryPairs query) with
      | none => return badQuery
      | some q => do
        let failures := (← app.health.get).attention (← Hub.Time.wholeNow)
        refusable app (Reads.attention · failures q) },
  { verb := .get, path := "/digests", operation := some "digests",
    handler := fun app _ _ => reading app fun db => return json .ok (← Digest.list db) },
  { verb := .get, path := "/digests/latest", operation := some "digest_latest", mcp := true,
    handler := fun app _ _ => found app Digest.latest "no digest yet" },
  { verb := .get, path := "/digests/{id}", operation := some "get_digest",
    handler := fun app params _ =>
      param params 0 "id" fun id => found app (Digest.get · id) "no such digest" },
  { verb := .get, path := "/evaluations", operation := some "evaluations",
    handler := fun app _ _ => reading app fun db => return json .ok (← Evaluate.list db) },
  { verb := .get, path := "/evaluations/latest", operation := some "evaluation_latest",
    handler := fun app _ _ => found app Evaluate.latest "no evaluation yet" },
  { verb := .get, path := "/evaluations/{day}", operation := some "get_evaluation",
    handler := fun app params _ =>
      param params 0 "day" fun day =>
        match Time.Day.parse? day with
        | none => return error .badRequest "not a day, YYYY-MM-DD"
        | some d => found app (Evaluate.day · d) "a day still to come" },
  { verb := .post, path := "/incidents/{uid}/ack", operation := some "ack",
    command := some { name := "ack", tier := "safe" },
    handler := fun app params _ =>
      param params 0 "uid" fun uid => decide app uid .ack },
  { verb := .post, path := "/incidents/{uid}/resolve/{reason}", operation := some "resolve",
    command := some { name := "resolve", tier := "confirm", inverse := some "reopen" },
    handler := fun app params _ =>
      param params 0 "uid" fun uid =>
        param params 1 "reason" fun reason =>
          if reasonOk reason then decide app uid (.resolve reason)
          else
            return error .badRequest
              "the reason is not one printable line of at most 200 characters" },
  { verb := .post, path := "/incidents/{uid}/reopen", operation := some "reopen",
    command := some { name := "reopen", tier := "safe" },
    handler := fun app params _ =>
      param params 0 "uid" fun uid => decide app uid .reopen }
]

/-- The table as `safehouse-hub-lean routes` prints it. -/
def routesJson : Json := Routes.toJson table

/-- `http://host/path` as `/path`: the path alone routes, and the guard reads the `Host` field. -/
private def originForm (target : String) : String :=
  if target.startsWith "/" then target
  else
    match target.splitOn "://" with
    | [_, rest] =>
      match rest.splitOn "/" with
      | _ :: path@(_ :: _) => "/" ++ "/".intercalate path
      | _ => "/"
    | _ => target

private def verbTakes : Routes.Verb → Method → Bool
  | .get, m => isRead m
  | .post, .post => true
  | .post, _ => false

/-- The one read answered without the token: the system dead-man probe reads it from UID 0
with no credential. -/
def openRead : String := "/healthz"

/-- Whether a peer running as kernel UID `peerUid` is permitted on `method` + `path`.
Own UID may access all routes (subject to `Origin`/`Host` and the write token); UID 0 may
probe `GET`/`HEAD /healthz` only; all other UIDs are refused. -/
def peerRouteAllowed (ownUid peerUid : Nat) (method : Method) (path : String) : Bool :=
  peerUid == ownUid || (peerUid == 0 && isRead method && path == openRead)

#guard peerRouteAllowed 999 999 .post "/incidents/inc-0000000000000001/ack"
  && peerRouteAllowed 999 0 .get "/healthz" && peerRouteAllowed 999 0 .head "/healthz"
#guard !peerRouteAllowed 999 0 .post "/healthz" && !peerRouteAllowed 999 0 .get "/status"
  && !peerRouteAllowed 999 1000 .get "/healthz"

/-- The layers: peer UID authorization, the Host/Origin guard (so nothing else answers a browser
or rebinding page and such a write is not counted), the write token (for every write, counted when
refused, and for every read except `/healthz`, not counted), then the route. A known path's refusal
of its method names what it takes in `allow`, whichever layer refused. -/
def answer (app : App) (ownUid peerUid : Nat) (method : Method) (target : String)
    (origin host : Option String) (authHeader : Option ByteArray) : IO Reply := do
  let (path, query) :=
    match (originForm target).splitOn "?" with
    | path :: rest => (path, "?".intercalate rest)
    | [] => (target, "")
  let found := Routes.find? table path
  let wrongMethod : Option String :=
    match found with
    | some (route, _) => if verbTakes route.verb method then none else some route.verb.allow
    | none => none
  let refuse (status : Status) (message : String) : Reply :=
    { error status message with allow := wrongMethod }
  if !peerRouteAllowed ownUid peerUid method path then
    return refuse .forbidden "peer uid is not authorized for this route"
  if origin.isSome then
    return refuse .forbidden "cross-origin requests are refused"
  match host with
  | none => return refuse .forbidden "only loopback hosts are served"
  | some host =>
    if !(host.all visible && loopback host) then
      return refuse .forbidden "only loopback hosts are served"
  if !isRead method then
    if let .error why ← app.writes.check authHeader then
      let message :=
        if why == .noToken then "writes are off: the hub has no write token"
        else "a write needs the write token"
      return { refuse .unauthorized message with bearer := true }
  else if path != openRead then
    if let .error why ← app.writes.checkRead authHeader then
      let message :=
        if why == .noToken then "reads are off: the hub has no write token"
        else "a read needs the write token"
      return { refuse .unauthorized message with bearer := true }
  match found with
  | none => return error .notFound "no such path"
  | some (route, params) =>
    if wrongMethod.isSome then return refuse .methodNotAllowed "method not allowed"
    route.handler app params query

end Hub.Api
