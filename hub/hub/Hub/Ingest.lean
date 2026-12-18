import Hub.Gateway
import Hub.Incidents
import Hub.Mappers
import Std.Sync.Mutex

/-!
One pass. Each read holds the store only while it writes, so the API answers while
the gateway reads; the linking runs also when the gateway is unreachable, so incidents still
resolve on time, and it stamps the time it holds the store at.
-/

namespace Hub.Ingest

open Hub.Sqlite Hub.Time

private def reread : Int := 5 * 60
private def defaultHorizon : Int := 7 * 86400
private def alertPage : Nat := 500
/-- The pages one walk of the sniffer reads in a pass; the rest waits as the horizon's do (plan D40). -/
def pageCap : Nat := 20
/-- A pass asks the gateway nothing this long after it began (plan D40). -/
def passDeadline : Int := 2 * 60

/-- A listed module, as far as it is a failure (plan D39). A batch tool's `idle` or `waiting` is none. -/
inductive Standing where
  | fine | degraded | down | unreachable
deriving BEq

structure Report where
  gateway : Option String := none
  reads : Nat := 0
  changed : Nat := 0
  closed : Nat := 0
  drops : Nat := 0
  failed : Array String := #[]
  unrated : Array String := #[]
  anchors : Option String := none
  incidents : Option String := none
  linking : Incidents.Linking := {}
  left : Nat := 0
  /-- The pass's `/overview`, the one the digest reads (D33). -/
  overview : Option Json := none
  /-- Each module the gateway lists and whether it is down. -/
  modules : Array (String × Bool) := #[]
  /-- Each module the gateway lists but the hub itself, and how it stands. -/
  standing : Array (String × Standing) := #[]
  /-- The modules whose read failed in this pass. -/
  unread : Array String := #[]
  /-- The modules whose ratings read has failed and not succeeded since. -/
  unratedSince : Array String := #[]
  /-- The overview answered and listed no module but the hub (plan D40); `gateway` says so too. -/
  noModules : Bool := false
  /-- The pass was at its deadline when its reads ended (plan D40). -/
  deadline : Bool := false
  /-- The modules whose open members this pass closed because the gateway no longer lists them. -/
  departed : Array String := #[]
  /-- The listed modules that declare findings the hub has no reader for, so never read. -/
  unmapped : Array String := #[]
  /-- The modules a read of which left findings out: ones that did not read, or pages past the cap. -/
  dropping : Array String := #[]

/-- Every read of the pass succeeded, or a module the pass has nothing to read of; what keeps a day's
evaluation (plan D39). -/
def Report.everyRead (r : Report) : Bool :=
  r.gateway.isNone && r.unread.isEmpty && r.unratedSince.isEmpty && r.anchors.isNone
    && r.standing.all (·.2 != .unreachable)

/-- Two-generation bounded set for deduplicating dropped-item keys without unbounded memory growth. -/
structure Counted where
  current : Std.HashSet UInt64 := {}
  previous : Std.HashSet UInt64 := {}

private def maxCountedGen : Nat := 5000

private def Counted.seen (c : Counted) (k : UInt64) : Bool :=
  c.current.contains k || c.previous.contains k

private def Counted.add (c : Counted) (k : UInt64) : Counted :=
  if c.current.size ≥ maxCountedGen then
    { current := ({} : Std.HashSet UInt64).insert k, previous := c.current }
  else
    { c with current := c.current.insert k }

structure Ingest where
  gateway : Gateway
  store : Std.Mutex Db
  journal : Store.Journal
  counted : IO.Ref Counted
  /-- A failed ratings read waits 5 minutes for its next try, and the passes between find no failure,
  so a module stays here until one succeeds. -/
  unrated : IO.Ref (Std.HashSet String)
  horizon : Int := defaultHorizon

private def Ingest.hold (i : Ingest) : Anchors.Holding :=
  fun _ k => i.store.atomically (do k (← get))

private def Ingest.count (i : Ingest) (dropped : Array Mappers.Dropped) : IO Nat :=
  i.counted.modifyGet fun counted =>
    dropped.foldl (init := (0, counted)) fun (n, counted) d =>
      if counted.seen d.key then (n, counted) else (n + 1, counted.add d.key)

def declares (module : Json) (read : String) : Bool :=
  (((module.field "read_commands").asArr?).getD #[]).any (·.asStr? == some read)

private def hasFindings (name : String) (module : Json) : Bool :=
  declares module "findings" && Mappers.hasFindingsMapper name

private def readName (name : String) (module : Json) : Option String :=
  if declares module "attention" then some "attention"
  else if hasFindings name module then some "findings"
  else none

/-- An overview that lists a module but the hub's own; one that lists none is a failure of the
gateway, never "every module read, nothing found" (plan D40). -/
def listsModules (overview : Json) : Bool :=
  (((overview.field "modules").asArr?).getD #[]).any fun m =>
    match (m.field "name").asStr? with
    | some name => name != Module.hub
    | none => false

/-- What `gateway` holds when the overview lists no module. -/
def noModules : String := "the gateway listed no modules"

private def Report.dropped (r : Report) (name : String) : Report :=
  if r.dropping.contains name then r else { r with dropping := r.dropping.push name }

/-- Whether the store holds the module's findings, so the digest counts them. -/
def readsFindings (name : String) (module : Json) : Bool :=
  name == Module.sniffer || (readName name module).isSome

/-- The manifest's code in lower case, else the table's. -/
def code (name : String) (module : Json) : String :=
  match (module.field "code").asStr? with
  | some c =>
    let c := c.toLower
    if !c.isEmpty && c.all (fun (ch : Char) => ch.isDigit || ch.isAlpha) then c else Module.codeOf name
  | none => Module.codeOf name

private def Ingest.mark (i : Ingest) (key stamp : String) (complete : Bool) : IO Unit :=
  i.hold _ fun db => Store.setCursor db key { status := "", readAt := stamp, complete }

private def paged (path : String) (cursor : Option String) : String :=
  match cursor with
  | some c => s!"{path}&cursor={encode c}"
  | none => path

private def ofExcept {α} (e : Except String α) : IO α :=
  match e with
  | .ok v => return v
  | .error why => throw (.userError why)

private partial def Ingest.readAttention (i : Ingest) (name : String) (report : IO.Ref Report) :
    IO Mappers.Read := do
  let base := s!"/m/{name}/read/attention"
  let rec go (cursor : Option String) (pages : Nat) (seen : Std.HashSet String)
      (allMembers : Array Member) (allDropped : Array Mappers.Dropped) : IO Mappers.Read := do
    let path := match cursor with
      | some c => s!"{base}?cursor={encode c}"
      | none => base
    let doc ← i.gateway.get path
    report.modify fun r => { r with reads := r.reads + 1 }
    let page ← ofExcept (Mappers.attention name doc)
    let members := allMembers ++ page.members
    let dropped := allDropped ++ page.dropped
    match page.next with
    | none =>
      return { members, dropped, complete := page.complete }
    | some next =>
      if seen.contains next || pages + 1 ≥ pageCap then
        report.modify (·.dropped name)
        return { members, dropped, complete := false }
      go (some next) (pages + 1) (seen.insert next) members dropped
  go none 0 {} #[] #[]

private def Ingest.batch (i : Ingest) (name : String) (module : Json) (now : Ts)
    (report : IO.Ref Report) : IO Unit := do
  let some which := readName name module | return
  let status := (module.field "status").serde.render
  let held ← i.hold _ (Store.cursor · name)
  let due :=
    match held with
    | none => true
    | some c =>
      c.status != status ||
        match Ts.parse? c.readAt with
        | none => true
        | some at' => now.nanos - at'.nanos ≥ reread * 1000000000
  if !due then return
  let read ←
    if which == "attention" then
      i.readAttention name report
    else do
      let doc ← i.gateway.get s!"/m/{name}/read/{which}"
      report.modify fun r => { r with reads := r.reads + 1 }
      ofExcept (Mappers.findings name doc)
  let drops ← i.count read.dropped
  report.modify fun r =>
    let r := { r with drops := r.drops + drops }
    if read.dropped.isEmpty then r else r.dropped name
  let rates := which == "attention" && hasFindings name module
  let ratings : Option Mappers.Ratings ←
    if rates then
      try
        let rated ← i.gateway.get s!"/m/{name}/read/findings"
        report.modify fun r => { r with reads := r.reads + 1 }
        let ratings ← ofExcept (Mappers.ratings name rated)
        i.unrated.modify (·.erase name)
        pure (some ratings)
      catch e =>
        report.modify fun r => { r with unrated := r.unrated.push s!"{name}: {e}" }
        i.unrated.modify (·.insert name)
        pure none
    else
      i.unrated.modify (·.erase name)
      pure none
  let stamp := now.show
  -- The replay's `install` mark is in the findings read: it joins the attention's member, and a
  -- member held with it keeps it while that read fails or leaves the record out (root row 67).
  let members := read.members.map fun m =>
    let m := { m with module := name }
    match (ratings.map (·.marks)).bind (·.find? (·.1 == m.uid)) with
    | some (_, run, case) =>
      if (Replay.held? m.entities).isSome then m
      else { m with entities := Replay.marked m.entities run case }
    | none => m
  let carry := if rates then some Replay.Case.install else none
  i.hold _ fun db => do
    let changed ← Store.upsert db members stamp carry
    report.modify fun r => { r with changed := r.changed + changed }
    if let some ratings := ratings then
      let byUid : Std.HashMap String Rated :=
        members.foldl (init := {}) fun acc m =>
          match m.rated with
          | some r => acc.insert m.uid r
          | none => acc
      let merged := ratings.rated.map fun (uid, r) =>
        match byUid[uid]? with
        | some a => (uid, { rule := r.rule.orElse (fun _ => a.rule),
                            label := r.label.orElse (fun _ => a.label) })
        | none => (uid, r)
      Store.rateMembers db name merged
    if read.complete && read.dropped.all (·.uid.isSome) then
      let listed : Std.HashSet String :=
        (read.members.map (·.uid) ++ read.dropped.filterMap (·.uid)).foldl
          (init := {}) (·.insert ·)
      let closed ← Store.closeMissing db name listed stamp
      report.modify fun r => { r with closed := r.closed + closed }
    Store.setCursor db name { status, readAt := stamp, complete := read.complete }

private partial def Ingest.alertProcesses (i : Ingest) (now : Ts) (new : Nat)
    (report : IO.Ref Report) : IO Unit := do
  let key := s!"{Module.sniffer}/attention"
  let held ← i.hold _ (Store.cursor · key)
  let readThrough := held.any (·.complete)
  if readThrough && new == 0 then return
  let stamp := now.show
  i.mark key stamp false
  let rec go (cursor : Option String) (pages : Nat) : IO Unit := do
    let path := paged s!"/m/{Module.sniffer}/api/attention?limit={alertPage}" cursor
    let some page ← i.gateway.get? path | return
    report.modify fun r => { r with reads := r.reads + 1 }
    let read ← ofExcept (Mappers.attention Module.sniffer page)
    let drops ← i.count read.dropped
    report.modify fun r =>
      let r := { r with drops := r.drops + drops }
      if read.dropped.isEmpty then r else r.dropped Module.sniffer
    let (stored, changed) ← i.hold _ (Store.keepAlertProcesses · read.members)
    let seenBefore := readThrough && changed == 0
    match (page.field "next_cursor").asStr? with
    | some next =>
      if stored == 0 || seenBefore then i.mark key stamp true
      else if pages + 1 ≥ pageCap then
        report.modify (·.dropped Module.sniffer)
        i.mark key stamp true
      else go (some next) (pages + 1)
    | none => i.mark key stamp true
  go none 0

private partial def Ingest.alerts (i : Ingest) (now : Ts) (report : IO.Ref Report) : IO Unit := do
  let held ← i.hold _ (Store.cursor · Module.sniffer)
  let readThrough := held.any (·.complete)
  let oldest := now.addSeconds (-i.horizon)
  let stamp := now.show
  i.mark Module.sniffer stamp false
  let rec go (cursor : Option String) (new pages : Nat) : IO Nat := do
    let path := paged s!"/m/{Module.sniffer}/api/alerts?status=all&limit={alertPage}" cursor
    let page ← i.gateway.get path
    report.modify fun r => { r with reads := r.reads + 1 }
    let read ← ofExcept (Mappers.snifferAlerts page)
    let drops ← i.count read.dropped
    report.modify fun r =>
      let r := { r with drops := r.drops + drops }
      if read.dropped.isEmpty then r else r.dropped Module.sniffer
    let pastHorizon := read.alerts.any (·.changed.nanos < oldest.nanos)
    let members := (read.alerts.filter (oldest.nanos ≤ ·.changed.nanos)).map (·.member)
    -- An alert's `fetch` mark comes from its process's launch, never from this read (root row 67).
    let changed ← i.hold _ (Store.upsert · members stamp (some .fetch))
    report.modify fun r => { r with changed := r.changed + changed }
    let new := new + changed
    let seenBefore := readThrough && changed == 0
    match read.next with
    | some next =>
      if pastHorizon || seenBefore then return new
      -- Past the cap the walk ends as at the horizon, read through, and the pass says so.
      else if pages + 1 ≥ pageCap then
        report.modify (·.dropped Module.sniffer)
        return new
      else go (some next) new (pages + 1)
    | none => return new
  let new ← go none 0 0
  i.mark Module.sniffer stamp true
  try
    i.alertProcesses now new report
  catch e =>
    report.modify fun r => { r with anchors := some s!"{Module.sniffer} attention: {e}" }

private def Ingest.read (i : Ingest) (overview : Json) (now : Ts) (report : IO.Ref Report) :
    IO Unit := do
  for module in ((overview.field "modules").asArr?).getD #[] do
    let some name := (module.field "name").asStr? | continue
    let unreachable := !(module.field "error").isNull
    let down := unreachable || ((module.field "status").field "state").asStr? == some "down"
    report.modify fun r => { r with modules := r.modules.push (name, down) }
    if name != Module.hub then
      let standing : Standing :=
        if unreachable then .unreachable
        else if down then .down
        else if ((module.field "status").field "state").asStr? == some "degraded" then .degraded
        else .fine
      report.modify fun r => { r with standing := r.standing.push (name, standing) }
    if unreachable then continue
    if name != Module.sniffer && declares module "findings" && (readName name module).isNone then
      report.modify fun r => { r with unmapped := r.unmapped.push name }
    try
      if name != Module.hub then
        let fixtureRecall := Recall.parseStatus? (module.field "status")
        i.hold _ (Store.setRecall · name fixtureRecall now.show)
      if name == Module.sniffer then i.alerts now report
      else i.batch name module now report
    catch e =>
      report.modify fun r => { r with
        failed := r.failed.push s!"{name}: {e}"
        unread := if name == Module.hub then r.unread else r.unread.push name }

private def registry (overview : Json) : List Link.RegistryEntry :=
  (((overview.field "modules").asArr?).getD #[]).toList.map fun m =>
    let name := ((m.field "name").asStr?).getD ""
    let validManifest := ((m.field "error").field "kind").asStr? != some "manifest"
    { name, validManifest }

def Ingest.pass (i : Ingest) : IO Report := do
  let report ← IO.mkRef ({} : Report)
  let now ← wholeNow
  let deadline := now.sec + passDeadline
  let i := { i with gateway := { i.gateway with deadline := some deadline } }
  let mut entries : List Link.RegistryEntry := []
  try
    let overview ← i.gateway.get "/overview"
    if listsModules overview then
      i.read overview now report
      let anchors ← Anchors.resolve i.hold i.gateway.sniffer now
      report.modify fun r => { r with anchors := anchors.orElse fun _ => r.anchors }
      entries := registry overview
      report.modify fun r => { r with overview := some overview }
    else
      report.modify fun r => { r with gateway := some noModules, noModules := true }
  catch e =>
    report.modify fun r => { r with gateway := some (toString e) }
  if (← Hub.Time.now).sec ≥ deadline then
    report.modify fun r => { r with deadline := true }
  let registered := entries
  i.hold _ fun db => do
    -- The clock once it holds the store, so the changes sort after every read and decision made
    -- while it read the gateway.
    let now ← wholeNow
    let closed ← EIO.toBaseIO (ε := IO.Error) (Incidents.closeDeparted db registered now)
    let linked ← EIO.toBaseIO (ε := IO.Error) do
      let linking ← Incidents.link db now
      report.modify fun r => { r with linking }
      i.journal.append db
    report.modify fun r =>
      match closed, linked with
      | .ok (left, departed), .ok _ => { r with left, departed, incidents := none }
      | .ok (left, departed), .error e => { r with left, departed, incidents := some (toString e) }
      | .error e, _ => { r with incidents := some (toString e) }
  -- Only a module still listed: one that left the registry has nothing left to read.
  let done ← report.get
  if done.gateway.isNone then
    let listed := done.standing.map (·.1)
    i.unrated.modify fun held =>
      held.fold (init := held) fun held name =>
        if listed.contains name then held else held.erase name
  let owed := (← i.unrated.get).toArray
  report.modify fun r => { r with unratedSince := owed.qsort (· < ·) }
  report.get

/-- Every module read again, the sniffer's alerts `days` back, for the rule keys and labels a store
from older stores lacks; nothing is linked. -/
def Ingest.reread (i : Ingest) (days : Int) : IO Report := do
  let i := { i with horizon := 86400 * max days 1 }
  let report ← IO.mkRef ({} : Report)
  let now ← wholeNow
  try
    i.hold _ Store.clearCursors
  catch e =>
    report.modify fun r => { r with incidents := some (toString e) }
    return ← report.get
  try
    let overview ← i.gateway.get "/overview"
    if listsModules overview then i.read overview now report
    else report.modify fun r => { r with gateway := some noModules, noModules := true }
  catch e =>
    report.modify fun r => { r with gateway := some (toString e) }
  report.get

end Hub.Ingest
