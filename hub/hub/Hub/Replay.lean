import Hub.Member
import Hub.Ocsf
import Hub.Sqlite
import Hub.Time

/-!
The weekly replay's marker. The replay plants four
harmless cases, one per sensor, each named `safehouse-test-replay-<run>`. A finding that carries the
marker gets a mark, an entity of kind `replay` whose id is the run and the case; a marked finding
opens no incident, and the evaluation counts a run's cases fired or missed.

The mark is the hub's own: a module's entity of this kind is dropped at the read. What is read for
the marker and not kept: an attention item's `labels`, a findings record's `requested` and a
launch's command line, which is captured data and leaves only the run's time here.
-/

namespace Hub.Replay

open Hub.Sqlite Hub.Time

/-- What every marker starts with; the run follows. -/
def lead : String := "safehouse-test-replay-"

/-- The kind of a mark, and of the anchor a marked launch gets. -/
def kind : String := "replay"

/-- A run's start, from its 16 bytes `YYYYMMDDTHHMMSSZ`, a real UTC time. -/
def runTime? (run : String) : Option Ts := do
  let c := run.toList
  let digits (from' n : Nat) : Option String :=
    let part := (c.drop from').take n
    if part.length == n && part.all Char.isDigit then some (String.ofList part) else none
  if c.length != 16 || c[8]? != some 'T' || c[15]? != some 'Z' then none
  let text := s!"{← digits 0 4}-{← digits 4 2}-{← digits 6 2}T{← digits 9 2}:{← digits 11 2}:{← digits 13 2}Z"
  let at' ← Ts.parse? text
  -- A second of 60 reads as 59: only a time that shows as it was written is a run.
  if at'.show == text then some at' else none

/-- The marker at the start of `text`: its run, and what follows it. -/
def leading? (text : List Char) : Option (String × List Char) := do
  if !lead.toList.isPrefixOf text then none
  let rest := text.drop lead.length
  let run := String.ofList (rest.take 16)
  let _ ← runTime? run
  return (run, rest.drop 16)

/-- The run when `text` is the marker and nothing else. -/
def exact? (text : String) : Option String :=
  match leading? text.toList with
  | some (run, []) => some run
  | _ => none

/-- The four cases, each its sensor's. -/
inductive Case where
  | unit | fetch | install | secret
deriving BEq, Inhabited

def Case.all : Array Case := #[.unit, .fetch, .install, .secret]

def Case.id : Case → String
  | .unit => "unit"
  | .fetch => "fetch"
  | .install => "install"
  | .secret => "secret"

def Case.ofId? (id : String) : Option Case :=
  Case.all.find? (·.id == id)

/-- The module whose finding carries the case. -/
def Case.module : Case → String
  | .unit => "persist-watch"
  | .fetch => "traffic-sniffer"
  | .install => "pkg-guard"
  | .secret => "secret-hygiene"

/-- A member's mark. -/
def entity (run : String) (case : Case) : Entity :=
  { kind, id := s!"{run}/{case.id}" }

/-- The mark among a member's entities: its run and case. -/
def held? (entities : Array Entity) : Option (String × Case) :=
  entities.findSome? fun e =>
    if e.kind != kind then none else
    match e.id.splitOn "/" with
    | [run, case] => do
      let _ ← runTime? run
      return (run, ← Case.ofId? case)
    | _ => none

/-- The entities with no mark: a module's own entity of the kind never counts as one. -/
def without (entities : Array Entity) : Array Entity :=
  entities.filter (·.kind != kind)

/-- The entities with this mark and no other, the mark last. -/
def marked (entities : Array Entity) (run : String) (case : Case) : Array Entity :=
  (without entities).push (entity run case)

/-- What a marked member's `entities` column holds, as SQL on `column`. `GLOB` reads case as it is,
and a module's text cannot hold the pattern: a `"` inside an id is stored as `\"`. -/
def markedSql (column : String) : String :=
  s!"{column} GLOB '*\{\"kind\":\"{kind}\",\"id\":\"*'"

private def paths (entities : Array Entity) : Array String :=
  Entity.ids entities "file"

/-- `unit`: a `file` entity whose file name starts with the marker, on an item its module labelled
`test` and nothing else. The module judges the writer, so the name alone is not the mark. -/
def unit? (entities : Array Entity) (labels : Json) : Option String :=
  let test :=
    match labels.asArr? with
    | some #[word] => word.asStr? == some "test"
    | _ => false
  if !test then none else
  (paths entities).findSome? fun path =>
    ((path.splitOn "/").getLast?.bind fun name => leading? name.toList).map (·.1)

/-- `secret`: a `file` entity one part of whose path is the marker. -/
def secret? (entities : Array Entity) : Option String :=
  (paths entities).findSome? fun path => (path.splitOn "/").findSome? exact?

/-- `install`: the version the install asked for is `0.0.0-` and the marker. -/
def install? (requested : String) : Option String :=
  let before := "0.0.0-".toList
  let text := requested.toList
  if before.isPrefixOf text then exact? (String.ofList (text.drop before.length)) else none

/-- A case with no finding this long after its run is missed: the replay's 30 minutes and the 5 the
hub waits between two reads of a module. A finding first seen later is not that run's. -/
def caseAfter : Int := 35 * 60
/-- How long before its run's time a finding may be first seen: both clocks are this machine's. -/
def early : Int := 60

/-- Whether a time is in its run's window, from `early` before the run's time to `caseAfter` after.
The marker's shape can be copied (root row 47d): a copy hides nothing first seen outside the window
of the time it names, so none dated ahead and none kept for later (plan D44). -/
def timelyAt (run : String) (at' : Ts) : Bool :=
  (runTime? run).any fun start => start.sec - early ≤ at'.sec && at'.sec ≤ start.sec + caseAfter

/-- The same on a time as a module gave it; no time is not in the window. -/
def timely (run : String) (seen : Option String) : Bool :=
  (seen.bind Ts.parse?).any (timelyAt run)

/-- Whether a finding is its run's: first and last seen in the run's window. One that is seen
again after it, a second install of the same version or an alert still raised, is an ordinary
finding from then on. -/
def keepsAt (run : String) (first last : Ts) : Bool :=
  timelyAt run first && timelyAt run last

/-- The same on the times as a module gave them; a finding with no last time is judged on its first. -/
def keeps (run : String) (first last : Option String) : Bool :=
  timely run first && (last.isNone || timely run last)

/-- The mark an attention item of `module` seen from `first` to `last` carries, if any. -/
def attention? (module : String) (entities : Array Entity) (labels : Json)
    (first last : Option String) : Option Entity :=
  let found : Option (String × Case) :=
    if module == Case.unit.module then (unit? entities labels).map (·, .unit)
    else if module == Case.secret.module then (secret? entities).map (·, .secret)
    else none
  (found.filter fun (run, _) => keeps run first last).map fun (run, case) => entity run case

private def eat (word : String) (text : List Char) : Option (List Char) :=
  if word.toList.isPrefixOf text then some (text.drop word.length) else none

private def sameRun (run : String) (text : List Char) : Option (List Char) := do
  let (found, rest) ← leading? text
  if found == run then some rest else none

/-- `fetch`: the run when the command line is the replay's whole fetch and nothing else, a script
of the marker's own name from a port of `127.0.0.1` into a folder the replay made under `/tmp`, then
run. The line is captured data: the answer is kept, never the line. -/
def fetch? (line : String) : Option String := do
  let text ← eat ("/bin/sh -c /usr/bin/curl -q -s --noproxy 127.0.0.1 --proto =http --max-time 10 " ++
    "-o /tmp/") line.toList
  let (run, text) ← leading? text
  let text ← eat "-" text
  let folder := text.take 8
  if folder.length != 8 || !folder.all (fun c => c.isLower || c.isDigit || c == '_') then none
  let text ← eat "/fetched.sh http://127.0.0.1:" (text.drop 8)
  let port := text.takeWhile Char.isDigit
  if port.isEmpty || port.length > 5 || port.head? == some '0' then none
  if (String.ofList port).toNat?.all (· > 65535) then none
  let text ← eat "/" (text.drop port.length)
  let text ← sameRun run text
  let text ← eat ".sh && /bin/sh /tmp/" text
  let text ← sameRun run text
  let text ← eat ("-" ++ String.ofList folder ++ "/fetched.sh") text
  if text.isEmpty then some run else none

/-- Allowed executable paths for the weekly replay's fetch shell (`/bin/sh` or its distro target). -/
def fetchShells : Array String := #["/bin/sh", "/usr/bin/sh", "/usr/bin/dash"]

private def notTrueFlag (e : Json) (ptr : String) : Bool :=
  match e.ptr? ptr with
  | none | some .null | some (.bool false) => true
  | _ => false

/-- The replay run of a sniffer process's launch events: requires a single non-agent launch of an
allowed shell binary whose path was neither truncated nor relative, with the exact replay command
line inside the run's time window (plan D44, row 167). -/
def fetchLaunch? (launches : Array Json) : Option String := do
  if launches.size != 1 then none
  let e := launches[0]!
  if e.strAt? "/unmapped/sniff/origin" == some "agent" then none
  let exe ← e.strAt? "/process/file/path"
  if !fetchShells.contains exe then none
  if !notTrueFlag e "/unmapped/sniff/path_truncated" then none
  if !notTrueFlag e "/unmapped/sniff/path_relative" then none
  let run ← (e.strAt? "/process/cmd_line").bind fetch?
  let ms ← (e.ptr? "/time").bind Json.asI64?
  if timelyAt run { sec := ms / 1000 } then some run else none

/-- The two traffic-sniffer Download-and-Execute rule UIDs the weekly replay's `fetch` case triggers.
Only sniffer alerts from these rules may take a `fetch` mark (row 167). -/
def fetchRuleUids : Array String := #[
  "a2d9e2f3-0f43-4c7a-bcd9-9acfc0d723aa",
  "8c64345d-62a9-4a62-9754-8a1e72c9b301"
]

def isFetchRule (rule : Option String) : Bool :=
  rule.any fetchRuleUids.contains

/-- The key of the anchor a marked launch gets. It anchors no incident: the linking reads it as the
`fetch` mark of the sniffer's alert on that process. -/
def anchorKey (run : String) : String := s!"{kind}:{run}"

def anchorRun? (key : String) : Option String :=
  match key.splitOn ":" with
  | [word, run] => if word == kind && (runTime? run).isSome then some run else none
  | _ => none

/-- A member the linking found on the replay's launch gets its mark, and waits for nothing. -/
def mark (db : Db) (module uid : String) (entities : Array Entity) (run : String) (case : Case) :
    IO Unit := do
  execute db "UPDATE members SET entities = ?3 WHERE module = ?1 AND uid = ?2"
    #[.text module, .text uid, .text (Json.arr ((marked entities run case).map Entity.json)).render]
  execute db "DELETE FROM waits WHERE module = ?1 AND uid = ?2" #[.text module, .text uid]

/-- Every mark the store holds: its run, and the case it says fired. A mark counts on its case's
module only. `fetch` fired only at High or above, the severity of the rule the case is for: a lesser
notice about the same launch is kept off the page and names its run with no case, so the run shows
and the rule reads missed. -/
def marks (db : Db) : IO (Array (String × Option Case)) := do
  let found ← rows db
    s!"SELECT module, entities, severity_id FROM members WHERE {markedSql "entities"}"
    #[] fun st => do return (← st.text 0, ← st.text 1, ← st.int? 2)
  return found.filterMap fun (module, entities, severity) => do
    let (run, case) ← held? (Entity.parseAll entities)
    if case.module != module then none
    if case == .fetch && !severity.any (fun s => Ocsf.severityHigh ≤ s && s ≤ Ocsf.severityFatal) then
      return (run, none)
    return (run, some case)

/-! ## A run's count -/

/-- A run whose 35 minutes ended, and its cases. -/
structure Counted where
  run : String
  fired : Array Case
  missed : Array Case
deriving BEq

def Counted.json (c : Counted) : Json :=
  .obj #[
    ("run", .str c.run), ("fired", .arr (c.fired.map (.str ·.id))),
    ("missed", .arr (c.missed.map (.str ·.id)))]

/-- The newest run and its cases, at a time. `run` is none when a week passed with no run.
`others` are the other runs whose 35 minutes ended in the day, oldest first: a run is judged in the
evaluation of that day whatever run came after it, so a copied marker with a newer run after it on
its day still shows as a run of its own. -/
structure Standing where
  run : Option String
  fired : Array Case
  missed : Array Case
  others : Array Counted := #[]
deriving BEq

def Standing.json (s : Standing) : Json :=
  .obj #[
    ("run", .strOrNull s.run), ("fired", .arr (s.fired.map (.str ·.id))),
    ("missed", .arr (s.missed.map (.str ·.id))), ("others", .arr (s.others.map (·.json)))]

/-- Every case a run of the count missed, the newest's or another's, each once. -/
def Standing.missing (s : Standing) : Array Case :=
  Case.all.filter fun c => s.missed.contains c || s.others.any (·.missed.contains c)

/-- A day's count looks this many UTC days back, the day itself among them: a weekly run and the
day a missed one has to be caught up (plan D45). -/
def windowDays : Int := 8
/-- With no run this long, the replay is taken as removed and nothing is counted (plan D46). -/
def offAfter : Int := 28 * 86400

/-- Where the window of the day that starts at `day` starts. -/
def windowStart (day : Ts) : Ts := day.addSeconds (-(windowDays - 1) * 86400)

/-- The count at `at'`, in the day that starts at `day`, from the marks the store holds: the newest
run in the day's window through `at'` and its cases, or no run and four missed when there is none.
None before the first run and four weeks after the last: the replay is on from its first marked
finding (plan D46). `settled` is a day that ended: it counts only a run it can judge, one
`caseAfter` old at `at'`, so a run in a day's last 35 minutes is the next day's and no day is kept
with a run not yet judged. Every other run whose `caseAfter` ended in the day, after its start and
by `at'`, is among `others` with what it missed: each run is judged in one day's evaluation. -/
def standing (marks : Array (String × Option Case)) (day at' : Ts) (settled : Bool := false) :
    Option Standing := do
  let age : Int := if settled then caseAfter else 0
  let times := marks.filterMap fun (run, _) => (runTime? run).map (·.sec, run)
  let (last, run) ← times.foldl (init := none) fun best r =>
    if r.1 + age > at'.sec then best else
    match best with
    | some b => if b.1 < r.1 then some r else some b
    | none => some r
  if at'.sec ≥ last + offAfter then none
  if last < (windowStart day).sec then return { run := none, fired := #[], missed := Case.all }
  let firedBy (run : String) : Array Case :=
    Case.all.filter fun c => marks.any fun (r, case) => r == run && case == some c
  let fired := firedBy run
  let missed := if at'.sec ≥ last + caseAfter then Case.all.filter (!fired.contains ·) else #[]
  let judged := times.foldl (init := #[]) fun all (t, r) =>
    if r == run || t + caseAfter ≤ day.sec || t + caseAfter > at'.sec || all.any (·.2 == r) then all
    else all.push (t, r)
  let others := (judged.qsort fun a b => a.1 < b.1).map fun (_, r) =>
    let fired := firedBy r
    { run := r, fired, missed := Case.all.filter (!fired.contains ·) : Counted }
  return { run := some run, fired, missed, others }

/-- A kept evaluation's count, as `Standing.json` wrote it. A case it does not know is left out. -/
def Standing.read? (j : Json) : Option Standing := do
  let cases (of : Json) (key : String) : Option (Array Case) := do
    let all ← (← of.get? key).asArr?
    return all.filterMap fun c => c.asStr?.bind Case.ofId?
  let run ← j.get? "run"
  if !run.isNull && run.asStr?.isNone then none
  -- A record kept without the key held no other run.
  let others ← match j.get? "others" with
    | none => some #[]
    | some all => do
      (← all.asArr?).mapM fun o => do
        return { run := ← (← o.get? "run").asStr?, fired := ← cases o "fired",
                 missed := ← cases o "missed" : Counted }
  return { run := run.asStr?, fired := ← cases j "fired", missed := ← cases j "missed", others }

/-! ## Synthetic cases only: no line here was captured. -/

private def run0 : String := "20261125T160000Z"
private def marker0 : String := lead ++ run0
private def line0 (tail : String := "") (host : String := "127.0.0.1") (port : String := "40123")
    (second : String := marker0) (folder : String := "ab3_x9zq") : String :=
  s!"/bin/sh -c /usr/bin/curl -q -s --noproxy 127.0.0.1 --proto =http --max-time 10 -o /tmp/{marker0}-ab3_x9zq/fetched.sh http://{host}:{port}/{second}.sh && /bin/sh /tmp/{marker0}-{folder}/fetched.sh{tail}"

#guard (runTime? run0).map (·.show) == some "2026-11-25T16:00:00Z"
  && ["", "20261125T160000", "20261125 160000Z", "20261325T160000Z", "20260230T160000Z",
    "20261125T250000Z", "20261125T160060Z", "2026112５T160000Z", "20261125t160000z",
    "20261125T160000Z "].all (fun run => (runTime? run).isNone)
  && exact? marker0 == some run0
  && [marker0 ++ "x", "x" ++ marker0, "safehouse-test-replay-",
    "SAFEHOUSE-TEST-REPLAY-20261125T160000Z"].all fun s => (exact? s).isNone

private def seen0 : Option String := some "2026-11-25T16:00:05Z"
private def file (path : String) : Array Entity := #[{ kind := "file", id := path }]
private def test : Json := .arr #[.str "test"]

#guard unit? (file s!"/home/user/.config/systemd/user/{marker0}.service") test == some run0
  && (unit? (file s!"/home/user/.config/systemd/user/{marker0}.service") (.arr #[.str "test", .str "real"])).isNone
  && (unit? (file s!"/home/user/{marker0}/other.service") test).isNone
  && (unit? (file s!"/home/user/.config/systemd/user/x-{marker0}.service") test).isNone
  && (unit? #[{ kind := "process", id := s!"{marker0}.service" }] test).isNone
  && secret? (file s!"/home/user/.config/{marker0}/token.env") == some run0
  && (secret? (file s!"/home/user/.config/{marker0}-old/token.env")).isNone
  && (secret? (file s!"/home/user/.config/x{marker0}/token.env")).isNone
  && install? s!"0.0.0-{marker0}" == some run0
  && [s!"1.0.0-{marker0}", s!"0.0.0-{marker0}.1", marker0].all fun s => (install? s).isNone
#guard attention? "persist-watch" (file s!"/u/{marker0}.service") test seen0 seen0 == some (entity run0 .unit)
  && attention? "secret-hygiene" (file s!"/c/{marker0}/token.env") .null seen0 none == some (entity run0 .secret)
  && (attention? "pkg-guard" (file s!"/c/{marker0}/token.env") test seen0 seen0).isNone
  && (attention? "secret-hygiene" (file s!"/u/{marker0}.service") test seen0 seen0).isNone
  && (attention? "persist-watch" (file s!"/u/{marker0}.service") test none none).isNone
  && (attention? "secret-hygiene" (file s!"/c/{marker0}/token.env") .null (some "2026-11-25T16:35:01Z") none).isNone
  && (attention? "secret-hygiene" (file s!"/c/{marker0}/token.env") .null (some "2026-11-25T15:58:59Z") none).isNone
  && (attention? "secret-hygiene" (file s!"/c/{marker0}/token.env") .null seen0 (some "2026-11-25T16:35:01Z")).isNone

#guard [line0, line0 (port := "9"), line0 (port := "65535")].all fun s => fetch? s == some run0
#guard [line0 (host := "198.51.100.7"), line0 (host := "127.0.0.1.example"),
  line0 (tail := "; /bin/sh /tmp/other.sh"), line0 (tail := " "),
  line0 (second := lead ++ "20261126T160000Z"), line0 (folder := "ab3_x9zr"),
  line0 (folder := "../../ab"), line0 (port := ""), line0 (port := "65536"),
  line0 (port := "080"), line0 (port := "401234"), " " ++ line0,
  line0.replace "/bin/sh -c /usr/bin/curl" "/bin/sh -c curl",
  line0.replace "--proto =http" "--proto =https", ""].all fun s => (fetch? s).isNone

private def launch0 (exe : Option String := some "/bin/sh") (origin : String := "program")
    (cmd : String := line0) (ms : Int := ((runTime? run0).getD default).sec * 1000)
    (extraSniff : Array (String × Json) := #[]) : Json :=
  let file := match exe with
    | some p => #[("file", .obj #[("path", .str p)])]
    | none => #[]
  .obj #[
    ("activity_id", .int 1),
    ("time", .int ms),
    ("process", .obj (#[("cmd_line", .str cmd)] ++ file)),
    ("unmapped", .obj #[("sniff", .obj (#[("origin", .str origin)] ++ extraSniff))])]

#guard fetchShells.all (fun exe => fetchLaunch? #[launch0 (exe := some exe)] == some run0)
  && fetchLaunch? #[launch0 (extraSniff := #[("path_truncated", .bool false), ("path_relative", .bool false)])] == some run0
  && fetchLaunch? #[launch0 (extraSniff := #[("path_truncated", .null), ("path_relative", .null)])] == some run0
#guard [#[], #[launch0 (exe := some "/tmp/evil"), launch0], #[launch0, launch0],
  #[launch0 (exe := none)], #[launch0 (exe := some "/tmp/sh")], #[launch0 (exe := some "/bin/bash")],
  #[launch0 (exe := some "/bin/dash")], #[launch0 (origin := "agent")],
  #[launch0 (extraSniff := #[("path_truncated", .bool true)])],
  #[launch0 (extraSniff := #[("path_relative", .bool true)])],
  #[launch0 (extraSniff := #[("path_truncated", .str "false")])],
  #[launch0 (extraSniff := #[("path_relative", .int 0)])],
  #[launch0 (ms := (((runTime? run0).getD default).sec + caseAfter + 1) * 1000)]].all
    fun ls => (fetchLaunch? ls).isNone
#guard fetchRuleUids.all (fun uid => isFetchRule (some uid))
  && [none, some "", some "rule-fetch", some "A2D9E2F3-0F43-4C7A-BCD9-9ACFC0D723AA",
    some "intel:feodo", some "00000000-0000-4000-8000-000000000099"].all fun r => !isFetchRule r

#guard held? #[{ kind := "file", id := "/a" }, entity run0 .install] == some (run0, .install)
  && (held? #[{ kind := "file", id := s!"{run0}/install" }]).isNone
  && (held? #[{ kind := kind, id := s!"{run0}/other" }]).isNone
  && (held? #[{ kind := kind, id := "20261325T160000Z/unit" }]).isNone
  && (marked #[entity run0 .unit, { kind := "file", id := "/a" }] run0 .fetch).map (·.id)
    == #["/a", s!"{run0}/fetch"]
  && anchorRun? (anchorKey run0) == some run0
  && (anchorRun? "process:0b6f2d8e-0000-5000-8000-0000000000a2").isNone
-- The column's text, as `markedSql` reads it (module text cannot inject the GLOB pattern).
#guard ((Json.arr #[Entity.json (entity run0 .unit)]).render.splitOn
    ("{\"kind\":\"" ++ kind ++ "\",\"id\":\"")).length == 2
  && ((Json.arr #[Entity.json { kind := "file", id := "{\"kind\":\"replay\",\"id\":\"" }]).render.splitOn
    ("{\"kind\":\"" ++ kind ++ "\",\"id\":\"")).length == 1

private def at0 (seconds : Int) : Ts := ((runTime? run0).getD default).addSeconds seconds
private def day0 (days : Int := 0) : Ts := ((at0 0).day.start).addSeconds (days * 86400)
private def all0 : Array (String × Option Case) := Case.all.map (run0, some ·)
private def closed0 (marks : Array (String × Option Case)) (days : Int) : Option Standing :=
  standing marks (day0 days) (day0 (days + 1)) true
private def missed0 (marks : Array (String × Option Case)) (seconds : Int) : Option (Array String) :=
  (standing marks (at0 seconds).day.start (at0 seconds)).map (·.missed.map (·.id))
private def copy0 : String := "20261125T100000Z"
private def copied0 : Array (String × Option Case) := all0.push (copy0, some .unit)
private def others0 (marks : Array (String × Option Case)) (days : Int) : Option (Array Counted) :=
  (closed0 marks days).map (·.others)

-- Exact window boundaries (`-early` .. `caseAfter`).
#guard timelyAt run0 (at0 (-early)) && timelyAt run0 (at0 caseAfter)
  && !timelyAt run0 (at0 (-early - 1)) && !timelyAt run0 (at0 (caseAfter + 1))
  && !timelyAt "20261325T160000Z" (at0 0)
  && keeps run0 seen0 none && !keeps run0 seen0 (some "later") && !keeps run0 none seen0
  && keepsAt run0 (at0 5) (at0 caseAfter) && !keepsAt run0 (at0 5) (at0 (caseAfter + 1))
-- Exact standing/judgment boundaries (offAfter, caseAfter, and day-end 23:25:00Z vs 23:25:01Z).
#guard (missed0 all0 (-1)).isNone && (missed0 all0 (offAfter - 1)).isSome && (missed0 all0 offAfter).isNone
  && missed0 #[(run0, some .unit)] (caseAfter - 1) == some #[]
  && missed0 #[(run0, some .unit)] caseAfter == some #["fetch", "install", "secret"]
  && (closed0 (all0.push ("20261126T232501Z", some .fetch)) 1).map (·.run) == some (some run0)
  && (closed0 (all0.push ("20261126T232500Z", some .fetch)) 1).map (fun s => (s.run, s.missed.size))
    == some (some "20261126T232500Z", 3)
  && (closed0 (all0.push ("20261126T232501Z", some .fetch)) 2).map (fun s => (s.run, s.missed.size))
    == some (some "20261126T232501Z", 3)
  && (closed0 #[("20261125T235900Z", some .unit)] 0).isNone
-- Cross-midnight `others` ordering, same-run case merge, and open-day 35-min boundary.
#guard (others0 (copied0 ++ #[("20261125T030000Z", none), (copy0, some .secret), ("20261124T232501Z", none)]) 0).map
    (·.map fun c => (c.run, c.fired))
    == some #[("20261124T232501Z", #[]), ("20261125T030000Z", #[]), (copy0, #[.unit, .secret])]
  && others0 (all0.push ("20261124T232500Z", none)) 0 == some #[]
private def near0 : Array (String × Option Case) := all0.push ("20261125T155000Z", none)
#guard (standing near0 day0 (at0 (25 * 60 - 1))).map (fun s => (s.run, s.others.size)) == some (some run0, 0)
  && (standing near0 day0 (at0 (25 * 60))).map (fun s => (s.run, s.others.map (·.run)))
    == some (some run0, #["20261125T155000Z"])
-- Kept JSON round-trip, backward-compat without `others`, and malformed rejection.
#guard (closed0 copied0 0).bind (Standing.read? ·.json) == closed0 copied0 0
  && (closed0 all0 8).bind (Standing.read? ·.json) == closed0 all0 8
  && Standing.read? (.obj #[("run", .str run0), ("fired", .arr #[]), ("missed", .arr #[])])
    == some { run := some run0, fired := #[], missed := #[] }
  && (Standing.read? (.obj #[("run", .null)])).isNone
  && (Standing.read? (.obj #[("run", .str run0), ("fired", .arr #[]), ("missed", .arr #[]),
    ("others", .arr #[.obj #[("run", .null)]])])).isNone

end Hub.Replay
