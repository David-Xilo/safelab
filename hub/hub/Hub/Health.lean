import Hub.Evaluate
import Hub.Ingest

/-!
What the last pass found wrong (plan D39): the words `/status` names each part in, and the Attention
items of the parts that need attention. Nothing here is stored: an item is there while its failure
is, and has no decisions. The hub's own row in `/overview` never counts, so a hub degraded by what
it found does not find itself degraded.
-/

namespace Hub.Health

open Hub.Time Hub.Sqlite

/-- Words in the style of the kinds table: no id, module code, abbreviation or captured name. A
module's headline follows its plain name. -/
private def degradedWords : Kind where
  code := "health.degraded"
  headline := "reports a problem"
  why := "It may be missing what it is meant to catch, so a quiet page here proves less."
  todo := "Open its page and read what it reports; restart it if the problem stays."

private def stoppedWords : Kind where
  code := "health.stopped"
  headline := "is not working"
  why := "Until it works again, nothing it watches reaches this page."
  todo := "Open its page and check that its service runs; start it again if it stopped."

private def unreadWords : Kind where
  code := "health.unread"
  headline := "not read for 2 hours"
  why := "What it found in that time is not on this page yet."
  todo := "Open its page and check that it answers; the hub reads it again by itself once it does."

private def leftWords : Kind where
  code := "health.left"
  headline := "left the gateway's list"
  why := "Its open findings were closed, and what it finds no longer reaches this page."
  todo := "If you did not remove it, check that its service runs and is listed; this goes a day after it left."

private def unmappedWords : Kind where
  code := "health.unmapped"
  headline := "is not read by the hub"
  why := "What it finds never reaches this page."
  todo := "Open its page to see what it found; a hub that knows it reads it once installed."

private def droppedWords : Kind where
  code := "health.dropped"
  headline := "has findings the hub could not take"
  why := "Some of what it found is missing from this page."
  todo := "Open its page to see everything it found; this goes a day after the last one."

private def tryAgain : String :=
  "Read the hub's log; it tries again every 30 seconds, and this goes away when it works."

private def linkWords : Kind where
  code := "health.link"
  headline := "Findings are not being grouped into incidents"
  why := "A serious finding may not reach this page until grouping works again."
  todo := tryAgain

private def evaluationWords : Kind where
  code := "health.evaluation"
  headline := "The daily check of the alert rules failed"
  why := "A rule that raises too many findings goes unnoticed until the check works again."
  todo := tryAgain

private def digestWords : Kind where
  code := "health.digest"
  headline := "The weekly digest could not be written"
  why := "The week's counts are missing until it is written."
  todo := tryAgain

private def deadlineWords : Kind where
  code := "health.deadline"
  headline := "A pass of the hub ran out of time"
  why := "Some modules were not read in it, so their newest findings wait for the next pass."
  todo := tryAgain

private def lateWords : Kind where
  code := "health.late"
  headline := "The hub has not finished a pass for 5 minutes"
  why := "New findings do not reach this page while it is stuck."
  todo := "Read the hub's log; its service restarts it when it stays stuck."

private def notifyWords : Kind where
  code := "health.notify"
  headline := "Desktop notifications are not working"
  why := "A new serious incident or failure shows here but raises nothing on the desktop."
  todo := "Read the hub's log; it tries again after every pass, and this goes away when it works."

private def testMissedWords : Kind where
  code := "health.test-missed"
  headline := "missed its weekly test"
  why := "The weekly test planted something harmless that it should catch, and no finding of it arrived."
  todo := "Open its page and check that it runs and its rules are on; this goes when it catches a test."

private def testSilentWords : Kind where
  code := "health.test-silent"
  headline := "The weekly test left no finding this week"
  why := "Either the test did not run or no sensor caught it, so a quiet page proves less."
  todo := "Check that its timer is on and read its log; this goes when a test is caught, or after four weeks without one."

/-- One item while its failure lasts. It names no `action`, which core's attention schema keeps for a
manifest command: the console links its `module` entity. -/
structure Item where
  uid : String
  kind : Kind
  /-- The module's name, the hub's for a part of its own. -/
  module : String
  title : String
  since : Ts
  last : Ts
  count : Nat

def Item.json (i : Item) : Json :=
  .obj #[
    ("uid", .str i.uid), ("title", .str i.title), ("module", .str Module.hub),
    ("severity_id", .int Ocsf.severityMedium), ("status_id", .int Ocsf.statusNew),
    ("first_seen", .str i.since.show), ("last_seen", .str i.last.show), ("count", .int (Int.ofNat i.count)),
    ("next_step", .str i.kind.todo), ("meaning", .str i.kind.why),
    ("entities", .arr #[.obj #[("kind", .str "module"), ("id", .str i.module)]])]

structure State where
  drops : Option Nat := none
  gateway : Option String := none
  /-- The gateway answered an overview that lists no module (plan D40). -/
  noModules : Bool := false
  /-- When this process started, the age of the first pass until it ends. -/
  started : Option Ts := none
  /-- When the last pass ended, its evaluation and digest with it (plan D40). -/
  passEnd : Option Ts := none
  /-- The modules the last overview that answered listed, the hub's own left out. -/
  listed : Array String := #[]
  /-- Modules absent from the last overview for one pass (row 45b: close/report after two passes). -/
  missing : Array String := #[]
  /-- Each module that left the gateway's list, and when, for a day or until it is listed again. -/
  left : Array (String × Ts) := #[]
  /-- Each module a read of which last left findings out, and when, for a day. -/
  dropped : Array (String × Ts) := #[]
  /-- The last time each module was read, or when the hub first found it unread. -/
  reads : Array (String × Ts) := #[]
  /-- The parts that failed, in `/status`'s words. -/
  parts : List String := []
  items : Array Item := #[]
  /-- The desktop notifier's last run failed (plan D41): its item, carried from pass to pass. -/
  notifier : Option Item := none

/-- A pass that has not ended for this long is late: `/status` degrades and an item says so. A pass
asks the gateway nothing after 2 minutes (`Ingest.passDeadline`), each request ends within 60 s and
the next begins 30 s after, so a working hub ends one well inside it (plan D40). -/
def lateAfter : Int := 5 * 60

/-- Seconds since the last pass ended, or since the start before the first. -/
def State.passAge (s : State) (now : Ts) : Option Int :=
  (s.passEnd.orElse fun _ => s.started).map fun at' => max 0 (now.sec - at'.sec)

def State.late (s : State) (now : Ts) : Bool :=
  (s.passAge now).any (· > lateAfter)

/-- `/status`'s `coverage`: one signal, healthy while the last pass ended at most 5 minutes ago. -/
def State.coverage (s : State) (now : Ts) : Json :=
  .arr #[.obj #[
    ("name", .str "last_pass_age"), ("value", .intOrNull (s.passAge now)),
    ("limit", .int lateAfter), ("unit", .str "seconds")]]

/-- What `/status`'s reason names, the late pass by its signal's name as the contract asks. -/
def State.reasons (s : State) (now : Ts) : List String :=
  (if s.late now then ["last_pass_age"] else []) ++ s.parts

/-- The items as `/attention` serves them; the late pass's first, as only a request finds it. -/
def State.attention (s : State) (now : Ts) : Array Json :=
  let late : Array Item :=
    if !s.late now then #[] else
    let since := (s.passEnd.orElse fun _ => s.started).getD now
    #[{ uid := s!"health-{Evaluate.hashed s!"{lateWords.code}/{Module.hub}"}", kind := lateWords,
        module := Module.hub, title := lateWords.headline, since, last := now, count := 1 }]
  (late ++ s.items).map Item.json

/-- What the keeping steps of the pass left failed. -/
structure Kept where
  evaluation : Bool
  digest : Bool

private def unreadAfter : Int := 2 * 3600
/-- How long a module that left, or whose read left findings out, stays an item (plan D40). -/
private def eventFor : Int := 86400

/-- A module the store last read, so a restart does not start its 2 hours again. The sniffer's cursor
is stamped before its read: only a finished one says it was read. -/
def seed (cursors : Array (String × String × Bool)) : Array (String × Ts) :=
  cursors.filterMap fun (name, readAt, complete) => do
    if name.contains '/' || (name == Module.sniffer && !complete) then none
    return (name, ← Ts.parse? readAt)

private def lookup (reads : Array (String × Ts)) (name : String) : Option Ts :=
  (reads.find? (·.1 == name)).map (·.2)

/-- The last read of each module after this pass. With no `/overview` the list stays as it was. -/
private def readsAfter (s : State) (r : Ingest.Report) (now : Ts) : Array (String × Ts) :=
  if r.gateway.isSome then s.reads else
  let unread (name : String) : Bool :=
    r.unread.contains name || r.unratedSince.contains name
      || (name == Module.sniffer && r.anchors.isSome)
  r.standing.map fun (name, standing) =>
    if standing == .unreachable || unread name then (name, (lookup s.reads name).getD now)
    else (name, now)

private def Item.of (s : State) (kind : Kind) (module title : String) (now : Ts) : Item :=
  let uid := s!"health-{Evaluate.hashed s!"{kind.code}/{module}"}"
  let held := s.items.find? (·.uid == uid)
  { uid, kind, module, title, last := now, since := (held.map (·.since)).getD now,
    count := (held.map (·.count)).getD 0 + 1 }

/-- What still holds after `now`: one a day old goes, a new one starts its day again. -/
private def events (held : Array (String × Ts)) (new : Array String) (now : Ts)
    (keep : String → Bool) : Array (String × Ts) :=
  let held := held.filter fun (name, at') =>
    keep name && !new.contains name && now.sec < at'.sec + eventFor
  held ++ new.map (·, now)

/-- How `/status` names a notifier that failed. -/
def notifierPart : String := "notifier failed"

/-- The uids of the items a pass left on the page, the notifier's own left out: what the desktop
notification counts (plan D41). -/
def State.notifiable (s : State) : Array String :=
  s.items.filterMap fun i => if i.kind.code == notifyWords.code then none else some i.uid

/-- The state after the notifier ran: its item and part while it fails, none once it works. -/
def State.notified (s : State) (failed : Bool) (now : Ts) : State :=
  let item : Option Item :=
    if !failed then none else
    some (Item.of { s with items := s.notifier.toArray } notifyWords Module.hub notifyWords.headline now)
  let items := s.items.filter (·.kind.code != notifyWords.code) ++ item.toArray
  let parts := s.parts.filter (· != notifierPart) ++ (if failed then [notifierPart] else [])
  { s with notifier := item, items, parts }

/-- How `/status` names a week with no run of the replay, and a case a run missed. -/
def testSilentPart : String := "weekly test not seen"
def testMissedPart (module : String) : String := s!"{module} missed the weekly test"

/-- The state after a pass: every failure it found, and what it found since the last. With no
overview the modules listed, left and read stay as they were. `test` is the weekly replay's count
in the newest kept evaluation (plan D45): its items stand while a run of that count, the newest or
another judged in its day, has a missed case, and as they stood on a pass that could not read it
(the outer none). -/
def after (s : State) (r : Ingest.Report) (kept : Kept) (now : Ts)
    (test : Option (Option Replay.Standing) := none) : State :=
  let reads := readsAfter s r now
  let answered := r.gateway.isNone
  let testSilent : Bool :=
    match test with
    | some count => count.any (·.run.isNone)
    | none => s.items.any (·.kind.code == testSilentWords.code)
  let testMissed : Array String :=
    match test with
    | some (some count) => if count.run.isSome then count.missing.map (·.module) else #[]
    | some none => #[]
    | none => (s.items.filter (·.kind.code == testMissedWords.code)).map (·.module)
  let listed := if answered then r.standing.map (·.1) else s.listed
  let gone :=
    if !answered then #[] else
    (s.missing.filter (!listed.contains ·) ++ r.departed).foldl (init := #[]) fun all name =>
      if name == Module.hub || listed.contains name || all.contains name
        || s.left.any (·.1 == name) then all
      else all.push name
  let left := events s.left gone now (!listed.contains ·)
  let missing :=
    if !answered then s.missing else
    s.listed.filter fun name =>
      !listed.contains name && !gone.contains name && !left.any (·.1 == name)
  let dropped := events s.dropped r.dropping now fun _ => true
  let late := reads.filterMap fun (name, at') =>
    if at'.sec + unreadAfter ≤ now.sec then some name else none
  let named (want : Ingest.Standing) : Array String :=
    r.standing.filterMap fun (name, standing) => if standing == want then some name else none
  let own := #[
    (r.deadline, "pass deadline reached", deadlineWords),
    (r.incidents.isSome, "link pass failed", linkWords),
    (kept.evaluation, "evaluation failed", evaluationWords),
    (kept.digest, "digest failed", digestWords)].filter (·.1)
  let stopped := named .unreachable ++ named .down
  let parts : List String :=
    (own.map (·.2.1)).toList
    ++ (if r.anchors.isSome then ["anchor lookup failed"] else [])
    ++ (r.unread.map (s!"{·} read failed")).toList
    ++ (r.unratedSince.map (s!"{·} ratings read failed")).toList
    ++ ((named .degraded).map (s!"{·} degraded")).toList
    ++ ((named .unreachable).map (s!"{·} unreachable")).toList
    ++ ((named .down).map (s!"{·} down")).toList
    ++ (late.map (s!"{·} not read for 2 hours")).toList
    ++ (r.unmapped.map (s!"{·} findings not read")).toList
    ++ (dropped.map (s!"{·.1} findings dropped")).toList
    ++ (left.map (s!"{·.1} left the registry")).toList
    ++ (testMissed.map testMissedPart).toList
    ++ (if testSilent then [testSilentPart] else [])
  let module (kind : Kind) (name : String) : Item :=
    Item.of s kind name s!"{Module.plainOf name} {kind.headline}" now
  let items :=
    own.map (fun (_, _, kind) => Item.of s kind Module.hub kind.headline now)
    ++ (named .degraded).map (module degradedWords)
    ++ stopped.map (module stoppedWords)
    ++ (late.filter (!stopped.contains ·)).map (module unreadWords)
    ++ r.unmapped.map (module unmappedWords)
    ++ dropped.map (module droppedWords ·.1)
    ++ left.map (fun (name, at') => { module leftWords name with since := at' })
    ++ testMissed.map (module testMissedWords)
    ++ (if testSilent then #[Item.of s testSilentWords Module.hub testSilentWords.headline now] else #[])
    ++ s.notifier.toArray
  let parts := parts ++ (if s.notifier.isSome then [notifierPart] else [])
  { s with
    drops := some (s.drops.getD 0 + r.drops), gateway := r.gateway, noModules := r.noModules, reads,
    parts, items, passEnd := some now, listed, missing, left, dropped }

#guard [degradedWords, stoppedWords, unreadWords, leftWords, unmappedWords, droppedWords, deadlineWords,
    lateWords, linkWords, evaluationWords, digestWords, notifyWords, testMissedWords,
    testSilentWords].all fun k =>
  k.headline.length ≤ 50 && k.why.endsWith "." && k.todo.endsWith "."
    && k.why.length + k.todo.length ≤ 300
#guard (seed #[("pkg-guard", "2026-11-05T00:00:00Z", false), ("traffic-sniffer", "2026-11-05T00:00:00Z", false),
    ("traffic-sniffer/attention", "2026-11-05T00:00:00Z", true), ("persist-watch", "not a time", true)]).map (·.1)
  == #["pkg-guard"]

end Hub.Health
