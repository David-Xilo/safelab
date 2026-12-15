/-!
`link`, the row logic of one pass: which members join which open incident, which `time`
members move, and which incidents resolve on their own. The store reads the rows, hands them
here as plain values and writes what comes back (`src/incidents.rs`).

Times are nanoseconds since 1970. Ids are the store's rows numbered for this pass.
-/

namespace Link

abbrev Time := Int

def second : Int := 1000000000
/-- A `time` link's gap, and how long a member waits for the sniffer: 15 minutes. -/
def window : Int := 900 * second
/-- An incident takes `time` members only this long after it opened (D29). -/
def firstHour : Int := 3600 * second
/-- An anchor links only to a member seen within a day of it (D13). -/
def bind : Int := 86400 * second
/-- An incident resolves on its own this long after its last member closed. -/
def quietTime : Int := 86400 * second

/-- The five values of `links.reason`. -/
inductive Reason where
  | opened | process | session | event | time
  deriving DecidableEq, Repr

/-- `severity_id` as D30 reads it. -/
inductive Severity where
  | none | low | medium | high
  deriving DecidableEq, Repr

/-- NULL, 0 and 99 are no severity; 3 is Medium; 1, 2 and below 0 are never a candidate;
4 and up are High or up, an id outside OCSF's included. -/
def Severity.ofId : Option Int → Severity
  | Option.none => .none
  | some id =>
    if id = 0 ∨ id = 99 then .none
    else if id < 3 then .low
    else if id = 3 then .medium
    else .high

/-- Where a member's link puts it before the pass. -/
inductive Place where
  | free
  /-- In a Resolved incident, with that incident's `changed_at`. -/
  | resolved (changedAt : Time)
  /-- In an open incident, with the link's reason. -/
  | linked (incident : Nat) (reason : Reason)

structure Member where
  id : Nat
  sniffer : Bool
  first : Time
  last : Time
  severity : Severity
  /-- Its owner has not closed it (status 1 or 2). -/
  active : Bool
  anchor : Option Nat
  sessions : List Nat
  events : List Nat
  /-- Its rule may open an incident alone. -/
  alone : Bool
  place : Place
  /-- The sniffer has answered for it (`stored_anchor`). -/
  answered : Bool
  /-- When its wait began, the `waits` row. -/
  since : Option Time

structure Incident where
  id : Nat
  openedAt : Time
  quietSince : Option Time

structure Pass where
  now : Time
  /-- The open incidents, oldest first. -/
  incidents : List Incident
  /-- The members of open incidents in link order, then the others in first-seen order. -/
  members : List Member

/-- How a member links, and the id they share. -/
inductive Via where
  | process (anchor : Nat)
  | session (id : Nat)
  | event (id : Nat)
  /-- `time`, to this opening member. -/
  | time (opener : Nat)

def Via.reason : Via → Reason
  | .process _ => .process
  | .session _ => .session
  | .event _ => .event
  | .time _ => .time

def Via.strong : Via → Bool
  | .time _ => false
  | _ => true

inductive Change where
  | opened (member incident : Nat)
  | joined (member incident : Nat) (via : Via)
  /-- A stronger link inside the same incident. -/
  | linked (member incident : Nat) (via : Via)
  /-- A stronger link in another incident; the store writes `left` plus `joined`. -/
  | moved (member fromIncident toIncident : Nat) (via : Via)
  | resolved (incident : Nat)

/-- Writes that are no change of an incident's members. -/
inductive Mark where
  /-- The member's wait begins. -/
  | wait (member : Nat)
  /-- The incident's `quiet_since` is set. -/
  | quiet (incident : Nat)
  /-- The incident's `quiet_since` is cleared. -/
  | loud (incident : Nat)

structure Output where
  changes : List Change
  marks : List Mark

/-- A member's link while the pass runs. -/
structure Placed where
  m : Member
  incident : Nat
  reason : Reason

structure Found where
  incident : Nat
  via : Via

/-- The gap between two seen spans, 0 when they overlap. -/
def gap (a b : Member) : Int :=
  max 0 (max (a.first - b.last) (b.first - a.last))

/-- High or up, or a Medium whose rule may open alone. -/
def Member.opens (m : Member) : Bool :=
  match m.severity with
  | .high => true
  | .medium => m.alone
  | _ => false

/-- Unanswered, and its wait began under 15 minutes ago; no `waits` row begins one now. -/
def Member.waiting (now : Time) (m : Member) : Bool :=
  !m.answered && decide (now - m.since.getD now < window)

/-- Not closed, not Low, in no incident or in a Resolved one it was seen after. -/
def Member.candidate (m : Member) : Bool :=
  m.active && m.severity != .low &&
    match m.place with
    | .free => true
    | .resolved changedAt => decide (changedAt < m.last)
    | .linked _ _ => false

def Member.placed (m : Member) : Option Placed :=
  match m.place with
  | .linked incident reason => some ⟨m, incident, reason⟩
  | _ => none

/-- The rows' pick: `better best r` says `r` takes over from `best`. -/
def pick (better : Placed → Placed → Bool) (rows : List Placed) : Option Placed :=
  rows.foldl (fun best r =>
    match best with
    | some b => if better b r then some r else some b
    | none => some r) none

/-- The one seen last, the later on a tie. -/
def newest (rows : List Placed) : Option Placed :=
  pick (fun b r => decide (b.m.last ≤ r.m.last)) rows

/-- The one closest to `m`, then the one seen last, the earlier on a full tie. -/
def closest (m : Member) (rows : List Placed) : Option Placed :=
  pick (fun b r =>
    decide (gap m r.m < gap m b.m) ||
      (decide (gap m r.m = gap m b.m) && decide (b.m.last < r.m.last))) rows

def byAnchor (others : List Placed) (m : Member) : Option Found :=
  match m.anchor with
  | none => none
  | some key =>
    (newest (others.filter fun l => l.m.anchor == some key && decide (gap m l.m ≤ bind))).map
      fun l => ⟨l.incident, .process key⟩

def byId (others : List Placed) (ids : Member → List Nat) (via : Nat → Via) (own : List Nat) :
    Option Found :=
  own.findSome? fun id =>
    (newest (others.filter fun l => (ids l.m).contains id)).map fun l => ⟨l.incident, via id⟩

/-- The strongest link to another member: process, then session, then event. -/
def strong (rows : List Placed) (m : Member) : Option Found :=
  let others := rows.filter (·.m.id != m.id)
  (byAnchor others m).or <|
    (byId others (·.sessions) .session m.sessions).or <|
      byId others (·.events) .event m.events

/-- The incident opened under an hour ago. -/
def young (now : Time) (incidents : List Incident) (i : Nat) : Bool :=
  incidents.any fun x => x.id == i && decide (now - x.openedAt < firstHour)

/-- The closest opening member within the window, in an incident's first hour. Neither side
is the sniffer's (D13). -/
def byTime (now : Time) (incidents : List Incident) (rows : List Placed) (m : Member) :
    Option Found :=
  if m.sniffer then none
  else
    (closest m (rows.filter fun l =>
      l.reason == .opened && !l.m.sniffer && young now incidents l.incident &&
        decide (gap m l.m ≤ window))).map
      fun l => ⟨l.incident, .time l.m.id⟩

structure State where
  /-- The members of open incidents. -/
  linked : List Placed
  incidents : List Incident
  /-- The next new incident's id. -/
  next : Nat
  /-- Newest first. -/
  changes : List Change
  /-- Tried with no link and unable to open: tried once more. Newest first. -/
  held : List Member

def State.join (s : State) (m : Member) (f : Found) : State :=
  { s with
    linked := s.linked ++ [⟨m, f.incident, f.via.reason⟩]
    changes := .joined m.id f.incident f.via :: s.changes }

def State.opening (s : State) (now : Time) (m : Member) : State :=
  { s with
    linked := s.linked ++ [⟨m, s.next, .opened⟩]
    incidents := s.incidents ++ [⟨s.next, now, none⟩]
    next := s.next + 1
    changes := .opened m.id s.next :: s.changes }

/-- One candidate: it waits, links, opens, or is held for the second round. -/
def tryLink (now : Time) (again : Bool) (s : State) (m : Member) : State :=
  if m.waiting now then s
  else
    match (strong s.linked m).or (byTime now s.incidents s.linked m) with
    | some f => s.join m f
    | none =>
      if m.opens then s.opening now m
      else if again then s
      else { s with held := m :: s.held }

/-- Two rounds: a member held in the first can join an incident a later member opened. -/
def rounds (now : Time) (s : State) (queue : List Member) : State :=
  let first := queue.foldl (tryLink now false) s
  first.held.reverse.foldl (tryLink now true) { first with held := [] }

/-- The store's `UPDATE links` by member, on the pass's rows. -/
def relink (rows : List Placed) (id incident : Nat) (reason : Reason) : List Placed :=
  rows.map fun x => if x.m.id = id then { x with incident, reason } else x

/-- A `time` member with a stronger link now takes it. -/
def moveOne (s : State) (r : Placed) : State :=
  if r.reason = .time then
    match strong s.linked r.m with
    | none => s
    | some f =>
      { s with
        linked := relink s.linked r.m.id f.incident f.via.reason
        changes :=
          (if f.incident = r.incident then .linked r.m.id f.incident f.via
           else .moved r.m.id r.incident f.incident f.via) :: s.changes }
  else s

def moves (s : State) : State :=
  s.linked.foldl moveOne s

/-- Every member of the incident, and at least one, closed by its owner. -/
def quietNow (rows : List Placed) (i : Nat) : Bool :=
  let members := rows.filter (·.incident == i)
  !members.isEmpty && members.all (!·.m.active)

/-- The quiet clock of one open incident. -/
def quietOne (now : Time) (rows : List Placed) (acc : List Change × List Mark) (x : Incident) :
    List Change × List Mark :=
  match quietNow rows x.id, x.quietSince with
  | false, some _ => (acc.1, .loud x.id :: acc.2)
  | true, none => (acc.1, .quiet x.id :: acc.2)
  | true, some since =>
    if quietTime ≤ now - since then (.resolved x.id :: acc.1, acc.2) else acc
  | false, none => acc

def Pass.queue (p : Pass) : List Member :=
  p.members.filter Member.candidate

def Pass.start (p : Pass) : State :=
  { linked := p.members.filterMap Member.placed
    incidents := p.incidents
    next := (p.incidents.map (·.id)).foldl max 0 + 1
    changes := []
    held := [] }

/-- The pass's state once members have linked and moved. -/
def Pass.settled (p : Pass) : State :=
  moves (rounds p.now p.start p.queue)

/-- The pass: what changed, oldest first. -/
def link (p : Pass) : Output :=
  let s := p.settled
  let (changes, marks) := s.incidents.foldl (quietOne p.now s.linked) (s.changes, [])
  let waits := (p.queue.filter fun m => !m.answered && m.since.isNone).map (Mark.wait ·.id)
  { changes := changes.reverse, marks := waits ++ marks.reverse }

/-! ## Registry departure -/

/-- One module entry from `/overview`'s `modules` list. -/
structure RegistryEntry where
  name : String
  /-- `false` when the gateway reported a manifest load failure (`error.kind == "manifest"`).
  An unreachable or degraded module still has a valid manifest. -/
  validManifest : Bool
  deriving DecidableEq, Repr

/-- Whether `name` matches the manifest contract's `^[a-z][a-z0-9-]*$` module name pattern. -/
def validManifestName (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: rest =>
    ('a' ≤ c && c ≤ 'z') &&
      rest.all fun ch => ('a' ≤ ch && ch ≤ 'z') || ('0' ≤ ch && ch ≤ '9') || ch == '-'

/-- A registry snapshot is usable for departure closing only when `/overview` answered with at
least one entry and every entry came from a valid manifest with a valid manifest name. -/
def registryValid (entries : List RegistryEntry) : Bool :=
  !entries.isEmpty && entries.all fun e => e.validManifest && validManifestName e.name

/-- Decision of one departure check pass over `openModules`. -/
structure DepartResult where
  /-- Modules whose open members should be closed on this pass. -/
  close : List String
  /-- Modules to keep marked pending-departing for the next pass. -/
  nextPending : List String
  deriving DecidableEq, Repr

/-- One pass of two-pass departure closing:
- If `entries` is empty or holds any invalid-manifest entry, close nothing and keep `pending`.
- Otherwise, an open module with a valid manifest name absent from `entries` closes if it was
  already in `pending`, and otherwise enters `nextPending`.
- Listed modules (and modules without open members) drop out of `nextPending`. -/
def departStep (entries : List RegistryEntry) (pending openModules : List String) : DepartResult :=
  if !registryValid entries then
    { close := [], nextPending := pending }
  else
    let listed := entries.map (·.name)
    let absent := openModules.filter fun m => validManifestName m && !listed.contains m
    { close := absent.filter fun m => pending.contains m
      nextPending := absent.filter fun m => !pending.contains m }

end Link
