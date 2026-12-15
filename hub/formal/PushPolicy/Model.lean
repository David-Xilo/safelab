namespace PushPolicy

/-- `alerts::CAP`: capped pushes in a UTC clock hour. -/
def cap : Nat := 6
/-- `alerts::RETRY_FOR`, in seconds. -/
def retryFor : Nat := 3600
/-- A UTC clock hour, in seconds. -/
def hourLen : Nat := 3600

/-- `alerts::hour_start`. -/
def hourStart (t : Nat) : Nat := t - t % hourLen
/-- The number of the UTC clock hour holding `t`. -/
def hourOf (t : Nat) : Nat := t / hourLen

/-- An `alerts` row's `rule`. `down` and `back` are capped like `notify`. -/
inductive Rule where
  | incident | notify | down | back | more | digest | lost
  deriving DecidableEq, Repr, Inhabited

/-- `alerts::UNCAPPED`: the rules outside the cap, never held and never counted in it. -/
def Rule.uncapped : Rule → Bool
  | .more | .digest | .lost => true
  | _ => false

/-- An `alerts` row's `state`. -/
inductive St where
  | pending | held | sent | summed | dropped | lost | failed
  deriving DecidableEq, Repr, Inhabited

/-- An `alerts` row. `count` is the number a "N more" or "N pushes lost" push says (1 for
the others). `carrier` is the model's own: the `seq` of the push that notifies the user
about a row folded into "N more" (`summed`) or counted as lost (`failed`). -/
structure Row where
  seq : Nat
  rule : Rule
  subject : Nat
  count : Nat
  time : Nat
  state : St
  sentAt : Option Nat
  carrier : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- A member of an incident, as far as pushes see it. -/
structure Member where
  severity : Nat
  late : Bool
  test : Bool
  deriving DecidableEq, Repr

/-- A member that may push: High (4) to Fatal (6), not first read over a day
late, not marked `test`. -/
def Member.pushes (m : Member) : Bool :=
  decide (4 ≤ m.severity) && decide (m.severity ≤ 6) && !m.late && !m.test

/-- An incident in the store. `isNew`: status New (1), not acknowledged or resolved. -/
structure Incident where
  id : Nat
  isNew : Bool
  members : List Member
  deriving DecidableEq, Repr

/-- An incident that needs a push: New, with a member that may push. -/
def Incident.pushes (i : Incident) : Bool := i.isNew && i.members.any Member.pushes

/-- What one daemon pass sees. -/
structure Input where
  /-- The pass's time. -/
  now : Nat
  /-- The store's incidents, in the order they opened. -/
  incidents : List Incident
  /-- Notices posted to `/notify` since the last pass, all at `now`. -/
  notices : Nat
  /-- Weekly digests written in this pass. -/
  digests : Nat
  /-- How many posts ntfy takes before it fails; `none`: all of them. -/
  takes : Option Nat
  deriving Repr

/-- The `alerts` table, in `seq` order, and the next `seq`. -/
structure State where
  rows : List Row
  next : Nat
  deriving Repr

def State.init : State := ⟨[], 0⟩

/-- `alerts::add`: a new pending row. -/
def State.add (s : State) (rule : Rule) (subject count time : Nat) : State :=
  { rows := s.rows ++ [{ seq := s.next, rule, subject, count, time, state := .pending,
                          sentAt := none, carrier := none }],
    next := s.next + 1 }

/-- Notices taken in the clock hour of `now`: `notify` rows whose `time` is in it. -/
def notifyTaken (now : Nat) (s : State) : Nat :=
  s.rows.countP fun r => decide (r.rule = .notify) && decide (hourStart now ≤ r.time)

def queueNotice (now : Nat) (s : State) : State :=
  if notifyTaken now s < cap then s.add .notify 0 1 now else s

def queueNotices (now : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => queueNotices now n (queueNotice now s)

/-- Held in an hour that ended before `h`. -/
def heldBefore (h : Nat) (r : Row) : Bool := decide (r.state = .held) && decide (r.time < h)

/-- The pushes held in hours that ended, folded into one "N more" push. -/
def fold (now : Nat) (s : State) : State :=
  let h := hourStart now
  let n := s.rows.countP (heldBefore h)
  if n = 0 then s
  else
    let rows := s.rows.map fun r =>
      if heldBefore h r then { r with state := .summed, carrier := some s.next } else r
    State.add { s with rows } .more 0 n now

def hasPush (s : State) (id : Nat) : Bool :=
  s.rows.any fun r => decide (r.rule = .incident) && decide (r.subject = id)

/-- An incident that needs a push and has no row yet gets one. -/
def decideIncident (now : Nat) (s : State) (i : Incident) : State :=
  if i.pushes && !hasPush s i.id then s.add .incident i.id 1 now else s

def decideIncidents (now : Nat) (incs : List Incident) (s : State) : State :=
  incs.foldl (decideIncident now) s

def addDigests (now : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => addDigests now n (s.add .digest 0 1 now)

/-- Incident `id` was acknowledged or resolved. -/
def actedOn (incs : List Incident) (id : Nat) : Bool :=
  incs.any fun i => decide (i.id = id) && !i.isNew

/-- A push for an incident acknowledged or resolved since is not sent. -/
def dropRow (incs : List Incident) (r : Row) : Row :=
  if r.rule = .incident ∧ (r.state = .pending ∨ r.state = .held) ∧ actedOn incs r.subject = true
  then { r with state := .dropped } else r

/-- Pending for longer than the retries' hour; the lost push itself is never lost. -/
def overdue (now : Nat) (r : Row) : Bool :=
  decide (r.state = .pending) && decide (r.rule ≠ .lost) && decide (r.time + retryFor < now)

def isLost (r : Row) : Bool := decide (r.state = .lost)

/-- The alerts a lost row stands for: its `count`, which is N for a "N more" push and 1
for the others. Any other row stands for none here. -/
def lostWeight (r : Row) : Nat := if isLost r then r.count else 0

/-- The alerts behind every lost row: what the "N pushes lost" push says. -/
def lostSum : List Row → Nat
  | [] => 0
  | r :: rs => lostWeight r + lostSum rs

def pendingLostPush (r : Row) : Bool := decide (r.rule = .lost) && decide (r.state = .pending)

/-- Pushes past their retries are lost; one lost push, replacing an earlier one not yet
sent, counts the alerts in every lost row (a lost "N more" push as N) and is
dated to the oldest of them. -/
def loseOverdue (now : Nat) (s : State) : State :=
  if s.rows.countP (overdue now) = 0 then s
  else
    let rows := s.rows.map fun r => if overdue now r then { r with state := .lost } else r
    let rows := rows.filter fun r => !pendingLostPush r
    let since := (rows.filter isLost).foldl (fun a r => min a r.time) now
    State.add { s with rows } .lost 0 (lostSum rows) since

/-- A capped push sent at or after `h`: the cap's count. -/
def cappedSentSince (h : Nat) (r : Row) : Bool :=
  decide (r.state = .sent) && !r.rule.uncapped &&
    (match r.sentAt with
     | some t => decide (h ≤ t)
     | none => false)

/-- Places left in the cap of the hour of `now`. -/
def room (now : Nat) (s : State) : Nat := cap - s.rows.countP (cappedSentSince (hourStart now))

/-- The cap and the posts, row by row in `seq` order: an uncapped push, or a capped one
while there is room, is posted; ntfy takes the first `takes` posts and the rest stay
pending; a capped push past the room is held, dated `now`. -/
def admitSend (now : Nat) : Nat → Option Nat → List Row → List Row
  | _, _, [] => []
  | room, takes, r :: rs =>
    if r.state = .pending then
      if r.rule.uncapped || decide (0 < room) then
        let room' := if r.rule.uncapped then room else room - 1
        match takes with
        | none => { r with state := .sent, sentAt := some now } :: admitSend now room' none rs
        | some (k + 1) =>
          { r with state := .sent, sentAt := some now } :: admitSend now room' (some k) rs
        | some 0 => r :: admitSend now room' (some 0) rs
      else { r with state := .held, time := now } :: admitSend now room takes rs
    else r :: admitSend now room takes rs

/-- The `seq` of the lost push `admitSend` posts and ntfy takes, if any. -/
def sendsLost : Nat → Option Nat → List Row → Option Nat
  | _, _, [] => none
  | room, takes, r :: rs =>
    if r.state = .pending then
      if r.rule.uncapped || decide (0 < room) then
        let room' := if r.rule.uncapped then room else room - 1
        match takes with
        | none => if r.rule = .lost then some r.seq else sendsLost room' none rs
        | some (k + 1) => if r.rule = .lost then some r.seq else sendsLost room' (some k) rs
        | some 0 => sendsLost room' (some 0) rs
      else sendsLost room takes rs
    else sendsLost room takes rs

/-- Once ntfy takes the lost push, the rows it counted go to `failed`. -/
def failLost : Option Nat → List Row → List Row
  | none, rows => rows
  | some q, rows => rows.map fun r =>
      if r.state = .lost then { r with state := .failed, carrier := some q } else r

/-- Everything `decide` does before the cap. -/
def prepare (i : Input) (s : State) : State :=
  let s := queueNotices i.now i.notices s
  let s := fold i.now s
  let s := decideIncidents i.now i.incidents s
  let s := addDigests i.now i.digests s
  let s := { s with rows := s.rows.map (dropRow i.incidents) }
  loseOverdue i.now s

/-- The cap and the posts. -/
def post (i : Input) (s : State) : State :=
  let r := room i.now s
  { s with rows := failLost (sendsLost r i.takes s.rows) (admitSend i.now r i.takes s.rows) }

/-- One daemon pass. -/
def pass (s : State) (i : Input) : State := post i (prepare i s)

/-- A run of passes from an empty store. -/
def run (inputs : List Input) : State := inputs.foldl pass State.init

/-- A capped push sent in UTC clock hour `h`. -/
def cappedSentIn (h : Nat) (r : Row) : Bool :=
  decide (r.state = .sent) && !r.rule.uncapped &&
    (match r.sentAt with
     | some t => decide (hourOf t = h)
     | none => false)

/-- A capped push sent in the `n` clock hours from hour `a`. -/
def cappedSentInHours (a n : Nat) (r : Row) : Bool :=
  decide (r.state = .sent) && !r.rule.uncapped &&
    (match r.sentAt with
     | some t => decide (a ≤ hourOf t) && decide (hourOf t < a + n)
     | none => false)

/-- Any push sent in clock hour `h`. -/
def sentIn (h : Nat) (r : Row) : Bool :=
  decide (r.state = .sent) &&
    (match r.sentAt with
     | some t => decide (hourOf t = h)
     | none => false)

/-- `r` was delivered: it was sent, or it was folded into a "N more" push
that was sent, or counted in a "N pushes lost" push that was sent, or folded into a "N
more" push that was itself counted in a sent lost push. -/
def told (rows : List Row) (r : Row) : Prop :=
  r.state = .sent ∨
  (r.state = .failed ∧ ∃ l ∈ rows, r.carrier = some l.seq ∧ l.rule = .lost ∧ l.state = .sent) ∨
  (r.state = .summed ∧ ∃ m ∈ rows, r.carrier = some m.seq ∧ m.rule = .more ∧
    (m.state = .sent ∨
     ∃ l ∈ rows, m.state = .failed ∧ m.carrier = some l.seq ∧ l.rule = .lost ∧ l.state = .sent))

end PushPolicy
