import PushPolicy

open PushPolicy

def PushPolicy.Rule.letter : Rule → String
  | .incident => "i" | .notify => "n" | .down => "d" | .back => "b"
  | .more => "m" | .digest => "g" | .lost => "l"

def PushPolicy.St.letter : St → String
  | .pending => "p" | .held => "h" | .sent => "s" | .summed => "u"
  | .dropped => "x" | .lost => "o" | .failed => "f"

def rowsText (rows : List Row) : String :=
  " ".intercalate (rows.map fun r => r.rule.letter ++ r.state.letter ++ toString r.count)

def boolJson (b : Bool) : String := if b then "true" else "false"

def memberJson (m : Member) : String :=
  s!"[{m.severity},{boolJson m.late},{boolJson m.test}]"

def incidentJson (i : Incident) : String :=
  s!"\{\"id\":{i.id},\"new\":{boolJson i.isNew},\"members\":[{",".intercalate (i.members.map memberJson)}]}"

def takesJson : Option Nat → String
  | none => "null"
  | some k => toString k

def sentRows (s : State) : Nat := s.rows.countP fun r => decide (r.state = .sent)

/-- One pass and what the model expects of it. -/
def passJson (before : State) (i : Input) : String × State :=
  let after := pass before i
  let held := after.rows.countP fun r => decide (r.state = .held) && decide (r.time = i.now)
  let json := s!"\{\"now\":{i.now},\"incidents\":[{",".intercalate (i.incidents.map incidentJson)}]," ++
    s!"\"notices\":{i.notices},\"digests\":{i.digests},\"takes\":{takesJson i.takes}," ++
    s!"\"sent\":{sentRows after - sentRows before},\"held\":{held}," ++
    s!"\"rows\":\"{rowsText after.rows}\"}"
  (json, after)

def traceJson (name : String) (inputs : List Input) : String := Id.run do
  let mut s := State.init
  let mut out : Array String := #[]
  for i in inputs do
    let (j, s') := passJson s i
    out := out.push j
    s := s'
  return s!"\{\"name\":\"{name}\",\"passes\":[\n{",\n".intercalate out.toList}]}"

/-- 12:00 on the replay's day, in seconds from its midnight. -/
def noon : Nat := 12 * 3600

def high (id : Nat) : Incident := ⟨id, true, [⟨4, false, false⟩]⟩
def highs (ids : List Nat) : List Incident := ids.map high
def acked (i : Incident) : Incident := { i with isNew := false }

def at' (now : Nat) (incidents : List Incident) (takes : Option Nat := none)
    (notices digests : Nat := 0) : Input :=
  { now, incidents, notices, digests, takes }

/-- Eight incidents at 12:59: six sent, two held; the next hour folds them. -/
def capAndFold : List Input :=
  let incs := highs (List.range 8)
  [at' (noon + 59 * 60) incs, at' (noon + 59 * 60 + 30) incs,
   at' (noon + 3600) (incs ++ [high 8])]

/-- ntfy down for over an hour: the incidents are lost and counted once it is back. -/
def lostAndCounted : List Input :=
  [at' noon [high 0] (some 0), at' (noon + 1800) (highs [0, 1]) (some 0),
   at' (noon + 3601) (highs [0, 1]) (some 0), at' (noon + 3 * 3600) (highs [0, 1]) (some 0),
   at' (noon + 3 * 3600 + 30) (highs [0, 1])]

/-- Notices share the cap; a 7th in an hour is refused. -/
def notices : List Input :=
  [at' noon (highs [0, 1, 2, 3, 4]) (notices := 3), at' (noon + 600) [] (notices := 5),
   at' (noon + 3600) [] (notices := 1)]

/-- An incident acknowledged while its push is held, or pending, sends nothing. -/
def ackedHeld : List Input :=
  let incs := highs (List.range 8)
  [at' (noon + 600) incs (some 0),
   at' (noon + 900) (incs.map fun i => if i.id = 7 ∨ i.id = 0 then acked i else i) (some 0),
   at' (noon + 3600) (incs.map fun i => if i.id = 7 ∨ i.id = 0 then acked i else i)]

/-- Late, test and Medium members never push. -/
def gate : List Input :=
  [at' noon [⟨0, true, [⟨5, true, false⟩]⟩, ⟨1, true, [⟨6, false, true⟩]⟩,
             ⟨2, true, [⟨3, false, false⟩]⟩, ⟨3, true, [⟨99, false, false⟩]⟩,
             ⟨4, true, [⟨3, false, false⟩, ⟨5, false, false⟩]⟩]]

/-- The digest goes past a full cap. -/
def digestPastCap : List Input :=
  [at' noon (highs (List.range 7)) (digests := 1)]

def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A number below `n` and the next seed. -/
def pick (seed n : Nat) : Nat × Nat :=
  let s := lcg seed
  ((s / 65536) % n, s)

def randomMember (seed : Nat) : Member × Nat := Id.run do
  let (sv, s) := pick seed 6
  let (l, s) := pick s 8
  let (t, s) := pick s 8
  return (⟨[3, 4, 4, 5, 6, 99][sv]!, l == 0, t == 0⟩, s)

def randomRun (seed0 : Nat) : List Input := Id.run do
  let mut seed := seed0
  let mut now := noon - 600
  let mut incs : Array Incident := #[]
  let mut out : Array Input := #[]
  let mut down := false
  for _ in [0:12] do
    let (step, s) := pick seed 6
    seed := s
    now := now + [30, 60, 600, 1800, 3600, 5400][step]!
    let (n, s) := pick seed 4
    seed := s
    for _ in [0:n] do
      let (k, s) := pick seed 3
      seed := s
      let mut members := []
      for _ in [0:k + 1] do
        let (m, s) := randomMember seed
        seed := s
        members := m :: members
      incs := incs.push ⟨incs.size, true, members⟩
    let (a, s) := pick seed 4
    seed := s
    if a == 0 && incs.size > 0 then
      let (j, s) := pick seed incs.size
      seed := s
      incs := incs.modify j fun i => { i with isNew := !i.isNew }
    let (no, s) := pick seed 5
    seed := s
    let (dg, s) := pick seed 10
    seed := s
    let (f, s) := pick seed 6
    seed := s
    if f == 0 then down := !down
    let (k, s) := pick seed 4
    seed := s
    let takes := if down then some 0 else if f == 1 then some k else none
    out := out.push { now, incidents := incs.toList, notices := if no ≥ 3 then no - 2 else 0,
                      digests := if dg == 0 then 1 else 0, takes }
  return out.toList

def runs : List (String × List Input) :=
  [("cap and fold", capAndFold), ("lost and counted", lostAndCounted),
   ("notices", notices), ("acknowledged while held", ackedHeld), ("gate", gate),
   ("digest past the cap", digestPastCap), ("finding 1: lost fold", lostFold),
   ("finding 2: eight in an hour", manyInHour), ("finding 3: held unsent", heldUnsent)] ++
  (List.range 40).map fun k => (s!"random {k}", randomRun (k + 1))

def main : IO Unit := do
  IO.println "{\"traces\":["
  IO.println (",\n".intercalate (runs.map fun (n, i) => traceJson n i))
  IO.println "]}"
