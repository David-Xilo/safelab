import PushPolicy.Model

namespace PushPolicy

private def noon : Nat := 12 * 3600
private def high (id : Nat) : Incident := ⟨id, true, [⟨4, false, false⟩]⟩
private def highs (ids : List Nat) : List Incident := ids.map high
private def at' (now : Nat) (incidents : List Incident) (takes : Option Nat := none) : Input :=
  { now, incidents, notices := 0, digests := 0, takes }

/-- F1: eight incidents at 12:00 (6 sent, 2 held); ntfy fails at 13:00, when the "2 more"
push is decided; at 14:00:01 that push is lost and ntfy is back. -/
def lostFold : List Input :=
  [at' noon (highs (List.range 8)), at' (noon + 3600) (highs (List.range 8)) (some 0),
   at' (noon + 2 * 3600 + 1) (highs (List.range 8))]

/-- **F1, fixed. A lost "N more" push counts the alerts inside it.** The phone reads "2
alerts never reached the phone" for the two incidents the lost "2 more" push stood for.
Earlier, a lost push counted rows and read "1 alert". -/
theorem lost_fold_counts_its_alerts :
    ((run lostFold).rows.filter fun r => decide (r.rule = .lost) && decide (r.state = .sent)).map
        (·.count) = [2] ∧
      (run lostFold).rows.countP
        (fun r => decide (r.rule = .incident) && decide (r.state = .summed)) = 2 := by
  decide +kernel

/-- F2: seven incidents at 12:00:50 (one held); at 13:00:50 the "1 more" push and seven
more incidents meet a failing ntfy (6 pending, 1 held); at 14:00:10 ntfy is back. -/
def manyInHour : List Input :=
  [at' (noon + 50) (highs (List.range 7)),
   at' (noon + 3600 + 50) (highs (List.range 14)) (some 0),
   at' (noon + 2 * 3600 + 10) (highs (List.range 14))]

/-- **F2, in the design's words. More than 7 pushes in an hour after ntfy fails.** After
ntfy fails across an hour boundary, the 14:00 hour sends 6 incident pushes and two "N
more" pushes: 8. The cap of 6 capped pushes holds (`cap_holds`); the design's "at most 7
an hour (6 and one "N more")" holds while ntfy takes every push. -/
theorem eight_in_an_hour : (run manyInHour).rows.countP (sentIn 14) = 8 := by
  decide +kernel

/-- F3: eight incidents at 12:10 while ntfy fails. -/
def heldUnsent : List Input := [at' (noon + 600) (highs (List.range 8)) (some 0)]

/-- **F3, in the design's words. Held although nothing was sent.** A pass holds what is
past the room left after its own posts, sent or not: with ntfy failing, 2 of 8 are held
with none sent in the hour, and reach the phone only as "N more" the next hour, while the
6 posted are retried each pass for an hour. -/
theorem held_with_none_sent :
    (run heldUnsent).rows.countP (fun r => decide (r.state = .held)) = 2 ∧
      (run heldUnsent).rows.countP (fun r => decide (r.state = .sent)) = 0 := by
  decide +kernel

end PushPolicy
