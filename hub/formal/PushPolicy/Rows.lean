import PushPolicy.Lemmas

namespace PushPolicy

def All (Q : Row → Prop) (rows : List Row) : Prop := ∀ r ∈ rows, Q r

/-- The changes a pass makes to a row, each kept by `Q`. -/
structure Closed (Q : Row → Prop) (incs : List Incident) (now : Nat) : Prop where
  added : ∀ r : Row, r.state = .pending →
    (r.rule = .incident → ∃ inc ∈ incs, inc.id = r.subject ∧ inc.pushes = true) → Q r
  summed : ∀ r c, Q r → r.state = .held → Q { r with state := .summed, carrier := some c }
  dropped : ∀ r, Q r → r.rule = .incident → (r.state = .pending ∨ r.state = .held) →
    actedOn incs r.subject = true → Q { r with state := .dropped }
  lost : ∀ r, Q r → r.state = .pending → Q { r with state := .lost }
  sent : ∀ r, Q r → r.state = .pending → Q { r with state := .sent, sentAt := some now }
  held : ∀ r, Q r → r.state = .pending → r.rule.uncapped = false →
    Q { r with state := .held, time := now }
  failed : ∀ r c, Q r → r.state = .lost → Q { r with state := .failed, carrier := some c }

section
variable {Q : Row → Prop} {incs : List Incident} {tnow : Nat}

theorem add_all (hQ : Closed Q incs tnow) {s : State} {rule : Rule} {subject count time : Nat}
    (h : All Q s.rows)
    (hi : rule = .incident → ∃ inc ∈ incs, inc.id = subject ∧ inc.pushes = true) :
    All Q (s.add rule subject count time).rows := by
  intro x hx
  rcases mem_add.1 hx with hx | rfl
  · exact h x hx
  · exact hQ.added _ rfl hi

theorem queueNotices_all (hQ : Closed Q incs tnow) (now : Nat) :
    ∀ n (s : State), All Q s.rows → All Q (queueNotices now n s).rows
  | 0, _, h => h
  | n + 1, s, h => by
    rw [queueNotices]
    apply queueNotices_all hQ now n
    unfold queueNotice
    split
    · exact add_all hQ h (by intro h; cases h)
    · exact h

theorem fold_all (hQ : Closed Q incs tnow) (now : Nat) (s : State) (h : All Q s.rows) :
    All Q (fold now s).rows := by
  unfold fold
  dsimp only
  split
  · exact h
  · apply add_all hQ _ (by intro h; cases h)
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    split
    · next hb =>
      have hs : r.state = .held := by simp [heldBefore] at hb; exact hb.1
      exact hQ.summed r _ (h r hr) hs
    · exact h r hr

theorem decideIncidents_all (hQ : Closed Q incs tnow) (now : Nat) :
    ∀ (l : List Incident), (∀ inc ∈ l, inc ∈ incs) →
      ∀ (s : State), All Q s.rows → All Q (decideIncidents now l s).rows
  | [], _, _, h => h
  | i :: is, hl, s, h => by
    simp only [decideIncidents, List.foldl_cons]
    apply decideIncidents_all hQ now is (fun inc hi => hl inc (by simp [hi]))
    unfold decideIncident
    split
    · next hp =>
      apply add_all hQ h
      intro _
      refine ⟨i, hl i (by simp), rfl, ?_⟩
      simp only [Bool.and_eq_true] at hp
      exact hp.1
    · exact h

theorem addDigests_all (hQ : Closed Q incs tnow) (now : Nat) :
    ∀ n (s : State), All Q s.rows → All Q (addDigests now n s).rows
  | 0, _, h => h
  | n + 1, s, h => by
    rw [addDigests]
    exact addDigests_all hQ now n _ (add_all hQ h (by intro h; cases h))

theorem drop_all (hQ : Closed Q incs tnow) (rows : List Row) (h : All Q rows) :
    All Q (rows.map (dropRow incs)) := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  unfold dropRow
  split
  · next hc => exact hQ.dropped r (h r hr) hc.1 hc.2.1 hc.2.2
  · exact h r hr

theorem loseOverdue_all (hQ : Closed Q incs tnow) (now : Nat) (s : State) (h : All Q s.rows) :
    All Q (loseOverdue now s).rows := by
  unfold loseOverdue
  dsimp only
  split
  · exact h
  · apply add_all hQ _ (by intro h; cases h)
    intro x hx
    have hx := (List.mem_filter.1 hx).1
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    split
    · next ho =>
      have hs : r.state = .pending := by simp [overdue] at ho; exact ho.1.1
      exact hQ.lost r (h r hr) hs
    · exact h r hr

theorem prepare_all {i : Input} (hQ : Closed Q i.incidents i.now) (s : State) (h : All Q s.rows) :
    All Q (prepare i s).rows := by
  unfold prepare
  dsimp only
  apply loseOverdue_all hQ
  apply drop_all hQ
  apply addDigests_all hQ
  apply decideIncidents_all hQ _ _ (fun _ h => h)
  apply fold_all hQ
  exact queueNotices_all hQ _ _ _ h

/-- A row of the cap step: as it was, or a pending one sent, or a pending capped one held. -/
theorem mem_admitSend (now : Nat) :
    ∀ (rows : List Row) (room : Nat) (takes : Option Nat) (x : Row),
      x ∈ admitSend now room takes rows → ∃ r ∈ rows,
        x = r ∨ (r.state = .pending ∧ x = { r with state := .sent, sentAt := some now }) ∨
        (r.state = .pending ∧ r.rule.uncapped = false ∧ x = { r with state := .held, time := now })
  | [], _, _, x, hx => by simp [admitSend] at hx
  | r :: rs, room, takes, x, hx => by
    have tail : ∀ room takes, x ∈ admitSend now room takes rs → ∃ r' ∈ r :: rs,
        x = r' ∨ (r'.state = .pending ∧ x = { r' with state := .sent, sentAt := some now }) ∨
        (r'.state = .pending ∧ r'.rule.uncapped = false ∧
          x = { r' with state := .held, time := now }) := by
      intro room takes hx
      obtain ⟨r', hr', h⟩ := mem_admitSend now rs room takes x hx
      exact ⟨r', by simp [hr'], h⟩
    unfold admitSend at hx
    split at hx
    · next hp =>
      split at hx
      · dsimp only at hx
        split at hx
        all_goals
          rcases List.mem_cons.1 hx with e | hx
          · first
              | exact ⟨r, by simp, Or.inr (Or.inl ⟨hp, e⟩)⟩
              | exact ⟨r, by simp, Or.inl e⟩
          · exact tail _ _ hx
      · next hc =>
        rcases List.mem_cons.1 hx with e | hx
        · refine ⟨r, by simp, Or.inr (Or.inr ⟨hp, ?_, e⟩)⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
          simpa using hc.1
        · exact tail _ _ hx
    · rcases List.mem_cons.1 hx with e | hx
      · exact ⟨r, by simp, Or.inl e⟩
      · exact tail _ _ hx

theorem admitSend_all (hQ : Closed Q incs tnow) (room : Nat) (takes : Option Nat)
    (rows : List Row) (h : All Q rows) : All Q (admitSend tnow room takes rows) := by
  intro x hx
  obtain ⟨r, hr, e | ⟨hp, e⟩ | ⟨hp, hu, e⟩⟩ := mem_admitSend tnow rows room takes x hx
  · exact e ▸ h r hr
  · exact e ▸ hQ.sent r (h r hr) hp
  · exact e ▸ hQ.held r (h r hr) hp hu

theorem failLost_all (hQ : Closed Q incs tnow) (q : Option Nat) (rows : List Row)
    (h : All Q rows) : All Q (failLost q rows) := by
  cases q with
  | none => exact h
  | some q =>
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    split
    · next hl => exact hQ.failed r _ (h r hr) hl
    · exact h r hr

theorem pass_all {i : Input} (hQ : Closed Q i.incidents i.now) (s : State) (h : All Q s.rows) :
    All Q (pass s i).rows := by
  unfold pass post
  dsimp only
  exact failLost_all hQ _ _ (admitSend_all hQ _ _ _ (prepare_all hQ s h))

end

/-- The row-by-row invariant, over the passes `H`. -/
def rowOK (H : List Input) (r : Row) : Prop :=
  ((r.state = .held ∨ r.state = .summed) → r.rule.uncapped = false) ∧
  (r.state = .dropped → r.rule = .incident ∧ ∃ j ∈ H, actedOn j.incidents r.subject = true) ∧
  (r.rule = .incident → ∃ j ∈ H, ∃ inc ∈ j.incidents, inc.id = r.subject ∧ inc.pushes = true)

theorem rowOK_closed (H : List Input) (i : Input) (hi : i ∈ H) :
    Closed (rowOK H) i.incidents i.now where
  added r hp ho := by
    refine ⟨by intro h; rcases h with h | h <;> simp [hp] at h, by simp [hp], ?_⟩
    intro hr
    obtain ⟨inc, hinc, hid, hpush⟩ := ho hr
    exact ⟨i, hi, inc, hinc, hid, hpush⟩
  summed r c h hs := ⟨fun _ => h.1 (Or.inl hs), by simp, h.2.2⟩
  dropped r h hr _ ha := ⟨by simp, fun _ => ⟨hr, i, hi, ha⟩, h.2.2⟩
  lost r h _ := ⟨by simp, by simp, h.2.2⟩
  sent r h _ := ⟨by simp, by simp, h.2.2⟩
  held r h _ hu := ⟨fun _ => hu, by simp, h.2.2⟩
  failed r c h _ := ⟨by simp, by simp, h.2.2⟩

theorem run_rowOK (inputs : List Input) : All (rowOK inputs) (run inputs).rows := by
  unfold run
  suffices ∀ (l : List Input), (∀ i ∈ l, i ∈ inputs) →
      ∀ s : State, All (rowOK inputs) s.rows → All (rowOK inputs) (l.foldl pass s).rows from
    this inputs (fun _ h => h) _ (by intro r hr; simp [State.init] at hr)
  intro l
  induction l with
  | nil => intro _ s h; exact h
  | cons i is ih =>
    intro hl s h
    exact ih (fun j hj => hl j (by simp [hj])) _
      (pass_all (rowOK_closed inputs i (hl i (by simp))) s h)

/-- **The uncapped pushes are never held.** "N more", the digest's push and the "N pushes
lost" push are never held, so they never wait on the cap (D6, D14). -/
theorem uncapped_never_held (inputs : List Input) :
    ∀ r ∈ (run inputs).rows, r.state = .held → r.rule.uncapped = false :=
  fun r hr hs => ((run_rowOK inputs) r hr).1 (Or.inl hs)

/-- **A push is dropped only after its incident was acted on.** A dropped push is an incident's,
and some pass saw that incident acknowledged or resolved. -/
theorem dropped_only_after_ack (inputs : List Input) :
    ∀ r ∈ (run inputs).rows, r.state = .dropped →
      r.rule = .incident ∧ ∃ i ∈ inputs, actedOn i.incidents r.subject = true :=
  fun r hr hs => ((run_rowOK inputs) r hr).2.1 hs

/-- **Only an incident that may push gets a push**: one some pass saw New with
a member at High to Fatal that is neither late nor marked `test`. -/
theorem incident_push_needs_a_pushing_member (inputs : List Input) :
    ∀ r ∈ (run inputs).rows, r.rule = .incident →
      ∃ i ∈ inputs, ∃ inc ∈ i.incidents, inc.id = r.subject ∧ inc.pushes = true :=
  fun r hr hi => ((run_rowOK inputs) r hr).2.2 hi

/-- A late or `test` member never pushes. -/
theorem late_or_test_never_pushes (m : Member) (h : m.late = true ∨ m.test = true) :
    m.pushes = false := by
  rcases h with h | h <;> simp [Member.pushes, h]

/-- An incident of Medium members only (one a rule with precision ≥ 0.5 on ≥ 10 labels may
open alone, D19) never pushes until a High member joins it. -/
theorem medium_only_never_pushes (i : Incident) (h : ∀ m ∈ i.members, m.severity < 4) :
    i.pushes = false := by
  unfold Incident.pushes
  cases hn : i.isNew
  · rfl
  · simp only [Bool.true_and, List.any_eq_false]
    intro m hm
    have := h m hm
    simp [Member.pushes]
    omega

end PushPolicy
