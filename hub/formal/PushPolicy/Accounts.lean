import PushPolicy.Told

namespace PushPolicy

theorem mem_failLost {q : Option Nat} {rows : List Row} {x : Row} (hx : x ∈ failLost q rows) :
    ∃ r ∈ rows, x = r ∨ (r.state = .lost ∧ x.state = .failed) := by
  cases q with
  | none => exact ⟨x, hx, Or.inl rfl⟩
  | some q =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    refine ⟨r, hr, ?_⟩
    split
    · next hl => exact Or.inr ⟨hl, rfl⟩
    · exact Or.inl rfl

def heldSince (h : Nat) (r : Row) : Prop := r.state = .held → h ≤ r.time

theorem heldSince_closed (incs : List Incident) (now : Nat) :
    Closed (heldSince (hourStart now)) incs now where
  added r hp _ := by intro h; simp [hp] at h
  summed r c _ _ := by intro h; simp at h
  dropped r _ _ _ _ := by intro h; simp at h
  lost r _ _ := by intro h; simp at h
  sent r _ _ := by intro h; simp at h
  held r _ _ _ := by
    intro _
    show hourStart now ≤ now
    unfold hourStart
    omega
  failed r c _ _ := by intro h; simp at h

theorem fold_heldSince (now : Nat) (s : State) :
    All (heldSince (hourStart now)) (fold now s).rows := by
  unfold fold
  dsimp only
  split
  · next hn =>
    intro r hr hs
    by_cases hb : heldBefore (hourStart now) r = true
    · have := countP_pos_of_mem _ hr hb
      omega
    · simp [heldBefore, hs] at hb
      exact hb
  · apply add_all (heldSince_closed [] now) _ (by intro h; cases h)
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    split
    · intro h; simp at h
    · next hb =>
      intro hs
      simp [heldBefore, hs] at hb
      exact hb

/-- **Held pushes are this hour's.** After a pass, every held push was held in the clock
hour of the pass: the pass folded every older one into its "N more" push. -/
theorem held_this_hour (s : State) (i : Input) :
    ∀ r ∈ (pass s i).rows, r.state = .held → hourStart i.now ≤ r.time := by
  have hQ := heldSince_closed i.incidents i.now
  unfold pass post prepare
  dsimp only
  apply failLost_all hQ
  apply admitSend_all hQ
  apply loseOverdue_all hQ
  apply drop_all hQ
  apply addDigests_all hQ
  apply decideIncidents_all hQ _ _ (fun _ h => h)
  exact fold_heldSince _ _

theorem pass_up_no_pending (s : State) (i : Input) (hup : i.takes = none) :
    ∀ r ∈ (pass s i).rows, r.state ≠ .pending := by
  intro x hx
  unfold pass post at hx
  dsimp only at hx
  rw [hup] at hx
  obtain ⟨r, hr, rfl | ⟨_, hf⟩⟩ := mem_failLost hx
  · exact admitSend_none_pending _ _ _ x hr
  · rw [hf]; simp

theorem pass_up_no_lost (s : State) (i : Input) (hup : i.takes = none) (hl : LostTold s.rows) :
    ∀ r ∈ (pass s i).rows, r.state ≠ .lost := by
  have hp := prepare_lostTold i s hl
  intro x hx
  unfold pass post at hx
  dsimp only at hx
  rw [hup] at hx
  by_cases he : ∃ l ∈ (prepare i s).rows, l.rule = .lost ∧ l.state = .pending
  · obtain ⟨q, hq⟩ := sendsLost_some i.now _ (room i.now (prepare i s)) he
    rw [hq] at hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    split
    · simp
    · next hrl => exact hrl
  · have h0 : lostCount (prepare i s).rows = 0 := by
      cases h : lostCount (prepare i s).rows with
      | zero => rfl
      | succ n =>
        obtain ⟨l, hl, h1, h2, _⟩ := hp (by omega)
        exact absurd ⟨l, hl, h1, h2⟩ he
    obtain ⟨r, hr, rfl | ⟨_, hf⟩⟩ := mem_failLost hx
    · obtain ⟨r', hr', rfl | ⟨hp', rfl⟩ | ⟨hp', _, rfl⟩⟩ := mem_admitSend _ _ _ _ x hr
      · intro hlost
        have := countP_pos_of_mem isLost hr' (by simp [isLost, hlost])
        unfold lostCount at h0
        omega
      · simp
      · simp
    · rw [hf]; simp

theorem pass_carried (s : State) (i : Input) (h : Carried s.rows) : Carried (pass s i).rows :=
  post_carried i _ (prepare_carried i s h)

theorem run_carried (inputs : List Input) : Carried (run inputs).rows := by
  unfold run
  suffices ∀ (l : List Input) (s : State), Carried s.rows → Carried (l.foldl pass s).rows from
    this inputs _ (by intro r hr; simp [State.init] at hr)
  intro l
  induction l with
  | nil => intro s h; exact h
  | cons i is ih => intro s h; exact ih _ (pass_carried s i h)

theorem run_append (inputs : List Input) (i : Input) :
    run (inputs ++ [i]) = pass (run inputs) i := by
  simp [run, List.foldl_append]

/-- **Nothing goes unaccounted.** After a pass in which ntfy took every post, each push
the hub ever decided is told (`told`: sent, or folded into a sent "N more" push, or
counted in a sent "N pushes lost" push, or folded into a "N more" push counted in a sent
lost push), or an incident's push dropped after some pass saw the incident acknowledged
or resolved, or held in this clock hour. -/
theorem good_pass_accounts (inputs : List Input) (i : Input) (hup : i.takes = none) :
    ∀ r ∈ (run (inputs ++ [i])).rows,
      told (run (inputs ++ [i])).rows r ∨
      (r.state = .dropped ∧ r.rule = .incident ∧
        ∃ j ∈ inputs ++ [i], actedOn j.incidents r.subject = true) ∨
      (r.state = .held ∧ hourStart i.now ≤ r.time) := by
  have hok := run_rowOK (inputs ++ [i])
  have hcar := run_carried (inputs ++ [i])
  have hlt : LostTold (run inputs).rows :=
    foldl_lostTold inputs _ (by intro h; simp [lostCount, State.init] at h)
  have hnp := pass_up_no_pending (run inputs) i hup
  have hnl := pass_up_no_lost (run inputs) i hup hlt
  have hheld := held_this_hour (run inputs) i
  rw [run_append] at hok hcar ⊢
  intro r hr
  cases hs : r.state with
  | pending => exact absurd hs (hnp r hr)
  | lost => exact absurd hs (hnl r hr)
  | held => exact Or.inr (Or.inr ⟨rfl, hheld r hr hs⟩)
  | sent => exact Or.inl (Or.inl hs)
  | dropped => exact Or.inr (Or.inl ⟨rfl, (hok r hr).2.1 hs⟩)
  | failed => exact Or.inl (Or.inr (Or.inl ⟨hs, (hcar r hr).2 hs⟩))
  | summed =>
    left; right; right
    refine ⟨hs, ?_⟩
    obtain ⟨m, hm, hc, hmr⟩ := (hcar r hr).1 hs
    refine ⟨m, hm, hc, hmr, ?_⟩
    have hmu : m.rule.uncapped = true := by rw [hmr]; rfl
    cases hms : m.state with
    | sent => exact Or.inl rfl
    | failed =>
      obtain ⟨l, hl, hlc, hlr, hls⟩ := (hcar m hm).2 hms
      exact Or.inr ⟨l, hl, rfl, hlc, hlr, hls⟩
    | pending => exact absurd hms (hnp m hm)
    | lost => exact absurd hms (hnl m hm)
    | held =>
      have := (hok m hm).1 (Or.inl hms)
      rw [hmu] at this; cases this
    | summed =>
      have := (hok m hm).1 (Or.inr hms)
      rw [hmu] at this; cases this
    | dropped =>
      have := ((hok m hm).2.1 hms).1
      rw [hmr] at this; cases this

def HasRow (rows : List Row) (rule : Rule) (subject : Nat) : Prop :=
  ∃ r ∈ rows, r.rule = rule ∧ r.subject = subject

theorem hasRow_add {s : State} {rule rule' : Rule} {subject subject' count time : Nat}
    (h : HasRow s.rows rule subject) : HasRow (s.add rule' subject' count time).rows rule subject := by
  obtain ⟨r, hr, h1, h2⟩ := h
  exact ⟨r, mem_add.2 (Or.inl hr), h1, h2⟩

theorem hasRow_map (f : Row → Row) (rows : List Row) (rule : Rule) (subject : Nat)
    (hf : ∀ r, (f r).rule = r.rule ∧ (f r).subject = r.subject) (h : HasRow rows rule subject) :
    HasRow (rows.map f) rule subject := by
  obtain ⟨r, hr, h1, h2⟩ := h
  exact ⟨f r, List.mem_map_of_mem hr, (hf r).1.trans h1, (hf r).2.trans h2⟩

theorem decideIncidents_hasRow_mono (now : Nat) (rule : Rule) (subject : Nat) :
    ∀ (l : List Incident) (s : State), HasRow s.rows rule subject →
      HasRow (decideIncidents now l s).rows rule subject
  | [], _, h => h
  | i :: is, s, h => by
    simp only [decideIncidents, List.foldl_cons]
    apply decideIncidents_hasRow_mono now rule subject is
    unfold decideIncident
    split
    · exact hasRow_add h
    · exact h

theorem decideIncidents_hasRow (now : Nat) :
    ∀ (l : List Incident) (s : State), ∀ inc ∈ l, inc.pushes = true →
      HasRow (decideIncidents now l s).rows .incident inc.id
  | [], _, _, h, _ => by simp at h
  | i :: is, s, inc, hinc, hp => by
    simp only [decideIncidents, List.foldl_cons]
    rcases List.mem_cons.1 hinc with rfl | hinc
    · apply decideIncidents_hasRow_mono
      unfold decideIncident
      split
      · exact ⟨_, mem_add.2 (Or.inr rfl), rfl, rfl⟩
      · next hn =>
        simp only [hp, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hn
        obtain ⟨r, hr, hr'⟩ := List.any_eq_true.1 hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
        exact ⟨r, hr, hr'.1, hr'.2⟩
    · exact decideIncidents_hasRow now is _ inc hinc hp

theorem addDigests_hasRow (now : Nat) (rule : Rule) (subject : Nat) :
    ∀ n (s : State), HasRow s.rows rule subject → HasRow (addDigests now n s).rows rule subject
  | 0, _, h => h
  | n + 1, s, h => by
    rw [addDigests]
    exact addDigests_hasRow now rule subject n _ (hasRow_add h)

theorem loseOverdue_hasRow (now : Nat) (s : State) (subject : Nat)
    (h : HasRow s.rows .incident subject) : HasRow (loseOverdue now s).rows .incident subject := by
  unfold loseOverdue
  dsimp only
  split
  · exact h
  · apply hasRow_add
    obtain ⟨r, hr, h1, h2⟩ := h
    refine ⟨if overdue now r = true then { r with state := .lost } else r,
      List.mem_filter.2 ⟨List.mem_map_of_mem hr, ?_⟩, ?_, ?_⟩
    · split <;> simp [pendingLostPush, h1]
    · split <;> exact h1
    · split <;> exact h2

theorem post_hasRow (i : Input) (p : State) (subject : Nat)
    (h : HasRow p.rows .incident subject) : HasRow (post i p).rows .incident subject := by
  unfold post
  dsimp only
  obtain ⟨r, hr, h1, h2⟩ := h
  obtain ⟨x, hx, _, hxr, hxs, _⟩ := admitSend_keeps i.now p.rows (room i.now p) i.takes r hr
  generalize sendsLost (room i.now p) i.takes p.rows = q
  cases q with
  | none => exact ⟨x, hx, hxr.trans h1, hxs.trans h2⟩
  | some q =>
    refine ⟨_, List.mem_map_of_mem hx, ?_, ?_⟩
    · split <;> exact hxr.trans h1
    · split <;> exact hxs.trans h2

/-- **Every incident that needs a push has one.** After a pass, each incident the pass saw
New with a member that may push has an incident push row. -/
theorem new_high_has_a_push (s : State) (i : Input) :
    ∀ inc ∈ i.incidents, inc.pushes = true → HasRow (pass s i).rows .incident inc.id := by
  intro inc hinc hp
  apply post_hasRow
  unfold prepare
  dsimp only
  apply loseOverdue_hasRow
  apply hasRow_map _ _ _ _ (fun r => by unfold dropRow; split <;> exact ⟨rfl, rfl⟩)
  apply addDigests_hasRow
  exact decideIncidents_hasRow _ _ _ inc hinc hp

end PushPolicy
