import PushPolicy.Lemmas

namespace PushPolicy

/-- The capped pushes sent in hour `h`. -/
def sentCount (h : Nat) (rows : List Row) : Nat := rows.countP (cappedSentIn h)

theorem add_sent (s : State) (rule : Rule) (subject count time h : Nat) :
    sentCount h (s.add rule subject count time).rows = sentCount h s.rows := by
  simp [sentCount, State.add, List.countP_append, cappedSentIn]

theorem queueNotices_sent (now h : Nat) :
    ∀ n s, sentCount h (queueNotices now n s).rows = sentCount h s.rows
  | 0, _ => rfl
  | n + 1, s => by
    rw [queueNotices, queueNotices_sent now h n]
    unfold queueNotice
    split
    · exact add_sent ..
    · rfl

theorem fold_sent (now h : Nat) (s : State) :
    sentCount h (fold now s).rows = sentCount h s.rows := by
  unfold fold
  dsimp only
  split
  · rfl
  · rw [add_sent]
    apply countP_map_congr
    intro r _
    by_cases hb : heldBefore (hourStart now) r = true
    · have hs : r.state = .held := by simp [heldBefore] at hb; exact hb.1
      simp [hb, cappedSentIn, hs]
    · simp [hb]

theorem decideIncidents_sent (now h : Nat) :
    ∀ (incs : List Incident) (s : State),
      sentCount h (decideIncidents now incs s).rows = sentCount h s.rows
  | [], _ => rfl
  | i :: is, s => by
    have ih := decideIncidents_sent now h is (decideIncident now s i)
    simp only [decideIncidents, List.foldl_cons] at ih ⊢
    rw [ih]
    unfold decideIncident
    split
    · exact add_sent ..
    · rfl

theorem addDigests_sent (now h : Nat) :
    ∀ n s, sentCount h (addDigests now n s).rows = sentCount h s.rows
  | 0, _ => rfl
  | n + 1, s => by rw [addDigests, addDigests_sent now h n, add_sent]

theorem dropRow_sent (incs : List Incident) (h : Nat) (r : Row) :
    cappedSentIn h (dropRow incs r) = cappedSentIn h r := by
  unfold dropRow
  split
  · next hc =>
    rcases hc with ⟨_, hs | hs, _⟩ <;> simp [cappedSentIn, hs]
  · rfl

theorem loseOverdue_sent (now h : Nat) (s : State) :
    sentCount h (loseOverdue now s).rows = sentCount h s.rows := by
  unfold loseOverdue
  dsimp only
  split
  · rfl
  · rw [add_sent]
    unfold sentCount
    rw [countP_filter_of]
    · apply countP_map_congr
      intro r _
      by_cases ho : overdue now r = true
      · have hs : r.state = .pending := by simp [overdue] at ho; exact ho.1.1
        simp [ho, cappedSentIn, hs]
      · simp [ho]
    · intro r _ hr
      have hs : r.state = .sent := by simp [cappedSentIn] at hr; exact hr.1.1
      simp [pendingLostPush, hs]

theorem prepare_sent (i : Input) (s : State) (h : Nat) :
    sentCount h (prepare i s).rows = sentCount h s.rows := by
  unfold prepare
  dsimp only
  rw [loseOverdue_sent]
  show sentCount h (List.map (dropRow i.incidents) _) = _
  unfold sentCount
  rw [countP_map_congr (cappedSentIn h) (cappedSentIn h) (dropRow i.incidents) _
        (fun r _ => dropRow_sent i.incidents h r)]
  rw [← sentCount, addDigests_sent, decideIncidents_sent, fold_sent, queueNotices_sent]
  rfl

/-- The cap step sends at most `room` capped pushes, all in the hour of `now`. -/
theorem admitSend_sent (now h : Nat) :
    ∀ (rows : List Row) (room : Nat) (takes : Option Nat),
      sentCount h (admitSend now room takes rows) ≤
        sentCount h rows + (if hourOf now = h then room else 0)
  | [], _, _ => by simp [admitSend, sentCount]
  | r :: rs, room, takes => by
    have ih := fun room takes => admitSend_sent now h rs room takes
    unfold sentCount at ih ⊢
    by_cases hp : r.state = .pending
    · have hr : cappedSentIn h r = false := by simp [cappedSentIn, hp]
      cases hu : r.rule.uncapped
      · by_cases h0 : 0 < room
        · have := ih (room - 1)
          rcases takes with _ | _ | k
          · have := this none
            simp only [admitSend, hp, hu, h0, ite_true, Bool.false_or, decide_true,
              List.countP_cons, hr, Bool.false_eq_true, ite_false] at this ⊢
            by_cases hh : hourOf now = h <;> simp [cappedSentIn, hu, hh] at this ⊢ <;> omega
          · have := this (some 0)
            simp only [admitSend, hp, hu, h0, ite_true, Bool.false_or, decide_true,
              List.countP_cons, hr, Bool.false_eq_true, ite_false] at this ⊢
            by_cases hh : hourOf now = h <;> simp [hh] at this ⊢ <;> omega
          · have := this (some k)
            simp only [admitSend, hp, hu, h0, ite_true, Bool.false_or, decide_true,
              List.countP_cons, hr, Bool.false_eq_true, ite_false] at this ⊢
            by_cases hh : hourOf now = h <;> simp [cappedSentIn, hu, hh] at this ⊢ <;> omega
        · have := ih room takes
          have h0' : room = 0 := by omega
          subst h0'
          simp only [admitSend, hp, hu, ite_true, Bool.false_or, List.countP_cons, hr]
          simp [cappedSentIn] at this ⊢
          omega
      · have := ih room
        rcases takes with _ | _ | k
        · have := this none
          simp [admitSend, hp, hu, cappedSentIn] at this ⊢
          omega
        · have := this (some 0)
          simp [admitSend, hp, hu, hr] at this ⊢
          omega
        · have := this (some k)
          simp [admitSend, hp, hu, cappedSentIn] at this ⊢
          omega
    · have := ih room takes
      simp only [admitSend, hp, ite_false, List.countP_cons]
      split <;> omega

theorem failLost_sent (q : Option Nat) (rows : List Row) (h : Nat) :
    sentCount h (failLost q rows) = sentCount h rows := by
  cases q with
  | none => rfl
  | some q =>
    apply countP_map_congr
    intro r _
    split
    · next hl => simp [cappedSentIn, hl]
    · rfl

/-- A capped push sent in the hour of `now` is in the cap's count. -/
theorem cappedSentIn_since (now : Nat) (r : Row) :
    cappedSentIn (hourOf now) r = true → cappedSentSince (hourStart now) r = true := by
  unfold cappedSentIn cappedSentSince hourOf hourStart hourLen
  cases r.sentAt with
  | none => simp
  | some t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨hs, ht⟩
    exact ⟨hs, by omega⟩

/-- At most 6 capped pushes in each clock hour. -/
def CapOK (s : State) : Prop := ∀ h, sentCount h s.rows ≤ cap

theorem pass_cap (s : State) (i : Input) (hs : CapOK s) : CapOK (pass s i) := by
  intro h
  unfold pass post
  dsimp only
  rw [failLost_sent]
  have hp := prepare_sent i s h
  have ha := admitSend_sent i.now h (prepare i s).rows (room i.now (prepare i s)) i.takes
  have hle : sentCount (hourOf i.now) (prepare i s).rows ≤
      (prepare i s).rows.countP (cappedSentSince (hourStart i.now)) :=
    countP_le_of _ _ _ (fun r _ => cappedSentIn_since i.now r)
  have hcap := hs h
  have hcap' := hs (hourOf i.now)
  rw [← prepare_sent i s (hourOf i.now)] at hcap'
  simp only [room] at ha ⊢
  by_cases hh : hourOf i.now = h
  · subst hh
    simp only [ite_true] at ha
    unfold cap at *
    omega
  · simp only [hh, ite_false] at ha
    omega

theorem init_cap : CapOK State.init := by
  intro h
  simp [sentCount, State.init, cap]

theorem foldl_cap (inputs : List Input) :
    ∀ s, CapOK s → CapOK (inputs.foldl pass s) := by
  induction inputs with
  | nil => intro s hs; exact hs
  | cons i is ih => intro s hs; exact ih _ (pass_cap s i hs)

/-- **The cap.** In every UTC clock hour at most 6 capped pushes are sent. -/
theorem cap_holds (inputs : List Input) (h : Nat) :
    (run inputs).rows.countP (cappedSentIn h) ≤ 6 :=
  foldl_cap inputs _ init_cap h

/-- The capped pushes sent in `n` hours from hour `a`, at most 6 an hour. -/
theorem hours_cap (rows : List Row) (hc : ∀ h, sentCount h rows ≤ cap) (a : Nat) :
    ∀ n, rows.countP (cappedSentInHours a n) ≤ cap * n
  | 0 => by
    rw [countP_eq_zero_of]
    · omega
    · intro r _
      unfold cappedSentInHours
      cases r.sentAt <;> simp
  | n + 1 => by
    have ih := hours_cap rows hc a n
    have hn := hc (a + n)
    have := countP_le_add (cappedSentInHours a (n + 1)) (cappedSentInHours a n)
      (cappedSentIn (a + n)) rows (by
        intro r _
        unfold cappedSentInHours cappedSentIn
        cases r.sentAt with
        | none => simp
        | some t =>
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          intro ⟨hs, h1, h2⟩
          by_cases hlt : hourOf t < a + n
          · exact Or.inl ⟨hs, h1, hlt⟩
          · exact Or.inr ⟨hs, by omega⟩)
    unfold sentCount at hn
    rw [Nat.mul_succ]
    omega

/-- **The day.** In every UTC day (hours `24 d` to `24 d + 23`) at most 144 capped pushes
are sent: the hub stays under ntfy.sh's 250 a day with 106 to spare for the uncapped. -/
theorem day_cap_holds (inputs : List Input) (d : Nat) :
    (run inputs).rows.countP (cappedSentInHours (24 * d) 24) ≤ 144 :=
  hours_cap _ (foldl_cap inputs _ init_cap) (24 * d) 24

end PushPolicy
