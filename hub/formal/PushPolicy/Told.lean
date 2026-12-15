import PushPolicy.Rows

namespace PushPolicy

/-- The lost rows. -/
def lostCount (rows : List Row) : Nat := rows.countP isLost

/-- While any row is lost, a pending lost push says the alerts behind them all. -/
def LostTold (rows : List Row) : Prop :=
  0 < lostCount rows →
    ∃ l ∈ rows, l.rule = .lost ∧ l.state = .pending ∧ l.count = lostSum rows

theorem lostSum_append : ∀ (a b : List Row), lostSum (a ++ b) = lostSum a + lostSum b
  | [], b => by simp [lostSum]
  | r :: rs, b => by simp [lostSum, lostSum_append rs b, Nat.add_assoc]

/-- A map that keeps each row's weight keeps the sum. -/
theorem lostSum_map (f : Row → Row) :
    ∀ (rows : List Row), (∀ r ∈ rows, lostWeight (f r) = lostWeight r) →
      lostSum (rows.map f) = lostSum rows
  | [], _ => rfl
  | r :: rs, h => by
    have ih := lostSum_map f rs (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, lostSum, h r (by simp), ih]

/-- A pending row stands for no lost alert. -/
theorem lostWeight_pending (r : Row) (h : r.state = .pending) : lostWeight r = 0 := by
  simp [lostWeight, isLost, h]

theorem lostTold_add {s : State} {rule : Rule} {subject count time : Nat}
    (h : LostTold s.rows) : LostTold (s.add rule subject count time).rows := by
  have hc : lostCount (s.add rule subject count time).rows = lostCount s.rows := by
    simp [lostCount, State.add, List.countP_append, isLost]
  have hs : lostSum (s.add rule subject count time).rows = lostSum s.rows := by
    simp [State.add, lostSum_append, lostSum, lostWeight, isLost]
  intro hpos
  rw [hc] at hpos
  rw [hs]
  obtain ⟨l, hl, h1, h2, h3⟩ := h hpos
  exact ⟨l, mem_add.2 (Or.inl hl), h1, h2, h3⟩

theorem lostTold_map (f : Row → Row) (rows : List Row)
    (hf1 : ∀ r ∈ rows, isLost (f r) = isLost r)
    (hf2 : ∀ r ∈ rows, r.rule = .lost → r.state = .pending → f r = r)
    (hf3 : ∀ r ∈ rows, (f r).count = r.count)
    (h : LostTold rows) : LostTold (rows.map f) := by
  have hc : lostCount (rows.map f) = lostCount rows := countP_map_congr _ _ _ _ hf1
  have hs : lostSum (rows.map f) = lostSum rows := by
    apply lostSum_map
    intro r hr
    unfold lostWeight
    rw [hf1 r hr, hf3 r hr]
  intro hpos
  rw [hc] at hpos
  rw [hs]
  obtain ⟨l, hl, h1, h2, h3⟩ := h hpos
  exact ⟨l, List.mem_map.2 ⟨l, hl, hf2 l hl h1 h2⟩, h1, h2, h3⟩

theorem queueNotices_lostTold (now : Nat) :
    ∀ n (s : State), LostTold s.rows → LostTold (queueNotices now n s).rows
  | 0, _, h => h
  | n + 1, s, h => by
    rw [queueNotices]
    apply queueNotices_lostTold now n
    unfold queueNotice
    split
    · exact lostTold_add h
    · exact h

theorem fold_lostTold (now : Nat) (s : State) (h : LostTold s.rows) :
    LostTold (fold now s).rows := by
  unfold fold
  dsimp only
  split
  · exact h
  · apply lostTold_add
    apply lostTold_map _ _ _ _ _ h
    · intro r _
      split
      · next hb =>
        have hs : r.state = .held := by simp [heldBefore] at hb; exact hb.1
        simp [isLost, hs]
      · rfl
    · intro r _ _ hp
      have : heldBefore (hourStart now) r = false := by simp [heldBefore, hp]
      simp [this]
    · intro r _
      split <;> rfl

theorem decideIncidents_lostTold (now : Nat) :
    ∀ (l : List Incident) (s : State), LostTold s.rows → LostTold (decideIncidents now l s).rows
  | [], _, h => h
  | i :: is, s, h => by
    simp only [decideIncidents, List.foldl_cons]
    apply decideIncidents_lostTold now is
    unfold decideIncident
    split
    · exact lostTold_add h
    · exact h

theorem addDigests_lostTold (now : Nat) :
    ∀ n (s : State), LostTold s.rows → LostTold (addDigests now n s).rows
  | 0, _, h => h
  | n + 1, s, h => by
    rw [addDigests]
    exact addDigests_lostTold now n _ (lostTold_add h)

theorem drop_lostTold (incs : List Incident) (rows : List Row) (h : LostTold rows) :
    LostTold (rows.map (dropRow incs)) := by
  apply lostTold_map _ _ _ _ _ h
  · intro r _
    unfold dropRow
    split
    · next hc => rcases hc with ⟨_, hs | hs, _⟩ <;> simp [isLost, hs]
    · rfl
  · intro r _ hl _
    unfold dropRow
    simp [hl]
  · intro r _
    unfold dropRow
    split <;> rfl

theorem loseOverdue_lostTold (now : Nat) (s : State) (h : LostTold s.rows) :
    LostTold (loseOverdue now s).rows := by
  unfold loseOverdue
  dsimp only
  split
  · exact h
  · intro hpos
    refine ⟨_, mem_add.2 (Or.inr rfl), rfl, rfl, ?_⟩
    simp [State.add, lostSum_append, lostSum, lostWeight, isLost]

theorem prepare_lostTold (i : Input) (s : State) (h : LostTold s.rows) :
    LostTold (prepare i s).rows := by
  unfold prepare
  dsimp only
  apply loseOverdue_lostTold
  apply drop_lostTold
  apply addDigests_lostTold
  apply decideIncidents_lostTold
  apply fold_lostTold
  exact queueNotices_lostTold _ _ _ h

/-- The cap step only posts or holds pending rows, which stand for no lost alert. -/
theorem admitSend_lostSum (now : Nat) :
    ∀ (rows : List Row) (room : Nat) (takes : Option Nat),
      lostSum (admitSend now room takes rows) = lostSum rows
  | [], _, _ => by simp [admitSend]
  | r :: rs, room, takes => by
    have ih := fun room takes => admitSend_lostSum now rs room takes
    unfold admitSend
    split
    · next hpend =>
      have h1 := lostWeight_pending r hpend
      have h2 : lostWeight { r with state := .sent, sentAt := some now } = 0 := by
        simp [lostWeight, isLost]
      have h3 : lostWeight { r with state := .held, time := now } = 0 := by
        simp [lostWeight, isLost]
      split
      · dsimp only
        split <;> simp only [lostSum, h1, h2, ih]
      · simp only [lostSum, h1, h3, ih]
    · simp only [lostSum, ih]

/-- The cap step keeps a count of rows it does not change when it posts or holds one. -/
theorem admitSend_countP (p : Row → Bool) (now : Nat)
    (hp : ∀ r : Row, r.state = .pending → p r = false ∧
      p { r with state := .sent, sentAt := some now } = false ∧
      p { r with state := .held, time := now } = false) :
    ∀ (rows : List Row) (room : Nat) (takes : Option Nat),
      (admitSend now room takes rows).countP p = rows.countP p
  | [], _, _ => by simp [admitSend]
  | r :: rs, room, takes => by
    have ih := fun room takes => admitSend_countP p now hp rs room takes
    unfold admitSend
    split
    · next hpend =>
      obtain ⟨h1, h2, h3⟩ := hp r hpend
      split
      · dsimp only
        split <;> simp only [List.countP_cons, h1, h2, ih] <;> rfl
      · simp only [List.countP_cons, h1, h3, ih]
    · simp only [List.countP_cons, ih]

/-- A row the cap step does not post or hold is kept as it is. -/
theorem admitSend_keeps (now : Nat) :
    ∀ (rows : List Row) (room : Nat) (takes : Option Nat) (m : Row), m ∈ rows →
      ∃ x ∈ admitSend now room takes rows, x.seq = m.seq ∧ x.rule = m.rule ∧
        x.subject = m.subject ∧ (m.state ≠ .pending → x = m)
  | [], _, _, _, hm => by simp at hm
  | r :: rs, room, takes, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · unfold admitSend
      split
      · next hp =>
        split
        · dsimp only
          split <;> exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl, fun h => absurd hp h⟩
        · exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl, fun h => absurd hp h⟩
      · exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl, fun _ => rfl⟩
    · have tail := fun room takes => admitSend_keeps now rs room takes m hm
      unfold admitSend
      split
      · split
        · dsimp only
          split <;>
          · obtain ⟨x, hx, h⟩ := tail _ _
            exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
        · obtain ⟨x, hx, h⟩ := tail _ _
          exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
      · obtain ⟨x, hx, h⟩ := tail _ _
        exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- With ntfy taking every post, the cap step leaves nothing pending. -/
theorem admitSend_none_pending (now : Nat) :
    ∀ (rows : List Row) (room : Nat), ∀ x ∈ admitSend now room none rows, x.state ≠ .pending
  | [], _ => by simp [admitSend]
  | r :: rs, room => by
    intro x hx
    have tail := fun room => admitSend_none_pending now rs room
    unfold admitSend at hx
    split at hx
    · split at hx
      · simp only at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact tail _ x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact tail _ x hx
    · next hp =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hp
      · exact tail _ x hx

/-- With ntfy taking every post, a pending lost push is posted and taken. -/
theorem sendsLost_some (now : Nat) :
    ∀ (rows : List Row) (room : Nat),
      (∃ l ∈ rows, l.rule = .lost ∧ l.state = .pending) → ∃ q, sendsLost room none rows = some q
  | [], _, ⟨_, hl, _⟩ => by simp at hl
  | r :: rs, room, ⟨l, hl, hr, hp⟩ => by
    have tail : l ≠ r → ∀ room, ∃ q, sendsLost room none rs = some q := by
      intro hne room
      exact sendsLost_some now rs room ⟨l, (List.mem_cons.1 hl).resolve_left hne, hr, hp⟩
    unfold sendsLost
    split
    · split
      · simp only
        split
        · exact ⟨_, rfl⟩
        · next hnl => exact tail (fun e => hnl (e ▸ hr)) _
      · next hc =>
        apply tail
        intro e
        subst e
        simp [Rule.uncapped, hr] at hc
    · next hnp => exact tail (fun e => hnp (e ▸ hp)) _

/-- The lost push `sendsLost` names was posted and taken in this cap step. -/
theorem sendsLost_sent (now : Nat) :
    ∀ (rows : List Row) (room : Nat) (takes : Option Nat) (q : Nat),
      sendsLost room takes rows = some q →
        ∃ l ∈ admitSend now room takes rows, l.seq = q ∧ l.rule = .lost ∧ l.state = .sent
  | [], _, _, _, h => by simp [sendsLost] at h
  | r :: rs, room, takes, q, h => by
    have tail : ∀ room takes (y : Row), sendsLost room takes rs = some q →
        ∃ l ∈ y :: admitSend now room takes rs, l.seq = q ∧ l.rule = .lost ∧ l.state = .sent := by
      intro room takes y h
      obtain ⟨l, hl, e⟩ := sendsLost_sent now rs room takes q h
      exact ⟨l, List.mem_cons_of_mem _ hl, e⟩
    unfold sendsLost at h
    unfold admitSend
    split at h
    · next hp =>
      simp only [hp, ite_true]
      split at h
      · next hc =>
        simp only [hc, ite_true]
        dsimp only at h ⊢
        split at h
        · split at h
          · next hl =>
            simp only [Option.some.injEq] at h
            exact ⟨_, List.mem_cons_self .., h, hl, rfl⟩
          · exact tail _ _ _ h
        · split at h
          · next hl =>
            simp only [Option.some.injEq] at h
            exact ⟨_, List.mem_cons_self .., h, hl, rfl⟩
          · exact tail _ _ _ h
        · exact tail _ _ _ h
      · next hc =>
        simp only [hc]
        exact tail _ _ _ h
    · next hp =>
      simp only [hp, ite_false]
      exact tail _ _ _ h

/-- With ntfy refusing the lost push, every pending lost push is kept as it is. -/
theorem sendsLost_none_keeps (now : Nat) :
    ∀ (rows : List Row) (room : Nat) (takes : Option Nat), sendsLost room takes rows = none →
      ∀ l ∈ rows, l.rule = .lost → l.state = .pending → l ∈ admitSend now room takes rows
  | [], _, _, _, _, hl, _, _ => by simp at hl
  | r :: rs, room, takes, h, l, hl, hr, hp => by
    have tail : ∀ room takes (y : Row), sendsLost room takes rs = none → l ∈ rs →
        l ∈ y :: admitSend now room takes rs := fun room takes _ h hl =>
      List.mem_cons_of_mem _ (sendsLost_none_keeps now rs room takes h l hl hr hp)
    unfold sendsLost at h
    unfold admitSend
    rcases List.mem_cons.1 hl with rfl | hl
    · simp only [hp, ite_true] at h ⊢
      have hu : l.rule.uncapped = true := by simp [Rule.uncapped, hr]
      simp only [hu, Bool.true_or, ite_true] at h ⊢
      split at h
      · simp [hr] at h
      · simp [hr] at h
      · exact List.mem_cons_self ..
    · split at h
      · next hpr =>
        simp only [hpr, ite_true]
        split at h
        · next hc =>
          simp only [hc, ite_true]
          dsimp only at h ⊢
          split at h
          · split at h
            · simp at h
            · exact tail _ _ _ h hl
          · split at h
            · simp at h
            · exact tail _ _ _ h hl
          · exact tail _ _ _ h hl
        · next hc =>
          simp only [hc]
          exact tail _ _ _ h hl
      · next hpr =>
        simp only [hpr, ite_false]
        exact tail _ _ _ h hl

theorem post_lostTold (i : Input) (p : State) (h : LostTold p.rows) : LostTold (post i p).rows := by
  unfold post
  dsimp only
  cases hq : sendsLost (room i.now p) i.takes p.rows with
  | some q =>
    intro hpos
    exfalso
    have : lostCount (failLost (some q) (admitSend i.now (room i.now p) i.takes p.rows)) = 0 := by
      apply countP_eq_zero_of
      intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
      split <;> simp_all [isLost]
    simp only [this, Nat.lt_irrefl] at hpos
  | none =>
    simp only [failLost]
    have hc : lostCount (admitSend i.now (room i.now p) i.takes p.rows) = lostCount p.rows :=
      admitSend_countP isLost i.now (fun r hr => by simp [isLost, hr]) _ _ _
    have hs : lostSum (admitSend i.now (room i.now p) i.takes p.rows) = lostSum p.rows :=
      admitSend_lostSum i.now _ _ _
    intro hpos
    rw [hc] at hpos
    rw [hs]
    obtain ⟨l, hl, h1, h2, h3⟩ := h hpos
    exact ⟨l, sendsLost_none_keeps i.now _ _ _ hq l hl h1 h2, h1, h2, h3⟩

theorem pass_lostTold (s : State) (i : Input) (h : LostTold s.rows) : LostTold (pass s i).rows :=
  post_lostTold i _ (prepare_lostTold i s h)

theorem foldl_lostTold (l : List Input) :
    ∀ s : State, LostTold s.rows → LostTold (l.foldl pass s).rows := by
  induction l with
  | nil => intro s h; exact h
  | cons i is ih => intro s h; exact ih _ (pass_lostTold s i h)

/-- **A lost push is never silent** (D6). While any push is lost, one pending "N pushes
lost" push counts the alerts in every lost push: 1 for each, N for a lost "N more" push
(counting its inner alerts). It is uncapped (`uncapped_never_held`), never lost itself (`overdue`), and
ntfy's next full pass takes it (`good_pass_accounts`). -/
theorem lost_never_silent (inputs : List Input) :
    0 < (run inputs).rows.countP isLost →
      ∃ l ∈ (run inputs).rows, l.rule = .lost ∧ l.state = .pending ∧
        l.count = lostSum (run inputs).rows :=
  foldl_lostTold inputs _ (by intro h; simp [lostCount, State.init] at h)

/-- A summed push names a "N more" push; a failed one names a lost push that was sent. -/
def Carried (rows : List Row) : Prop := ∀ r ∈ rows,
  (r.state = .summed → ∃ m ∈ rows, r.carrier = some m.seq ∧ m.rule = .more) ∧
  (r.state = .failed → ∃ l ∈ rows, r.carrier = some l.seq ∧ l.rule = .lost ∧ l.state = .sent)

/-- A step keeps `Carried` when it keeps every "N more" push and every sent push, by `seq`
and rule (a sent one still sent), and makes no row summed or failed of its own. -/
theorem carried_of (old new : List Row) (h : Carried old)
    (keep : ∀ m ∈ old, (m.rule = .more ∨ m.state = .sent) →
      ∃ x ∈ new, x.seq = m.seq ∧ x.rule = m.rule ∧ (m.state = .sent → x.state = .sent))
    (back : ∀ x ∈ new,
      (x.state = .summed → ∃ r ∈ old, r.state = .summed ∧ x.carrier = r.carrier) ∧
      (x.state = .failed → ∃ r ∈ old, r.state = .failed ∧ x.carrier = r.carrier)) :
    Carried new := by
  intro x hx
  constructor
  · intro hxs
    obtain ⟨r, hr, hrs, hc⟩ := (back x hx).1 hxs
    obtain ⟨m, hm, hmc, hmr⟩ := (h r hr).1 hrs
    obtain ⟨y, hy, hys, hyr, _⟩ := keep m hm (Or.inl hmr)
    exact ⟨y, hy, by rw [hc, hmc, hys], by rw [hyr, hmr]⟩
  · intro hxf
    obtain ⟨r, hr, hrf, hc⟩ := (back x hx).2 hxf
    obtain ⟨l, hl, hlc, hlr, hls⟩ := (h r hr).2 hrf
    obtain ⟨y, hy, hys, hyr, hyst⟩ := keep l hl (Or.inr hls)
    exact ⟨y, hy, by rw [hc, hlc, hys], by rw [hyr, hlr], hyst hls⟩

theorem carried_add {s : State} {rule : Rule} {subject count time : Nat}
    (h : Carried s.rows) : Carried (s.add rule subject count time).rows := by
  apply carried_of _ _ h
  · intro m hm _
    exact ⟨m, mem_add.2 (Or.inl hm), rfl, rfl, id⟩
  · intro x hx
    rcases mem_add.1 hx with hx | rfl
    · exact ⟨fun hs => ⟨x, hx, hs, rfl⟩, fun hf => ⟨x, hx, hf, rfl⟩⟩
    · exact ⟨fun hs => by simp at hs, fun hf => by simp at hf⟩

/-- A map that changes no row's `seq` or rule, keeps sent rows sent, and makes no row
summed or failed. -/
theorem carried_map (f : Row → Row) (rows : List Row) (h : Carried rows)
    (hseq : ∀ r, (f r).seq = r.seq) (hrule : ∀ r, (f r).rule = r.rule)
    (hsent : ∀ r, r.state = .sent → (f r).state = .sent)
    (hsum : ∀ r, (f r).state = .summed → r.state = .summed ∧ (f r).carrier = r.carrier)
    (hfail : ∀ r, (f r).state = .failed → r.state = .failed ∧ (f r).carrier = r.carrier) :
    Carried (rows.map f) := by
  apply carried_of _ _ h
  · intro m hm _
    exact ⟨f m, List.mem_map_of_mem hm, hseq m, hrule m, hsent m⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact ⟨fun hs => ⟨r, hr, hsum r hs⟩, fun hf => ⟨r, hr, hfail r hf⟩⟩

theorem queueNotices_carried (now : Nat) :
    ∀ n (s : State), Carried s.rows → Carried (queueNotices now n s).rows
  | 0, _, h => h
  | n + 1, s, h => by
    rw [queueNotices]
    apply queueNotices_carried now n
    unfold queueNotice
    split
    · exact carried_add h
    · exact h

theorem fold_carried (now : Nat) (s : State) (h : Carried s.rows) : Carried (fold now s).rows := by
  unfold fold
  dsimp only
  split
  · exact h
  · generalize hf : (fun r : Row => if heldBefore (hourStart now) r = true then
        { r with state := .summed, carrier := some s.next } else r) = f
    generalize s.rows.countP (heldBefore (hourStart now)) = n
    have more : ∃ m ∈ (State.add { s with rows := s.rows.map f } .more 0 n now).rows,
        some s.next = some m.seq ∧ m.rule = .more :=
      ⟨_, mem_add.2 (Or.inr rfl), rfl, rfl⟩
    have kept : ∀ m ∈ s.rows, ∃ y ∈ (State.add { s with rows := s.rows.map f } .more 0 n now).rows,
        y.seq = m.seq ∧ y.rule = m.rule ∧ (m.state = .sent → y = m) := by
      intro m hm
      refine ⟨f m, mem_add.2 (Or.inl (List.mem_map_of_mem hm)), ?_, ?_, ?_⟩
      · subst hf; dsimp only; split <;> rfl
      · subst hf; dsimp only; split <;> rfl
      · intro hs
        have : heldBefore (hourStart now) m = false := by simp [heldBefore, hs]
        subst hf; simp [this]
    intro x hx
    rcases mem_add.1 hx with hx | rfl
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      by_cases hb : heldBefore (hourStart now) r = true
      · have : f r = { r with state := .summed, carrier := some s.next } := by subst hf; simp [hb]
        rw [this]
        exact ⟨fun _ => more, by simp⟩
      · have : f r = r := by subst hf; simp [hb]
        rw [this]
        constructor
        · intro hs
          obtain ⟨m, hm, hc, hr'⟩ := (h r hr).1 hs
          obtain ⟨y, hy, hys, hyr, _⟩ := kept m hm
          exact ⟨y, hy, by rw [hc, hys], by rw [hyr, hr']⟩
        · intro hfl
          obtain ⟨l, hl, hc, hlr, hls⟩ := (h r hr).2 hfl
          obtain ⟨y, hy, hys, hyr, hyeq⟩ := kept l hl
          exact ⟨y, hy, by rw [hc, hys], by rw [hyr, hlr], by rw [hyeq hls]; exact hls⟩
    · exact ⟨by simp, by simp⟩

theorem decideIncidents_carried (now : Nat) :
    ∀ (l : List Incident) (s : State), Carried s.rows → Carried (decideIncidents now l s).rows
  | [], _, h => h
  | i :: is, s, h => by
    simp only [decideIncidents, List.foldl_cons]
    apply decideIncidents_carried now is
    unfold decideIncident
    split
    · exact carried_add h
    · exact h

theorem addDigests_carried (now : Nat) :
    ∀ n (s : State), Carried s.rows → Carried (addDigests now n s).rows
  | 0, _, h => h
  | n + 1, s, h => by
    rw [addDigests]
    exact addDigests_carried now n _ (carried_add h)

theorem drop_carried (incs : List Incident) (rows : List Row) (h : Carried rows) :
    Carried (rows.map (dropRow incs)) := by
  apply carried_map _ _ h
  · intro r; unfold dropRow; split <;> rfl
  · intro r; unfold dropRow; split <;> rfl
  · intro r hs; unfold dropRow; split
    · next hc => rcases hc with ⟨_, hp | hp, _⟩ <;> simp_all
    · exact hs
  · intro r; unfold dropRow; split
    · intro hs; simp at hs
    · intro hs; exact ⟨hs, rfl⟩
  · intro r; unfold dropRow; split
    · intro hs; simp at hs
    · intro hs; exact ⟨hs, rfl⟩

theorem loseOverdue_carried (now : Nat) (s : State) (h : Carried s.rows) :
    Carried (loseOverdue now s).rows := by
  unfold loseOverdue
  dsimp only
  split
  · exact h
  · apply carried_add
    have hm : Carried (s.rows.map fun r => if overdue now r = true then { r with state := .lost } else r) := by
      apply carried_map _ _ h
      · intro r; split <;> rfl
      · intro r; split <;> rfl
      · intro r hs; split
        · next ho => simp [overdue, hs] at ho
        · exact hs
      · intro r; split
        · intro hs; simp at hs
        · intro hs; exact ⟨hs, rfl⟩
      · intro r; split
        · intro hs; simp at hs
        · intro hs; exact ⟨hs, rfl⟩
    apply carried_of _ _ hm
    · intro m hm' hw
      have hp : pendingLostPush m = false := by
        rcases hw with hw | hw <;> simp [pendingLostPush, hw]
      exact ⟨m, List.mem_filter.2 ⟨hm', by simp [hp]⟩, rfl, rfl, id⟩
    · intro x hx
      have hx := (List.mem_filter.1 hx).1
      exact ⟨fun hs => ⟨x, hx, hs, rfl⟩, fun hf => ⟨x, hx, hf, rfl⟩⟩

theorem prepare_carried (i : Input) (s : State) (h : Carried s.rows) :
    Carried (prepare i s).rows := by
  unfold prepare
  dsimp only
  apply loseOverdue_carried
  apply drop_carried
  apply addDigests_carried
  apply decideIncidents_carried
  apply fold_carried
  exact queueNotices_carried _ _ _ h

theorem post_carried (i : Input) (p : State) (h : Carried p.rows) : Carried (post i p).rows := by
  unfold post
  dsimp only
  have ha : Carried (admitSend i.now (room i.now p) i.takes p.rows) := by
    apply carried_of _ _ h
    · intro m hm hw
      obtain ⟨x, hx, hs, hr, _, he⟩ := admitSend_keeps i.now p.rows (room i.now p) i.takes m hm
      refine ⟨x, hx, hs, hr, fun hms => ?_⟩
      rw [he (by rw [hms]; simp)]
      exact hms
    · intro x hx
      obtain ⟨r, hr, e | ⟨_, e⟩ | ⟨_, _, e⟩⟩ := mem_admitSend i.now p.rows (room i.now p) i.takes x hx
      · subst e; exact ⟨fun hs => ⟨x, hr, hs, rfl⟩, fun hf => ⟨x, hr, hf, rfl⟩⟩
      · subst e; exact ⟨fun hs => by simp at hs, fun hf => by simp at hf⟩
      · subst e; exact ⟨fun hs => by simp at hs, fun hf => by simp at hf⟩
  cases hq : sendsLost (room i.now p) i.takes p.rows with
  | none => exact ha
  | some q =>
    obtain ⟨l, hl, hlq, hlr, hls⟩ := sendsLost_sent i.now p.rows (room i.now p) i.takes q hq
    simp only [failLost]
    have keepL : ∀ m ∈ admitSend i.now (room i.now p) i.takes p.rows, m.state ≠ .lost →
        (if m.state = .lost then { m with state := .failed, carrier := some q } else m) = m := by
      intro m _ hm; simp [hm]
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have lIn : l ∈ (admitSend i.now (room i.now p) i.takes p.rows).map fun m =>
        if m.state = .lost then { m with state := .failed, carrier := some q } else m := by
      have := List.mem_map_of_mem (f := fun m =>
        if m.state = .lost then { m with state := .failed, carrier := some q } else m) hl
      rwa [keepL l hl (by rw [hls]; simp)] at this
    by_cases hrl : r.state = .lost
    · simp only [hrl, ite_true]
      exact ⟨fun hs => by simp at hs, fun _ => ⟨l, lIn, by rw [hlq], hlr, hls⟩⟩
    · simp only [hrl, ite_false]
      obtain ⟨hs, hf⟩ := ha r hr
      constructor
      · intro hrs
        obtain ⟨m, hm, hc, hmr⟩ := hs hrs
        refine ⟨_, List.mem_map_of_mem hm, ?_, ?_⟩
        · rw [hc]; split <;> rfl
        · split <;> exact hmr
      · intro hrf
        obtain ⟨l', hl', hc, hlr', hls'⟩ := hf hrf
        refine ⟨l', ?_, hc, hlr', hls'⟩
        have := List.mem_map_of_mem (f := fun m =>
          if m.state = .lost then { m with state := .failed, carrier := some q } else m) hl'
        rwa [keepL l' hl' (by rw [hls']; simp)] at this

end PushPolicy
