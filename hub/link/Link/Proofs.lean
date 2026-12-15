import Link.Model

/-!
What holds of `link` on every pass. `after` is what the store holds once it has written a
pass's changes, so each theorem is about the output the binary acts on, not about a state
inside the function.

`Pass.Valid` is what the store's keys and its one transaction give: member ids are distinct, and
a member's link names an open incident the pass was given.
-/

namespace Link

/-- A row of `links` in an open incident. -/
structure Row where
  member : Nat
  incident : Nat
  reason : Reason
  deriving DecidableEq

def Placed.row (r : Placed) : Row := ⟨r.m.id, r.incident, r.reason⟩

/-- The rows before the pass. -/
def Pass.rows (p : Pass) : List Row :=
  (p.members.filterMap Member.placed).map Placed.row

/-- `UPDATE links ... WHERE module, uid`. -/
def relinkRows (rows : List Row) (id incident : Nat) (reason : Reason) : List Row :=
  rows.map fun x => if x.member = id then { x with incident, reason } else x

/-- What the store does to `links` with one change. -/
def replay (c : Change) (rows : List Row) : List Row :=
  match c with
  | .opened m i => rows ++ [⟨m, i, .opened⟩]
  | .joined m i v => rows ++ [⟨m, i, v.reason⟩]
  | .linked m i v => relinkRows rows m i v.reason
  | .moved m _ i v => relinkRows rows m i v.reason
  | .resolved _ => rows

/-- The rows once the store has written the pass's changes, in order. -/
def after (p : Pass) : List Row :=
  (link p).changes.foldl (fun rows c => replay c rows) p.rows

/-- The incident is open after the pass: given open or opened by it, and not resolved by it. -/
def IsOpen (p : Pass) (i : Nat) : Prop :=
  (i ∈ p.incidents.map (·.id) ∨ ∃ m, Change.opened m i ∈ (link p).changes) ∧
    Change.resolved i ∉ (link p).changes

/-- The member is in that incident, and the incident is open, after the pass. -/
def InOpen (p : Pass) (id i : Nat) : Prop :=
  (∃ r, (⟨id, i, r⟩ : Row) ∈ after p) ∧ IsOpen p i

structure Pass.Valid (p : Pass) : Prop where
  ids : (p.members.map (·.id)).Nodup
  linked : ∀ m ∈ p.members, ∀ i r, m.place = .linked i r → i ∈ p.incidents.map (·.id)

/-- D31's two exceptions: waiting for the sniffer, or in a Resolved incident it was not seen
after. A member already in an open incident has neither. -/
def Held (now : Time) (m : Member) : Prop :=
  match m.place with
  | .linked _ _ => False
  | .free => m.waiting now = true
  | .resolved changedAt => m.waiting now = true ∨ m.last ≤ changedAt

/-! ### The picks -/

theorem pick_foldl (better : Placed → Placed → Bool) (rows : List Placed) (init : Option Placed)
    (r : Placed)
    (h : rows.foldl (fun best r =>
      match best with
      | some b => if better b r then some r else some b
      | none => some r) init = some r) :
    init = some r ∨ r ∈ rows := by
  induction rows generalizing init with
  | nil => exact Or.inl h
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with h' | h'
    · cases init with
      | none => simp at h'; subst h'; simp
      | some b =>
        simp only at h'
        split at h'
        · simp at h'; subst h'; simp
        · simp at h'; subst h'; simp
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem pick_mem {better : Placed → Placed → Bool} {rows : List Placed} {r : Placed}
    (h : pick better rows = some r) : r ∈ rows := by
  rcases pick_foldl better rows none r h with h' | h'
  · simp at h'
  · exact h'

theorem newest_mem {rows : List Placed} {r : Placed} (h : newest rows = some r) : r ∈ rows :=
  pick_mem h

theorem closest_mem {m : Member} {rows : List Placed} {r : Placed}
    (h : closest m rows = some r) : r ∈ rows :=
  pick_mem h

theorem byAnchor_spec {others : List Placed} {m : Member} {f : Found}
    (h : byAnchor others m = some f) : f.via.strong = true ∧ ∃ r ∈ others, r.incident = f.incident := by
  unfold byAnchor at h
  split at h
  · simp at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    have := newest_mem hl
    simp only [List.mem_filter] at this
    exact ⟨rfl, l, this.1, rfl⟩

theorem byId_spec {others : List Placed} {ids : Member → List Nat} {via : Nat → Via}
    {own : List Nat} {f : Found} (hv : ∀ id, (via id).strong = true)
    (h : byId others ids via own = some f) :
    f.via.strong = true ∧ ∃ r ∈ others, r.incident = f.incident := by
  unfold byId at h
  obtain ⟨id, -, hid⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.map_eq_some_iff] at hid
  obtain ⟨l, hl, rfl⟩ := hid
  have := newest_mem hl
  simp only [List.mem_filter] at this
  exact ⟨hv id, l, this.1, rfl⟩

theorem strong_spec {rows : List Placed} {m : Member} {f : Found} (h : strong rows m = some f) :
    f.via.strong = true ∧ ∃ r ∈ rows, r.incident = f.incident := by
  have lift : ∀ {g : Found}, (g.via.strong = true ∧
      ∃ r ∈ rows.filter (·.m.id != m.id), r.incident = g.incident) →
      g.via.strong = true ∧ ∃ r ∈ rows, r.incident = g.incident := by
    rintro g ⟨hs, r, hr, hi⟩
    exact ⟨hs, r, (List.mem_filter.mp hr).1, hi⟩
  unfold strong at h
  simp only [Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · exact lift (byAnchor_spec h)
  · exact lift (byId_spec (fun _ => rfl) h)
  · exact lift (byId_spec (fun _ => rfl) h)

theorem young_spec {now : Time} {incidents : List Incident} {i : Nat}
    (h : young now incidents i = true) :
    ∃ x ∈ incidents, x.id = i ∧ now - x.openedAt < firstHour := by
  simp only [young, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨x, hx, hi, ht⟩ := h
  exact ⟨x, hx, hi, ht⟩

theorem byTime_spec {now : Time} {incidents : List Incident} {rows : List Placed} {m : Member}
    {f : Found} (h : byTime now incidents rows m = some f) :
    m.sniffer = false ∧ ∃ r ∈ rows, f.via = .time r.m.id ∧ r.incident = f.incident ∧
      r.reason = .opened ∧ r.m.sniffer = false ∧ gap m r.m ≤ window ∧
      ∃ x ∈ incidents, x.id = f.incident ∧ now - x.openedAt < firstHour := by
  unfold byTime at h
  split at h
  · simp at h
  · rename_i hs
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    have := closest_mem hl
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq] at this
    obtain ⟨hr, ⟨⟨ho, hn⟩, hy⟩, hg⟩ := this
    exact ⟨by simpa using hs, l, hr, rfl, rfl, ho, hn, hg, young_spec hy⟩

/-! ### The rows -/

theorem Via.strong_reason {v : Via} (h : v.strong = true) : v.reason ≠ .time := by
  cases v <;> simp_all [Via.strong, Via.reason]

theorem map_row_relink (rows : List Placed) (id i : Nat) (re : Reason) :
    (relink rows id i re).map Placed.row = relinkRows (rows.map Placed.row) id i re := by
  simp only [relink, relinkRows, List.map_map]
  apply List.map_congr_left
  intro x _
  by_cases he : x.m.id = id <;> simp [he, Placed.row]

theorem map_id_relink (rows : List Placed) (id i : Nat) (re : Reason) :
    (relink rows id i re).map (·.m.id) = rows.map (·.m.id) := by
  simp only [relink, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  split <;> rfl

theorem mem_relink {rows : List Placed} {id i : Nat} {re : Reason} {y : Placed}
    (h : y ∈ relink rows id i re) :
    ∃ x ∈ rows, y.m = x.m ∧ (y = x ∨ (x.m.id = id ∧ y.incident = i ∧ y.reason = re)) := by
  simp only [relink, List.mem_map] at h
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x, hx, ?_, ?_⟩
  · split <;> rfl
  · split
    · rename_i he; exact Or.inr ⟨he, rfl, rfl⟩
    · exact Or.inl rfl

theorem relink_keeps {rows : List Placed} {id i : Nat} {re : Reason} {y : Placed}
    (h : y ∈ rows) (hid : y.m.id ≠ id) : y ∈ relink rows id i re := by
  simp only [relink, List.mem_map]
  exact ⟨y, h, by simp [hid]⟩

theorem mem_relink_of_id {rows : List Placed} {id i : Nat} {re : Reason} {y : Placed}
    (h : y ∈ rows) (hid : y.m.id = id) :
    (⟨y.m, i, re⟩ : Placed) ∈ relink rows id i re := by
  simp only [relink, List.mem_map]
  exact ⟨y, h, by simp [hid]⟩

theorem eq_of_id {rows : List Placed} (h : (rows.map (·.m.id)).Nodup) {a b : Placed}
    (ha : a ∈ rows) (hb : b ∈ rows) (hi : a.m.id = b.m.id) : a = b := by
  induction rows with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    obtain ⟨hx, hn⟩ := h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd ⟨b, hb, hi.symm⟩ hx
    · exact absurd ⟨a, ha, hi⟩ hx
    · exact ih hn ha hb

theorem eq_of_id_members {ms : List Member} (h : (ms.map (·.id)).Nodup) {a b : Member}
    (ha : a ∈ ms) (hb : b ∈ ms) (hi : a.id = b.id) : a = b := by
  induction ms with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    obtain ⟨hx, hn⟩ := h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd ⟨b, hb, hi.symm⟩ hx
    · exact absurd ⟨a, ha, hi⟩ hx
    · exact ih hn ha hb

theorem mem_placed {m : Member} {r : Placed} (h : m.placed = some r) :
    r.m = m ∧ m.place = .linked r.incident r.reason := by
  unfold Member.placed at h
  split at h
  · rename_i hp; simp at h; subst h; exact ⟨rfl, hp⟩
  · simp at h

theorem placed_ids_sublist (ms : List Member) :
    ((ms.filterMap Member.placed).map (·.m.id)).Sublist (ms.map (·.id)) := by
  induction ms with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.map_cons]
    cases hx : x.placed with
    | none => exact ih.cons _
    | some r =>
      simp only [List.map_cons, (mem_placed hx).1]
      exact ih.cons_cons _

theorem foldl_max_ge (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    have := ih (max init y)
    have h1 := Nat.le_max_left init y
    have h2 := Nat.le_max_right init y
    exact ⟨Nat.le_trans h1 this.1, Nat.le_trans h2 this.1, this.2⟩

/-! ### What a pass keeps true -/

/-- The row a change found: its member in `i` by `time`, in the store as that change is written. -/
def Before (p : Pass) (s : State) (c : Change) (m i : Nat) : Prop :=
  ∃ post pre, s.changes = post ++ c :: pre ∧ (⟨m, i, .time⟩ : Row) ∈ pre.foldr replay p.rows

/-- A `time` link's row came from before the pass or from a join of this one. -/
def WasTime (p : Pass) (s : State) (m : Nat) : Prop :=
  (∃ i, (⟨m, i, .time⟩ : Row) ∈ p.rows) ∨ ∃ i o, Change.joined m i (.time o) ∈ s.changes

/-- What a `time` join held of its opening member. -/
def TimeOk (p : Pass) (s : State) (m i o : Nat) : Prop :=
  ∃ M ∈ p.members, M.id = m ∧ M.sniffer = false ∧
    ∃ r ∈ s.linked, r.m.id = o ∧ r.reason = .opened ∧ r.incident = i ∧ r.m.sniffer = false ∧
      gap M r.m ≤ window ∧ ∃ x ∈ s.incidents, x.id = i ∧ p.now - x.openedAt < firstHour

def Ok (p : Pass) (s : State) : Change → Prop
  | .opened m i =>
    (∃ M ∈ p.members, M.id = m ∧ M.candidate = true ∧ M.opens = true) ∧
      i ∉ p.incidents.map (·.id) ∧
      ∃ r ∈ s.linked, r.m.id = m ∧ r.incident = i ∧ r.reason = .opened
  | .joined m i via =>
    (∃ M ∈ p.members, M.id = m ∧ M.candidate = true) ∧
      (via.strong = true ∨ ∃ o, via = .time o ∧ TimeOk p s m i o)
  | .linked m i via => via.strong = true ∧ Before p s (.linked m i via) m i
  | .moved m f t via => via.strong = true ∧ Before p s (.moved m f t via) m f
  | .resolved _ => False

structure Keeps (s s' : State) : Prop where
  rows : ∀ r ∈ s.linked, r.reason ≠ .time → r ∈ s'.linked
  members : ∀ r ∈ s.linked, ∃ r' ∈ s'.linked, r'.m = r.m
  incidents : ∀ x ∈ s.incidents, x ∈ s'.incidents
  changes : s.changes <:+ s'.changes

theorem Keeps.refl (s : State) : Keeps s s :=
  ⟨fun _ h _ => h, fun r h => ⟨r, h, rfl⟩, fun _ h => h, List.suffix_refl _⟩

theorem Keeps.trans {a b c : State} (h : Keeps a b) (h' : Keeps b c) : Keeps a c := by
  refine ⟨fun r hr ht => h'.rows r (h.rows r hr ht) ht, ?_, fun x hx => h'.incidents x (h.incidents x hx),
    h.changes.trans h'.changes⟩
  intro r hr
  obtain ⟨r', hr', he⟩ := h.members r hr
  obtain ⟨r'', hr'', he'⟩ := h'.members r' hr'
  exact ⟨r'', hr'', he'.trans he⟩

theorem WasTime.mono {p : Pass} {s s' : State} {m : Nat} (h : WasTime p s m) (hk : Keeps s s') :
    WasTime p s' m := by
  rcases h with h | ⟨i, o, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, o, hk.changes.subset h⟩

theorem Before.mono {p : Pass} {s s' : State} {c : Change} {m i : Nat} (h : Before p s c m i)
    (hk : Keeps s s') : Before p s' c m i := by
  obtain ⟨post, pre, he, hr⟩ := h
  obtain ⟨added, ha⟩ := hk.changes
  exact ⟨added ++ post, pre, by rw [← ha, he]; simp, hr⟩

theorem Ok.mono {p : Pass} {s s' : State} {c : Change} (h : Ok p s c) (hk : Keeps s s') :
    Ok p s' c := by
  cases c with
  | opened m i =>
    obtain ⟨h1, h2, r, hr, a, b, e⟩ := h
    exact ⟨h1, h2, r, hk.rows r hr (by simp [e]), a, b, e⟩
  | joined m i via =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨o, ho, M, hM, a, b, r, hr, c, d, e, f, g, x, hx, y⟩
    · exact Or.inl h2
    · exact Or.inr ⟨o, ho, M, hM, a, b, r, hk.rows r hr (by simp [d]), c, d, e, f, g, x,
        hk.incidents x hx, y⟩
  | linked m i via => exact ⟨h.1, h.2.mono hk⟩
  | moved m f t via => exact ⟨h.1, h.2.mono hk⟩
  | resolved i => exact h

structure Good (p : Pass) (s : State) : Prop where
  bridge : s.changes.foldr replay p.rows = s.linked.map Placed.row
  members : ∀ r ∈ s.linked, r.m ∈ p.members
  legit : ∀ r ∈ s.linked, (∃ i re, r.m.place = .linked i re) ∨
    (r.m.candidate = true ∧ r.m.waiting p.now = false)
  ids : (s.linked.map (·.m.id)).Nodup
  linkedIn : ∀ r ∈ s.linked, r.incident ∈ s.incidents.map (·.id)
  base : ∀ x ∈ p.incidents, x ∈ s.incidents
  origin : ∀ x ∈ s.incidents, x ∈ p.incidents ∨
    (x.quietSince = none ∧ ∃ m, Change.opened m x.id ∈ s.changes)
  fresh : ∀ x ∈ s.incidents, x.id < s.next
  changes : ∀ c ∈ s.changes, Ok p s c
  wasTime : ∀ r ∈ s.linked, r.reason = .time → WasTime p s r.m.id
  original : ∀ r ∈ p.members.filterMap Member.placed, r.reason ≠ .time → r ∈ s.linked

theorem good_start {p : Pass} (hv : p.Valid) : Good p p.start where
  bridge := rfl
  members := by
    intro r hr
    simp only [Pass.start, List.mem_filterMap] at hr
    obtain ⟨m, hm, he⟩ := hr
    rw [(mem_placed he).1]; exact hm
  legit := by
    intro r hr
    simp only [Pass.start, List.mem_filterMap] at hr
    obtain ⟨m, _, he⟩ := hr
    have := mem_placed he
    exact Or.inl ⟨_, _, by rw [this.1]; exact this.2⟩
  ids := (List.Sublist.nodup (placed_ids_sublist p.members)) hv.ids
  linkedIn := by
    intro r hr
    simp only [Pass.start, List.mem_filterMap] at hr
    obtain ⟨m, hm, he⟩ := hr
    exact hv.linked m hm _ _ (mem_placed he).2
  base := fun _ h => h
  origin := fun _ h => Or.inl h
  fresh := by
    intro x hx
    have := (foldl_max_ge (p.incidents.map (·.id)) 0).2 x.id (List.mem_map_of_mem hx)
    simp only [Pass.start] at *
    omega
  changes := by simp [Pass.start]
  wasTime := by
    intro r hr ht
    refine Or.inl ⟨r.incident, ?_⟩
    simp only [Pass.rows, List.mem_map]
    exact ⟨r, hr, by simp [Placed.row, ht]⟩
  original := fun _ h _ => h

theorem keeps_held (s : State) (held : List Member) : Keeps s { s with held } :=
  ⟨fun _ h _ => h, fun r h => ⟨r, h, rfl⟩, fun _ h => h, List.suffix_refl _⟩

theorem Good.keep_held {p : Pass} {s : State} (h : Good p s) (held : List Member) :
    Good p { s with held } := by
  have hk := keeps_held s held
  exact ⟨h.bridge, h.members, h.legit, h.ids, h.linkedIn, h.base,
    fun x hx => (h.origin x hx).imp id fun ⟨q, a, b⟩ => ⟨q, a, b⟩, h.fresh,
    fun c hc => (h.changes c hc).mono hk, fun r hr ht => (h.wasTime r hr ht).mono hk, h.original⟩

/-- The members not tried yet: not linked, and distinct. -/
structure Todo (p : Pass) (s : State) (rest : List Member) : Prop where
  good : ∀ x ∈ rest ++ s.held, x ∈ p.members ∧ x.candidate = true ∧ ∀ r ∈ s.linked, r.m.id ≠ x.id
  nodup : ((rest ++ s.held).map (·.id)).Nodup

/-- Appending a row for `m`: what `join` and `opening` share. -/
theorem nodup_snoc {s : State} {m : Member} (h : (s.linked.map (·.m.id)).Nodup)
    (hm : ∀ r ∈ s.linked, r.m.id ≠ m.id) : (s.linked.map (·.m.id) ++ [m.id]).Nodup := by
  refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  simp only [List.mem_map] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact hm r hr

theorem Todo.tail {p : Pass} {s : State} {m : Member} {rest : List Member}
    (ht : Todo p s (m :: rest)) : Todo p s rest := by
  constructor
  · intro x hx
    exact ht.good x (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hx)
  · have := ht.nodup
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at this
    exact this.2

theorem Todo.ne {p : Pass} {s : State} {m x : Member} {rest : List Member}
    (ht : Todo p s (m :: rest)) (hx : x ∈ rest ++ s.held) : m.id ≠ x.id := by
  have := ht.nodup
  simp only [List.cons_append, List.map_cons, List.nodup_cons, List.mem_map] at this
  exact fun he => this.1 ⟨x, hx, he.symm⟩

theorem good_join {p : Pass} {s : State} {m : Member} {rest : List Member} {f : Found}
    (h : Good p s) (ht : Todo p s (m :: rest)) (hw : m.waiting p.now = false)
    (hf : f.incident ∈ s.incidents.map (·.id))
    (hv : f.via.strong = true ∨ ∃ o, f.via = .time o ∧ TimeOk p s m.id f.incident o) :
    Good p (s.join m f) ∧ Todo p (s.join m f) rest ∧ Keeps s (s.join m f) := by
  have hm := ht.good m (by simp)
  have hk : Keeps s (s.join m f) :=
    ⟨fun r hr _ => by simp [State.join, hr], fun r hr => ⟨r, by simp [State.join, hr], rfl⟩,
     fun _ h => h, List.suffix_cons _ _⟩
  have hnew : Ok p (s.join m f) (.joined m.id f.incident f.via) := by
    refine ⟨⟨m, hm.1, rfl, hm.2.1⟩, ?_⟩
    rcases hv with hv | ⟨o, ho, M, hM, a, b, r, hr, c, d, e, g, i, x, hx, y⟩
    · exact Or.inl hv
    · exact Or.inr ⟨o, ho, M, hM, a, b, r, hk.rows r hr (by simp [d]), c, d, e, g, i, x, hx, y⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, h.base, ?_, h.fresh, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hk⟩
  · simp [State.join, List.foldr_cons, replay, h.bridge, Placed.row]
  · intro r hr
    simp only [State.join, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h.members r hr
    · exact hm.1
  · intro r hr
    simp only [State.join, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h.legit r hr
    · exact Or.inr ⟨hm.2.1, hw⟩
  · simpa [State.join] using nodup_snoc h.ids hm.2.2
  · intro r hr
    simp only [State.join, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h.linkedIn r hr
    · exact hf
  · intro x hx
    rcases h.origin x hx with h' | ⟨hq, a, ha⟩
    · exact Or.inl h'
    · exact Or.inr ⟨hq, a, hk.changes.subset ha⟩
  · intro c hc
    simp only [State.join, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hnew
    · exact (h.changes c hc).mono hk
  · intro r hr he
    simp only [State.join, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (h.wasTime r hr he).mono hk
    · cases hvia : f.via with
      | process _ => simp [hvia, Via.reason] at he
      | session _ => simp [hvia, Via.reason] at he
      | event _ => simp [hvia, Via.reason] at he
      | time o => exact Or.inr ⟨f.incident, o, by simp [State.join, hvia]⟩
  · exact fun r hr ht' => hk.rows r (h.original r hr ht') ht'
  · intro x hx
    have hx' := (ht.tail).good x hx
    refine ⟨hx'.1, hx'.2.1, ?_⟩
    intro r hr
    simp only [State.join, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hx'.2.2 r hr
    · exact ht.ne hx
  · exact ht.tail.nodup

theorem good_opening {p : Pass} {s : State} {m : Member} {rest : List Member}
    (h : Good p s) (ht : Todo p s (m :: rest)) (hw : m.waiting p.now = false)
    (ho : m.opens = true) :
    Good p (s.opening p.now m) ∧ Todo p (s.opening p.now m) rest ∧ Keeps s (s.opening p.now m) := by
  have hm := ht.good m (by simp)
  have hk : Keeps s (s.opening p.now m) :=
    ⟨fun r hr _ => by simp [State.opening, hr], fun r hr => ⟨r, by simp [State.opening, hr], rfl⟩,
     fun x hx => by simp [State.opening, hx], List.suffix_cons _ _⟩
  have hnotin : s.next ∉ p.incidents.map (·.id) := by
    intro hn
    simp only [List.mem_map] at hn
    obtain ⟨x, hx, he⟩ := hn
    have := h.fresh x (h.base x hx)
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hk⟩
  · simp [State.opening, List.foldr_cons, replay, h.bridge, Placed.row]
  · intro r hr
    simp only [State.opening, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h.members r hr
    · exact hm.1
  · intro r hr
    simp only [State.opening, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h.legit r hr
    · exact Or.inr ⟨hm.2.1, hw⟩
  · simpa [State.opening] using nodup_snoc h.ids hm.2.2
  · intro r hr
    simp only [State.opening, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have := h.linkedIn r hr
      simp only [State.opening, List.map_append, List.mem_append]
      exact Or.inl this
    · simp [State.opening]
  · exact fun x hx => hk.incidents x (h.base x hx)
  · intro x hx
    simp only [State.opening, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rcases h.origin x hx with h' | ⟨hq, a, ha⟩
      · exact Or.inl h'
      · exact Or.inr ⟨hq, a, hk.changes.subset ha⟩
    · exact Or.inr ⟨rfl, m.id, by simp [State.opening]⟩
  · intro x hx
    simp only [State.opening, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have := h.fresh x hx
      simp only [State.opening]
      omega
    · simp [State.opening]
  · intro c hc
    simp only [State.opening, List.mem_cons] at hc
    rcases hc with rfl | hc
    · refine ⟨⟨m, hm.1, rfl, hm.2.1, ho⟩, hnotin, ⟨m, s.next, .opened⟩, ?_, rfl, rfl, rfl⟩
      simp [State.opening]
    · exact (h.changes c hc).mono hk
  · intro r hr he
    simp only [State.opening, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (h.wasTime r hr he).mono hk
    · simp at he
  · exact fun r hr ht' => hk.rows r (h.original r hr ht') ht'
  · intro x hx
    have hx' := ht.tail.good x hx
    refine ⟨hx'.1, hx'.2.1, ?_⟩
    intro r hr
    simp only [State.opening, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hx'.2.2 r hr
    · exact ht.ne hx
  · exact ht.tail.nodup

/-- What `tryLink` found holds. -/
theorem found_ok {p : Pass} {s : State} {m : Member} {rest : List Member} {f : Found}
    (h : Good p s) (ht : Todo p s (m :: rest))
    (hf : (strong s.linked m).or (byTime p.now s.incidents s.linked m) = some f) :
    f.incident ∈ s.incidents.map (·.id) ∧
      (f.via.strong = true ∨ ∃ o, f.via = .time o ∧ TimeOk p s m.id f.incident o) := by
  simp only [Option.or_eq_some_iff] at hf
  rcases hf with hf | ⟨-, hf⟩
  · obtain ⟨hs, r, hr, hi⟩ := strong_spec hf
    exact ⟨hi ▸ h.linkedIn r hr, Or.inl hs⟩
  · obtain ⟨hsn, r, hr, hv, hi, ho, hn, hg, x, hx, hxi, hxt⟩ := byTime_spec hf
    exact ⟨hi ▸ h.linkedIn r hr, Or.inr ⟨r.m.id, hv, m, (ht.good m (by simp)).1, rfl, hsn,
      r, hr, rfl, ho, hi, hn, hg, x, hx, hxi, hxt⟩⟩

/-- A first-round try. -/
theorem good_first {p : Pass} {s : State} {m : Member} {rest : List Member}
    (h : Good p s) (ht : Todo p s (m :: rest)) :
    let s' := tryLink p.now false s m
    Good p s' ∧ Keeps s s' ∧ Todo p s' rest ∧
      (m.waiting p.now = false → m.opens = true → ∃ r ∈ s'.linked, r.m.id = m.id) := by
  simp only
  unfold tryLink
  split
  · rename_i hw
    exact ⟨h, Keeps.refl s, ht.tail, fun hw' => by simp_all⟩
  · rename_i hw
    have hw' : m.waiting p.now = false := by simpa using hw
    split
    · rename_i f hf
      obtain ⟨hi, hv⟩ := found_ok h ht hf
      obtain ⟨g1, g2, g3⟩ := good_join h ht hw' hi hv
      exact ⟨g1, g3, g2, fun _ _ => ⟨⟨m, f.incident, f.via.reason⟩, by simp [State.join], rfl⟩⟩
    · split
      · rename_i ho
        obtain ⟨g1, g2, g3⟩ := good_opening h ht hw' ho
        exact ⟨g1, g3, g2, fun _ _ => ⟨⟨m, s.next, .opened⟩, by simp [State.opening], rfl⟩⟩
      · rename_i ho
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨h.keep_held _, keeps_held s _, ?_, fun _ ho' => by simp_all⟩
        constructor
        · intro x hx
          refine ht.good x ?_
          simp only [List.cons_append, List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with hx | rfl | hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hx)
        · have hp : (rest ++ m :: s.held).Perm (m :: rest ++ s.held) := List.perm_middle
          exact (hp.map _).nodup_iff.mpr ht.nodup

/-- A second-round try: the held list stays empty. -/
theorem good_second {p : Pass} {s : State} {m : Member} {rest : List Member}
    (h : Good p s) (ht : Todo p s (m :: rest)) (hh : s.held = []) :
    let s' := tryLink p.now true s m
    Good p s' ∧ Keeps s s' ∧ Todo p s' rest ∧ s'.held = [] := by
  simp only
  unfold tryLink
  split
  · exact ⟨h, Keeps.refl s, ht.tail, hh⟩
  · rename_i hw
    have hw' : m.waiting p.now = false := by simpa using hw
    split
    · rename_i f hf
      obtain ⟨hi, hv⟩ := found_ok h ht hf
      obtain ⟨g1, g2, g3⟩ := good_join h ht hw' hi hv
      exact ⟨g1, g3, g2, hh⟩
    · split
      · rename_i ho
        obtain ⟨g1, g2, g3⟩ := good_opening h ht hw' ho
        exact ⟨g1, g3, g2, hh⟩
      · exact ⟨h, Keeps.refl s, ht.tail, hh⟩

theorem fold_first {p : Pass} (rest : List Member) (s : State)
    (h : Good p s) (ht : Todo p s rest) :
    let s' := rest.foldl (tryLink p.now false) s
    Good p s' ∧ Keeps s s' ∧ Todo p s' [] ∧
      ∀ m ∈ rest, m.waiting p.now = false → m.opens = true → ∃ r ∈ s'.linked, r.m.id = m.id := by
  induction rest generalizing s with
  | nil => exact ⟨h, Keeps.refl s, ht, by simp⟩
  | cons m ms ih =>
    obtain ⟨g1, g2, g3, g4⟩ := good_first h ht
    obtain ⟨i1, i2, i3, i4⟩ := ih _ g1 g3
    refine ⟨i1, g2.trans i2, i3, ?_⟩
    intro x hx hw ho
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · obtain ⟨r, hr, he⟩ := g4 hw ho
      obtain ⟨r', hr', he'⟩ := i2.members r hr
      exact ⟨r', hr', by rw [he', he]⟩
    · exact i4 x hx hw ho

theorem fold_second {p : Pass} (rest : List Member) (s : State)
    (h : Good p s) (ht : Todo p s rest) (hh : s.held = []) :
    let s' := rest.foldl (tryLink p.now true) s
    Good p s' ∧ Keeps s s' := by
  induction rest generalizing s with
  | nil => exact ⟨h, Keeps.refl s⟩
  | cons m ms ih =>
    obtain ⟨g1, g2, g3, g4⟩ := good_second h ht hh
    obtain ⟨i1, i2⟩ := ih _ g1 g3 g4
    exact ⟨i1, g2.trans i2⟩

theorem good_rounds {p : Pass} {s : State} (h : Good p s) (ht : Todo p s p.queue) :
    let s' := rounds p.now s p.queue
    Good p s' ∧ Keeps s s' ∧
      ∀ m ∈ p.queue, m.waiting p.now = false → m.opens = true → ∃ r ∈ s'.linked, r.m.id = m.id := by
  simp only [rounds]
  obtain ⟨g1, g2, g3, g4⟩ := fold_first p.queue s h ht
  generalize hf : p.queue.foldl (tryLink p.now false) s = first at *
  have hk := keeps_held first []
  have hT : Todo p { first with held := [] } first.held.reverse := by
    constructor
    · intro x hx
      have : x ∈ ([] : List Member) ++ first.held := by simpa using hx
      exact g3.good x this
    · have : (first.held.map (·.id)).Nodup := by simpa using g3.nodup
      have hr : (first.held.reverse.map (·.id)).Nodup := by
        rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr this
      simpa using hr
  obtain ⟨i1, i2⟩ := fold_second first.held.reverse { first with held := [] } (g1.keep_held []) hT rfl
  refine ⟨i1, g2.trans (hk.trans i2), ?_⟩
  intro m hm hw ho
  obtain ⟨r, hr, he⟩ := g4 m hm hw ho
  obtain ⟨r', hr', he'⟩ := (hk.trans i2).members r hr
  exact ⟨r', hr', by rw [he', he]⟩

theorem good_moveOne {p : Pass} {s : State} {r : Placed} (h : Good p s) (hr : r ∈ s.linked) :
    Good p (moveOne s r) ∧ Keeps s (moveOne s r) ∧
      ∀ y ∈ s.linked, y.m.id ≠ r.m.id → y ∈ (moveOne s r).linked := by
  unfold moveOne
  split
  · rename_i ht
    split
    · exact ⟨h, Keeps.refl s, fun _ hy _ => hy⟩
    · rename_i f hf
      obtain ⟨hs, o, ho, hi⟩ := strong_spec hf
      have hstay : ∀ y ∈ s.linked, y.reason ≠ .time → y.m.id ≠ r.m.id := by
        intro y hy hyt he
        have := eq_of_id h.ids hy hr he
        rw [this] at hyt
        exact hyt ht
      have hfi : f.incident ∈ s.incidents.map (·.id) := hi ▸ h.linkedIn o ho
      generalize hc : (if f.incident = r.incident then Change.linked r.m.id f.incident f.via
        else Change.moved r.m.id r.incident f.incident f.via) = c
      have hbefore : (⟨r.m.id, r.incident, .time⟩ : Row) ∈ s.changes.foldr replay p.rows := by
        rw [h.bridge]
        exact List.mem_map.mpr ⟨r, hr, by simp [Placed.row, ht]⟩
      have hreplay : replay c (s.linked.map Placed.row) =
          (relink s.linked r.m.id f.incident f.via.reason).map Placed.row := by
        rw [map_row_relink, ← hc]
        split <;> rfl
      have hk : Keeps s { s with
          linked := relink s.linked r.m.id f.incident f.via.reason
          changes := c :: s.changes } := by
        refine ⟨?_, ?_, fun _ hx => hx, List.suffix_cons _ _⟩
        · exact fun y hy hyt => relink_keeps hy (hstay y hy hyt)
        · intro y hy
          by_cases he : y.m.id = r.m.id
          · exact ⟨_, mem_relink_of_id hy he, rfl⟩
          · exact ⟨y, relink_keeps hy he, rfl⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, h.base, ?_, h.fresh, ?_, ?_, ?_⟩, hk,
        fun y hy he => relink_keeps hy he⟩
      · simp only [List.foldr_cons, h.bridge]
        exact hreplay
      · intro y hy
        obtain ⟨x, hx, he, -⟩ := mem_relink hy
        rw [he]; exact h.members x hx
      · intro y hy
        obtain ⟨x, hx, he, -⟩ := mem_relink hy
        rw [he]; exact h.legit x hx
      · simpa only [map_id_relink] using h.ids
      · intro y hy
        obtain ⟨x, hx, -, hor⟩ := mem_relink hy
        rcases hor with rfl | ⟨-, hi', -⟩
        · exact h.linkedIn _ hx
        · rw [hi']; exact hfi
      · intro x hx
        rcases h.origin x hx with h' | ⟨hq, a, ha⟩
        · exact Or.inl h'
        · exact Or.inr ⟨hq, a, hk.changes.subset ha⟩
      · intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · rw [← hc]
          split
          · exact ⟨hs, [], s.changes, by simp [*], by rename_i he; rw [he]; exact hbefore⟩
          · exact ⟨hs, [], s.changes, by simp [*], hbefore⟩
        · exact (h.changes c' hc').mono hk
      · intro y hy hyt
        obtain ⟨x, hx, he, hor⟩ := mem_relink hy
        rcases hor with rfl | ⟨-, -, hre⟩
        · exact (h.wasTime _ hx hyt).mono hk
        · rw [hre] at hyt
          exact absurd hyt (Via.strong_reason hs)
      · exact fun y hy hyt => hk.rows y (h.original y hy hyt) hyt
  · exact ⟨h, Keeps.refl s, fun _ hy _ => hy⟩

theorem good_moves_fold {p : Pass} (l : List Placed) (s : State) (h : Good p s)
    (hl : ∀ r ∈ l, r ∈ s.linked) (hn : (l.map (·.m.id)).Nodup) :
    Good p (l.foldl moveOne s) ∧ Keeps s (l.foldl moveOne s) := by
  induction l generalizing s with
  | nil => exact ⟨h, Keeps.refl s⟩
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    obtain ⟨g1, g2, g3⟩ := good_moveOne h (hl r (by simp))
    have hrest : ∀ y ∈ rs, y ∈ (moveOne s r).linked := fun y hy =>
      g3 y (hl y (by simp [hy])) fun he => hn.1 ⟨y, hy, he⟩
    obtain ⟨i1, i2⟩ := ih _ g1 hrest hn.2
    exact ⟨i1, g2.trans i2⟩

theorem good_moves {p : Pass} {s : State} (h : Good p s) : Good p (moves s) ∧ Keeps s (moves s) :=
  good_moves_fold s.linked s h (fun _ hr => hr) h.ids

theorem todo_start {p : Pass} (hv : p.Valid) : Todo p p.start p.queue := by
  have hg := good_start hv
  constructor
  · intro x hx
    simp only [Pass.start, List.append_nil] at hx
    have hx' := List.mem_filter.mp hx
    refine ⟨hx'.1, hx'.2, ?_⟩
    intro r hr he
    have hsame := eq_of_id_members hv.ids (hg.members r hr) hx'.1 he
    rcases hg.legit r hr with ⟨i, re, hp⟩ | ⟨-, -⟩
    · have hc := hx'.2
      rw [← hsame] at hc
      simp [Member.candidate, hp] at hc
    · simp only [Pass.start, List.mem_filterMap] at hr
      obtain ⟨m, _, hm⟩ := hr
      have := mem_placed hm
      have hc := hx'.2
      rw [← hsame, this.1] at hc
      simp [Member.candidate, this.2] at hc
  · simp only [Pass.start, List.append_nil]
    exact (List.Sublist.map _ List.filter_sublist).nodup hv.ids

theorem good_settled {p : Pass} (hv : p.Valid) :
    Good p p.settled ∧ Keeps p.start p.settled ∧
      ∀ m ∈ p.queue, m.waiting p.now = false → m.opens = true →
        ∃ r ∈ p.settled.linked, r.m.id = m.id := by
  obtain ⟨g1, g2, g3⟩ := good_rounds (good_start hv) (todo_start hv)
  obtain ⟨i1, i2⟩ := good_moves g1
  refine ⟨i1, g2.trans i2, ?_⟩
  intro m hm hw ho
  obtain ⟨r, hr, he⟩ := g3 m hm hw ho
  obtain ⟨r', hr', he'⟩ := i2.members r hr
  exact ⟨r', hr', by rw [he', he]⟩

/-! ### The quiet clock -/

/-- A resolve of this pass: the incident's members all closed, and the quiet time passed. -/
def Quiet (now : Time) (rows : List Placed) (x : Incident) : Prop :=
  quietNow rows x.id = true ∧ ∃ since, x.quietSince = some since ∧ quietTime ≤ now - since

theorem quiet_fold (now : Time) (rows : List Placed) (xs : List Incident)
    (acc : List Change × List Mark) :
    ∃ added, (xs.foldl (quietOne now rows) acc).1 = added ++ acc.1 ∧
      ∀ c ∈ added, ∃ x ∈ xs, c = .resolved x.id ∧ Quiet now rows x := by
  induction xs generalizing acc with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨added, h1, h2⟩ := ih (quietOne now rows acc x)
    have lift : ∀ c ∈ added, ∃ y ∈ x :: xs, c = .resolved y.id ∧ Quiet now rows y := by
      intro c hc
      obtain ⟨y, hy, a, b⟩ := h2 c hc
      exact ⟨y, List.mem_cons_of_mem _ hy, a, b⟩
    rw [h1]
    unfold quietOne
    split
    · exact ⟨added, rfl, lift⟩
    · exact ⟨added, rfl, lift⟩
    · rename_i since hq hs
      split
      · rename_i hle
        refine ⟨added ++ [.resolved x.id], by simp, ?_⟩
        intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact lift c hc
        · exact ⟨x, by simp, rfl, hq, since, hs, hle⟩
      · exact ⟨added, rfl, lift⟩
    · exact ⟨added, rfl, lift⟩

theorem link_changes (p : Pass) :
    ∃ added, (link p).changes = (added ++ p.settled.changes).reverse ∧
      ∀ c ∈ added, ∃ x ∈ p.settled.incidents, c = .resolved x.id ∧
        Quiet p.now p.settled.linked x := by
  obtain ⟨added, h1, h2⟩ := quiet_fold p.now p.settled.linked p.settled.incidents
    (p.settled.changes, [])
  refine ⟨added, ?_, h2⟩
  rw [← h1]
  rfl

theorem foldr_resolved (added : List Change) (rows : List Row)
    (h : ∀ c ∈ added, ∃ i, c = .resolved i) : added.foldr replay rows = rows := by
  induction added with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨i, rfl⟩ := h c (by simp)
    simp only [List.foldr_cons, replay]
    exact ih fun c hc => h c (by simp [hc])

/-- What the store holds after the pass is what the pass settled on. -/
theorem after_eq {p : Pass} (hv : p.Valid) : after p = p.settled.linked.map Placed.row := by
  obtain ⟨added, h1, h2⟩ := link_changes p
  have hb := (good_settled hv).1.bridge
  unfold after
  rw [h1, List.foldl_reverse, List.foldr_append, hb]
  exact foldr_resolved added _ fun c hc => by
    obtain ⟨x, -, he, -⟩ := h2 c hc
    exact ⟨_, he⟩

theorem mem_after {p : Pass} (hv : p.Valid) {y : Row} :
    y ∈ after p ↔ ∃ r ∈ p.settled.linked, r.row = y := by
  rw [after_eq hv, List.mem_map]

/-- A change the pass returns: a member's, from the settled state, or a quiet resolve. -/
theorem change_cases {p : Pass} (hv : p.Valid) {c : Change} (h : c ∈ (link p).changes) :
    (c ∈ p.settled.changes ∧ Ok p p.settled c) ∨
      ∃ x ∈ p.settled.incidents, c = .resolved x.id ∧ Quiet p.now p.settled.linked x := by
  obtain ⟨added, h1, h2⟩ := link_changes p
  rw [h1] at h
  simp only [List.mem_reverse, List.mem_append] at h
  rcases h with h | h
  · exact Or.inr (h2 c h)
  · exact Or.inl ⟨h, (good_settled hv).1.changes c h⟩

theorem settled_ok {p : Pass} (hv : p.Valid) {c : Change} (h : c ∈ (link p).changes)
    (hc : ∀ i, c ≠ .resolved i) : c ∈ p.settled.changes ∧ Ok p p.settled c := by
  rcases change_cases hv h with h' | ⟨x, -, he, -⟩
  · exact h'
  · exact absurd he (hc _)

theorem settled_mem {p : Pass} {c : Change} (h : c ∈ p.settled.changes) : c ∈ (link p).changes := by
  obtain ⟨added, h1, -⟩ := link_changes p
  rw [h1]
  simp [h]

/-! ### The row's theorems -/

/-- D31's first theorem: a member at High or up, or a Medium whose rule may open alone, that its
owner has not closed and that nothing holds, is in exactly one open incident after the pass. -/
theorem open_member_in_one_open_incident {p : Pass} (hv : p.Valid) {m : Member}
    (hm : m ∈ p.members) (ha : m.active = true) (ho : m.opens = true) (hh : ¬Held p.now m) :
    ∃ i, InOpen p m.id i ∧ ∀ j, InOpen p m.id j → j = i := by
  obtain ⟨hg, hk, hq⟩ := good_settled hv
  have hrow : ∃ r ∈ p.settled.linked, r.m = m := by
    have hcand : m.place = .free ∨ (∃ at', m.place = .resolved at') → m.candidate = true →
        m ∈ p.queue := fun _ hc => List.mem_filter.mpr ⟨hm, hc⟩
    have hlow : (m.severity != .low) = true := by
      cases hs : m.severity <;> simp_all [Member.opens]
    have viaQueue : m ∈ p.queue → m.waiting p.now = false → ∃ r ∈ p.settled.linked, r.m = m := by
      intro hin hw
      obtain ⟨r, hr, he⟩ := hq m hin hw ho
      exact ⟨r, hr, eq_of_id_members hv.ids (hg.members r hr) hm he⟩
    cases hp : m.place with
    | free =>
      have hw : m.waiting p.now = false := by simpa [Held, hp] using hh
      exact viaQueue (hcand (Or.inl hp) (by simp [Member.candidate, ha, hlow, hp])) hw
    | resolved at' =>
      have hn : m.waiting p.now = false ∧ at' < m.last := by
        simp only [Held, hp, not_or, Bool.not_eq_true, Int.not_le] at hh
        exact hh
      exact viaQueue (hcand (Or.inr ⟨at', hp⟩) (by simp [Member.candidate, ha, hlow, hp, hn.2])) hn.1
    | linked i re =>
      have hstart : (⟨m, i, re⟩ : Placed) ∈ p.start.linked := by
        simp only [Pass.start, List.mem_filterMap]
        exact ⟨m, hm, by simp [Member.placed, hp]⟩
      obtain ⟨r', hr', he⟩ := hk.members _ hstart
      exact ⟨r', hr', he⟩
  obtain ⟨r, hr, rfl⟩ := hrow
  have hrowAfter : (⟨r.m.id, r.incident, r.reason⟩ : Row) ∈ after p :=
    (mem_after hv).mpr ⟨r, hr, rfl⟩
  refine ⟨r.incident, ⟨⟨r.reason, hrowAfter⟩, ?_, ?_⟩, ?_⟩
  · have := hg.linkedIn r hr
    simp only [List.mem_map] at this
    obtain ⟨x, hx, he⟩ := this
    rcases hg.origin x hx with h' | ⟨-, a, ha'⟩
    · exact Or.inl (he ▸ List.mem_map_of_mem h')
    · exact Or.inr ⟨a, he ▸ settled_mem ha'⟩
  · intro hres
    rcases change_cases hv hres with ⟨-, hok⟩ | ⟨x, -, he, hq', -⟩
    · exact hok
    · simp only [Change.resolved.injEq] at he
      simp only [quietNow, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hq'
      have := hq'.2 r (List.mem_filter.mpr ⟨hr, by simp [he]⟩)
      simp [ha] at this
  · rintro j ⟨⟨re, hj⟩, -⟩
    obtain ⟨r', hr', he⟩ := (mem_after hv).mp hj
    simp only [Placed.row, Row.mk.injEq] at he
    have := eq_of_id hg.ids hr' hr he.1
    rw [← he.2.1, this]

/-- A member in no open incident, waiting for the sniffer, is in none after the pass. -/
theorem waiting_stays_out {p : Pass} (hv : p.Valid) {m : Member} (hm : m ∈ p.members)
    (hp : ∀ i re, m.place ≠ .linked i re) (hw : m.waiting p.now = true) (i : Nat) (re : Reason) :
    (⟨m.id, i, re⟩ : Row) ∉ after p := by
  intro h
  obtain ⟨hg, -, -⟩ := good_settled hv
  obtain ⟨r, hr, he⟩ := (mem_after hv).mp h
  simp only [Placed.row, Row.mk.injEq] at he
  have hs := eq_of_id_members hv.ids (hg.members r hr) hm he.1
  rcases hg.legit r hr with ⟨a, b, hq⟩ | ⟨-, hq⟩
  · rw [hs] at hq; exact hp a b hq
  · rw [hs, hw] at hq; simp at hq

/-- An open member of a Resolved incident it was not seen after stays out of every open one. -/
theorem resolved_member_stays {p : Pass} (hv : p.Valid) {m : Member} (hm : m ∈ p.members)
    {changedAt : Time} (hp : m.place = .resolved changedAt) (hl : m.last ≤ changedAt)
    (i : Nat) (re : Reason) : (⟨m.id, i, re⟩ : Row) ∉ after p := by
  intro h
  obtain ⟨hg, -, -⟩ := good_settled hv
  obtain ⟨r, hr, he⟩ := (mem_after hv).mp h
  simp only [Placed.row, Row.mk.injEq] at he
  have hs := eq_of_id_members hv.ids (hg.members r hr) hm he.1
  rcases hg.legit r hr with ⟨a, b, hq⟩ | ⟨hc, -⟩
  · rw [hs, hp] at hq; simp at hq
  · rw [hs] at hc
    simp only [Member.candidate, hp, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact absurd hc.2 (Int.not_lt.mpr hl)

/-- A member has at most one row, so it is in at most one incident. -/
theorem at_most_one_incident {p : Pass} (hv : p.Valid) : ((after p).map (·.member)).Nodup := by
  have := (good_settled hv).1.ids
  rw [after_eq hv, List.map_map]
  exact this

theorem one_row {p : Pass} (hv : p.Valid) {m i j : Nat} {a b : Reason}
    (h : (⟨m, i, a⟩ : Row) ∈ after p) (h' : (⟨m, j, b⟩ : Row) ∈ after p) : i = j ∧ a = b := by
  obtain ⟨r, hr, he⟩ := (mem_after hv).mp h
  obtain ⟨r', hr', he'⟩ := (mem_after hv).mp h'
  simp only [Placed.row, Row.mk.injEq] at he he'
  have := eq_of_id (good_settled hv).1.ids hr hr' (he.1.trans he'.1.symm)
  subst this
  exact ⟨he.2.1.symm.trans he'.2.1, he.2.2.symm.trans he'.2.2⟩

/-- A row from before the pass that is not `time` is the same row after it. -/
theorem strong_row_stays {p : Pass} (hv : p.Valid) {y : Row} (hy : y ∈ p.rows)
    (ht : y.reason ≠ .time) : y ∈ after p := by
  simp only [Pass.rows, List.mem_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact (mem_after hv).mpr ⟨r, (good_settled hv).1.original r hr ht, rfl⟩

/-- An incident's first member stays where it is, whether it opened before the pass or in it. -/
theorem opener_never_moves {p : Pass} (hv : p.Valid) {m i : Nat} :
    ((⟨m, i, .opened⟩ : Row) ∈ p.rows ∨ Change.opened m i ∈ (link p).changes) →
      (⟨m, i, .opened⟩ : Row) ∈ after p := by
  rintro (h | h)
  · exact strong_row_stays hv h (by simp)
  · obtain ⟨-, -, -, r, hr, a, b, c⟩ := settled_ok hv h (by simp)
    exact (mem_after hv).mpr ⟨r, hr, by simp [Placed.row, a, b, c]⟩

/-- One change moves one member: every other member's row is as it was. -/
theorem change_moves_one {c : Change} {rows : List Row} {x : Row}
    (hx : x ∈ rows) (hm : ∀ m i v, (c = .linked m i v ∨ ∃ f, c = .moved m f i v) → x.member ≠ m) :
    x ∈ replay c rows := by
  cases c with
  | opened m i => simp [replay, hx]
  | joined m i v => simp [replay, hx]
  | linked m i v =>
    simp only [replay, relinkRows, List.mem_map]
    exact ⟨x, hx, by simp [hm m i v (Or.inl rfl)]⟩
  | moved m f t v =>
    simp only [replay, relinkRows, List.mem_map]
    exact ⟨x, hx, by simp [hm m t v (Or.inr ⟨f, rfl⟩)]⟩
  | resolved i => exact hx

/-- Incidents never merge: two incidents' first members are in their own incidents after the
pass, and each change moves one member (`change_moves_one`). -/
theorem no_merge {p : Pass} (hv : p.Valid) {a b i j : Nat}
    (ha : (⟨a, i, .opened⟩ : Row) ∈ p.rows) (hb : (⟨b, j, .opened⟩ : Row) ∈ p.rows) :
    (⟨a, i, .opened⟩ : Row) ∈ after p ∧ (⟨b, j, .opened⟩ : Row) ∈ after p :=
  ⟨opener_never_moves hv (Or.inl ha), opener_never_moves hv (Or.inl hb)⟩

theorem split_changes {p : Pass} {c : Change} {m i : Nat} (h : Before p p.settled c m i) :
    ∃ before later, (link p).changes = before ++ c :: later ∧
      (⟨m, i, .time⟩ : Row) ∈ before.foldl (fun rows c => replay c rows) p.rows := by
  obtain ⟨post, pre, he, hr⟩ := h
  obtain ⟨added, h1, -⟩ := link_changes p
  refine ⟨pre.reverse, (added ++ post).reverse, ?_, ?_⟩
  · rw [h1, he]; simp
  · rw [List.foldl_reverse]; exact hr

/-- Only a `time` member moves, and only to a stronger link: as the store writes a move, the
member's row is `time` in the incident it leaves. -/
theorem only_time_moves {p : Pass} (hv : p.Valid) {m f t : Nat} {via : Via}
    (h : Change.moved m f t via ∈ (link p).changes) :
    via.strong = true ∧ ∃ before later, (link p).changes = before ++ .moved m f t via :: later ∧
      (⟨m, f, .time⟩ : Row) ∈ before.foldl (fun rows c => replay c rows) p.rows := by
  obtain ⟨-, hs, hb⟩ := settled_ok hv h (by simp)
  exact ⟨hs, split_changes hb⟩

/-- The same inside one incident: a stronger link for a `time` member. -/
theorem only_time_relinks {p : Pass} (hv : p.Valid) {m i : Nat} {via : Via}
    (h : Change.linked m i via ∈ (link p).changes) :
    via.strong = true ∧ ∃ before later, (link p).changes = before ++ .linked m i via :: later ∧
      (⟨m, i, .time⟩ : Row) ∈ before.foldl (fun rows c => replay c rows) p.rows := by
  obtain ⟨-, hs, hb⟩ := settled_ok hv h (by simp)
  exact ⟨hs, split_changes hb⟩

/-- A `time` join is to the incident's opening member, within the window, in its first hour
(D29). An incident opened in this pass is in its first hour. -/
theorem time_join_window {p : Pass} (hv : p.Valid) {m i o : Nat}
    (h : Change.joined m i (.time o) ∈ (link p).changes) :
    ∃ M ∈ p.members, M.id = m ∧ ∃ O ∈ p.members, O.id = o ∧
      (⟨o, i, .opened⟩ : Row) ∈ after p ∧ gap M O ≤ window ∧
      ((∃ x ∈ p.incidents, x.id = i ∧ p.now - x.openedAt < firstHour) ∨
        ∃ a, Change.opened a i ∈ (link p).changes) := by
  obtain ⟨hg, -, -⟩ := good_settled hv
  obtain ⟨-, -, hvia⟩ := settled_ok hv h (by simp)
  rcases hvia with hs | ⟨o', ho', M, hM, a, -, r, hr, b, c, d, -, e, x, hx, f, g⟩
  · simp [Via.strong] at hs
  · simp only [Via.time.injEq] at ho'
    subst ho'
    refine ⟨M, hM, a, r.m, hg.members r hr, b, ?_, e, ?_⟩
    · exact (mem_after hv).mpr ⟨r, hr, by simp [Placed.row, b, c, d]⟩
    · rcases hg.origin x hx with h' | ⟨-, y, hy⟩
      · exact Or.inl ⟨x, h', f, g⟩
      · exact Or.inr ⟨y, by rw [← f]; exact settled_mem hy⟩

/-- The sniffer's alerts never link by `time` (D13), on either side of the link. A `time` row
of the sniffer's after the pass was there before it. -/
theorem sniffer_never_by_time {p : Pass} (hv : p.Valid) {m : Member} (hm : m ∈ p.members)
    (hs : m.sniffer = true) :
    (∀ i o, Change.joined m.id i (.time o) ∉ (link p).changes) ∧
      (∀ i, (⟨m.id, i, .time⟩ : Row) ∈ after p → ∃ j, (⟨m.id, j, .time⟩ : Row) ∈ p.rows) ∧
      (∀ x i, Change.joined x i (.time m.id) ∈ (link p).changes → False) := by
  obtain ⟨hg, -, -⟩ := good_settled hv
  have noJoin : ∀ i o, Change.joined m.id i (.time o) ∉ (link p).changes := by
    intro i o h
    obtain ⟨-, -, hvia⟩ := settled_ok hv h (by simp)
    rcases hvia with hv' | ⟨o', -, M, hM, a, b, -⟩
    · simp [Via.strong] at hv'
    · have := eq_of_id_members hv.ids hM hm a
      rw [this, hs] at b
      simp at b
  refine ⟨noJoin, ?_, ?_⟩
  · intro i h
    obtain ⟨r, hr, he⟩ := (mem_after hv).mp h
    simp only [Placed.row, Row.mk.injEq] at he
    rcases hg.wasTime r hr he.2.2 with ⟨j, hj⟩ | ⟨j, o, hj⟩
    · exact ⟨j, he.1 ▸ hj⟩
    · exact absurd (settled_mem (he.1 ▸ hj)) (noJoin j o)
  · intro x i h
    obtain ⟨-, -, hvia⟩ := settled_ok hv h (by simp)
    rcases hvia with hv' | ⟨o', ho', M, -, -, -, r, hr, b, -, -, c, -⟩
    · simp [Via.strong] at hv'
    · simp only [Via.time.injEq] at ho'
      subst ho'
      have := eq_of_id_members hv.ids (hg.members r hr) hm b
      rw [this, hs] at c
      simp at c

/-- A member opens an incident only at High or up, or at Medium with a rule that may open alone. -/
theorem opened_may_open {p : Pass} (hv : p.Valid) {m : Member} (hm : m ∈ p.members) {i : Nat}
    (h : Change.opened m.id i ∈ (link p).changes) : m.opens = true := by
  obtain ⟨-, ⟨M, hM, a, -, b⟩, -⟩ := settled_ok hv h (by simp)
  rw [← eq_of_id_members hv.ids hM hm a]
  exact b

/-- A member with no severity never opens one. -/
theorem no_severity_never_opens {p : Pass} (hv : p.Valid) {m : Member} (hm : m ∈ p.members)
    (hs : m.severity = .none) (i : Nat) : Change.opened m.id i ∉ (link p).changes := by
  intro h
  have := opened_may_open hv hm h
  simp [Member.opens, hs] at this

/-- NULL, 0 and 99 are no severity (D30). -/
theorem no_severity_ids : Severity.ofId none = .none ∧ Severity.ofId (some 0) = .none ∧
    Severity.ofId (some 99) = .none := by
  simp [Severity.ofId]

/-- A Low member joins nothing and opens nothing. -/
theorem low_joins_nothing {p : Pass} (hv : p.Valid) {m : Member} (hm : m ∈ p.members)
    (hs : m.severity = .low) (i : Nat) :
    Change.opened m.id i ∉ (link p).changes ∧ ∀ via, Change.joined m.id i via ∉ (link p).changes := by
  have low : ∀ M ∈ p.members, M.id = m.id → M.candidate = true → False := by
    intro M hM a hc
    rw [eq_of_id_members hv.ids hM hm a] at hc
    simp [Member.candidate, hs] at hc
  constructor
  · intro h
    obtain ⟨-, ⟨M, hM, a, c, -⟩, -⟩ := settled_ok hv h (by simp)
    exact low M hM a c
  · intro via h
    obtain ⟨-, ⟨M, hM, a, c⟩, -⟩ := settled_ok hv h (by simp)
    exact low M hM a c

/-- An incident resolves on its own only after its owners closed every member, and at least one,
and the quiet time passed. -/
theorem quiet_resolve_only_after {p : Pass} (hv : p.Valid) {i : Nat}
    (h : Change.resolved i ∈ (link p).changes) :
    (∃ x ∈ p.incidents, x.id = i ∧ ∃ since, x.quietSince = some since ∧
        quietTime ≤ p.now - since) ∧
      (∃ y ∈ after p, y.incident = i) ∧
      ∀ y ∈ after p, y.incident = i → ∃ M ∈ p.members, M.id = y.member ∧ M.active = false := by
  obtain ⟨hg, -, -⟩ := good_settled hv
  rcases change_cases hv h with ⟨-, hok⟩ | ⟨x, hx, he, hq, since, hs, hle⟩
  · exact hok.elim
  · simp only [Change.resolved.injEq] at he
    subst he
    simp only [quietNow, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.isEmpty_eq_false_iff] at hq
    refine ⟨?_, ?_, ?_⟩
    · rcases hg.origin x hx with h' | ⟨hn, -⟩
      · exact ⟨x, h', rfl, since, hs, hle⟩
      · rw [hn] at hs; simp at hs
    · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hq.1
      have hr' := List.mem_filter.mp hr
      exact ⟨r.row, (mem_after hv).mpr ⟨r, hr'.1, rfl⟩, by simpa [Placed.row] using hr'.2⟩
    · intro y hy hyi
      obtain ⟨r, hr, rfl⟩ := (mem_after hv).mp hy
      refine ⟨r.m, hg.members r hr, rfl, ?_⟩
      have := hq.2 r (List.mem_filter.mpr ⟨hr, by simpa [Placed.row] using hyi⟩)
      simpa using this

/-- An incident the pass opens is new, and its opener's row is in it. -/
theorem opened_is_new {p : Pass} (hv : p.Valid) {m i : Nat}
    (h : Change.opened m i ∈ (link p).changes) : i ∉ p.incidents.map (·.id) :=
  (settled_ok hv h (by simp)).2.2.1

/-! ### Registry departure -/

theorem depart_first_pass_never_closes (entries : List RegistryEntry) (openModules : List String) :
    (departStep entries [] openModules).close = [] := by
  unfold departStep
  split
  · rfl
  · simp

theorem depart_invalid_registry_closes_nothing {entries : List RegistryEntry}
    {pending openModules : List String}
    (h : entries = [] ∨ ∃ e ∈ entries, e.validManifest = false ∨ validManifestName e.name = false) :
    (departStep entries pending openModules).close = [] ∧
      (departStep entries pending openModules).nextPending = pending := by
  have hinv : registryValid entries = false := by
    unfold registryValid
    rcases h with rfl | ⟨e, he, hbad⟩
    · rfl
    · simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.all_eq_false]
      right
      refine ⟨e, he, ?_⟩
      rcases hbad with hbad | hbad <;> simp [hbad]
  simp [departStep, hinv]

theorem depart_close_spec {entries : List RegistryEntry} {pending openModules : List String}
    {m : String} (h : m ∈ (departStep entries pending openModules).close) :
    registryValid entries = true ∧ validManifestName m = true ∧
      m ∈ openModules ∧ (∀ e ∈ entries, e.name ≠ m) ∧ m ∈ pending := by
  unfold departStep at h
  split at h
  · simp at h
  · rename_i hnv
    have hv : registryValid entries = true := by simpa using hnv
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem, List.mem_map, not_exists, not_and] at h
    obtain ⟨⟨hm, hname, hnot⟩, hp⟩ := h
    exact ⟨hv, hname, hm, fun e he hne => hnot e he hne, hp⟩

theorem depart_nextPending_spec {entries : List RegistryEntry} {pending openModules : List String}
    {m : String} (hv : registryValid entries = true)
    (h : m ∈ (departStep entries pending openModules).nextPending) :
    validManifestName m = true ∧ m ∈ openModules ∧ (∀ e ∈ entries, e.name ≠ m) ∧ m ∉ pending := by
  simp only [departStep, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem,
    List.mem_map, not_exists, not_and] at h
  obtain ⟨⟨hm, hname, hnot⟩, hnp⟩ := h
  exact ⟨hname, hm, fun e he hne => hnot e he hne, hnp⟩

theorem depart_listed_resets {entries : List RegistryEntry} {pending openModules : List String}
    {m : String} (hv : registryValid entries = true) (hl : ∃ e ∈ entries, e.name = m) :
    m ∉ (departStep entries pending openModules).close ∧
      m ∉ (departStep entries pending openModules).nextPending := by
  obtain ⟨e, he, hname⟩ := hl
  constructor
  · intro hc
    exact (depart_close_spec hc).2.2.2.1 e he hname
  · intro hp
    exact (depart_nextPending_spec hv hp).2.2.1 e he hname

/-- A module's members close only after two consecutive passes without it and only for names
from valid manifests. -/
theorem close_after_two_passes {pending₀ open₁ open₂ : List String}
    {entries₁ entries₂ : List RegistryEntry} {m : String}
    (hv₁ : registryValid entries₁ = true)
    (h : m ∈ (departStep entries₂ (departStep entries₁ pending₀ open₁).nextPending open₂).close) :
    registryValid entries₂ = true ∧
      validManifestName m = true ∧
      (∀ e ∈ entries₁, e.name ≠ m) ∧
      (∀ e ∈ entries₂, e.name ≠ m) ∧
      m ∉ (departStep entries₁ pending₀ open₁).close := by
  obtain ⟨hv₂, hname, -, ha₂, hp₁⟩ := depart_close_spec h
  obtain ⟨-, -, ha₁, hnp₀⟩ := depart_nextPending_spec hv₁ hp₁
  refine ⟨hv₂, hname, ha₁, ha₂, ?_⟩
  intro hc₁
  exact hnp₀ (depart_close_spec hc₁).2.2.2.2

/-- Returning for one valid pass resets the absence count so the following absent pass closes
nothing. -/
theorem depart_returning_resets_two_passes {pending₀ open₁ open₂ open₃ : List String}
    {entries₁ entries₂ entries₃ : List RegistryEntry} {m : String}
    (hv₂ : registryValid entries₂ = true) (hback : ∃ e ∈ entries₂, e.name = m) :
    let r₁ := departStep entries₁ pending₀ open₁
    let r₂ := departStep entries₂ r₁.nextPending open₂
    let r₃ := departStep entries₃ r₂.nextPending open₃
    m ∉ r₃.close := by
  intro r₁ r₂ r₃ hc₃
  have hnot := (@depart_listed_resets entries₂ r₁.nextPending open₂ m hv₂ hback).2
  exact hnot (depart_close_spec hc₃).2.2.2.2

/-- Two consecutive valid passes without a valid-named open module close it on the second pass
and clear its pending marker. -/
theorem depart_closes_on_second_absent_pass {pending₀ open₁ open₂ : List String}
    {entries₁ entries₂ : List RegistryEntry} {m : String}
    (hnew : m ∉ pending₀) (hname : validManifestName m = true)
    (hv₁ : registryValid entries₁ = true) (hv₂ : registryValid entries₂ = true)
    (ho₁ : m ∈ open₁) (ho₂ : m ∈ open₂)
    (ha₁ : ∀ e ∈ entries₁, e.name ≠ m) (ha₂ : ∀ e ∈ entries₂, e.name ≠ m) :
    let r₁ := departStep entries₁ pending₀ open₁
    let r₂ := departStep entries₂ r₁.nextPending open₂
    m ∉ r₁.close ∧ m ∈ r₂.close ∧ m ∉ r₂.nextPending := by
  have hp₁ : m ∈ (departStep entries₁ pending₀ open₁).nextPending := by
    simp only [departStep, hv₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem,
      List.mem_map, not_exists, not_and]
    exact ⟨⟨ho₁, hname, fun e he hne => ha₁ e he hne⟩, hnew⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hc₁
    exact hnew (depart_close_spec hc₁).2.2.2.2
  · generalize (departStep entries₁ pending₀ open₁).nextPending = pend at hp₁ ⊢
    simp only [departStep, hv₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem,
      List.mem_map, not_exists, not_and]
    exact ⟨⟨ho₂, hname, fun e he hne => ha₂ e he hne⟩, hp₁⟩
  · intro hp₂
    exact (depart_nextPending_spec hv₂ hp₂).2.2.2 hp₁

end Link
