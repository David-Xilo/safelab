/-!
# OSV ranges

An OSV range is a list of events: `introduced` opens it at a version, `fixed` and `limit`
close it at a version, `last_affected` closes it just after one; `introduced: "0"` is
below every version. The Go code (`internal/match`) sorts a range's events by version,
stably, `"0"` first, and sweeps them: each event that `v` has reached opens or closes the
range, and `v` is affected when the range is open at the end. `affected` is that sweep,
for any lawful order.
-/

namespace PkgGuard

inductive EventKind where
  | introduced
  | fixed
  | lastAffected
  | limit
  /-- An event the Go code does not know; it changes nothing. -/
  | other
  deriving DecidableEq, Repr

def EventKind.ofString : String → EventKind
  | "introduced" => .introduced
  | "fixed" => .fixed
  | "last_affected" => .lastAffected
  | "limit" => .limit
  | _ => .other

/-- An event at a version; `at? = none` is `introduced: "0"`, below every version. -/
structure Event (α : Type) where
  kind : EventKind
  at? : Option α
  deriving DecidableEq, Repr

namespace Event

variable {α : Type} [Ord α]

def cmpAt (v : α) : Option α → Ordering
  | none => .gt
  | some a => compare v a

def opens (v : α) (e : Event α) : Bool := e.kind == .introduced && cmpAt v e.at? != .lt

def closes (v : α) (e : Event α) : Bool :=
  match e.kind with
  | .fixed | .limit => cmpAt v e.at? != .lt
  | .lastAffected => cmpAt v e.at? == .gt
  | _ => false

def step (v : α) (open? : Bool) (e : Event α) : Bool :=
  if opens v e then true else if closes v e then false else open?

/-- The Go code's sort order: `"0"` first, then by version. -/
def before (x y : Event α) : Bool :=
  match x.at?, y.at? with
  | none, some _ => true
  | some p, some q => compare p q == .lt
  | _, _ => false

def insert (x : Event α) : List (Event α) → List (Event α)
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: insert x ys

/-- A stable sort of a range's events into version order. -/
def sort (evs : List (Event α)) : List (Event α) := evs.foldl (fun acc x => insert x acc) []

def sweep (v : α) (evs : List (Event α)) : Bool := evs.foldl (step v) false

def Reached (v : α) : Option α → Prop
  | none => True
  | some a => compare a v ≠ .gt

def Bound (v : α) (e : Event α) : Prop :=
  match e.kind, e.at? with
  | .fixed, some f => compare v f = .lt
  | .limit, some f => compare v f = .lt
  | .lastAffected, some l => compare v l ≠ .gt
  | .fixed, none => False
  | .limit, none => False
  | .lastAffected, none => False
  | _, _ => True

end Event

open Event

variable {α : Type} [Ord α]

def affected (v : α) (ranges : List (List (Event α))) : Bool :=
  ranges.any fun evs => sweep v (sort evs)

theorem foldl_step_iff (v : α) :
    ∀ (b : Bool) (evs : List (Event α)), evs.foldl (step v) b = true ↔
      (b = true ∧ ∀ e ∈ evs, closes v e = false) ∨
      ∃ pre e post, evs = pre ++ e :: post ∧ opens v e = true ∧
        ∀ e' ∈ post, closes v e' = false := by
  intro b evs
  induction evs generalizing b with
  | nil => simp
  | cons e evs ih =>
    rw [List.foldl_cons, ih]
    have split : (∃ pre e' post, e :: evs = pre ++ e' :: post ∧ opens v e' = true ∧
          ∀ x ∈ post, closes v x = false) ↔
        (opens v e = true ∧ ∀ x ∈ evs, closes v x = false) ∨
          ∃ pre e' post, evs = pre ++ e' :: post ∧ opens v e' = true ∧
            ∀ x ∈ post, closes v x = false := by
      constructor
      · rintro ⟨pre, e', post, h, ho, hc⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inl ⟨ho, hc⟩
        | cons p pre =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨pre, e', post, h.2, ho, hc⟩
      · rintro (⟨ho, hc⟩ | ⟨pre, e', post, h, ho, hc⟩)
        · exact ⟨[], e, evs, rfl, ho, hc⟩
        · exact ⟨e :: pre, e', post, by simp [h], ho, hc⟩
    rw [split]
    have hoc : opens v e = true → closes v e = false := by
      unfold opens closes
      cases e.kind <;> simp
    unfold step
    by_cases ho : opens v e = true
    · simp only [ho, ite_true, true_and, List.mem_cons, forall_eq_or_imp, hoc ho]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h.2
        · exact Or.inl h
        · exact Or.inr h
    · simp only [Bool.not_eq_true] at ho
      simp only [ho, Bool.false_eq_true, ite_false, false_and, false_or, List.mem_cons,
        forall_eq_or_imp]
      by_cases hc : closes v e = true
      · simp [hc]
      · simp only [Bool.not_eq_true] at hc
        simp [hc]

theorem sweep_iff (v : α) (evs : List (Event α)) :
    sweep v evs = true ↔
      ∃ pre e post, evs = pre ++ e :: post ∧ opens v e = true ∧
        ∀ e' ∈ post, closes v e' = false := by
  unfold sweep; rw [foldl_step_iff]; simp

variable [Std.OrientedOrd α]

theorem opens_iff (v : α) (e : Event α) :
    opens v e = true ↔ e.kind = .introduced ∧ Reached v e.at? := by
  rcases e with ⟨k, _ | a⟩ <;> simp only [opens, cmpAt, Reached, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  · simp
  · rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := v)]
    cases compare a v <;> simp

omit [Std.OrientedOrd α] in
theorem closes_eq_false_iff (v : α) (e : Event α) : closes v e = false ↔ Bound v e := by
  rcases e with ⟨k, _ | a⟩ <;> cases k <;>
    simp [closes, cmpAt, Bound] <;> cases compare v a <;> simp

/-- `affected v ranges` holds exactly when some range, its events in version order, has
an `introduced ≤ v` after which every bound holds: `v < fixed`, `v < limit`,
`v ≤ last_affected`; with no bound after it, every version from it on. -/
theorem affected_iff (v : α) (ranges : List (List (Event α))) :
    affected v ranges = true ↔
      ∃ evs ∈ ranges, ∃ pre e post, sort evs = pre ++ e :: post ∧
        e.kind = .introduced ∧ Reached v e.at? ∧ ∀ e' ∈ post, Bound v e' := by
  simp only [affected, List.any_eq_true, sweep_iff, opens_iff, closes_eq_false_iff, and_assoc]

theorem le_iff_not_lt (a v : α) : compare a v ≠ .gt ↔ compare v a ≠ .lt := by
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := a) (b := v)]
  cases compare v a <;> simp

omit [Std.OrientedOrd α] in
theorem affected_introduced_zero (v : α) : affected v [[⟨.introduced, none⟩]] = true := by
  simp [affected, sort, Event.insert, sweep, step, opens, cmpAt]

theorem affected_introduced_interval (v a : α) :
    affected v [[⟨.introduced, some a⟩]] = true ↔ compare a v ≠ .gt := by
  rw [le_iff_not_lt]
  simp only [affected, sort, List.foldl, Event.insert, List.any_cons, List.any_nil,
    Bool.or_false, sweep, step, opens, closes, cmpAt]
  simp only [beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq]
  cases h : compare v a <;> simp

omit [Std.OrientedOrd α] in
theorem sort_pair {x y : Event α} (h : before y x = false) : sort [x, y] = [x, y] := by
  simp [sort, Event.insert, h]

theorem before_false {k j : EventKind} {a b : α} (h : compare a b ≠ .gt) :
    before (⟨j, some b⟩ : Event α) ⟨k, some a⟩ = false := by
  simp only [before, beq_eq_false_iff_ne, ne_eq]
  exact (le_iff_not_lt a b).mp h

theorem affected_fixed_interval (v a f : α) (h : compare a f ≠ .gt) :
    affected v [[⟨.introduced, some a⟩, ⟨.fixed, some f⟩]] = true ↔
      compare a v ≠ .gt ∧ compare v f = .lt := by
  rw [le_iff_not_lt]
  simp only [affected, sort_pair (before_false h), List.any_cons, List.any_nil, Bool.or_false,
    sweep, List.foldl, step, opens, closes, cmpAt]
  simp only [beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq]
  cases compare v a <;> cases compare v f <;> simp

theorem affected_last_affected_interval (v a l : α) (h : compare a l ≠ .gt) :
    affected v [[⟨.introduced, some a⟩, ⟨.lastAffected, some l⟩]] = true ↔
      compare a v ≠ .gt ∧ compare v l ≠ .gt := by
  rw [le_iff_not_lt]
  simp only [affected, sort_pair (before_false h), List.any_cons, List.any_nil, Bool.or_false,
    sweep, List.foldl, step, opens, closes, cmpAt]
  simp only [beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq]
  cases compare v a <;> cases compare v l <;> simp

omit [Std.OrientedOrd α] in
theorem affected_zero_fixed_interval (v f : α) :
    affected v [[⟨.introduced, none⟩, ⟨.fixed, some f⟩]] = true ↔ compare v f = .lt := by
  simp only [affected, sort, List.foldl, Event.insert, before, List.any_cons, List.any_nil,
    Bool.or_false, sweep, ite_false, Bool.false_eq_true]
  cases h : compare v f <;> simp [step, opens, closes, cmpAt, h]

omit [Std.OrientedOrd α] in
theorem affected_zero_last_affected_interval (v l : α) :
    affected v [[⟨.introduced, none⟩, ⟨.lastAffected, some l⟩]] = true ↔
      compare v l ≠ .gt := by
  simp only [affected, sort, List.foldl, Event.insert, before, List.any_cons, List.any_nil,
    Bool.or_false, sweep, ite_false, Bool.false_eq_true]
  cases h : compare v l <;> simp [step, opens, closes, cmpAt, h]

end PkgGuard
