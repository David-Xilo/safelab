import PushPolicy.Model

namespace PushPolicy

theorem countP_map_congr {α β : Type} (p : β → Bool) (q : α → Bool) (f : α → β) :
    ∀ (l : List α), (∀ x ∈ l, p (f x) = q x) → (l.map f).countP p = l.countP q
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := countP_map_congr p q f xs (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.countP_cons, hx, ih]

theorem countP_le_of {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := countP_le_of p q xs (fun y hy => h y (by simp [hy]))
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem countP_filter_of {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → (l.filter q).countP p = l.countP p
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := countP_filter_of p q xs (fun y hy => h y (by simp [hy]))
    cases hq : q x <;> cases hp : p x <;> simp_all

/-- Rows with `p` or `q` are at most those with `p` and those with `q`. -/
theorem countP_le_add {α : Type} (p q r : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true ∨ r x = true) →
      l.countP p ≤ l.countP q + l.countP r
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := countP_le_add p q r xs (fun y hy => h y (by simp [hy]))
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

theorem countP_eq_zero_of {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rfl

theorem exists_of_countP_pos {α : Type} (p : α → Bool) (l : List α)
    (h : 0 < l.countP p) : ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases hp : p x
    · simp only [List.countP_cons, hp] at h
      obtain ⟨y, hy, py⟩ := ih (by simpa using h)
      exact ⟨y, by simp [hy], py⟩
    · exact ⟨x, by simp, hp⟩

theorem countP_pos_of_mem {α : Type} (p : α → Bool) {l : List α} {x : α} (hx : x ∈ l)
    (hp : p x = true) : 0 < l.countP p := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hp]
    · have := ih hx
      omega

/-- `State.add` appends one pending row. -/
theorem mem_add {s : State} {rule : Rule} {subject count time : Nat} {r : Row} :
    r ∈ (s.add rule subject count time).rows ↔
      r ∈ s.rows ∨ r = { seq := s.next, rule, subject, count, time, state := .pending,
                         sentAt := none, carrier := none } := by
  simp [State.add]

end PushPolicy
