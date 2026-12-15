namespace PkgGuard

attribute [local instance] lexOrd

structure StrictTotalOrder {α : Type} (lt : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a

theorem strictTotalOrder_of_lawful {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] :
    StrictTotalOrder (fun a b : α => compare a b = .lt) where
  irrefl a h := by simp [Std.ReflCmp.compare_self] at h
  trans := Std.TransCmp.lt_trans
  total a b := by
    cases h : compare a b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Std.LawfulEqCmp.eq_of_compare h))
    · exact Or.inr (Or.inr (Std.OrientedCmp.lt_of_gt h))

theorem transCmp_of_key {α κ : Type} [Ord κ] [Std.TransOrd κ] (cmp : α → α → Ordering)
    (key : α → κ) (h : ∀ a b, cmp a b = compare (key a) (key b)) : Std.TransCmp cmp where
  eq_swap {a b} := by rw [h, h]; exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} hab hbc := by
    rw [h] at *; exact Std.TransCmp.isLE_trans hab hbc

theorem lawfulEqCmp_of_key {α κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]
    (cmp : α → α → Ordering) (key : α → κ) (h : ∀ a b, cmp a b = compare (key a) (key b))
    (inj : ∀ a b, key a = key b → a = b) : Std.LawfulEqCmp cmp where
  compare_self {a} := by rw [h]; exact Std.ReflCmp.compare_self
  eq_of_compare {a b} hab := by rw [h] at hab; exact inj a b (Std.LawfulEqCmp.eq_of_compare hab)

theorem compare_pair {α β : Type} [Ord α] [Ord β] (a c : α) (b d : β) :
    compare (a, b) (c, d) = (compare a c).then (compare b d) := rfl

theorem map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ l l' : List α, l.map f = l'.map f → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b h.1, map_inj hf l l' h.2]

end PkgGuard
