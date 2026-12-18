import Link
import PushPolicy
import Hub.Ocsf
import Hub.Recall
import Safehouse.Ocsf
import Safehouse.Status

/-!
One `lake build` checks the proofs (`Link`, `PushPolicy`) with the daemon, that the ids and
labels `Hub.Ocsf` names are the contract's, and that `Hub.Recall` matches `Safehouse.Status.FixtureRecall`
and `Safehouse.Status.fixtureRecallProblem`. The daemon does not import `Safehouse.Ocsf` or
`Safehouse.Status`: their JSON is `Lean.Data.Json`, and a binary that imports a `Lean` module
starts the whole compiler.
-/

namespace Hub.Ocsf

theorem status_ids : [statusNew, statusInProgress, statusSuppressed, statusResolved]
    = Safehouse.Ocsf.Status.all.map (Int.ofNat ·.id) := rfl

theorem severity_ids : [severityNone, severityInfo, severityLow, severityMedium, severityHigh,
    severityCritical, severityFatal, severityOther] = Safehouse.Ocsf.Severity.all.map (Int.ofNat ·.id) := rfl

theorem labels_eq : labels = Safehouse.Ocsf.Label.all ∧ labelBenign = Safehouse.Ocsf.Label.benign := ⟨rfl, rfl⟩

end Hub.Ocsf

namespace Hub.Recall

def toCore (e : Entry) : Safehouse.Status.FixtureRecall :=
  { rule := e.rule, fired := e.fired, fixtures := e.fixtures, checkedAt := e.checkedAt }

theorem knownFields_eq_core : knownFields = Safehouse.Status.FixtureRecall.codec.known := rfl

theorem entry_valid_eq_core (e : Entry) : e.valid = (toCore e).valid := rfl

theorem entry_ratio_eq_core (e : Entry) : e.ratio? = (toCore e).ratio? := rfl

theorem hasDuplicateRule_eq_core (rows : Array Entry) :
    hasDuplicateRule rows = Safehouse.Status.hasDupRecallRule (rows.map toCore) := by
  unfold hasDuplicateRule Safehouse.Status.hasDupRecallRule
  simp [Array.forIn_map, toCore]
  rfl

theorem validRows_iff_core_problem_none (rows : Array Entry) :
    validRows rows = true ↔ Safehouse.Status.fixtureRecallProblem (rows.map toCore) = none := by
  unfold validRows Safehouse.Status.fixtureRecallProblem
  rw [← hasDuplicateRule_eq_core rows, Array.toList_map]
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    rcases h with ⟨hdup, hall⟩
    simp only [hdup, Bool.false_eq_true, ↓reduceIte]
    have hnoZero : (rows.toList.map toCore).any (fun r => r.fixtures == 0) = false := by
      cases h0 : (rows.toList.map toCore).any (fun r => r.fixtures == 0)
      · rfl
      · exfalso
        obtain ⟨c, hc, hcz⟩ := List.any_eq_true.mp h0
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        have hbounds := (Entry.valid_iff r).mp (hall r hr)
        simp only [toCore, beq_iff_eq] at hcz
        omega
    have hnoOver : (rows.toList.map toCore).any (fun r => decide (r.fired > r.fixtures)) = false := by
      cases ho : (rows.toList.map toCore).any (fun r => decide (r.fired > r.fixtures))
      · rfl
      · exfalso
        obtain ⟨c, hc, hco⟩ := List.any_eq_true.mp ho
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        have hbounds := (Entry.valid_iff r).mp (hall r hr)
        simp [toCore] at hco
        omega
    simp [hnoZero, hnoOver]
  · intro h
    split at h
    · cases h
    · rename_i hdup
      split at h
      · cases h
      · rename_i hnoZero
        split at h
        · cases h
        · rename_i hnoOver
          have hdupF : hasDuplicateRule rows = false := by
            cases hd : hasDuplicateRule rows <;> simp_all
          simp only [hdupF, Bool.not_false, Bool.true_and, List.all_eq_true]
          intro r hr
          apply (Entry.valid_iff r).mpr
          have hnz : r.fixtures ≠ 0 := by
            intro hz
            have : (rows.toList.map toCore).any (fun x => x.fixtures == 0) = true :=
              List.any_eq_true.mpr ⟨toCore r, List.mem_map.mpr ⟨r, hr, rfl⟩, by simp [toCore, hz]⟩
            exact hnoZero this
          have hle : r.fired ≤ r.fixtures := by
            cases Nat.lt_or_ge r.fixtures r.fired with
            | inl hgt =>
              have : (rows.toList.map toCore).any (fun x => decide (x.fired > x.fixtures)) = true :=
                List.any_eq_true.mpr ⟨toCore r, List.mem_map.mpr ⟨r, hr, rfl⟩, by simp [toCore, hgt]⟩
              exact absurd this hnoOver
            | inr hle => exact hle
          exact ⟨Nat.pos_of_ne_zero hnz, hle⟩

end Hub.Recall
