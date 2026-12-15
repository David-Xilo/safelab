import Link
import PushPolicy
import Hub.Ocsf
import Safehouse.Ocsf

/-!
One `lake build` checks the proofs (`Link`, `PushPolicy`) with the daemon, and that the ids and
labels `Hub.Ocsf` names are the contract's. The daemon does not import `Safehouse.Ocsf`: its JSON
is `Lean.Data.Json`, and a binary that imports a `Lean` module starts the whole compiler.
-/

namespace Hub.Ocsf

theorem status_ids : [statusNew, statusInProgress, statusSuppressed, statusResolved]
    = Safehouse.Ocsf.Status.all.map (Int.ofNat ·.id) := rfl

theorem severity_ids : [severityNone, severityInfo, severityLow, severityMedium, severityHigh,
    severityCritical, severityFatal, severityOther] = Safehouse.Ocsf.Severity.all.map (Int.ofNat ·.id) := rfl

theorem labels_eq : labels = Safehouse.Ocsf.Label.all ∧ labelBenign = Safehouse.Ocsf.Label.benign := ⟨rfl, rfl⟩

end Hub.Ocsf
