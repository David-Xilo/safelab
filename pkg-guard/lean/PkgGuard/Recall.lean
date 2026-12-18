import Safehouse.Status
import PkgGuard.Audit
import PkgGuard.Observe
import PkgGuard.Shim

/-!
# Synthetic fixture recall (`status --json`)

Evaluates pkg-guard's pure detection rules (`pkg.malicious_package`, `pkg.vulnerable_package`,
`pkg.installed`) against embedded synthetic `MAL-2099-*` / `*-2099-*` fixtures and reports
per-rule recall rows (`Safehouse.Status.FixtureRecall`) in `pkg-guard status --json`.

Zero I/O, zero real malicious package names, zero host paths, and zero captured data.
-/

namespace PkgGuard.Recall

open Safehouse.Status (FixtureRecall fixtureRecallProblem)

private def malAllEntry (key id : String) : Entry :=
  { key, id, spec := { all := true } }

private def malVersionEntry (key id version : String) : Entry :=
  { key, id, spec := { all := false, versions := [version], ranges := some [] } }

private def advRangeEntry (key id sev : String) (aliases : List String) (fixed : String) : Entry :=
  { key, id, spec := {
      all := false,
      versions := [],
      ranges := some [{ type := .ecosystem, events := [("introduced", "0"), ("fixed", fixed)] }],
      advisory := some { aliases, severity := sev } } }

def countTrue (xs : List Bool) : Nat :=
  (xs.filter (· == true)).length

theorem countTrue_le_length (xs : List Bool) : countTrue xs ≤ xs.length := by
  unfold countTrue
  exact List.length_filter_le _ _

/-! ## `pkg.malicious_package` synthetic fixtures -/

private def malShimNpmFires : Bool :=
  let (_, reqs) := Shim.parse "npm" ["install", "pkg-guard-fixture-mal"]
  let look (r : Request) : List Entry :=
    if r.eco == "npm" && r.name == "pkg-guard-fixture-mal" then
      [malAllEntry "npm/pkg-guard-fixture-mal" "MAL-2099-9001"]
    else []
  (Shim.decision (some look) reqs).isBlock

private def malShimPypiFires : Bool :=
  let (_, reqs) := Shim.parse "pip" ["install", "pkg-guard-fixture-py==1.0.0"]
  let look (r : Request) : List Entry :=
    if r.eco == "pypi" && r.name == "pkg-guard-fixture-py" then
      [malVersionEntry "pypi/pkg-guard-fixture-py" "MAL-2099-9002" "1.0.0"]
    else []
  (Shim.decision (some look) reqs).isBlock

private def malAuditCrateFires : Bool :=
  let p : Pinned := { eco := .cratesIo, name := "pkg-guard-fixture-crate", version := "0.1.0" }
  let place : Audit.Place := { project := "fixture", lockfile := "Cargo.lock" }
  let mal := [malAllEntry "crates.io/pkg-guard-fixture-crate" "MAL-2099-9003"]
  match Audit.derive p place mal [] (fun _ => false) "2099-01-01T00:00:00Z" with
  | some f => f.severity == .high && f.rule.1 == Audit.ruleMalicious
  | none => false

private def malNegativeClean : Bool :=
  let (_, reqs) := Shim.parse "npm" ["install", "pkg-guard-fixture-clean@1.0.0"]
  let look (r : Request) : List Entry :=
    if r.eco == "npm" && r.name == "pkg-guard-fixture-mal" then
      [malAllEntry "npm/pkg-guard-fixture-mal" "MAL-2099-9001"]
    else []
  !(Shim.decision (some look) reqs).isBlock

def malFixtures : List Bool :=
  [malShimNpmFires, malShimPypiFires, malAuditCrateFires]

/-! ## `pkg.vulnerable_package` synthetic fixtures -/

private def vulnKevHighFires : Bool :=
  let p : Pinned := { eco := .npm, name := "pkg-guard-fixture-kev", version := "1.0.0" }
  let place : Audit.Place := { project := "fixture", lockfile := "package-lock.json" }
  let adv := [advRangeEntry "npm/pkg-guard-fixture-kev" "GHSA-2099-9001" "medium" ["CVE-2099-9001"] "2.0.0"]
  match Audit.derive p place [] adv (· == "CVE-2099-9001") "2099-01-01T00:00:00Z" with
  | some f => f.severity == .high && f.rule.1 == Audit.ruleVulnerable
  | none => false

private def vulnAdvMediumFires : Bool :=
  let p : Pinned := { eco := .pypi, name := "pkg-guard-fixture-vuln", version := "2.0.0" }
  let place : Audit.Place := { project := "fixture", lockfile := "uv.lock" }
  let adv := [advRangeEntry "pypi/pkg-guard-fixture-vuln" "PYSEC-2099-9001" "high" [] "3.0.0"]
  match Audit.derive p place [] adv (fun _ => false) "2099-01-01T00:00:00Z" with
  | some f => f.severity == .medium && f.rule.1 == Audit.ruleVulnerable
  | none => false

private def vulnUbuntuFires : Bool :=
  let p : Pinned := { eco := .ubuntu, name := "pkg-guard-fixture-deb", version := "1.0-1" }
  let place : Audit.Place := { project := "host", lockfile := "dpkg", host := true }
  let adv := [advRangeEntry "ubuntu/pkg-guard-fixture-deb" "USN-2099-1" "low" [] "1.0-2"]
  match Audit.derive p place [] adv (fun _ => false) "2099-01-01T00:00:00Z" with
  | some f => f.severity == .low && f.rule.1 == Audit.ruleVulnerable
  | none => false

private def vulnNegativeClean : Bool :=
  let p : Pinned := { eco := .pypi, name := "pkg-guard-fixture-vuln", version := "3.0.0" }
  let place : Audit.Place := { project := "fixture", lockfile := "uv.lock" }
  let adv := [advRangeEntry "pypi/pkg-guard-fixture-vuln" "PYSEC-2099-9001" "high" [] "3.0.0"]
  (Audit.derive p place [] adv (fun _ => false) "2099-01-01T00:00:00Z").isNone

def vulnFixtures : List Bool :=
  [vulnKevHighFires, vulnAdvMediumFires, vulnUbuntuFires]

/-! ## `pkg.installed` synthetic fixtures -/

private def installedOsvHighFires : Bool :=
  let req : Request := { eco := "npm", name := "pkg-guard-fixture-mal", version := "1.0.0", exact := true }
  let mal := [malAllEntry "npm/pkg-guard-fixture-mal" "MAL-2099-9001"]
  match Observe.decide (hit req mal) .program with
  | .raise .high .all ["MAL-2099-9001"] => true
  | _ => false

private def installedAgentMediumFires : Bool :=
  match Observe.decide none .agent with
  | .raise .medium .miss [] => true
  | _ => false

private def installedNegativeClean : Bool :=
  Observe.decide none .human == .ignore && Observe.decide none .program == .ignore

def installedFixtures : List Bool :=
  [installedOsvHighFires, installedAgentMediumFires]

/-! ## Recall summary & theorems -/

/-- Computes the contract `fixture_recall` rows stamped with `checked_at = now` (UTC). -/
def fixtureRecall (now : Time) : Array FixtureRecall :=
  let checkedAt := some ({ now with offset := 0 } : Time).format
  #[ { rule := Audit.ruleMalicious, fired := countTrue malFixtures,
       fixtures := malFixtures.length, checkedAt },
     { rule := Audit.ruleVulnerable, fired := countTrue vulnFixtures,
       fixtures := vulnFixtures.length, checkedAt },
     { rule := Observe.ruleInstalled, fired := countTrue installedFixtures,
       fixtures := installedFixtures.length, checkedAt } ]

/-- Kernel-verified recall for pure `Observe.decide` synthetic fixtures and negative controls. -/
theorem installed_fixtures_pass :
    installedOsvHighFires = true ∧
    installedAgentMediumFires = true ∧
    installedNegativeClean = true := by
  decide

-- Compile-time checks for the pure (non-FFI) shim and observe fixtures.
#guard malShimNpmFires && malShimPypiFires && malNegativeClean &&
  installedOsvHighFires && installedAgentMediumFires && installedNegativeClean

/-- The emitted `fixture_recall` array always satisfies the core contract (`unique rule`,
`fixtures >= 1`, `fired <= fixtures`). -/
theorem fixtureRecall_valid (now : Time) :
    fixtureRecallProblem (fixtureRecall now) = none := by
  have hm : countTrue malFixtures ≤ 3 := countTrue_le_length malFixtures
  have hv : countTrue vulnFixtures ≤ 3 := countTrue_le_length vulnFixtures
  have hi : countTrue installedFixtures ≤ 2 := countTrue_le_length installedFixtures
  have hdup : Safehouse.Status.hasDupRecallRule (fixtureRecall now) = false := by
    unfold Safehouse.Status.hasDupRecallRule fixtureRecall
    simp [Audit.ruleMalicious, Audit.ruleVulnerable, Observe.ruleInstalled]
  unfold fixtureRecallProblem
  rw [hdup]
  simp only [Bool.false_eq_true, ↓reduceIte, fixtureRecall, List.any_cons, List.any_nil,
    Bool.or_false, malFixtures, vulnFixtures, installedFixtures, List.length_cons, List.length_nil]
  have h1 : ¬ (countTrue [malShimNpmFires, malShimPypiFires, malAuditCrateFires] > 3) :=
    Nat.not_lt.mpr hm
  have h2 : ¬ (countTrue [vulnKevHighFires, vulnAdvMediumFires, vulnUbuntuFires] > 3) :=
    Nat.not_lt.mpr hv
  have h3 : ¬ (countTrue [installedOsvHighFires, installedAgentMediumFires] > 2) :=
    Nat.not_lt.mpr hi
  simp [h1, h2, h3]

end PkgGuard.Recall
