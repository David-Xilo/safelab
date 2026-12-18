module

/-!
Canonical contract constants owned by the Lean types. `Safehouse.Schema` derives the JSON
Schemas from these definitions and verifies the committed files under `contract/schemas/`
against them so one source releases every part.
-/

@[expose] public section

namespace Safehouse

/-- The contract version every status, batch status and manifest carries. -/
def contractVersion : String := "0.1"

/-- The UUIDv5 namespace of `process_uid`. -/
def processUidNamespace : String := "85b56229-910c-4309-8415-ad67a9107337"

/-- The most bytes one encoded attention page may hold (1 MiB). -/
def pageMaxBytes : Nat := 1048576

/-- The most items an attention request may ask for in one page. -/
def attentionMaxLimit : Nat := 10000

/-- Days an item stays on the attention page once it reaches 3 Suppressed or 4 Resolved. -/
def closedItemDays : Nat := 30

/-- The most bytes the log file a module appends to may hold (64 MiB). -/
def logCapBytes : Nat := 67108864

/-- Rotated files kept beside a log. -/
def logKeepFiles : Nat := 4

/-- Maximum byte length of a Linux `AF_UNIX` `sockaddr_un.sun_path` (excluding NUL). -/
def unixSocketMaxBytes : Nat := 107

/-- Maximum allowed permission bits on an `AF_UNIX` socket directory (`rwxr-x---`). -/
def unixSocketDirMode : Nat := 0o750

/-- Maximum allowed permission bits on an `AF_UNIX` socket file (`rw-rw----`). -/
def unixSocketMode : Nat := 0o660

/-- Whether a fixture-recall row's counts satisfy the contract (`1 ≤ fixtures` and
`fired ≤ fixtures`). Compiler-free so daemons can validate counts without `Lean.*` imports. -/
def validFixtureRecallCounts (fired fixtures : Nat) : Bool :=
  decide (1 ≤ fixtures ∧ fired ≤ fixtures)

/-- Recall ratio `fired / fixtures` in `[0, 1]`, or `none` when counts violate the contract. -/
def fixtureRecallRatio? (fired fixtures : Nat) : Option Float :=
  if validFixtureRecallCounts fired fixtures then
    some (Float.ofNat fired / Float.ofNat fixtures)
  else
    none

theorem validFixtureRecallCounts_iff (fired fixtures : Nat) :
    validFixtureRecallCounts fired fixtures = true ↔ 1 ≤ fixtures ∧ fired ≤ fixtures := by
  simp [validFixtureRecallCounts]

theorem fixtureRecallRatio_isSome_iff (fired fixtures : Nat) :
    (fixtureRecallRatio? fired fixtures).isSome = true ↔ 1 ≤ fixtures ∧ fired ≤ fixtures := by
  unfold fixtureRecallRatio?
  by_cases h : validFixtureRecallCounts fired fixtures = true
  · simp [h, (validFixtureRecallCounts_iff fired fixtures).mp h]
  · have hf : validFixtureRecallCounts fired fixtures = false := by
      cases hv : validFixtureRecallCounts fired fixtures <;> simp_all
    have hnot : ¬ (1 ≤ fixtures ∧ fired ≤ fixtures) := by
      intro hok
      exact h ((validFixtureRecallCounts_iff fired fixtures).mpr hok)
    simp [hf, hnot]

end Safehouse
