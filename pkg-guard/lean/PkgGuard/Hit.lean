import Safehouse.Hash
import Safehouse.Id
import Safehouse.Ocsf
import PkgGuard.Line

/-!
# What a hit carries, and the finding it makes

`hit` is one rule for the entries of a request's hit. A definite hit (All or
Version) keeps only its All and Version entries; an incomparable rider lends it no ID, CVE, KEV
flag or severity. The rule only drops entries, so no finding rises.

`findingSeverity` and `findingUid` compute audit severity and finding UIDs over that rule.
-/

namespace PkgGuard

open Safehouse.Ocsf (Severity)

/-- The version is covered: every version, or this one. -/
def MatchKind.definite : MatchKind → Bool
  | .all | .version => true
  | .miss | .unpinned => false

structure Hit where
  /-- All or Version, the first in index order, else Unpinned. -/
  kind : MatchKind
  entries : List Entry
  deriving DecidableEq, Repr

/-- A request's hit among the entries of its key, in index order; `none` when all miss. -/
def hit (r : Request) (entries : List Entry) : Option Hit :=
  match entries.filter fun e => (check r e.spec).definite with
  | first :: rest => some { kind := check r first.spec, entries := first :: rest }
  | [] =>
    match entries.filter fun e => check r e.spec != .miss with
    | [] => none
    | unpinned => some { kind := .unpinned, entries := unpinned }

theorem hit_definite_only {r : Request} {entries : List Entry} {h : Hit}
    (found : hit r entries = some h) (definite : h.kind.definite = true) :
    ∀ e ∈ h.entries, (check r e.spec).definite = true := by
  unfold hit at found
  split at found
  · next first rest filtered =>
    cases found
    intro e he
    rw [← filtered] at he
    exact (List.mem_filter.1 he).2
  · split at found
    · cases found
    · cases found
      simp [MatchKind.definite] at definite

/-- The hit when it covers the version; an Unpinned hit makes no finding. -/
def definiteHit (r : Request) (entries : List Entry) : Option Hit :=
  (hit r entries).filter (·.kind.definite)

/-- The Go audit's rank of a GitHub severity, `0` for any other text. -/
def severityRank : String → Nat
  | "low" => 1
  | "moderate" | "medium" => 2
  | "high" => 3
  | "critical" => 4
  | _ => 0

/-- The CVEs of an advisory entry: its ID and its aliases. -/
def Entry.cves (e : Entry) : List String :=
  match e.spec.advisory with
  | none => []
  | some a => (e.id :: a.aliases).filter (·.startsWith "CVE-")

def Entry.rank (e : Entry) : Nat :=
  match e.spec.advisory with
  | none => 0
  | some a => severityRank a.severity

/-- The severity of a pinned version's finding, `none` when it makes no finding: High for
a MAL record or a CVE on the KEV list, Medium for a high or critical advisory, else Low. `mal`
and `advisories` are the entries of its key in each index. -/
def findingSeverity (r : Request) (mal advisories : List Entry) (kev : String → Bool) :
    Option Severity :=
  match definiteHit r mal, definiteHit r advisories with
  | none, none => none
  | some _, _ => some .high
  | none, some h =>
    if h.entries.any fun e => e.cves.any kev then some .high
    else if h.entries.any fun e => severityRank "high" ≤ e.rank then some .medium
    else some .low

/-- `pkg-` and 32 hex digits of SHA-256 over the parts joined by NUL: every finding uid. -/
def uidOf (parts : List String) : String :=
  let digest := Safehouse.Hash.sha256 ("\x00".intercalate parts).toUTF8
  let hex (b : UInt8) : List Char :=
    [Safehouse.Id.hexDigit (b.toNat / 16), Safehouse.Id.hexDigit (b.toNat % 16)]
  "pkg-" ++ String.ofList ((digest.toList.take 16).flatMap hex)

/-- An audit finding's uid: over project, package and severity. -/
def findingUid (project : String) (e : Ecosystem) (name version : String) (s : Severity) : String :=
  uidOf [project, e.key name ++ "@" ++ version, toString s.id]

end PkgGuard
