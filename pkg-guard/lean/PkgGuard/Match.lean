import PkgGuard.Version
import PkgGuard.Range

/-!
# Matching a request against an index spec

What the Go code's `match.Check` decides for one install request and one index line's
spec: every version, a listed version, a version in an OSV range, or not pinned.
`SEMVER` ranges use the semver order whatever the ecosystem, `ECOSYSTEM` ranges the
ecosystem's own, and any other range type (`GIT`) names commits and is skipped.
-/

namespace PkgGuard

inductive RangeType where
  | semver
  | ecosystem
  /-- `GIT`, or any type the Go code does not compare. -/
  | other
  deriving DecidableEq, Repr

def RangeType.ofString : String → RangeType
  | "SEMVER" => .semver
  | "ECOSYSTEM" => .ecosystem
  | _ => .other

/-- An OSV range as the index keeps it: its type and its events as `(kind, version)`
text, in the order they were written. -/
structure Range where
  type : RangeType
  events : List (String × String)
  deriving DecidableEq, Repr

structure Advisory where
  aliases : List String
  severity : String
  deriving DecidableEq, Repr

/-- An index line's spec. `ranges = none` is a `ranges` value that does not decode as a
list of ranges: the Go code cannot tell, so a pinned request counts as not pinned. -/
structure Spec where
  all : Bool := false
  versions : List String := []
  ranges : Option (List Range) := some []
  advisory : Option Advisory := none
  deriving DecidableEq, Repr

inductive MatchKind where
  | miss
  | all
  | version
  | unpinned
  deriving DecidableEq, Repr

structure Request where
  eco : String
  name : String
  /-- The version text as given, `""` when none. -/
  version : String
  /-- The version names one release. -/
  exact : Bool
  deriving DecidableEq, Repr

/-- An event of a range; `introduced: "0"` is below every version, `limit: "*"` is unbounded above. -/
def toEvent {α : Type} (parse : String → α) : String × String → Event α
  | ("introduced", "0") => ⟨.introduced, none⟩
  | ("limit", "*") => ⟨.other, none⟩
  | (k, s) => ⟨EventKind.ofString k, some (parse s)⟩

def Scheme.inRange : Scheme → String → List (String × String) → Bool
  | .semver, v, evs => affected (SemVer.parse v) [evs.map (toEvent SemVer.parse)]
  | .pep440, v, evs => affected (Pep440.parse v) [evs.map (toEvent Pep440.parse)]
  | .dpkg, v, evs => affected (Dpkg.parse v) [evs.map (toEvent Dpkg.parse)]

def Spec.affects (s : Scheme) (v : String) (spec : Spec) : Option Bool :=
  if spec.versions.any (fun l => s.compare v l == .eq) then some true
  else spec.ranges.map fun rs => rs.any fun r =>
    match r.type with
    | .semver => Scheme.semver.inRange v r.events
    | .ecosystem => s.inRange v r.events
    | .other => false

/-- How a request relates to one index line's spec, as the Go code's `match.Check`. -/
def check (r : Request) (spec : Spec) : MatchKind :=
  if spec.all then .all
  else if !r.exact then .unpinned
  else match Ecosystem.ofKey? r.eco with
    | none => .unpinned
    | some e =>
      match spec.affects e.scheme r.version with
      | none => .unpinned
      | some true => .version
      | some false => .miss

end PkgGuard
