import PkgGuard.Version.SemVer
import PkgGuard.Version.Pep440
import PkgGuard.Version.Dpkg

namespace PkgGuard

inductive Scheme where
  | semver
  | pep440
  | dpkg
  deriving DecidableEq, Repr

/-- Compares two version texts in a scheme, as the Go code's `semantic` versions do. -/
def Scheme.compare : Scheme → String → String → Ordering
  | .semver, a, b => Ord.compare (SemVer.parse a) (SemVer.parse b)
  | .pep440, a, b => Ord.compare (Pep440.parse a) (Pep440.parse b)
  | .dpkg, a, b => Ord.compare (Dpkg.parse a) (Dpkg.parse b)

/-- The single ecosystem list: every function below matches each constructor, so a new
ecosystem does not build until it has them all. No `_` arm anywhere. -/
inductive Ecosystem where
  | npm
  | pypi
  | cratesIo
  | go
  | ubuntu
  deriving DecidableEq, Repr

namespace Ecosystem

/-- In the order the update fetches them; Ubuntu, by far the largest, last. -/
def all : List Ecosystem := [.npm, .pypi, .cratesIo, .go, .ubuntu]

theorem mem_all (e : Ecosystem) : e ∈ all := by cases e <;> decide

/-- The directory of the OSV exports. -/
def bucket : Ecosystem → String
  | .npm => "npm"
  | .pypi => "PyPI"
  | .cratesIo => "crates.io"
  | .go => "Go"
  | .ubuntu => "Ubuntu"

/-- What an index line's key starts with, before the `/`. -/
def keyPrefix : Ecosystem → String
  | .npm => "npm"
  | .pypi => "pypi"
  | .cratesIo => "crates.io"
  | .go => "go"
  | .ubuntu => "ubuntu"

def scheme : Ecosystem → Scheme
  | .npm => .semver
  | .pypi => .pep440
  | .cratesIo => .semver
  | .go => .semver
  | .ubuntu => .dpkg

def lower (cs : List Char) : List Char := cs.map Char.toLower

/-- PEP 503: each run of `-`, `_` and `.` is one `-`. -/
def pep503 (cs : List Char) : List Char :=
  let sep (c : Char) : Bool := c == '-' || c == '_' || c == '.'
  let step (c : Char) (acc : List Char × Bool) : List Char × Bool :=
    if sep c then (if acc.2 then acc else ('-' :: acc.1, true)) else (c :: acc.1, false)
  (cs.foldr step ([], false)).1

/-- The name as the key holds it, normalized the same at build and at lookup. -/
def normalize : Ecosystem → String → String
  | .npm, s => String.ofList (lower s.toList)
  | .pypi, s => String.ofList (pep503 (lower s.toList))
  | .cratesIo, s => String.ofList ((lower s.toList).map fun c => if c = '_' then '-' else c)
  | .go, s => String.ofList (lower s.toList)
  | .ubuntu, s => String.ofList (lower s.toList)

def key (e : Ecosystem) (name : String) : String := e.keyPrefix ++ "/" ++ e.normalize name

def ofKey? (s : String) : Option Ecosystem := all.find? (·.keyPrefix = s)

def ofBucket? (s : String) : Option Ecosystem := all.find? (·.bucket = s)

theorem ofKey_keyPrefix : ∀ e ∈ all, ofKey? e.keyPrefix = some e := by decide

theorem ofBucket_bucket : ∀ e ∈ all, ofBucket? e.bucket = some e := by decide

end Ecosystem

end PkgGuard

namespace PkgGuard

/-! ## Text a name or a version may hold

A package name or version comes from a cloned repository, the host or an OSV record, and ends
up in an index line, a finding and terminal output. One with a control character (a tab
or a newline splits a line) or a bidirectional formatting character (which reorders displayed
text) is refused where it is read. -/

/-- C0 and C1 controls, DEL, and the bidirectional marks, embeddings, overrides and isolates. -/
def hostileChar (c : Char) : Bool :=
  let v := c.val
  v < 0x20 || (0x7f ≤ v && v < 0xa0) || v == 0x061c || v == 0x200e || v == 0x200f ||
    (0x202a ≤ v && v ≤ 0x202e) || (0x2066 ≤ v && v ≤ 0x2069)

def cleanText (s : String) : Bool := !s.any hostileChar

/-- The longest version text read: the longest real one is far below it, and a longer one is a
file written to hurt the reader. -/
def maxVersionLength : Nat := 256

/-- A package name and version the readers keep. -/
def wellFormed (name version : String) : Bool :=
  cleanText name && cleanText version && version.length ≤ maxVersionLength

#guard wellFormed "left-pad" (String.ofList (List.replicate maxVersionLength '1')) &&
  !wellFormed "left-pad" (String.ofList (List.replicate (maxVersionLength + 1) '1')) &&
  !wellFormed "left\tpad" "1.3.0" && !wellFormed "x" "1.0\u202e"

end PkgGuard
