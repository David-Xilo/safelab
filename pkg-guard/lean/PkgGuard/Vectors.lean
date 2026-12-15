import PkgGuard.Hit

namespace PkgGuard.Vectors

def oneRange (type : RangeType) (events : List (String × String)) : Spec :=
  { ranges := some [{ type, events }] }

def listed : Spec := { versions := ["1.2.3"] }
def semverRange : Spec := oneRange .semver [("introduced", "1.2.3"), ("fixed", "1.2.5")]
def lastAffected : Spec := oneRange .ecosystem [("introduced", "0"), ("last_affected", "2.0.0")]
def unordered : Spec := oneRange .ecosystem [("fixed", "3.1"), ("introduced", "3.0")]
def pypi : Spec := { versions := ["1.0"] }
def git : Spec := oneRange .other [("introduced", "abc123")]

def pinned (eco v : String) : Request := { eco, name := "x", version := v, exact := true }
def loose (eco v : String) : Request := { eco, name := "x", version := v, exact := false }

example : check (loose "npm" "") { all := true } = .all := by decide
example : check (pinned "npm" "9.9.9") { all := true } = .all := by decide
example : check (pinned "npm" "1.2.3") listed = .version := by decide
example : check (pinned "npm" "1.2.4") listed = .miss := by decide
example : check (loose "npm" "^1.2.0") listed = .unpinned := by decide
example : check (pinned "npm" "1.2.3") semverRange = .version := by decide
example : check (pinned "npm" "1.2.5") semverRange = .miss := by decide
example : check (pinned "npm" "1.2.3-rc.1") semverRange = .miss := by decide
example : check (pinned "crates.io" "2.0.0") lastAffected = .version := by decide
example : check (pinned "crates.io" "2.0.1") lastAffected = .miss := by decide
example : check (pinned "pypi" "3.0.5") unordered = .version := by decide
example : check (pinned "pypi" "3.1") unordered = .miss := by decide
example : check (pinned "pypi" "1.0.0") pypi = .version := by decide
example : check (pinned "pypi" "1.0.post1") pypi = .miss := by decide
example : check (pinned "npm" "1.0.0") git = .miss := by decide

def advisory (type : RangeType) (fixed : String) : Spec :=
  oneRange type [("introduced", "0"), ("fixed", fixed)]

example : check (pinned "npm" "1.1.0") (advisory .semver "1.2.0") = .version := by decide
example : check (pinned "npm" "1.2.0") (advisory .semver "1.2.0") = .miss := by decide
example : check (pinned "go" "v1.4.0") (advisory .semver "1.5.0") = .version := by decide

-- OSV {"limit": "*"} is unbounded above (SemVer and PEP 440).
example : check (pinned "npm" "1.2.3") (oneRange .semver [("introduced", "0"), ("limit", "*")]) = .version := by decide
example : check (pinned "npm" "1.2.3") (oneRange .semver [("introduced", "1.0.0"), ("limit", "*")]) = .version := by decide
example : check (pinned "npm" "0.9.9") (oneRange .semver [("introduced", "1.0.0"), ("limit", "*")]) = .miss := by decide
example : check (pinned "pypi" "2.0") (oneRange .ecosystem [("introduced", "1.0"), ("limit", "*")]) = .version := by decide
example : check (pinned "pypi" "0.5") (oneRange .ecosystem [("introduced", "1.0"), ("limit", "*")]) = .miss := by decide

def listsIt : Entry :=
  { key := "npm/x", id := "GHSA-2099-aaaa-aaaa", spec := { versions := ["1.2.3"] } }
def rider : Entry := { key := "npm/x", id := "GHSA-2099-bbbb-bbbb", spec := { ranges := none } }

example : hit (pinned "npm" "1.2.3") [rider, listsIt] =
    some { kind := .version, entries := [listsIt] } := by decide
example : hit (pinned "npm" "1.2.3") [rider] = some { kind := .unpinned, entries := [rider] } ∧
    findingSeverity (pinned "npm" "1.2.3") [] [rider] (fun _ => false) = none := by decide

def withAdvisory (e : Entry) (aliases : List String) (severity : String) : Entry :=
  { e with spec := { e.spec with advisory := some { aliases, severity } } }

def onKev (id : String) : Bool := id == "CVE-2099-0002"
def kevRider : Entry := withAdvisory rider ["CVE-2099-0002"] "critical"
def severityOf (mal advisories : List Entry) : Option Safehouse.Ocsf.Severity :=
  findingSeverity (pinned "npm" "1.2.3") mal advisories onKev

#guard severityOf [] [listsIt, kevRider] == some .low
#guard severityOf [] [withAdvisory listsIt ["CVE-2099-0002"] "low", kevRider] == some .high
#guard severityOf [] [withAdvisory listsIt [] "critical", kevRider] == some .medium
#guard severityOf [] [withAdvisory listsIt [] "moderate"] == some .low
#guard severityOf [rider] [listsIt] == some .low
#guard severityOf [rider] [] == none
#guard (hit (pinned "npm" "9.9.9") [listsIt]).isNone
#guard (hit (loose "npm" "") [listsIt, { rider with spec := { all := true } }]).map (·.kind) ==
  some .all

def dpkgCmp (a b : String) : Ordering := Scheme.dpkg.compare a b

example : dpkgCmp "1.0" "1.00" = .eq := by decide
example : dpkgCmp "1.0" "1.0-0" = .eq := by decide
example : dpkgCmp "1.0~rc1" "1.0" = .lt := by decide
example : dpkgCmp "1.0~~" "1.0~" = .lt := by decide
example : dpkgCmp "1.0" "1.0a" = .lt := by decide
example : dpkgCmp "1.0a" "1.0+b" = .lt := by decide
example : dpkgCmp "1.9" "1.10" = .lt := by decide
example : dpkgCmp "a1" "ab" = .lt := by decide
example : dpkgCmp "a~" "a1" = .lt := by decide
example : dpkgCmp "1:0.1" "2.0" = .gt := by decide
example : dpkgCmp "0:2.0" "2.0" = .eq := by decide
example : dpkgCmp "1.0-1" "1.0-1ubuntu1" = .lt := by decide
example : dpkgCmp "1.2-3-4" "1.2-3-5" = .lt := by decide

example : check (pinned "ubuntu" "1.0-1ubuntu1") (advisory .ecosystem "1.0-1ubuntu2") = .version := by
  decide
example : check (pinned "ubuntu" "1.0-1ubuntu2") (advisory .ecosystem "1.0-1ubuntu2") = .miss := by
  decide
example : check (pinned "ubuntu" "1.0-1ubuntu1~esm1") (advisory .ecosystem "1.0-1ubuntu1") = .version := by
  decide

open Ecosystem in
example : ofKey? "PyPI" = none ∧ ofBucket? "pypi" = none := by decide

#guard Ecosystem.key .npm "@Scope/Pkg_Guard.Test" == "npm/@scope/pkg_guard.test"
#guard Ecosystem.key .pypi "Pkg_Guard..-Test" == "pypi/pkg-guard-test"
#guard Ecosystem.key .cratesIo "pkg_guard_Test" == "crates.io/pkg-guard-test"
#guard Ecosystem.key .go "github.com/Pkg/Guard" == "go/github.com/pkg/guard"
#guard Ecosystem.key .ubuntu "Linux-AWS" == "ubuntu/linux-aws"

example : compare (SemVer.parse "v1.4.0") (SemVer.parse "1.4.0") = .eq := by decide
example : compare (SemVer.parse "1.0.0-a..b") (SemVer.parse "1.0.0-a.b") = .lt := by decide
example : compare (SemVer.parse "v0.0.0-20990101000000-abcdef123456")
    (SemVer.parse "v0.0.0-20990102000000-abcdef123456") = .lt := by decide
example : compare (SemVer.parse "v1.2.4-0.20990101000000-abcdef123456")
    (SemVer.parse "v1.2.4") = .lt := by decide
example : compare (Pep440.parse "1.0.dev1") (Pep440.parse "1.0a1") = .lt := by decide
example : compare (Pep440.parse "1!0.1") (Pep440.parse "2.0") = .gt := by decide
example : compare (Pep440.parse "1.0+local.1") (Pep440.parse "1.0") = .gt := by decide
example : compare (Pep440.parse "1.0a-b!2") (Pep440.parse "0.0") = .lt := by decide
example : compare (Pep440.parse "foo-1.0") (Pep440.parse "foo-2.0") = .lt := by decide

#guard (Line.decode "npm/evil\tMAL-2099-7\t{\"all\":true}").toOption ==
  some { key := "npm/evil", id := "MAL-2099-7", spec := { all := true } }

#guard (Line.decode ("npm/pkg-guard-test-vulnerable\tGHSA-2099-aaaa-bbbb\t" ++
    "{\"ranges\":[{\"type\":\"SEMVER\",\"events\":[{\"introduced\":\"0\"},{\"fixed\":\"2.0.0\"}]}]," ++
    "\"advisory\":{\"aliases\":[\"CVE-2099-0001\"],\"severity\":\"high\"}}")).toOption ==
  some { key := "npm/pkg-guard-test-vulnerable", id := "GHSA-2099-aaaa-bbbb",
         spec := { ranges := some [{ type := .semver,
                                     events := [("introduced", "0"), ("fixed", "2.0.0")] }],
                   advisory := some { aliases := ["CVE-2099-0001"], severity := "high" } } }

#guard ["npm/evil\tMAL-2099-7", "npm/evil\tMAL-2099-7\t{", "npm/evil\tMAL-2099-7\t{\"all\":\"yes\"}"].all
  fun l => (Line.decode l).toOption.isNone
#guard (Line.decode "npm/evil\tMAL-2099-7\t{\"all\":\ttrue,\"versions\":null}").toOption ==
  some { key := "npm/evil", id := "MAL-2099-7", spec := { all := true } }
#guard (Line.decode "npm/evil\tMAL-2099-7\t{\"ranges\":{}}").toOption.map (·.spec.ranges) ==
  some none
#guard (Line.decode ("npm/evil\tMAL-2099-7\t{\"ranges\":" ++
  String.ofList (List.replicate 65 '[') ++ String.ofList (List.replicate 65 ']') ++ "}")).isOk == false

end PkgGuard.Vectors
