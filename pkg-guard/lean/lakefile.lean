import Lake
open Lake DSL System

package «pkg-guard» where
  version := v!"0.4.0"
  -- libcurl and libzip are the system's shared libraries (`libcurl4-openssl-dev`,
  -- `libzip-dev`). The toolchain links against its own older glibc, which those libraries'
  -- symbol versions go beyond; the loader resolves them against the system's at run time.
  moreLinkArgs := #["/usr/lib/x86_64-linux-gnu/libcurl.so", "/usr/lib/x86_64-linux-gnu/libzip.so",
    "-Wl,--allow-shlib-undefined", "-s"]

require «safehouse-core» from "../../core/lean"

def systemIncludeDirs : Array FilePath := #["/usr/include/x86_64-linux-gnu", "/usr/include"]
def leanVersion := "4.35.0"
def curlTested := "8.18.0"
def zipTested := "1.11.4"
def curlLib : FilePath := "/usr/lib/x86_64-linux-gnu/libcurl.so"
def zipLib : FilePath := "/usr/lib/x86_64-linux-gnu/libzip.so"

def headerVersion (define text : String) : Option String :=
  text.splitOn "\n" |>.findSome? fun line =>
    match line.splitOn "\"" with
    | [head, v, _] => if (head.splitOn " ").filter (· ≠ "") == ["#define", define] then some v else none
    | _ => none

def parseTriple (v : String) : Option (Nat × Nat × Nat) :=
  match v.splitOn "-" with
  | core :: _ =>
    match core.splitOn "." with
    | [a, b, c] => do return (← a.toNat?, ← b.toNat?, ← c.toNat?)
    | _ => none
  | [] => none

def verLt (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

def verInRange (v lo hi : Nat × Nat × Nat) : Bool :=
  !verLt v lo && verLt v hi

def checkInputs : FetchM Unit := do
  unless Lean.versionString == leanVersion do
    error s!"pkg-guard builds with Lean {leanVersion} (lean-toolchain), not \
      {Lean.versionString}: run lake through elan"
  let mut foundCurl := ""
  let mut foundZip := ""
  for (name, pkg, define, tested, relHeader, lib, lo, hi, rangeLabel) in
      [("libcurl", "libcurl4-openssl-dev", "LIBCURL_VERSION", curlTested, "curl/curlver.h",
        curlLib, (7, 85, 0), (9, 0, 0), "7.85.0 to 8.x"),
       ("libzip", "libzip-dev", "LIBZIP_VERSION", zipTested, "zipconf.h",
        zipLib, (1, 7, 0), (2, 0, 0), "1.7.0 to 1.x")] do
    let install := s!"install {pkg} ({rangeLabel}; tested with {tested})"
    let headers ← systemIncludeDirs.filterM fun dir => (dir / relHeader).pathExists
    let some headerDir := headers[0]?
      | error s!"{relHeader} is missing from /usr/include/x86_64-linux-gnu and /usr/include: {install}"
    let header := headerDir / relHeader
    unless ← lib.pathExists do error s!"{lib} is missing: {install}"
    match headerVersion define (← IO.FS.readFile header) with
    | some v =>
      match parseTriple v with
      | some triple =>
        unless verInRange triple lo hi do
          error s!"{header} is {name} {v}, outside {rangeLabel}: {install}"
        if name == "libcurl" then foundCurl := v else foundZip := v
      | none => error s!"{header} has unparseable {define} {v}: {install}"
    | none => error s!"{header} names no {define}: {install}"
  logInfo s!"Lean {leanVersion}, libcurl {foundCurl}, libzip {foundZip}"

def buildCommit (dir : FilePath) : IO String := do
  let git (args : Array String) : IO (Option String) := do
    let out ← IO.Process.output
      { cmd := "git", args := #["-C", dir.toString, "--no-optional-locks"] ++ args }
    return if out.exitCode == 0 then some out.stdout.trimAscii.toString else none
  try
    let some head ← git #["rev-parse", "--short", "HEAD"] | return "unknown"
    let clean := (← git #["status", "--porcelain", "--untracked-files=no"]) == some ""
    return if clean then head else s!"{head}-dirty"
  catch _ => return "unknown"

def cStringSafe (s : String) : Bool := !s.isEmpty && s.all fun c => c.isAlphanum || c == '-'

/-- One C shim, built by the toolchain's compiler; `lean.h` comes from the toolchain, libc's,
`curl.h` and `zip.h` from the system. The commit is a traced argument, so a new one rebuilds the
shims. -/
def shimObject (pkg : Package) (name : String) : FetchM (Job FilePath) := do
  checkInputs
  let src ← inputTextFile (pkg.dir / "c" / s!"{name}.c")
  let hdr ← inputTextFile (pkg.dir / "c" / "common.h")
  let src := src.zipWith (fun s _ => s) hdr
  let commit ← buildCommit pkg.dir
  let commit := if cStringSafe commit then commit else "unknown"
  buildO (pkg.buildDir / "c" / s!"{name}.o") src
    #["-I", (← getLeanIncludeDir).toString, "-idirafter", "/usr/include/x86_64-linux-gnu",
      "-idirafter", "/usr/include"]
    #["-O2", "-fPIC", "-Wall", "-Wextra", "-Werror", s!"-DPKG_GUARD_BUILD_COMMIT=\"{commit}\""]
    (← getLeanc)

target curlShim pkg : FilePath := shimObject pkg "curl"
target zipShim pkg : FilePath := shimObject pkg "zip"
target fileShim pkg : FilePath := shimObject pkg "file"
target execShim pkg : FilePath := shimObject pkg "exec"
target unixShim pkg : FilePath := shimObject pkg "unix"

extern_lib pkgguardshim pkg := do
  let objects := #[← curlShim.fetch, ← zipShim.fetch, ← fileShim.fetch, ← execShim.fetch,
    ← unixShim.fetch]
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "pkgguardshim") objects

@[default_target]
lean_lib PkgGuard

@[default_target]
lean_exe «pkg-guard» where
  root := `Main

/-- Helper listing findings whose severity changes under the definite-hit rule, apart from the installed binary. -/
lean_exe riders where
  root := `Riders

/-- `lake test`: integration tests against a local fake server, audit, shims, reads and units. -/
@[test_driver]
lean_exe pkgGuardTest where
  root := `PkgGuardTest
