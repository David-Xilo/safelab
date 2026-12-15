import Lake
open Lake DSL System

package «safehouse-hub» where
  srcDir := "hub"

require hublink from "link"
require «push-policy» from "formal"
require «safehouse-core» from "../core/lean"

input_file openapi where
  path := "docs/openapi.json"
  text := true

input_file sqliteShim where
  path := "c/sqlite.c"
  text := true

input_file notifyShim where
  path := "c/notify.c"
  text := true

input_file unixShim where
  path := "c/unix.c"
  text := true

input_file buildShim where
  path := "c/build.c"
  text := true

def sqliteHeader : FilePath := "/usr/include/sqlite3.h"
def sqliteLib : FilePath := "/usr/lib/x86_64-linux-gnu/libsqlite3.a"
def sqliteTested := "3.46.1"
def sqliteFloor : Nat := 3046000

def checkSqlite : LogIO Unit := do
  let install := s!"install libsqlite3-dev (safehouse-hub is tested with SQLite {sqliteTested})"
  unless ← sqliteLib.pathExists do error s!"{sqliteLib} is missing: {install}"
  unless ← sqliteHeader.pathExists do error s!"{sqliteHeader} is missing: {install}"
  let header ← IO.FS.readFile sqliteHeader
  let line := (header.splitOn "\n").find? (·.startsWith "#define SQLITE_VERSION_NUMBER ")
  let found := line.bind fun l => ((l.splitOn " ").filter (· ≠ "")).getLast?.bind String.toNat?
  match found with
  | some n =>
    unless sqliteFloor ≤ n && n < 4000000 do
      error s!"{sqliteHeader} is SQLite version number {n}, outside 3.46 to 3.x: {install}"
  | none => error s!"{sqliteHeader} names no SQLITE_VERSION_NUMBER: {install}"

/-- The SQLite shim, compiled with the toolchain's compiler against the system's `sqlite3.h`. -/
target sqliteShimO (pkg : NPackage __name__) : FilePath := do
  checkSqlite
  let src ← sqliteShim.fetch
  buildLeanO (pkg.buildDir / "c" / "sqlite.o") src #["-isystem", "/usr/include", "-isystem", "/usr/include/x86_64-linux-gnu"] #["-O2", "-Wall", "-Wextra", "-Werror"]

/-- The watchdog's notify and process-group kill, against the system's headers (plan D40). -/
target notifyShimO (pkg : NPackage __name__) : FilePath := do
  let src ← notifyShim.fetch
  buildLeanO (pkg.buildDir / "c" / "notify.o") src #["-isystem", "/usr/include", "-isystem", "/usr/include/x86_64-linux-gnu"] #["-O2", "-Wall", "-Wextra", "-Werror"]

/-- AF_UNIX server listen/accept, deadline-bounded stream I/O and user/group lookup (plan D47). -/
target unixShimO (pkg : NPackage __name__) : FilePath := do
  let src ← unixShim.fetch
  buildLeanO (pkg.buildDir / "c" / "unix.o") src #["-isystem", "/usr/include", "-isystem", "/usr/include/x86_64-linux-gnu"] #["-O2", "-Wall", "-Wextra", "-Werror"]

def manifestVersion (dir : FilePath) : IO String := do
  let lines := (← IO.FS.readFile (dir / "safehouse.module.toml")).splitOn "\n"
  match (lines.find? (·.startsWith "version = \"")).map (·.splitOn "\"") with
  | some [_, v, ""] =>
    if !v.isEmpty && v.all (fun c => c.isAlphanum || c == '.' || c == '-') then return v
    throw <| IO.userError s!"safehouse.module.toml's version {v} is not a semver"
  | _ => throw <| IO.userError "safehouse.module.toml names no version"

def buildCommit (dir : FilePath) : IO String := do
  let git (args : Array String) := IO.Process.output { cmd := "git", args, cwd := dir }
  let head ← git #["rev-parse", "--short", "HEAD"]
  let short := head.stdout.trimAscii.toString
  if head.exitCode != 0 || short.isEmpty || !short.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then
    return "unknown"
  let changes ← git #["--no-optional-locks", "status", "--porcelain", "--untracked-files=no"]
  let dirty := changes.exitCode != 0 || !changes.stdout.trimAscii.isEmpty
  return short ++ (if dirty then "-dirty" else "")

/-- `/status`'s version, the manifest's and the commit: a trace argument, so a new one rebuilds this
object alone. -/
target buildShimO (pkg : NPackage __name__) : FilePath := do
  let version := s!"{← manifestVersion pkg.dir}+{← buildCommit pkg.dir}"
  let src ← buildShim.fetch
  buildLeanO (pkg.buildDir / "c" / "build.o") src #[] #["-O2", "-Wall", "-Wextra", "-Werror", s!"-DHUB_VERSION=\"{version}\""]

/-- One `lake build` checks both proofs (`Link`, `PushPolicy`) with the daemon. -/
@[default_target]
lean_lib Proofs where
  roots := #[`Proofs]

lean_lib Hub where
  roots := #[`Hub]
  needs := #[openapi]

@[default_target]
lean_exe «safehouse-hub-lean» where
  root := `Main
  moreLinkObjs := #[sqliteShimO, notifyShimO, unixShimO, buildShimO]
  moreLinkArgs := #[sqliteLib.toString]
