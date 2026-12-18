import Lake
open Lake DSL System

package «safehouse-core» where
  version := v!"0.25.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- The contract files the library reads at compile time: a change to one rebuilds it. -/
input_dir contractFiles where
  path := "../contract"
  filter := .extension <| .mem #["toml", "json"]

/-- libc's headers and `pcre2.h` come from the system, as the toolchain ships none of its own. -/
def systemIncludeDirs : Array FilePath := #["/usr/include/x86_64-linux-gnu", "/usr/include"]

/-- PCRE2's static archive from the system: no loader dependency, and a consumer links it
through this package without any argument of its own. -/
def pcre2Archive : FilePath := "/usr/lib/x86_64-linux-gnu/libpcre2-8.a"

def requirePcre2 : FetchM Unit := do
  let install := "install the PCRE2 development package (libpcre2-dev on Debian and Ubuntu)"
  let headers ← systemIncludeDirs.filterM fun dir => (dir / "pcre2.h").pathExists
  if headers.isEmpty then
    let dirs := " or ".intercalate (systemIncludeDirs.map (·.toString)).toList
    error s!"libpcre2: pcre2.h is not in {dirs}: {install}"
  unless ← pcre2Archive.pathExists do
    error s!"libpcre2: {pcre2Archive} is missing: {install}"

/-- One C shim, built by the toolchain's compiler, which links against the toolchain's sysroot;
`lean.h` comes from the toolchain. -/
def shimObject (pkg : Package) (name : String) : FetchM (Job FilePath) := do
  let src ← inputTextFile (pkg.dir / "c" / s!"{name}.c")
  let systemDirs := systemIncludeDirs.flatMap fun dir => #["-idirafter", dir.toString]
  buildO (pkg.buildDir / "c" / s!"{name}.o") src
    (#["-I", (← getLeanIncludeDir).toString] ++ systemDirs)
    #["-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"] (← getLeanc)

target hashShim pkg : FilePath := shimObject pkg "hash"
target regexShim pkg : FilePath := do
  requirePcre2
  shimObject pkg "regex"
target fileShim pkg : FilePath := shimObject pkg "file"
target unixPeerShim pkg : FilePath := shimObject pkg "unix_peer"
target unixPathShim pkg : FilePath := shimObject pkg "unix_path"

extern_lib safehouseshim pkg := do
  let objects := #[← hashShim.fetch, ← regexShim.fetch, ← fileShim.fetch,
    ← unixPeerShim.fetch, ← unixPathShim.fetch]
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "safehouseshim") objects

extern_lib pcre2 := do
  requirePcre2
  inputBinFile pcre2Archive

@[default_target]
lean_lib Safehouse where
  needs := #[`@/contractFiles]

@[test_driver]
lean_exe safehouseTest where
  root := `SafehouseTest

lean_exe safehouseSchema where
  root := `SafehouseSchema
