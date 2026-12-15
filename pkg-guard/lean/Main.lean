import PkgGuard.Cli

/-! `pkg-guard`: the commands, and the shims when it runs as `npm`, `pip`, `pip3`, `uv` or `cargo`
through a symlink. -/

/-- The name it was run by: `argv[0]` from `/proc/self/cmdline`, as a Lean `main` gets no
`argv[0]`. -/
def argv0 : IO String := do
  try
    let raw ← IO.FS.readBinFile "/proc/self/cmdline"
    let mut n := 0
    while n < raw.size && raw[n]! != 0 do
      n := n + 1
    return (String.fromUTF8? (raw.extract 0 n)).getD ""
  catch _ => return ""

def main (args : List String) : IO UInt32 := do
  let a0 ← argv0
  let tool := (System.FilePath.mk a0).fileName.getD ""
  if PkgGuard.Shim.tools.contains tool then PkgGuard.Shim.main a0 tool args
  else PkgGuard.Cli.main args PkgGuard.Update.Settings.ofEnv PkgGuard.Host.Settings.ofEnv
