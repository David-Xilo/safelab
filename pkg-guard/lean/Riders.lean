import PkgGuard.Riders

/-! `lake exe riders <copy>`: findings whose severity changes under the definite-hit rule, listed beside the copy. -/

def main (args : List String) : IO UInt32 :=
  PkgGuard.Riders.main args PkgGuard.Store.defaultDir
