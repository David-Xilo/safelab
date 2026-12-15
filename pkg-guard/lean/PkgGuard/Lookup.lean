import Std.Data.HashMap
import Std.Data.HashSet
import PkgGuard.Line
import PkgGuard.Net

/-!
# Reading the index files for some keys

All multi-key lookups run through `Net.tsvLookupMany` on a single open file descriptor: small
batches use monotone binary search with an in-C 4 KiB page cache, and large batches stream the file
in 256 KiB chunks in C using a hash table, decoding only the lines of requested keys in Lean.
-/

namespace PkgGuard.Lookup

open Std (HashMap HashSet)

/-- The lines of an index file for some keys, in file order; a line of one of them that does not
decode fails the read, as the Go `match.Hits` does. -/
def entriesFor (path : System.FilePath) (keys : HashSet String) :
    IO (HashMap String (List Entry)) := do
  if keys.isEmpty then return {}
  let lines ← Net.tsvLookupMany path.toString keys.toArray
  if lines.isEmpty then return {}
  let name := path.fileName.getD ""
  let mut out : HashMap String (Array Entry) := {}
  for line in lines do
    match Line.decode line with
    | .ok e => out := out.insert e.key ((out.getD e.key #[]).push e)
    | .error err => throw (IO.userError s!"{name}: {err}")
  return out.fold (fun m k v => m.insert k v.toList) {}

/-- The KEV list; none is an empty list, as for the Go audit. -/
def readKev (path : System.FilePath) : IO (HashSet String) := do
  unless ← path.pathExists do return {}
  let words := (← IO.FS.readFile path).split Char.isWhitespace
  return words.fold (fun s w => if w.isEmpty then s else s.insert w.toString) {}

end PkgGuard.Lookup
