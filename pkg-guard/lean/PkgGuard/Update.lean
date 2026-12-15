import Std.Data.HashSet
import PkgGuard.Lockfile
import PkgGuard.Osv
import PkgGuard.Store

/-!
# `update`

A full rebuild from each ecosystem's `all.zip` when there is no usable
index, a delta from `modified_id.csv` otherwise, then the KEV catalogue. A failure
keeps the old index: the files are written only after everything was read. Ubuntu is an
additional ecosystem with one extra rule: a change of the host's release rebuilds.

Two guards: the sources are `https`, or plain `http` on the loopback only, where
the tests' fake server listens; and a build that would lose more than a tenth of what the last
one held (an ecosystem's malicious-package records, the advisory lines, the KEV CVEs) is refused
and the old files are kept, unless `--accept-shrink` takes it.
-/

namespace PkgGuard.Update

open Osv Store
open System (FilePath)

def userAgent : String := "pkg-guard/" ++ Store.release
def maxDelta : Nat := 2000
/-- A member's bytes in memory; the largest in the exports is under 4 MiB. -/
def maxMember : USize := 256 * 1024 * 1024
/-- Caps for downloads, zip archives, and `readBinFileCapped` under the unit's 2 GiB memory limit. -/
def maxZipBytes : UInt64 := 2 * 1024 * 1024 * 1024
def maxZipEntries : UInt64 := 2000000
def maxZipTotalBytes : UInt64 := 32 * 1024 * 1024 * 1024
def maxIndexBytes : Nat := 256 * 1024 * 1024
def maxCsvBytes : Nat := 64 * 1024 * 1024
def maxRecordBytes : Nat := 32 * 1024 * 1024
def maxKevBytes : Nat := 32 * 1024 * 1024

def defaultOsv : String := "https://osv-vulnerabilities.storage.googleapis.com"
def defaultKev : String :=
  "https://www.cisa.gov/sites/default/files/feeds/known_exploited_vulnerabilities.json"

def licenceOf : Ecosystem → String
  | .npm | .pypi | .cratesIo | .go => "OSV MAL records from ossf/malicious-packages, Apache-2.0"
  | .ubuntu => "OSV records from canonical/ubuntu-security-notices"

/-- Where the update reads from: the environment's choice, or a test's. -/
structure Settings where
  base : String
  kevUrl : String
  /-- The host's Ubuntu release; empty on another system: no `ubuntu/` lines. -/
  release : String

structure Context where
  dir : FilePath
  tmp : FilePath
  base : String
  kevUrl : String
  /-- The host's Ubuntu release; empty on another system: no `ubuntu/` lines. -/
  release : String
  run : IO.Ref Run
  /-- The last build's meta, when it is this format and release: what the shrink guard compares. -/
  prev : Option Meta := none
  /-- The last KEV catalogue's record, whatever the release: the KEV list does not depend on it. -/
  prevKev : Option KevSource := none
  acceptShrink : Bool := false

def envOr (name def_ : String) : IO String := do
  match ← IO.getEnv name with
  | some v => return if v.isEmpty then def_ else v
  | none => return def_

def unquoted (s : String) : String :=
  let s := s.trimAscii.toString
  if s.length ≥ 2 && s.startsWith "\"" && s.endsWith "\"" then
    String.ofList (s.toList.drop 1 |>.dropLast)
  else s

/-- `VERSION_ID` of `/etc/os-release` when `ID` is `ubuntu`. `PKG_GUARD_UBUNTU_RELEASE`
overrides it for tests. -/
def hostRelease : IO String := do
  if let some r ← IO.getEnv "PKG_GUARD_UBUNTU_RELEASE" then return r
  let text ← try IO.FS.readFile "/etc/os-release" catch _ => return ""
  let value (k : String) : Option String :=
    (text.splitOn "\n").findSome? fun line =>
      if line.startsWith (k ++ "=") then some (unquoted (line.drop (k.length + 1)).toString)
      else none
  return if value "ID" == some "ubuntu" then (value "VERSION_ID").getD "" else ""

inductive Got where
  | ok (v : Validators)
  | notModified
  | notFound

def get (url : String) (v : Validators) (path : FilePath) (maxBytes : UInt64) : IO Got := do
  let r ← Net.httpGet url userAgent v.etag v.lastModified path.toString maxBytes
  match r.status with
  | 200 => return .ok { etag := r.etag, lastModified := r.lastModified }
  | 304 => return .notModified
  | 404 => return .notFound
  | s => throw (IO.userError s!"GET {url}: {s}")

def orThrow {α : Type} (prefix_ : String) : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError (prefix_ ++ e))

def setMode (c : Context) (k v : String) : IO Unit := c.run.modify (·.setMode k v)

/-! ## The guards -/

/-- A source URL the update may fetch: `https`, or `http` to the loopback by name or address
with no user part. -/
def allowedUrl (url : String) : Bool :=
  if url.startsWith "https://" then true
  else if url.startsWith "http://" then
    let rest := (url.drop 7).toString
    let authority := (rest.takeWhile fun ch => ch != '/' && ch != '?' && ch != '#').toString
    let host := if authority.startsWith "[" then (authority.takeWhile (· != ']')).toString ++ "]"
      else (authority.takeWhile (· != ':')).toString
    let port := (authority.drop host.length).toString
    !authority.contains '@' && ["127.0.0.1", "localhost", "[::1]"].contains host &&
      (port.isEmpty || (port.startsWith ":" && port.length > 1 && (port.drop 1).all Char.isDigit))
  else false

/-- The least a guarded count must have held: below it, a few withdrawn records are a large
share. -/
def shrinkFloor : Nat := 1000

/-- More than a tenth lost from a count of at least `shrinkFloor`. -/
def shrank (old new : Nat) : Bool := old ≥ shrinkFloor && new * 10 < old * 9

def refuseShrink (c : Context) (what : String) (old new : Nat) : IO Unit := do
  if !c.acceptShrink && shrank old new then
    throw (IO.userError (s!"{what} would shrink from {old} to {new}, more than a tenth: the old " ++
      "files are kept; `update --accept-shrink` takes it"))

/-! ## Lines in order -/

def sortLines (lines : Array Line) : Array Line :=
  let sorted := lines.mergeSort fun a b => a.compare b != .gt
  sorted.foldl (init := Array.emptyWithCapacity sorted.size) fun acc l =>
    match acc.back? with
    | some last => if last.compare l == .eq then acc else acc.push l
    | none => acc.push l

def render (lines : Array Line) : ByteArray :=
  let size := lines.foldl (init := 0) fun n l => n + l.key.utf8ByteSize + l.id.utf8ByteSize + l.spec.size + 3
  lines.foldl (init := ByteArray.emptyWithCapacity size) fun out l =>
    let out := (out.append l.key.toUTF8).push 0x09
    let out := (out.append l.id.toUTF8).push 0x09
    (out.append l.spec).push 0x0a

def countsOf (lines : Array Line) : Counts :=
  let ids : Std.HashSet String := lines.foldl (init := {}) fun s l => s.insert l.id
  let keys : Std.HashSet String := lines.foldl (init := {}) fun s l => s.insert l.key
  { entries := lines.size, records := ids.size, keys := keys.size }

/-- The records of a source's lines: its ID count under the source's key prefix. -/
def countRecords (lines : Array Line) (prefix_ : String) : Nat :=
  let ids : Std.HashSet String := lines.foldl (init := {}) fun s l =>
    if l.key.startsWith prefix_ then s.insert l.id else s
  ids.size

/-- The lines of a source: entries under the source's key prefix. -/
def countEntries (lines : Array Line) (prefix_ : String) : Nat :=
  lines.foldl (init := 0) fun n l => if l.key.startsWith prefix_ then n + 1 else n

/-- An index file's lines. A spec stays the bytes the file holds, which are what `json.Marshal`
gives for them. -/
def readLines (path : FilePath) : IO (Array Line) := do
  let data ← Store.readBinFileCapped path maxIndexBytes
  let tab (from_ to : Nat) : Option Nat := Id.run do
    for i in [from_:to] do
      if RawJson.byteAt data i == 0x09 then return some i
    return none
  let mut out := #[]
  let mut start := 0
  let mut number := 0
  while start < data.size do
    let mut stop := start
    while stop < data.size && RawJson.byteAt data stop != 0x0a do
      stop := stop + 1
    number := number + 1
    if stop > start then
      let bad := IO.userError s!"{path}:{number}: not an index line"
      if stop - start > Osv.maxLineBytes then throw bad
      let some t1 := tab start stop | throw bad
      let some t2 := tab (t1 + 1) stop | throw bad
      let spec := data.extract (t2 + 1) stop
      let some key := String.fromUTF8? (data.extract start t1) | throw bad
      let some id := String.fromUTF8? (data.extract (t1 + 1) t2) | throw bad
      match RawJson.whole? spec with
      | some s => unless RawJson.isObject spec s do throw bad
      | none => throw bad
      let line ← match Osv.checkLine Osv.maxLineBytes { key, id, spec } with
        | .ok l => pure l
        | .error _ => throw bad
      out := out.push line
    start := stop + 1
  return out

/-! ## Writing what was read -/

def write (c : Context) (info : Meta) (mal adv : Array Line) : IO Meta := do
  let mal := sortLines mal
  let adv := sortLines adv
  let info := { info with
    sources := info.sources.map fun (k, (s : Source)) =>
      let prefix_ := match Ecosystem.ofBucket? k with
        | some e => e.keyPrefix ++ "/"
        | none => ""
      (k, { s with advisoryEntries := countEntries adv prefix_ }) }
  if let some prev := c.prev then
    for (eco, src) in info.sources do
      if let some old := prev.sources.lookup eco then
        refuseShrink c s!"the {eco} malicious-package records" old.records src.records
        refuseShrink c s!"the {eco} advisory lines" old.advisoryEntries src.advisoryEntries
    refuseShrink c "the advisory lines" prev.advisories.entries (countsOf adv).entries
  Net.writeAtomic (advisoriesPath c.dir).toString (render adv)
  Net.writeAtomic (indexPath c.dir).toString (render mal)
  let info := { info with
    updated := ← Time.now, index := countsOf mal, advisories := countsOf adv }
  saveMeta c.dir info
  return info

/-! ## Streaming spill & k-way merge for full rebuilds -/

private def appendLine (out : ByteArray) (l : Line) : ByteArray :=
  let out := (out.append l.key.toUTF8).push 0x09
  let out := (out.append l.id.toUTF8).push 0x09
  (out.append l.spec).push 0x0a

private def writeSpill (path : FilePath) (lines : Array Line) : IO Unit := do
  let sorted := sortLines lines
  let h ← IO.FS.Handle.mk path .write
  let mut buf := ByteArray.emptyWithCapacity (64 * 1024)
  for l in sorted do
    buf := appendLine buf l
    if buf.size ≥ 64 * 1024 then
      h.write buf
      buf := ByteArray.emptyWithCapacity (64 * 1024)
  if !buf.isEmpty then h.write buf
  h.flush

private structure SpillReader where
  handle : IO.FS.Handle
  buf : ByteArray := ByteArray.empty
  pos : Nat := 0
  eof : Bool := false
  cur : Option Line := none

private def parseSpillLine (raw : ByteArray) : IO Line := do
  if raw.size > Osv.maxLineBytes then throw (IO.userError "spill: line too large")
  let findTab (from_ : Nat) : Option Nat := Id.run do
    for i in [from_:raw.size] do
      if raw.get! i == 0x09 then return some i
    return none
  let some t1 := findTab 0 | throw (IO.userError "spill: corrupt line")
  let some t2 := findTab (t1 + 1) | throw (IO.userError "spill: corrupt line")
  let some key := String.fromUTF8? (raw.extract 0 t1) | throw (IO.userError "spill: corrupt key")
  let some id := String.fromUTF8? (raw.extract (t1 + 1) t2) | throw (IO.userError "spill: corrupt id")
  let spec := raw.extract (t2 + 1) raw.size
  return { key, id, spec }

private partial def SpillReader.next (r : SpillReader) : IO SpillReader := do
  let rec loop (buf : ByteArray) (pos : Nat) (eof : Bool) : IO SpillReader := do
    let mut nl : Option Nat := none
    for i in [pos:buf.size] do
      if buf.get! i == 0x0a then
        nl := some i
        break
    if let some end_ := nl then
      let line ← parseSpillLine (buf.extract pos end_)
      return { handle := r.handle, buf, pos := end_ + 1, eof, cur := some line }
    if eof then
      if pos < buf.size then
        let line ← parseSpillLine (buf.extract pos buf.size)
        return { handle := r.handle, buf := ByteArray.empty, pos := 0, eof := true, cur := some line }
      return { handle := r.handle, buf := ByteArray.empty, pos := 0, eof := true, cur := none }
    let rest := if pos == 0 then buf else buf.extract pos buf.size
    let chunk ← r.handle.read (64 * 1024)
    if chunk.isEmpty then
      loop rest 0 true
    else
      loop (rest.append chunk) 0 false
  loop r.buf r.pos r.eof

private def SpillReader.open (path : FilePath) : IO SpillReader := do
  let h ← IO.FS.Handle.mk path .read
  SpillReader.next { handle := h }

private def prefixOfKey (key : String) : String :=
  match key.splitOn "/" with
  | p :: _ :: _ => p ++ "/"
  | _ => ""

private def mergeSpills (spills : Array FilePath) (outPath : FilePath) :
    IO (Counts × Std.HashMap String Nat) := do
  let mut readers : Array SpillReader := #[]
  for p in spills do
    readers := readers.push (← SpillReader.open p)
  let out ← IO.FS.Handle.mk outPath .write
  let mut buf := ByteArray.emptyWithCapacity (64 * 1024)
  let mut entries : Nat := 0
  let mut keys : Nat := 0
  let mut prevKey : Option String := none
  let mut ids : Std.HashSet String := {}
  let mut byPrefix : Std.HashMap String Nat := {}
  let mut lastEmitted : Option Line := none
  repeat do
    let mut bestIdx : Option (Nat × Line) := none
    for h : i in [0:readers.size] do
      if let some cand := readers[i].cur then
        match bestIdx with
        | none => bestIdx := some (i, cand)
        | some (_, bestLine) =>
          if cand.compare bestLine == .lt then
            bestIdx := some (i, cand)
    let some (bi, line) := bestIdx | break
    if h : bi < readers.size then
      let nextR ← readers[bi].next
      readers := readers.set bi nextR
    let dup : Bool := match lastEmitted with
      | some prev => prev.compare line == .eq
      | none => false
    if !dup then
      lastEmitted := some line
      entries := entries + 1
      if prevKey != some line.key then
        keys := keys + 1
        prevKey := some line.key
      ids := ids.insert line.id
      let pfx := prefixOfKey line.key
      byPrefix := byPrefix.insert pfx (byPrefix.getD pfx 0 + 1)
      buf := appendLine buf line
      if buf.size ≥ 64 * 1024 then
        out.write buf
        buf := ByteArray.emptyWithCapacity (64 * 1024)
  if !buf.isEmpty then out.write buf
  out.flush
  return ({ entries, records := ids.size, keys }, byPrefix)

/-! ## The full rebuild -/

def full (c : Context) : IO Meta := do
  let mut info : Meta := { format := formatVersion, ubuntuRelease := some c.release, kev := c.prevKev }
  let mut malSpills : Array FilePath := #[]
  let mut advSpills : Array FilePath := #[]
  for e in Ecosystem.all do
    let eco := e.bucket
    let url := s!"{c.base}/{eco}/all.zip"
    let zipPath := c.tmp / s!"{eco}.zip"
    let wrap {α : Type} (act : IO α) : IO α :=
      try act catch err => throw (IO.userError s!"{eco}/all.zip: {err}")
    let v ← wrap do
      match ← get url {} zipPath maxZipBytes with
      | .ok v => return v
      | .notModified => throw (IO.userError "not modified")
      | .notFound => throw (IO.userError "not found")
    let fetched ← Time.now
    let mut src : Source :=
      { url, zip := v, fetched, licence := licenceOf e, fullAt := ← Time.now }
    let mut ecoMal : Array Line := #[]
    let mut ecoAdv : Array Line := #[]
    let archive ← wrap (Net.zipOpen zipPath.toString maxZipEntries maxZipTotalBytes)
    let count ← wrap (Net.zipCount archive)
    for i in [0:count] do
      let name ← wrap (Net.zipName archive i.toUSize)
      unless name.endsWith ".json" do continue
      let bytes ← wrap (Net.zipRead archive i.toUSize maxMember)
      let r ← orThrow s!"{eco}/all.zip: {name}: " (memberOf bytes)
      if r.modified.after src.cursor then src := { src with cursor := r.modified }
      if r.isMal && r.withdrawn then
        info := { info with withdrawn := info.withdrawn + 1 }
        continue
      let (m, a) ← orThrow s!"{eco}/all.zip: {name}: " (linesOfRecord c.release bytes r)
      if !m.isEmpty then
        ecoMal := ecoMal.append m
        src := { src with records := src.records + 1 }
      ecoAdv := ecoAdv.append a
    IO.FS.removeFile zipPath
    let malSpill := c.tmp / s!"mal-{eco}.tsv"
    let advSpill := c.tmp / s!"adv-{eco}.tsv"
    writeSpill malSpill ecoMal
    writeSpill advSpill ecoAdv
    malSpills := malSpills.push malSpill
    advSpills := advSpills.push advSpill
    info := { info with sources := info.sources ++ [(eco, src)] }
    setMode c eco "full"
  let indexTmp := c.tmp / "index.new"
  let advTmp := c.tmp / "advisories.new"
  let (malCounts, _) ← mergeSpills malSpills indexTmp
  let (advCounts, advByPrefix) ← mergeSpills advSpills advTmp
  info := { info with
    sources := info.sources.map fun (k, (s : Source)) =>
      let prefix_ := match Ecosystem.ofBucket? k with
        | some e => e.keyPrefix ++ "/"
        | none => ""
      (k, { s with advisoryEntries := advByPrefix.getD prefix_ 0 }) }
  if let some prev := c.prev then
    for (eco, src) in info.sources do
      if let some old := prev.sources.lookup eco then
        refuseShrink c s!"the {eco} malicious-package records" old.records src.records
        refuseShrink c s!"the {eco} advisory lines" old.advisoryEntries src.advisoryEntries
    refuseShrink c "the advisory lines" prev.advisories.entries advCounts.entries
  Net.installAtomic advTmp.toString (advisoriesPath c.dir).toString
  Net.installAtomic indexTmp.toString (indexPath c.dir).toString
  info := { info with updated := ← Time.now, index := malCounts, advisories := advCounts }
  saveMeta c.dir info
  return info

/-! ## The delta -/

inductive Delta where
  | rebuild
  | done (info : Meta)

def delta (c : Context) (info0 : Meta) : IO Delta := do
  let mut info := info0
  let mut ids : Std.HashSet String := {}
  let mut newMal : Array Line := #[]
  let mut newAdv : Array Line := #[]
  let mut changedAny := false
  let body := c.tmp / "body"
  for e in Ecosystem.all do
    let eco := e.bucket
    let some src0 := info.sources.lookup eco | return .rebuild
    let mut src := src0
    let got ← try get s!"{c.base}/{eco}/modified_id.csv" src.changes body maxCsvBytes.toUInt64
      catch err => throw (IO.userError s!"{eco}/modified_id.csv: {err}")
    match got with
    | .notFound => throw (IO.userError s!"{eco}/modified_id.csv: not found")
    | .notModified =>
      setMode c eco "unchanged"
      continue
    | .ok v =>
      let csv ← Store.readBinFileCapped body maxCsvBytes
      let some text := String.fromUTF8? csv
        | throw (IO.userError s!"{eco}: modified_id.csv: not text")
      let changes ← orThrow s!"{eco}: " (changesSince text src.cursor)
      if changes.size > maxDelta then return .rebuild
      for ch in changes do
        ids := ids.insert ch.id
        let file := s!"{eco}/{ch.id}.json"
        match ← get s!"{c.base}/{file}" {} body maxRecordBytes.toUInt64 with
        | .notFound => continue
        | .notModified => throw (IO.userError s!"{file}: not modified")
        | .ok _ =>
          let bytes ← Store.readBinFileCapped body maxRecordBytes
          let r ← orThrow s!"{file}: " (fileOf bytes)
          if r.withdrawn && r.isMal then
            info := { info with withdrawn := info.withdrawn + 1 }
          let (m, a) ← orThrow s!"{file}: " (linesOfRecord c.release bytes r)
          newMal := newMal.append m
          newAdv := newAdv.append a
      for ch in changes do
        if ch.modified.after src.cursor then src := { src with cursor := ch.modified }
      let now ← Time.now
      src := { src with changes := v, fetched := now, deltasAt := now }
      info := { info with
        sources := info.sources.map fun (k, s) => (k, if k == eco then src else s) }
      setMode c eco "delta"
      c.run.modify fun r => { r with changed := r.changed + changes.size }
      changedAny := true
  let fallbackRebuild : IO Delta := do
    c.run.modify fun r => { r with changed := 0 }
    return .rebuild
  let readExisting (path : FilePath) : IO (Option (Array Line)) :=
    try some <$> readLines path catch _ => pure none
  if !changedAny then
    let some _ ← readExisting (indexPath c.dir) | return ← fallbackRebuild
    let some _ ← readExisting (advisoriesPath c.dir) | return ← fallbackRebuild
    info := { info with updated := ← Time.now }
    saveMeta c.dir info
    return .done info
  let some oldMal ← readExisting (indexPath c.dir) | return ← fallbackRebuild
  let some oldAdv ← readExisting (advisoriesPath c.dir) | return ← fallbackRebuild
  let keep (l : Line) : Bool := !ids.contains l.id
  let mal := (oldMal.filter keep) ++ newMal
  let adv := (oldAdv.filter keep) ++ newAdv
  info := { info with
    sources := info.sources.map fun (k, s) =>
      let prefix_ := match Ecosystem.ofBucket? k with
        | some e => e.keyPrefix ++ "/"
        | none => ""
      (k, { s with records := countRecords mal prefix_ }) }
  return .done (← write c info mal adv)

/-! ## The KEV catalogue -/

/-- A CVE identifier safe to write to `kev.txt`: `CVE-YYYY-NNNN...`, ASCII digits only. -/
def validCveId (s : String) : Bool :=
  s.length ≤ 64 && cleanText s &&
    match s.splitOn "-" with
    | ["CVE", year, num] =>
      year.length == 4 && year.all Char.isDigit && !num.isEmpty && num.all Char.isDigit
    | _ => false

/-- The catalogue's CVE IDs, sorted, each once. -/
def kevCves (text : String) : Except String (Array String) := do
  Lockfile.shallow text
  let j ← Lean.Json.parse text
  let items ← match j with
    | .null => pure #[]
    | .obj _ => match j.getObjValD "vulnerabilities" with
      | .null => pure #[]
      | .arr a => pure a
      | _ => throw "vulnerabilities: not a list"
    | _ => throw "not an object"
  let ids ← items.mapM fun v => match v with
    | .null => pure ""
    | .obj _ => Store.str v "cveID"
    | _ => throw "vulnerabilities: not an object"
  if ids.any (!cleanText ·) then throw "cveID: hostile character"
  let cves := (ids.filter validCveId).qsort (· < ·)
  return cves.foldl (init := #[]) fun acc c =>
    if acc.back? == some c then acc else acc.push c

def kev (c : Context) (info : Meta) : IO Unit := do
  let mut src : KevSource := match info.kev with
    | some s => if s.url == c.kevUrl then s else { url := c.kevUrl }
    | none => { url := c.kevUrl }
  unless ← (kevPath c.dir).pathExists do src := { src with file := {} }
  let wrap {α : Type} (act : IO α) : IO α :=
    try act catch err => throw (IO.userError s!"KEV catalogue: {err}")
  let body := c.tmp / "kev.json"
  match ← wrap (get c.kevUrl src.file body maxKevBytes.toUInt64) with
  | .notFound => throw (IO.userError "KEV catalogue: not found")
  | .notModified => setMode c "kev" "unchanged"
  | .ok v =>
    let bytes ← wrap (Store.readBinFileCapped body maxKevBytes)
    let some text := String.fromUTF8? bytes | throw (IO.userError "KEV catalogue: not text")
    let cves ← orThrow "KEV catalogue: " (kevCves text)
    if let some old := c.prevKev then
      if old.url == c.kevUrl && (← (kevPath c.dir).pathExists) then
        refuseShrink c "the KEV CVEs" old.cves cves.size
    let lines := cves.foldl (init := "") fun acc c => acc ++ c ++ "\n"
    Net.writeAtomic (kevPath c.dir).toString lines.toUTF8
    src := { src with file := v, fetched := ← Time.now, cves := cves.size }
    saveMeta c.dir { info with kev := some src }
    setMode c "kev" "fetched"

/-! ## The run -/

def usable (info : Except String Meta) (release : String) : Option Meta :=
  match info with
  | .ok m =>
    if m.format == formatVersion && m.ubuntuRelease == some release then some m else none
  | .error _ => none

/-- `PKG_GUARD_OSV_URL` and `PKG_GUARD_KEV_URL` overrides, or the public upstream URLs. -/
def Settings.ofEnv : IO Settings := do
  return {
    base := ((← envOr "PKG_GUARD_OSV_URL" defaultOsv).dropEndWhile (· == '/')).toString,
    kevUrl := ← envOr "PKG_GUARD_KEV_URL" defaultKev,
    release := ← hostRelease }

/-- One update: its record says `running`, then how it ended. A failure throws after the record
is saved. -/
def run (settings : Settings) (dir : FilePath) (rebuild : Bool) (acceptShrink := false) :
    IO Unit := do
  makeDirs (dir / "runs")
  markLean dir
  let started ← Time.now
  let first := Run.start .update started
  saveRun dir first
  let ref ← IO.mkRef first
  let tmp := dir / s!"tmp-{first.id}"
  let result ← EIO.toBaseIO do
    for url in [settings.base, settings.kevUrl] do
      unless allowedUrl url do
        throw (IO.userError "a source URL is not https (plain http only on the loopback)")
    makeDirs tmp
    let saved ← loadMeta dir
    let c : Context := {
      dir, tmp, run := ref, base := settings.base, kevUrl := settings.kevUrl,
      release := settings.release, prev := usable saved settings.release,
      prevKev := saved.toOption.bind fun m => if m.format == formatVersion then m.kev else none,
      acceptShrink }
    let hasIndex ← (indexPath dir).pathExists
    let info ← match (if rebuild || !hasIndex then none else usable saved c.release) with
      | none => full c
      | some m =>
        match ← delta c m with
        | .done m => pure m
        | .rebuild => full c
    kev c info
  try IO.FS.removeDirAll tmp catch _ => pure ()
  let finished ← Time.now
  let r ← ref.get
  match result with
  | .ok () => saveRun dir { r with finished := some finished, outcome := .succeeded }
  | .error err =>
    try saveRun dir { r with finished := some finished, outcome := .failed, error := toString err }
    catch _ => pure ()
    throw err

end PkgGuard.Update
