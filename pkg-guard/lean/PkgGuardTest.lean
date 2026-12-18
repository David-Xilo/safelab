import Lake.Toml.Load
import Std.Async.TCP
import Std.Data.HashMap
import Safehouse.Schema
import Safehouse.Schema.Validate
import PkgGuard

/-!
# `lake test`: pkg-guard against a local fake OSV server and synthetic projects

The fake server serves stored zips, `modified_id.csv` files, record files and a KEV catalogue,
answers `If-None-Match` with 304 and fails the paths a step asks. Synthetic data only:
`MAL-2099-*` records, `*-2099-*` advisories, `pkg-guard-test-*` names.

Golden outputs stay in `testdata/golden/`, with the
test root, the fake server's URL, the host name, the module version and the finding uids (they
hash a project's path) masked. `PKG_GUARD_CAPTURE=1 lake test` writes them again from the Lean
output, for a change that means them to change; review that diff.
-/

open Std.Async.TCP Std.Net
open PkgGuard

namespace PkgGuardTest

/-! ## A stored zip -/

def crc32 (b : ByteArray) : UInt32 :=
  let c := b.foldl (init := (0xffffffff : UInt32)) fun (c : UInt32) (x : UInt8) =>
    (List.range 8).foldl (init := c ^^^ x.toUInt32) fun (c : UInt32) _ =>
      if c &&& 1 == 1 then (c >>> 1) ^^^ (0xedb88320 : UInt32) else c >>> 1
  c ^^^ (0xffffffff : UInt32)

def le (out : ByteArray) (bytes n : Nat) : ByteArray :=
  (List.range bytes).foldl (init := out) fun o i => o.push (n / 256 ^ i % 256).toUInt8

def be (out : ByteArray) (bytes n : Nat) : ByteArray :=
  (List.range bytes).reverse.foldl (init := out) fun o i => o.push (n / 256 ^ i % 256).toUInt8

def putInt (isLe : Bool) (out : ByteArray) (bytes n : Nat) : ByteArray :=
  if isLe then le out bytes n else be out bytes n

def encodeUvarint (n : Nat) : ByteArray := Id.run do
  let mut v := n
  let mut out := ByteArray.empty
  repeat do
    let b := (v &&& 0x7f).toUInt8
    v := v >>> 7
    if v == 0 then
      out := out.push b
      break
    else
      out := out.push (b ||| 0x80)
  return out

/-- Go's 16-byte `infoStart` and `infoEnd` framing around `.go.buildinfo` module lines. -/
def frameMod (mod : String) : ByteArray :=
  let infoStart : ByteArray :=
    ByteArray.mk #[0x30, 0x77, 0xaf, 0x0c, 0x92, 0x74, 0x08, 0x02, 0x41, 0xe1, 0xc1, 0x07, 0xe6, 0xd6, 0x18, 0xe6]
  let infoEnd : ByteArray :=
    ByteArray.mk #[0xf9, 0x32, 0x43, 0x31, 0x86, 0x18, 0x20, 0x72, 0x00, 0x82, 0x42, 0x10, 0x41, 0x16, 0xd8, 0xf2]
  if mod.isEmpty then ByteArray.empty
  else infoStart ++ mod.toUTF8 ++ infoEnd

/-- Go 1.18+ inline varint `.go.buildinfo` section bytes. -/
def inlineBuildInfo (ptrSize : Nat) (isLe : Bool) (goVersion mod : String) : ByteArray :=
  let flags : UInt8 := (if isLe then 0 else 1) ||| 2
  let hdr := GoBuildInfo.magic
    |>.push ptrSize.toUInt8
    |>.push flags
    |>.append (ByteArray.mk (Array.replicate 16 0))
  let vb := goVersion.toUTF8
  let mb := frameMod mod
  hdr ++ encodeUvarint vb.size ++ vb ++ encodeUvarint mb.size ++ mb

/-- Builds a minimal valid ELF64 or ELF32 binary with a `.go.buildinfo` section (or any named section). -/
def elfWithSection (is64 isLe : Bool) (secName : String) (payload : ByteArray)
    (shType : Nat := 1) : ByteArray :=
  let ehSize := if is64 then 64 else 52
  let shEntSize := if is64 then 64 else 40
  let strtab := ByteArray.mk #[0] ++ ".shstrtab".toUTF8 ++ ByteArray.mk #[0] ++
    secName.toUTF8 ++ ByteArray.mk #[0]
  let nameOff := 1 + ".shstrtab".toUTF8.size + 1
  -- Align payload to 16 bytes right after the ELF header.
  let payOff := ((ehSize + 15) / 16) * 16
  let pad1 := ByteArray.mk (Array.replicate (payOff - ehSize) 0)
  let strOff := payOff + payload.size
  let shOff := ((strOff + strtab.size + 7) / 8) * 8
  let pad2 := ByteArray.mk (Array.replicate (shOff - (strOff + strtab.size)) 0)
  let put := putInt isLe
  -- ELF header
  let hdr : ByteArray :=
    ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46, if is64 then 2 else 1, if isLe then 1 else 2, 1, 0,
                   0, 0, 0, 0, 0, 0, 0, 0]
  let hdr := put (put (put hdr 2 2) 2 (if is64 then 62 else 3)) 4 1
  let hdr :=
    if is64 then
      let hdr := put (put (put hdr 8 0) 8 0) 8 shOff
      put (put (put (put (put (put (put hdr 4 0) 2 ehSize) 2 56) 2 0) 2 shEntSize) 2 3) 2 1
    else
      let hdr := put (put (put hdr 4 0) 4 0) 4 shOff
      put (put (put (put (put (put (put hdr 4 0) 2 ehSize) 2 32) 2 0) 2 shEntSize) 2 3) 2 1
  let mkSec (nOff sType fOff fSize : Nat) : ByteArray :=
    if is64 then
      put (put (put (put (put (put (put (put (put (put ByteArray.empty 4 nOff) 4 sType)
        8 0) 8 0) 8 fOff) 8 fSize) 4 0) 4 0) 8 16) 8 0
    else
      put (put (put (put (put (put (put (put (put (put ByteArray.empty 4 nOff) 4 sType)
        4 0) 4 0) 4 fOff) 4 fSize) 4 0) 4 0) 4 16) 4 0
  let sh0 := mkSec 0 0 0 0
  let sh1 := mkSec 1 3 strOff strtab.size
  let sh2 := mkSec nameOff shType payOff payload.size
  hdr ++ pad1 ++ payload ++ strtab ++ pad2 ++ sh0 ++ sh1 ++ sh2

/-- Builds a stripped ELF64 (no section headers, `e_shoff = 0`) with one writable `PT_LOAD`
segment holding `payload` at virtual address `vaddrBase`. -/
def elf64StrippedLoad (isLe : Bool) (vaddrBase : Nat) (payload : ByteArray) : ByteArray :=
  let put := putInt isLe
  let ehSize := 64
  let phOff := ehSize
  let phEntSize := 56
  -- Place segment payload at 16-byte aligned offset after program header.
  let segOff := ((phOff + phEntSize + 15) / 16) * 16
  let pad := ByteArray.mk (Array.replicate (segOff - (phOff + phEntSize)) 0)
  let hdr : ByteArray :=
    ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46, 2, if isLe then 1 else 2, 1, 0,
                   0, 0, 0, 0, 0, 0, 0, 0]
  let hdr := put (put (put hdr 2 2) 2 62) 4 1
  let hdr := put (put (put hdr 8 0) 8 phOff) 8 0
  let hdr := put (put (put (put (put (put (put hdr 4 0) 2 ehSize) 2 phEntSize) 2 1) 2 64) 2 0) 2 0
  -- PT_LOAD (1), PF_R|PF_W (6)
  let ph := put (put (put (put (put (put (put (put ByteArray.empty 4 1) 4 6)
    8 segOff) 8 vaddrBase) 8 vaddrBase) 8 payload.size) 8 payload.size) 8 0x1000
  hdr ++ ph ++ pad ++ payload

/-- Builds a pre-Go 1.18 pointer-based ELF64 binary (`flagsVersionPtr = 0`), with `vers` and `mod`
string structs and bytes resolved through a `PT_LOAD` segment. -/
def elf64Pre118 (isLe : Bool) (goVersion mod : String) : ByteArray :=
  let put := putInt isLe
  let vbase := 0x400000
  let vb := goVersion.toUTF8
  let mb := frameMod mod
  -- Layout inside segment (starting at vbase):
  --   [0..32):   buildinfo header (magic + ptrSize=8 + flags + versHdrAddr + modHdrAddr)
  --   [32..48):  vers Go string header {ptr, len}
  --   [48..64):  mod  Go string header {ptr, len}
  --   [64..):    vb ++ mb
  let versHdrAddr := vbase + 32
  let modHdrAddr := vbase + 48
  let versDataAddr := vbase + 64
  let modDataAddr := versDataAddr + vb.size
  let flags : UInt8 := if isLe then 0 else 1
  let biHdr := GoBuildInfo.magic
    |>.push 8
    |>.push flags
  let biHdr := put (put biHdr 8 versHdrAddr) 8 modHdrAddr
  let versHdr := put (put ByteArray.empty 8 versDataAddr) 8 vb.size
  let modHdr := put (put ByteArray.empty 8 modDataAddr) 8 mb.size
  let segPayload := biHdr ++ versHdr ++ modHdr ++ vb ++ mb
  elf64StrippedLoad isLe vbase segPayload

def zipOf (members : List (String × ByteArray)) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut central := ByteArray.empty
  for (name, data) in members do
    let offset := out.size
    let n := name.toUTF8
    let crc := (crc32 data).toNat
    let common (o : ByteArray) : ByteArray :=
      let o := le (le (le (le o 2 0) 2 0) 2 0) 2 0x21
      le (le (le (le (le o 4 crc) 4 data.size) 4 data.size) 2 n.size) 2 0
    out := (common (le (le out 4 0x04034b50) 2 20)).append n |>.append data
    central := (le (le (le (le (le (common (le (le (le central 4 0x02014b50) 2 20) 2 20)) 2 0) 2 0)
      2 0) 4 0) 4 offset).append n
  let cdOffset := out.size
  out := out.append central
  le (le (le (le (le (le (le (le out 4 0x06054b50) 2 0) 2 0) 2 members.length) 2 members.length)
    4 central.size) 4 cdOffset) 2 0

/-! ## The fake server -/

structure Fake where
  files : IO.Ref (Std.HashMap String ByteArray)
  failing : IO.Ref (List String)
  port : UInt16

def Fake.put (f : Fake) (path : String) (body : ByteArray) : IO Unit :=
  f.files.modify (·.insert path body)

def Fake.putText (f : Fake) (path text : String) : IO Unit := f.put path text.toUTF8

def Fake.drop (f : Fake) (path : String) : IO Unit := f.files.modify (·.erase path)

def Fake.url (f : Fake) : String := s!"http://127.0.0.1:{f.port}"

def etagOf (path : String) (body : ByteArray) : String :=
  s!"\"{path}-{body.size}-{hash body}\""

def endOfHead (b : ByteArray) : Bool := Id.run do
  for i in [0:b.size] do
    if b[i]! == 0x0d && b[i+1]! == 0x0a && b[i+2]! == 0x0d && b[i+3]! == 0x0a then return true
  return false

def response (f : Fake) (request : String) : IO ByteArray := do
  let lines := request.splitOn "\r\n"
  let path := ((lines.head?.getD "").splitOn " ").getD 1 "/" |>.drop 1 |>.toString
  let inm := lines.findSome? fun l =>
    let (k, v) := (l.takeWhile (· != ':') |>.toString, l.dropWhile (· != ':') |>.drop 1 |>.toString)
    if k.toLower == "if-none-match" then some v.trimAscii.toString else none
  let head (status : String) (headers : List String) (n : Nat) : ByteArray :=
    (s!"HTTP/1.1 {status}\r\n" ++ String.join (headers.map (· ++ "\r\n"))
      ++ s!"Content-Length: {n}\r\nConnection: close\r\n\r\n").toUTF8
  if (← f.failing.get).contains path then return head "500 Internal Server Error" [] 0
  match (← f.files.get)[path]? with
  | none => return head "404 Not Found" [] 0
  | some body =>
    let etag := etagOf path body
    if inm == some etag then return head "304 Not Modified" [s!"ETag: {etag}"] 0
    return (head "200 OK" [s!"ETag: {etag}"] body.size).append body

def handle (f : Fake) (c : Socket.Client) : Std.Async.Async Unit := do
  let mut got := ByteArray.empty
  while !endOfHead got do
    match ← c.recv? 65536 with
    | some b => got := got.append b
    | none => break
  let reply ← response f ((String.fromUTF8? got).getD "")
  c.send reply
  c.shutdown

partial def serve (f : Fake) (s : Socket.Server) : Std.Async.Async Unit := do
  let c ← s.accept
  Std.Async.background (handle f c)
  serve f s

def Fake.start : IO Fake := do
  let s ← Socket.Server.mk
  s.bind (.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 })
  s.listen 128
  let f : Fake := {
    files := ← IO.mkRef {}, failing := ← IO.mkRef [], port := (← s.getSockName).port }
  let _ ← (serve f s).toIO
  return f

/-! ## Checks -/

structure Ctx where
  fake : Fake
  root : System.FilePath
  failures : IO.Ref (List String)

def check (c : Ctx) (name : String) (ok : Bool) : IO Unit := do
  if ok then IO.println s!"ok   {name}"
  else
    IO.println s!"FAIL {name}"
    c.failures.modify (name :: ·)

def readOr (p : System.FilePath) : IO ByteArray := do
  try IO.FS.readBinFile p catch _ => return ByteArray.empty

/-- Host sources that are all absent. -/
def noHost (top : System.FilePath) : Host.Settings :=
  let absent := top / "absent"
  { dpkgStatus := absent, kernelRelease := absent, goDirs := [],
    uv := absent.toString, npm := absent.toString }

def settings (c : Ctx) (release : String) : Update.Settings :=
  { base := c.fake.url, kevUrl := s!"{c.fake.url}/kev/catalogue.json", release }

def leanRun (c : Ctx) (dir : System.FilePath) (release : String := "") (full := false) :
    IO UInt32 :=
  Cli.main (["update", "--data", dir.toString] ++ (if full then ["--full"] else []))
    (pure (settings c release)) (pure (noHost c.root))

def json (p : System.FilePath) : IO Lean.Json := do
  match Lean.Json.parse (← IO.FS.readFile p) with
  | .ok j => return j
  | .error e => throw (IO.userError s!"{p}: {e}")

def at? (j : Lean.Json) (path : List String) : Lean.Json :=
  path.foldl (fun j k => j.getObjValD k) j

/-- `status --json` on a data directory: its state and its last run's outcome. -/
def leanStatus (dir : System.FilePath) : IO (String × String) := do
  let b := Reads.status (← Reads.seen dir)
    [← Reads.readFold (Events.eventsPath dir), ← Reads.readFold (Store.auditEventsPath dir)]
  return (b.state.toWire, (b.lastRun.map (·.outcome.toWire)).getD "")

/-- The newest run record's mode for an ecosystem. -/
def lastMode (dir : System.FilePath) (key : String) : IO String := do
  let names ← (dir / "runs").readDir
  let newest := (names.map (·.fileName)).qsort (· > ·)
  let some (n : String) := newest[0]? | return ""
  return ((at? (← json (dir / "runs" / n)) ["mode", key]).getStr?).toOption.getD ""

def metaField (dir : System.FilePath) (path : List String) : IO String := do
  return (at? (← json (dir / "index.meta.json")) path).compress

def modeOf (p : System.FilePath) : IO String := do
  return (← IO.Process.output { cmd := "stat", args := #["-c", "%a", p.toString] }).stdout.trimAscii.toString

/-- Whether `pat` is somewhere in `out`. -/
def has (out pat : String) : Bool := (out.splitOn pat).length > 1

def lines (p : System.FilePath) : IO (List String) := do
  return ((← IO.FS.readFile p).splitOn "\n").filter (!·.isEmpty)

/-! ## Golden files -/

def goldenDir : System.FilePath := "testdata" / "golden"

def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- A finding uid (`pkg-` and 32 hex digits) as `pkg-UID`: a uid hashes the project's path. -/
partial def maskGo : List Char → List Char
  | [] => []
  | 'p' :: 'k' :: 'g' :: '-' :: rest =>
    if (rest.take 32).length == 32 && (rest.take 32).all isHex then "pkg-UID".toList ++ maskGo (rest.drop 32)
    else 'p' :: maskGo ('k' :: 'g' :: '-' :: rest)
  | c :: rest => c :: maskGo rest

def maskUids (s : String) : String := String.ofList (maskGo s.toList)

def normal (c : Ctx) (s : String) : IO String := do
  let host := s!"\"hostname\":\"{← Audit.hostname}\""
  return maskUids ((((s.replace c.root.toString "$ROOT").replace c.fake.url "$FAKE").replace host
    "\"hostname\":\"$HOST\"").replace s!"\"{Audit.version}\"" "\"$VERSION\"")

/-- `text` is the golden file `name`, masked; `PKG_GUARD_CAPTURE` writes it instead. -/
def goldenOk (c : Ctx) (name : String) (text : String) : IO Bool := do
  let got ← normal c text
  if (← IO.getEnv "PKG_GUARD_CAPTURE").isSome then
    IO.FS.createDirAll goldenDir
    IO.FS.writeFile (goldenDir / name) got
  let want ← try IO.FS.readFile (goldenDir / name) catch _ => pure "<missing>"
  if got != want then
    IO.println s!"     {name} differs: the output is in .lake/golden-got/{name}"
    IO.FS.createDirAll (".lake" / "golden-got")
    IO.FS.writeFile (".lake" / "golden-got" / name) got
  return got == want

def golden (c : Ctx) (check_ : String) (name : String) (text : String) : IO Unit := do
  check c check_ (← goldenOk c name text)

def metaFields : List (List String) := Id.run do
  let mut fields : List (List String) :=
    [["format"], ["entries"], ["records"], ["keys"], ["withdrawn_skipped"],
     ["advisories"], ["kev", "url"], ["kev", "cves"], ["kev", "file"]]
  for eco in ["npm", "PyPI", "crates.io", "Go"] do
    for k in ["url", "zip", "changes", "cursor", "records", "licence"] do
      fields := fields ++ [["sources", eco, k]]
  return fields

/-! ## The records -/

def rec_ (id modified : String) (rest : String) : String :=
  s!"\{\"id\":\"{id}\",\"modified\":\"{modified}\"{rest}}"

def aff (eco name : String) (rest : String := "") : String :=
  s!"\{\"package\":\{\"ecosystem\":\"{eco}\",\"name\":\"{name}\"}{rest}}"

def all0 : String := ",\"ranges\":[{\"type\":\"ECOSYSTEM\",\"events\":[{\"introduced\":\"0\"}]}]"

/-- A record with everything the Go encoder escapes and the decoder replaces, and raw bad bytes. -/
def tricky : ByteArray :=
  ("{\n  \"modified\" : \"2099-01-01T01:00:00.5+01:00\",\n  \"aliases\": null, \"database_specific\": null,\n  \"id\": \"MAL-2099-0002\",\n  \"affected\": [ {\n     \"package\": {\"name\": \"pkg-guard-test-tricky\", \"ecosystem\": \"npm\"},\n     \"versions\": [\"1.0.0\", \"1.0.0<b>&\u2028\u2029\u007f\", \"caf\\u00e9\", \"\\ud83d\\ude00\",\n        \"\\ud800x\", \"\\udc00\\ud800\", \"tab\\there\\b\\f\\r\\n\\/\", \"nul\\u0000\\u001f\", \"bad ").toUTF8
    ++ ByteArray.mk #[0xff, 0xc0, 0xaf, 0xed, 0xa0, 0x80, 0xe2, 0x82]
    ++ ("\", null],\n     \"ranges\": [ {\"events\": [ {\"introduced\": \"1.0.0\"} , {\"fixed\":\"1.0.2\"} ],\n        \"type\" : \"SEMVER\",\n        \"database_specific\": {\"n\": 1e5, \"m\": -0.5E-2, \"z\": 0, \"t\": true, \"f\": false, \"x\": null,\n          \"s\": \"a <b> & c \\\" \\\\ \\u0041 \u2028 \\u2028 \\u003c\" } } ]\n  } ]\n}").toUTF8

def npmDay1 : List (String × ByteArray) :=
  [ ("MAL-2099-0001.json", r#"{
  "modified" : "2099-01-01T00:00:00Z",
  "id": "MAL-2099-0001",
  "affected": [ { "package": {"ecosystem": "npm", "name": "pkg-guard-test-Upper"},
     "ranges": [ {"type":"SEMVER", "events": [ {"introduced": "0"} ] } ] } ]
}"#.toUTF8),
    ("MAL-2099-0002.json", tricky),
    ("MAL-2099-0003.json", (rec_ "MAL-2099-0003" "2099-01-01T00:00:00Z"
      (",\"withdrawn\":\"2099-01-01T00:00:00Z\",\"affected\":[" ++ aff "npm" "pkg-guard-test-gone" all0 ++ "]")).toUTF8),
    ("GHSA-2099-aaaa-bbbb.json", (rec_ "GHSA-2099-aaaa-bbbb" "2099-01-01T00:00:00Z"
      (",\"aliases\":[\"CVE-2099-0001\",null],\"upstream\":[\"CVE-2099-9999\"],\"severity\":[{\"type\":\"Ubuntu\",\"score\":\"high\"}],\"database_specific\":{\"severity\":\"MODERATE\"},\"affected\":["
        ++ aff "npm" "pkg-guard-test-adv" ",\"ranges\":[{\"type\":\"SEMVER\",\"events\":[{\"introduced\":\"0\"},{\"fixed\":\"2.0.0\"}]}]"
        ++ "," ++ aff "PyPI" "Pkg_Guard..Test" ",\"versions\":[\"1.0\"]"
        ++ "," ++ aff "Debian:12" "pkg-guard-test-debian" all0
        ++ "," ++ aff "npm" "" all0 ++ "]")).toUTF8),
    ("GHSA-2099-cccc-dddd.json", (rec_ "GHSA-2099-cccc-dddd" "2099-01-01T00:00:00Z"
      (",\"withdrawn\":\"2099-01-01T00:00:00Z\",\"affected\":[" ++ aff "npm" "pkg-guard-test-adv" all0 ++ "]")).toUTF8),
    ("MAL-2099-0006.json", (rec_ "MAL-2099-0006" "2099-01-01T00:00:00Z"
      (",\"affected\":[" ++ aff "npm" "pkg-guard-test-null" ",\"ranges\":null"
        ++ "," ++ aff "npm" "pkg-guard-test-object" ",\"versions\":[],\"ranges\":{\"x\": 1}"
        ++ "," ++ aff "npm" "pkg-guard-test-empty" ",\"versions\":[\"2\"],\"ranges\":[]"
        ++ "," ++ aff "npm" "pkg-guard-test-ranges-null" ",\"versions\":[\"3\"],\"ranges\":null" ++ "]")).toUTF8),
    ("MAL-2099-0007.json", (rec_ "MAL-2099-0007" "2099-01-01T00:00:00Z"
      (",\"affected\":["
        ++ aff "npm" "pkg-guard-test-dup-a" ",\"ranges\":[{\"events\":[{\"introduced\":\"0\",\"introduced\":\"1\"}]}]"
        ++ "," ++ aff "npm" "pkg-guard-test-dup-b" ",\"ranges\":[{\"events\":[{\"introduced\":\"1\",\"introduced\":\"0\"}]}]"
        ++ "," ++ aff "npm" "pkg-guard-test-null-event" ",\"ranges\":[{\"events\":[{\"introduced\":\"0\",\"fixed\":null}]}]"
        ++ "," ++ aff "npm" "pkg-guard-test-number-event" ",\"ranges\":[{\"events\":[{\"introduced\":0}]}]"
        ++ "," ++ aff "npm" "pkg-guard-test-no-events" ",\"ranges\":[{\"events\":null},null]"
        ++ "," ++ aff "npm" "pkg-guard-test-string-range" ",\"ranges\":[\"x\"]" ++ "]")).toUTF8),
    ("MAL-2099-0008.json", ((rec_ "MAL-2099-0008" "2099-01-01T00:00:00Z"
      (",\"affected\":[" ++ aff "npm" "pkg-guard-test-trailing" all0 ++ "]")) ++ " trailing ]] garbage").toUTF8),
    ("README.txt", "not a record".toUTF8),
    ("null.json", "null".toUTF8) ]

def oneEco (eco id name : String) (extra : String := "") : List (String × ByteArray) :=
  [(s!"{id}.json", (rec_ id "2099-01-01T00:00:00Z" (extra ++ ",\"affected\":[" ++ aff eco name all0 ++ "]")).toUTF8)]

def csv (rows : List (String × String)) : String :=
  String.join (rows.map fun (t, id) => s!"{t},{id}\n")

def kevCatalogue : String :=
  r#"{"title":"synthetic","vulnerabilities":[{"cveID":"CVE-2099-0002"},{"cveID":"CVE-2099-0001"},{"cveID":"CVE-2099-0001"},{"cveID":"X-2099-1"},null]}"#

def ubuntuRecords : List (String × ByteArray) :=
  [ ("USN-2099-1.json", (rec_ "USN-2099-1" "2099-01-01T00:00:00Z"
      (",\"upstream\":[\"CVE-2099-0001\",\"CVE-2099-0002\"],\"affected\":["
        ++ aff "Ubuntu:26.04:LTS" "Pkg-Guard-Test" ",\"versions\":[\"1.0-1ubuntu1\"],\"ranges\":[{\"type\":\"ECOSYSTEM\",\"events\":[{\"introduced\":\"0\"},{\"fixed\":\"1.0-1ubuntu2\"}]}]"
        ++ "," ++ aff "Ubuntu:Pro:26.04:LTS" "pkg-guard-test-pro" ",\"versions\":[\"2.0\"]"
        ++ "," ++ aff "Ubuntu:24.04:LTS" "pkg-guard-test-old" ",\"versions\":[1, 2]"
        ++ "," ++ aff "Ubuntu:Pro:FIPS-updates:22.04:LTS" "pkg-guard-test-fips" all0
        ++ "," ++ aff "Ubuntu" "pkg-guard-test-bare" all0 ++ "]")).toUTF8),
    ("UBUNTU-CVE-2099-0003.json", (rec_ "UBUNTU-CVE-2099-0003" "2099-01-01T00:00:00Z"
      (",\"upstream\":[\"CVE-2099-0003\"],\"severity\":[{\"type\":\"CVSS_V3\",\"score\":\"x\"},{\"type\":\"Ubuntu\",\"score\":\"Medium\"}],\"affected\":["
        ++ aff "Ubuntu:26.04:LTS" "pkg-guard-test" all0 ++ "]")).toUTF8),
    ("UBUNTU-CVE-2099-0004.json", (rec_ "UBUNTU-CVE-2099-0004" "2099-01-01T00:00:00Z"
      (",\"withdrawn\":\"2099-01-01T00:00:00Z\",\"affected\":[" ++ aff "Ubuntu:26.04:LTS" "pkg-guard-test-withdrawn" all0 ++ "]")).toUTF8) ]

def day1 (f : Fake) : IO Unit := do
  f.put "npm/all.zip" (zipOf npmDay1)
  f.put "PyPI/all.zip" (zipOf (oneEco "PyPI" "MAL-2099-0101" "Pkg.Guard__Test"))
  f.put "crates.io/all.zip" (zipOf (oneEco "crates.io" "MAL-2099-0201" "pkg_guard_Test"))
  f.put "Go/all.zip" (zipOf (oneEco "Go" "MAL-2099-0301" "github.com/Pkg-Guard/Test"
    ++ oneEco "Go" "GO-2099-0001" "github.com/pkg-guard/test-adv" ",\"database_specific\":{\"severity\":\"HIGH\"}"))
  f.put "Ubuntu/all.zip" (zipOf ubuntuRecords)
  f.putText "npm/modified_id.csv" (csv [("2099-01-01T00:00:00Z", "MAL-2099-0001")])
  for eco in ["PyPI", "crates.io", "Go", "Ubuntu"] do
    f.putText s!"{eco}/modified_id.csv" (csv [("2099-01-01T00:00:00Z", "X-2099-0000")])
  f.putText "kev/catalogue.json" kevCatalogue

/-! ## The steps -/

def compareAll (c : Ctx) (step : String) (lean : System.FilePath) (goldenStep := step) :
    IO Unit := do
  let mut ok := true
  for f in ["index.tsv", "advisories.tsv", "kev.txt"] do
    ok := ok && (← goldenOk c s!"update-{goldenStep}-{f}" (← IO.FS.readFile (lean / f)))
  let metaText := "\n".intercalate (← metaFields.mapM fun p => do
    return ".".intercalate p ++ " " ++ (← metaField lean p))
  ok := ok && (← goldenOk c s!"update-{goldenStep}-meta" metaText)
  let (state, outcome) ← leanStatus lean
  check c s!"{step}: index, advisories, kev, meta match golden and status is idle/succeeded"
    (ok && state == "idle" && outcome == "succeeded")

def steps (c : Ctx) : IO Unit := do
  let f := c.fake
  let lean := c.root / "lean"
  day1 f

  -- A: the full build.
  check c "A: Lean update full build and KEV fetch"
    ((← leanRun c lean) == 0 && (← lastMode lean "npm") == "full" &&
     (← lastMode lean "Ubuntu") == "full" && (← lastMode lean "kev") == "fetched")
  compareAll c "A" lean
  let advLines ← lines (lean / "advisories.tsv")
  let idxBad := (← lines (lean / "index.tsv")).filter fun l => (Line.decode l).toOption.isNone
  let advBad := advLines.filter fun l => (Line.decode l).toOption.isNone
  check c "A: lines decode, no ubuntu line without release, no tmp dir left"
    (!advLines.any (·.startsWith "ubuntu/") && idxBad.isEmpty && advBad.isEmpty &&
     !(← lean.readDir).any (·.fileName.startsWith "tmp-"))
  let mut modesOk := (← modeOf (lean / "runs")) == "700"
  for p in ["index.tsv", "advisories.tsv", "kev.txt", "index.meta.json", "writer"] do
    modesOk := modesOk && (← modeOf (lean / p)) == "600"
  check c "A: output files are 0600 and runs/ is 0700" modesOk

  -- B: nothing changed (first delta of 0 records, then 304 unchanged).
  let before ← readOr (lean / "index.tsv")
  check c "B: delta of 0 records leaves index untouched, KEV unchanged"
    ((← leanRun c lean) == 0 && (← lastMode lean "npm") == "delta" &&
     (← lastMode lean "kev") == "unchanged" && (← readOr (lean / "index.tsv")) == before)
  compareAll c "B" lean
  check c "B again: 304 unchanged"
    ((← leanRun c lean) == 0 && (← lastMode lean "npm") == "unchanged")
  compareAll c "B again" lean

  -- C: a delta.
  f.putText "npm/modified_id.csv" (csv
    [("2099-01-02T00:00:03Z", "MAL-2099-0404"), ("2099-01-02T00:00:02Z", "MAL-2099-0001"),
     ("2099-01-02T00:00:01Z", "MAL-2099-0002"), ("2099-01-02T00:00:00.25+02:00", "GHSA-2099-aaaa-bbbb"),
     ("2099-01-01T00:00:00Z", "MAL-2099-0001")])
  f.putText "npm/MAL-2099-0001.json" (rec_ "MAL-2099-0001" "2099-01-02T00:00:02Z"
    (",\"withdrawn\":\"2099-01-02T00:00:02Z\",\"affected\":[" ++ aff "npm" "pkg-guard-test-Upper" all0 ++ "]"))
  f.putText "npm/MAL-2099-0002.json" (rec_ "MAL-2099-0002" "2099-01-02T00:00:01Z"
    (",\"affected\":[" ++ aff "npm" "pkg-guard-test-tricky" ",\"versions\":[\"1.0.0\"]" ++ "]") ++ "\n \n")
  f.putText "npm/GHSA-2099-aaaa-bbbb.json" (rec_ "GHSA-2099-aaaa-bbbb" "2099-01-02T00:00:00Z"
    (",\"aliases\":[\"CVE-2099-0001\"],\"database_specific\":{\"severity\":\"LOW\"},\"affected\":["
      ++ aff "npm" "pkg-guard-test-adv" all0 ++ "]"))
  f.putText "PyPI/modified_id.csv" (csv [("2099-01-02T00:00:00Z", "MAL-2099-0110")])
  f.putText "PyPI/MAL-2099-0110.json" (rec_ "MAL-2099-0110" "2099-01-02T00:00:00Z"
    (",\"affected\":[" ++ aff "PyPI" "pkg-guard-test-new" ",\"versions\":[\"0.1\"]" ++ "]"))
  check c "C: delta update drops withdrawn record and leaves untouched ecosystems unchanged"
    ((← leanRun c lean) == 0 && (← lastMode lean "npm") == "delta" &&
     (← lastMode lean "crates.io") == "unchanged" &&
     !(← lines (lean / "index.tsv")).any (·.startsWith "npm/pkg-guard-test-upper\t"))
  compareAll c "C" lean
  let changed (dir : System.FilePath) : IO String := do
    let names ← (dir / "runs").readDir
    let n := ((names.map (·.fileName)).qsort (· > ·))[0]!
    return (at? (← json (dir / "runs" / n)) ["changed_records"]).compress
  golden c "C: changed_records matches golden" "update-C-changed" (← changed lean)

  -- D: a failed download keeps the index, and the run says failed.
  let before ← readOr (lean / "index.tsv")
  f.putText "npm/modified_id.csv" (csv [("2099-01-03T00:00:00Z", "MAL-2099-0002")])
  f.failing.set ["npm/modified_id.csv"]
  check c "D: failed download exits 1, keeps index, and sets status failed"
    ((← leanRun c lean) == 1 && (← readOr (lean / "index.tsv")) == before &&
     (← leanStatus lean) == ("failed", "failed"))
  f.failing.set []
  f.putText "npm/modified_id.csv" (csv
    [("2099-01-02T00:00:03Z", "MAL-2099-0404"), ("2099-01-02T00:00:02Z", "MAL-2099-0001")])
  check c "D: update recovers after failure" ((← leanRun c lean) == 0)
  compareAll c "D" lean

  -- E: --full with a failing zip keeps the index.
  let before ← readOr (lean / "index.tsv")
  f.failing.set ["Go/all.zip"]
  check c "E: --full failure keeps index and leaves no tmp dir"
    ((← leanRun c lean (full := true)) == 1 && (← readOr (lean / "index.tsv")) == before &&
     !(← lean.readDir).any (·.fileName.startsWith "tmp-"))
  f.failing.set []
  check c "E: --full rebuilds cleanly"
    ((← leanRun c lean (full := true)) == 0 && (← lastMode lean "npm") == "full")
  compareAll c "E" lean

  -- G: more than 2,000 changes rebuild.
  f.putText "npm/modified_id.csv" (csv ((List.range 2001).map fun i =>
    ("2099-01-04T00:00:00Z", s!"MAL-2099-{10000 + i}")))
  check c "G: >2000 delta changes trigger full rebuild"
    ((← leanRun c lean) == 0 && (← lastMode lean "npm") == "full")
  compareAll c "G" lean

  -- H: the host's Ubuntu release, additive.
  check c "H: new Ubuntu release triggers full rebuild"
    ((← leanRun c lean "26.04") == 0 && (← lastMode lean "npm") == "full")
  let adv ← lines (lean / "advisories.tsv")
  let ubuntu := adv.filter (·.startsWith "ubuntu/")
  let rest := adv.filter (!·.startsWith "ubuntu/")
  let hIdxOk ← goldenOk c "update-G-index.tsv" (← IO.FS.readFile (lean / "index.tsv"))
  let hRestOk ← goldenOk c "update-H-advisories-rest" ("\n".intercalate rest)
  let hAdvBad := adv.filter fun l => (Line.decode l).toOption.isNone
  check c "H: Ubuntu release lines, upstream CVE aliases, severity, meta, and non-Ubuntu golden"
    (hIdxOk && hRestOk && hAdvBad.isEmpty &&
     ubuntu.map (·.takeWhile (· != '\t') |>.toString) ==
       ["ubuntu/pkg-guard-test", "ubuntu/pkg-guard-test", "ubuntu/pkg-guard-test-pro"] &&
     ubuntu.any (fun l => (l.splitOn "\"aliases\":[\"CVE-2099-0001\",\"CVE-2099-0002\"]").length == 2) &&
     ubuntu.any (fun l => l.startsWith "ubuntu/pkg-guard-test\tUBUNTU-CVE-2099-0003\t" &&
       (l.splitOn "\"severity\":\"medium\"").length == 2) &&
     (← metaField lean ["ubuntu_release"]) == "\"26.04\"")
  f.putText "npm/modified_id.csv" (csv [("2099-01-05T00:00:00Z", "MAL-2099-0002")])
  f.putText "npm/MAL-2099-0002.json" (rec_ "MAL-2099-0002" "2099-01-05T00:00:00Z"
    (",\"affected\":[" ++ aff "npm" "pkg-guard-test-tricky" ",\"versions\":[\"1.0.1\"]" ++ "]"))
  check c "H: same Ubuntu release deltas and preserves Ubuntu advisory lines"
    ((← leanRun c lean "26.04") == 0 && (← lastMode lean "npm") == "delta" &&
     (← lines (lean / "advisories.tsv")).filter (·.startsWith "ubuntu/") == ubuntu &&
     (← leanStatus lean).1 == "idle")

  -- I: the command line (via real binary and Cli.main).
  let bin := (← IO.currentDir) / ".lake" / "build" / "bin" / "pkg-guard"
  let emptyData ← IO.Process.output { cmd := bin.toString, args := #["update", "--data", ""] }
  check c "I: --data '' exits 1 naming --data with no cause, and bad flags/commands exit 2"
    (emptyData.exitCode == 1 && has emptyData.stderr "no data directory: give --data" &&
     (← Cli.main ["update", "--bogus"] (pure (settings c "")) (pure (noHost c.root))) == 2 &&
     (← Cli.main ["bogus"] (pure (settings c "")) (pure (noHost c.root))) == 2 &&
     (← Cli.main ["update", "--root", "/"] (pure (settings c "")) (pure (noHost c.root))) == 2)

def strAt (j : Lean.Json) (path : List String) : String :=
  ((at? j path).getStr?).toOption.getD ""

def findingKeys : List String :=
  ["uid", "severity_id", "title", "ecosystem", "name", "version", "project", "lockfile", "mal_ids",
   "advisory_ids", "cves", "kev", "severity"]

/-- `audit.json` without its times: the counts, then each finding's fields, in order. -/
def auditShape (dir : System.FilePath) : IO (List String) := do
  let j ← json (dir / "audit.json")
  let top := ["contract_version", "module", "version", "lockfiles", "unread", "packages"].map
    fun k => s!"{k}={(j.getObjValD k).compress}"
  let .arr items := j.getObjValD "findings" | return top
  return top ++ items.toList.map fun f =>
    ",".intercalate (findingKeys.map fun k => (f.getObjValD k).compress)

/-! ## J: the definite-hit rider listing -/

def advLine (name id spec : String) : String := s!"npm/{name}\t{id}\t{spec}\n"

/-- The GHSA that lists the version; its severity comes from the package. -/
def listing (name severity : String) : String :=
  advLine name "GHSA-2099-aaaa-aaaa"
    s!"\{\"versions\":[\"1.2.3\"],\"advisory\":\{\"aliases\":[],\"severity\":\"{severity}\"}}"

/-- The GHSA whose ranges do not decode. -/
def ridingOn (name : String) (aliases : String := "") : String :=
  advLine name "GHSA-2099-bbbb-bbbb"
    s!"\{\"ranges\":\{\"x\":1},\"advisory\":\{\"aliases\":[{aliases}],\"severity\":\"critical\"}}"

def npmLock (names : List String) : String :=
  let pkgs := names.map fun n => s!",\"node_modules/{n}\":\{\"version\":\"1.2.3\"}"
  s!"\{\"lockfileVersion\":3,\"packages\":\{\"\":\{\"name\":\"app\"}{String.join pkgs}}}"

def writeData (dir : System.FilePath) (advisories : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "index.tsv") "npm/pkg-guard-test-other\tMAL-2099-0900\t{\"all\":true}\n"
  IO.FS.writeFile (dir / "advisories.tsv") advisories
  IO.FS.writeFile (dir / "kev.txt") "CVE-2099-0001\nCVE-2099-0002\n"

/-- The Go audit's `audit.json` of step J, rebuilt from its golden shape: the test root put back
and each uid by the formula, over the finding's severity as the Go audit gave it. -/
def goRidersAudit (c : Ctx) : IO Lean.Json := do
  let text ← IO.FS.readFile (goldenDir / "riders-go-audit")
  let ls := ((text.replace "$ROOT" c.root.toString).replace "$VERSION" Audit.version).splitOn "\n"
    |>.filter (!·.isEmpty)
  let top ← (ls.take 6).mapM fun l => do
    let [k, v] := l.splitOn "=" | throw (IO.userError s!"riders-go-audit: {l}")
    return (k, ← IO.ofExcept (Lean.Json.parse v))
  let findings ← (ls.drop 6).mapM fun l => do
    let .arr vs ← IO.ofExcept (Lean.Json.parse ("[" ++ l ++ "]"))
      | throw (IO.userError s!"riders-go-audit: {l}")
    let kv := (findingKeys.zip vs.toList).filter fun (k, v) => k != "uid" && v != .null
    let j := Lean.Json.mkObj kv
    let str (k : String) := ((j.getObjValD k).getStr?).toOption.getD ""
    let some eco := Ecosystem.ofKey? (str "ecosystem") | throw (IO.userError "riders-go-audit: ecosystem")
    let some sev := (j.getObjValAs? Nat "severity_id").toOption.bind Safehouse.Ocsf.Severity.ofId?
      | throw (IO.userError "riders-go-audit: severity_id")
    let uid := findingUid (str "project") eco (str "name") (str "version") sev
    -- The unread project's finding is an older one: its last sighting is before the audit.
    let seen := if (str "project").endsWith "/old" then "2098-12-31T00:00:00Z" else "2099-01-01T00:00:00Z"
    return Lean.Json.mkObj ([("uid", .str uid)] ++ kv ++
      [("first_seen", .str "2098-12-31T00:00:00Z"), ("last_seen", .str seen)])
  return Lean.Json.mkObj (top ++ [("checked", .str "2099-01-01T00:00:00Z"),
    ("findings", .arr findings.toArray)])

/-- The findings of `audit.json` in a project, by package name. -/
def findingsIn (dir project : System.FilePath) : IO (List (String × Lean.Json)) := do
  let .arr items := (← json (dir / "audit.json")).getObjValD "findings" | return []
  return items.toList.filterMap fun f =>
    if ((f.getObjValD "project").getStr?).toOption == some project.toString then
      some (((f.getObjValD "name").getStr?).toOption.getD "", f)
    else none

def uidIn (fs : List (String × Lean.Json)) (name : String) : String :=
  match fs.lookup name with
  | some f => ((f.getObjValD "uid").getStr?).toOption.getD ""
  | none => ""

def ridersSteps (c : Ctx) : IO Unit := do
  let noLive : IO (Store.Read System.FilePath) := pure (.error "none")
  let top := c.root / "riders"
  let projects := top / "projects"
  let app := projects / "app"
  let old := projects / "old"
  let kev := "pkg-guard-test-rider-kev"
  let crit := "pkg-guard-test-rider-crit"
  let plain := "pkg-guard-test-plain"
  let alone := "pkg-guard-test-rider-alone"
  IO.FS.createDirAll app
  IO.FS.createDirAll old
  IO.FS.writeFile (app / "package-lock.json") (npmLock [kev, crit, plain, alone])
  IO.FS.writeFile (old / "package-lock.json") (npmLock [kev])
  let clean := listing plain "high" ++ listing crit "low" ++ listing kev "low"
  let data := top / "data"
  writeData data (listing plain "high" ++ ridingOn alone ++ listing crit "low" ++ ridingOn crit
    ++ listing kev "low" ++ ridingOn kev "\"CVE-2099-0002\"")
  -- The lockfile that cannot be read kept its project's finding, as an older one.
  IO.FS.writeFile (old / "package-lock.json") "{"
  -- The Go audit's file on this data, the bug: the rider's IDs and KEV flag on the finding.
  IO.FS.writeFile (data / "audit.json") (← goRidersAudit c).pretty
  let found ← findingsIn data app

  -- The oracle: the audit with the riders' lines gone gives the uids the rule must give.
  let oracle := top / "oracle"
  writeData oracle clean
  let oracleCode ← Cli.main ["audit", "--root", projects.toString, "--data", oracle.toString]
    (pure (settings c "")) (pure (noHost c.root))
  let want ← findingsIn oracle app
  check c "J: audit without riders succeeds with lowered severities"
    (oracleCode == 0 && match want.lookup kev, want.lookup crit with
      | some a, some b => (a.getObjValD "severity_id").compress == "2" && (b.getObjValD "severity_id").compress == "2"
      | _, _ => false)

  let rows := [(uidIn found kev, uidIn want kev), (uidIn found crit, uidIn want crit)]
  let rows := rows.toArray.qsort (·.1 < ·.1) |>.toList
  let out := Riders.outputPath data
  let ridersCode ← Riders.main [data.toString] noLive
  let outLines ← lines out
  let outMode ← modeOf out
  let counts ← Riders.run data
  check c "J: riders writes 0600 old->new uid listing with exact counts"
    (ridersCode == 0 && outLines == rows.map (fun (a, b) => s!"{a}\t{b}") &&
     rows.all (fun (a, b) => a.startsWith "pkg-" && a.length == 36 && a != b && b.length == 36) &&
     outMode == "600" &&
     counts.read == 3 && counts.kept == 1 && counts.lowered == 2 &&
     counts.raised == 0 && counts.gone == 0)

  -- Nothing to change: an empty listing.
  check c "J: riders on oracle exits 0 with empty listing"
    ((← Riders.main [oracle.toString] noLive) == 0 && (← lines (Riders.outputPath oracle)).isEmpty)

  -- A change the rule cannot make fails the run: the version order disagrees.
  let disagree := top / "disagree"
  writeData disagree (advLine crit "GHSA-2099-cccc-cccc"
    "{\"all\":true,\"advisory\":{\"aliases\":[],\"severity\":\"critical\"}}")
  IO.FS.writeFile (disagree / "audit.json") (← IO.FS.readFile (oracle / "audit.json"))
  let disCode ← Riders.main [disagree.toString] noLive
  let counts ← Riders.run disagree
  check c "J: raise or lost finding exits 1 with raised/gone counts"
    (disCode == 1 && counts.raised == 1 && counts.gone == 2)

  -- A uid off the formula: nothing written.
  let tampered := top / "tampered"
  writeData tampered clean
  let text ← IO.FS.readFile (oracle / "audit.json")
  IO.FS.writeFile (tampered / "audit.json") (text.replace (uidIn want crit) "pkg-0000")
  check c "J: tampered uid exits 1 and writes nothing"
    ((← Riders.main [tampered.toString] noLive) == 1 && !(← (Riders.outputPath tampered).pathExists))

  -- Only a copy, and missing arg.
  let live := top / "live"
  writeData live clean
  IO.FS.writeFile (live / "audit.json") text
  check c "J: live directory or missing arg exits 2 and writes nothing"
    ((← Riders.main [(live / ".").toString] (pure (.ok live))) == 2 &&
     !(← (Riders.outputPath live).pathExists) && (← Riders.main [] noLive) == 2)

/-! ## K: the Lean audit -/

def leanAudit (c : Ctx) (dir : System.FilePath) (roots : List System.FilePath)
    (host : Host.Settings) : IO UInt32 :=
  Cli.main (["audit", "--data", dir.toString] ++ roots.flatMap fun r => ["--root", r.toString])
    (pure (settings c "")) (pure host)

def auditFindings (dir : System.FilePath) : IO (List Lean.Json) := do
  let .arr items := (← json (dir / "audit.json")).getObjValD "findings" | return []
  return items.toList

/-- An event's fields but its own uid, its times and the Go one's remediation. -/
def eventPaths : List (List String) :=
  [["activity_id"], ["category_uid"], ["class_uid"], ["type_uid"], ["severity_id"], ["status_id"],
   ["is_alert"], ["message"], ["metadata", "version"], ["metadata", "product"],
   ["metadata", "profiles"], ["metadata", "labels"], ["device"], ["finding_info"], ["malware"],
   ["unmapped"]]

def eventShapes (dir : System.FilePath) : IO (List String) := do
  let p := dir / "audit-events.jsonl"
  unless ← p.pathExists do return []
  (← lines p).mapM fun l => do
    match Lean.Json.parse l with
    | .ok j => return ";".intercalate (eventPaths.map fun path => (at? j path).compress)
    | .error e => return s!"unparsable: {e}"

/-- Every line is an OCSF Detection Finding whose header checks hold, with a UUIDv7; a new
finding's remediation is the fixed next step, a closed one has none. -/
def eventsWellFormed (dir : System.FilePath) : IO Bool := do
  let ls ← lines (dir / "audit-events.jsonl")
  return !ls.isEmpty && ls.all fun l =>
    match Lean.Json.parse l >>= Lean.fromJson? (α := Safehouse.Ocsf.Finding) with
    | .ok x =>
      (x.header.problem Safehouse.Ocsf.detectionFinding).isNone &&
        (if x.header.activityId == some 3 then x.remediation.isNone
         else x.remediation.bind (·.desc) == some Audit.nextStep) &&
        x.header.metadata.uid.length == 36 && x.header.metadata.uid.toList.getD 14 ' ' == '7' &&
        (x.header.metadata.extra.lookup "processed_time").isSome
    | .error _ => false

def lastRun (dir : System.FilePath) : IO Lean.Json := do
  let names := ((← (dir / "runs").readDir).map (·.fileName)).qsort (· < ·)
  match names.back? with
  | some n => json (dir / "runs" / n)
  | none => return .null

/-- `attention --json`'s items. -/
def attentionItems (dir : System.FilePath) : IO (List Lean.Json) := do
  let xs := Reads.items (← Reads.seen dir) (← Reads.readFold (Events.eventsPath dir))
    (← Reads.readFold (Store.auditEventsPath dir)) (← Reads.loadAudit dir)
  return xs.map Lean.toJson

def writeAt (p : System.FilePath) (text : String) : IO Unit := do
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p text

def advOf (key id versions severity : String) (aliases := "") : String :=
  s!"{key}\t{id}\t\{\"versions\":[{versions}],\"advisory\":\{\"aliases\":[{aliases}],\"severity\":\"{severity}\"}}\n"

/-- Sorted by key, as the update writes them. -/
def auditAdvisories : String := String.join [
  advOf "crates.io/pkg-guard-test-crate" "GHSA-2099-cccc-0001" "\"0.1.0\"" "low",
  advOf "go/example.com/pkg-guard-test-mod" "GO-2099-0001" "\"1.0.0\"" "",
  advOf "go/example.com/pkg-guard-test-new" "GO-2099-0003" "\"0.2.0\"" "",
  advOf "go/example.com/pkg-guard-test-old" "GO-2099-0002" "\"0.1.0\"" "",
  advOf "go/stdlib" "GO-2099-0004" "\"1.99.1\"" "",
  advOf "npm/pkg-guard-test-vuln" "GHSA-2099-cccc-0002" "\"1.2.3\"" "high",
  advOf "pypi/pkg-guard-test-req" "GHSA-2099-cccc-0003" "\"3.1.0\"" "moderate",
  advOf "pypi/pkg-guard-test-uv" "GHSA-2099-cccc-0004" "\"2.0.0\"" "critical" "\"CVE-2099-0001\"",
  advOf "ubuntu/linux" "UBUNTU-CVE-2099-0002" "\"9.99.0-2099.1\"" "high" "\"CVE-2099-0002\"",
  advOf "ubuntu/pkg-guard-test-src" "UBUNTU-CVE-2099-0005" "\"1.0-1\"" "medium" ]

def auditData (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0910\t{\"all\":true}\n"
  IO.FS.writeFile (dir / "advisories.tsv") auditAdvisories
  IO.FS.writeFile (dir / "kev.txt") "CVE-2099-0001\nCVE-2099-0002\n"

def cargoLock : String :=
  "version = 4\n\n[[package]]\nname = \"pkg-guard-test-crate\"\nversion = \"0.1.0\"\n" ++
  "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\n" ++
  "[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n"

def uvLock : String :=
  "version = 1\n\n[[package]]\nname = \"pkg-guard-test-uv\"\nversion = \"2.0.0\"\n" ++
  "source = { registry = \"https://pypi.org/simple\" }\n\n" ++
  "[[package]]\nname = \"app\"\nversion = \"0.1.0\"\nsource = { editable = \".\" }\n"

def goModText : String :=
  "module example.com/app\n\ngo 1.99\n\nrequire (\n\texample.com/pkg-guard-test-mod v1.0.0\n" ++
  "\texample.com/pkg-guard-test-other v0.3.0+incompatible // indirect\n)\n\n" ++
  "require example.com/pkg-guard-test-single v2.0.0\n"

def dpkgStatus (withTest : Bool) : String :=
  "Package: linux-image-9.99.0-2099-generic\nStatus: install ok installed\n" ++
  "Source: linux-signed (9.99.0-2099.1)\nVersion: 9.99.0-2099.1\nDescription: synthetic\n" ++
  " a continuation: with a colon\n\n" ++
  "Package: linux-modules-9.99.0-2099-generic\nStatus: install ok installed\nSource: linux\n" ++
  "Version: 9.99.0-2099.1\n\n" ++
  (if withTest then
    "Package: pkg-guard-test-deb\nStatus: install ok installed\n" ++
    "Source: pkg-guard-test-src (1.0-1)\nVersion: 1.0-1build1\n\n" else "") ++
  "Package: pkg-guard-test-removed\nStatus: deinstall ok config-files\n" ++
  "Source: pkg-guard-test-src\nVersion: 1.0-1\n"

/-- The finding at a place for a package name. -/
def findingAt (fs : List Lean.Json) (project lockfile name : String) : Option Lean.Json :=
  fs.find? fun f => strAt f ["project"] == project && strAt f ["lockfile"] == lockfile &&
    strAt f ["name"] == name

def auditSteps (c : Ctx) : IO Unit := do
  let top := c.root / "audit"
  let projects := top / "projects"
  let none_ := noHost top
  writeAt (projects / "app" / "package-lock.json")
    ("{\"lockfileVersion\":3,\"packages\":{\"\":{\"name\":\"app\"}," ++
     "\"node_modules/pkg-guard-test-mal\":{\"version\":\"1.2.3\"}," ++
     "\"node_modules/pkg-guard-test-vuln\":{\"version\":\"1.2.3\"}," ++
     "\"node_modules/alias\":{\"name\":\"pkg-guard-test-vuln\",\"version\":\"1.2.3\"}," ++
     "\"node_modules/local\":{\"version\":\"1.2.3\",\"link\":true}}}")
  writeAt (projects / "rust" / "Cargo.lock") cargoLock
  writeAt (projects / "py" / "uv.lock") uvLock
  writeAt (projects / "gomod" / "go.mod") goModText
  writeAt (projects / "req" / "requirements.txt")
    "pkg-guard-test-req==3.1.0  # pinned\npkg-guard-test-loose>=1.0\n-r other.txt\n"
  writeAt (projects / "req" / "requirements-dev.txt")
    "pkg-guard-test-req[extra]==3.1.0; python_version > \"3\"\n"
  writeAt (projects / "broken" / "package-lock.json") "{"
  writeAt (projects / "broken" / "requirements.txt") "pkg-guard-test-req==3.1.0\n"
  -- Not read: a hidden directory, node_modules, past the depth, a symlink.
  writeAt (projects / ".hidden" / "package-lock.json") (npmLock ["pkg-guard-test-mal"])
  writeAt (projects / "app" / "node_modules" / "dep" / "package-lock.json") (npmLock ["pkg-guard-test-mal"])
  let deep7 := (List.range 8).foldl (fun p i => p / s!"d{i}") projects
  writeAt (deep7 / "package-lock.json") (npmLock ["pkg-guard-test-mal"])
  writeAt (deep7 / "d8" / "package-lock.json") (npmLock ["pkg-guard-test-mal"])
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (projects / "app").toString, (projects / "link").toString] }
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (projects / "app" / "package-lock.json").toString,
    (projects / "req" / "package-lock.json").toString] }
  let leanData := top / "lean"
  auditData leanData
  let same (step : String) (resolved : String) : IO Unit := do
    let fileOk ← goldenOk c s!"audit-{step}-file" ("\n".intercalate (← auditShape leanData))
    let evOk ← goldenOk c s!"audit-{step}-events" ("\n".intercalate (← eventShapes leanData))
    let wfOk ← eventsWellFormed leanData
    let r ← lastRun leanData
    check c s!"K: {step}: audit.json & OCSF events match golden (resolved={resolved})"
      (fileOk && evOk && wfOk && strAt r ["mode", "resolved"] == resolved)

  check c "K: first audit exits 0" ((← leanAudit c leanData [projects] none_) == 0)
  same "first run" "0"
  let r ← lastRun leanData
  let (_, outcome) ← leanStatus leanData
  check c "K: first audit run record, status, loadAudit, and 0600 modes"
    (strAt r ["kind"] == "audit" && strAt r ["outcome"] == "succeeded" &&
     (strAt r ["id"]).endsWith "-audit" && strAt r ["mode", "unread"] == "1" &&
     strAt r ["mode", "kernel"] == "skipped" && (at? r ["findings"]).compress == "8" &&
     (at? r ["lockfiles"]).compress == "9" && outcome == "succeeded" &&
     (← Reads.loadAudit leanData).findings.length == 8 &&
     (← modeOf (leanData / "audit.json")) == "600" &&
     (← modeOf (leanData / "audit-events.jsonl")) == "600")

  -- A lockfile gone closes its findings; an unread one in the project keeps them.
  IO.FS.removeFile (projects / "rust" / "Cargo.lock")
  IO.FS.removeFile (projects / "broken" / "requirements.txt")
  IO.FS.writeFile (projects / "py" / "uv.lock") "garbage ["
  check c "K: second audit exits 0" ((← leanAudit c leanData [projects] none_) == 0)
  same "a gone lockfile and an unread one" "1"
  -- Projects outside the roots are not reached: their findings stay, but for the one whose
  -- lockfile is gone, which its project's unread lockfile no longer holds open.
  check c "K: third audit exits 0 and keeps unreached findings"
    ((← leanAudit c leanData [projects / "app"] none_) == 0 && (← auditFindings leanData).length == 6)
  same "projects not reached" "1"

  -- The host sources, from synthetic files and commands (Go binaries read directly from ELF).
  let hostTop := top / "host"
  let bin := hostTop / "bin"
  IO.FS.createDirAll bin
  let toolMod :=
    "path\texample.com/tool\n" ++
    "mod\texample.com/tool\t(devel)\t\n" ++
    "dep\texample.com/pkg-guard-test-mod\tv1.0.0\th1:x=\n" ++
    "dep\texample.com/pkg-guard-test-old\tv0.1.0\n" ++
    "=>\texample.com/pkg-guard-test-new\tv0.2.0\th1:y=\n" ++
    "build\t-compiler=gc\n"
  IO.FS.writeBinFile (bin / "tool")
    (elfWithSection true true ".go.buildinfo" (inlineBuildInfo 8 true "go1.99.1" toolMod))
  -- Non-Go file beside it must be silently skipped and not counted.
  IO.FS.writeFile (bin / "not-go") "#!/bin/sh\necho hi\n"
  let script (name body : String) : IO String := do
    let p := hostTop / name
    IO.FS.writeFile p ("#!/bin/sh\n" ++ body)
    IO.setAccessRights p { user := { read := true, write := true, execution := true } }
    return p.toString
  let hs : Host.Settings := {
    dpkgStatus := hostTop / "status", kernelRelease := hostTop / "osrelease",
    goDirs := [bin, hostTop / "absent-bin"],
    uv := ← script "uv" "printf 'pkg-guard-test-uv v2.0.0\\n- pkg-guard-test-uv\\n'\n",
    npm := ← script "npm" "printf '{\"dependencies\":{\"pkg-guard-test-mal\":{\"version\":\"1.0.0\"}}}\\n'\n" }
  IO.FS.writeFile (hostTop / "status") (dpkgStatus true)
  IO.FS.writeFile (hostTop / "osrelease") "9.99.0-2099-generic\n"
  let hostData := hostTop / "data"
  auditData hostData
  let empty := top / "empty"
  IO.FS.createDirAll empty
  let hostCode ← leanAudit c hostData [empty] hs
  let fs ← auditFindings hostData
  let sev (f : Option Lean.Json) : String := (f.map fun f => (f.getObjValD "severity_id").compress).getD ""
  let titleOf (f : Option Lean.Json) : String := (f.map fun f => strAt f ["title"]).getD ""
  let kernel := findingAt fs "host" "kernel" "linux"
  let npmF := findingAt fs "host" "npm global" "pkg-guard-test-mal"
  let binDir := bin.toString
  check c "K: host audit finds kernel (KEV High), dpkg source, Go ELF binary, uv tool, and global npm"
    (hostCode == 0 && fs.length == 7 &&
     sev kernel == "4" && titleOf kernel == "Known-exploited vulnerability: ubuntu/linux@9.99.0-2099.1" &&
     (findingAt fs "host" "dpkg" "linux").isNone &&
     (match findingAt fs "host" "dpkg" "pkg-guard-test-src" with
       | some f => strAt f ["version"] == "1.0-1" && (f.getObjValD "severity_id").compress == "2"
       | none => false) &&
     (findingAt fs binDir "tool" "stdlib").isSome &&
     (findingAt fs binDir "tool" "example.com/pkg-guard-test-mod").isSome &&
     (findingAt fs binDir "tool" "example.com/pkg-guard-test-new").isSome &&
     (findingAt fs binDir "tool" "example.com/pkg-guard-test-old").isNone &&
     sev (findingAt fs "host" "uv tools" "pkg-guard-test-uv") == "4" &&
     sev npmF == "4" && titleOf npmF == "Known-malicious package on the host: npm/pkg-guard-test-mal@1.0.0")
  let r ← lastRun hostData
  let counts : AuditRun.HostCounts :=
    { kernel := some 1, dpkg := some 3, goBinaries := some 1, npm := some 0 }
  check c "K: host run record counts, HostCounts.line, and 3 High attention items"
    (strAt r ["mode", "kernel"] == "1" && strAt r ["mode", "dpkg"] == "3" &&
     strAt r ["mode", "go_binaries"] == "1" && strAt r ["mode", "uv_tools"] == "1" &&
     strAt r ["mode", "npm_global"] == "1" && (at? r ["packages"]).compress == "7" &&
     counts.line == "host: kernel 1, dpkg 3, go 1 binaries, uv skipped, npm 0 (1 skipped)" &&
     (← attentionItems hostData).length == 3)
  -- A source that fails or is gone keeps its findings; one that is read closes them.
  IO.FS.writeFile (hostTop / "status") (dpkgStatus false)
  IO.FS.removeFile (hostTop / "uv")
  let _ ← script "npm" "printf '{\"error\":{\"code\":\"E2099\"}}\\n'\nexit 1\n"
  IO.FS.removeFile (bin / "tool")
  let hostCode2 ← leanAudit c hostData [empty] hs
  let fs ← auditFindings hostData
  let r ← lastRun hostData
  check c "K: second host audit closes removed dpkg/Go findings and holds skipped uv/npm findings"
    (hostCode2 == 0 && strAt r ["mode", "resolved"] == "4" && fs.length == 3 &&
     strAt r ["mode", "uv_tools"] == "skipped" && strAt r ["mode", "npm_global"] == "skipped" &&
     strAt r ["mode", "go_binaries"] == "0" &&
     (findingAt fs "host" "uv tools" "pkg-guard-test-uv").isSome &&
     (findingAt fs "host" "npm global" "pkg-guard-test-mal").isSome)

  -- Waiting and failing, as the Go one.
  let fresh := top / "fresh"
  let freshCode ← leanAudit c fresh [empty] none_
  let freshRun ← lastRun fresh
  check c "K: no index waits (exit 0) naming missing index"
    (freshCode == 0 && strAt freshRun ["outcome"] == "waiting" &&
     strAt freshRun ["error"] == "no index; run pkg-guard update")
  let before ← IO.FS.readFile (leanData / "audit.json")
  let relCode ← Cli.main ["audit", "--data", leanData.toString, "--root", "rel"]
    (pure (settings c "")) (pure none_)
  let relRun ← lastRun leanData
  let missCode ← leanAudit c leanData [empty, top / "missing"] none_
  let missRun ← lastRun leanData
  check c "K: relative/missing audit roots fail without leaking path or overwriting audit.json; --full exits 2"
    (relCode == 1 && strAt relRun ["outcome"] == "failed" &&
     strAt relRun ["error"] == "audit root 1 is not an absolute path" &&
     missCode == 1 && strAt missRun ["error"] == "audit root 2 cannot be read: no such file or directory" &&
     (← IO.FS.readFile (leanData / "audit.json")) == before &&
     (← Cli.main ["audit", "--full"] (pure (settings c "")) (pure none_)) == 2)

  -- A synthetic MAL record in a scratch lockfile is one High item; accept/reopen/close lifecycle.
  let acc := top / "accept"
  let accRoot := top / "accept-root"
  writeAt (accRoot / "app" / "package-lock.json") (npmLock ["pkg-guard-test-accept"])
  IO.FS.createDirAll acc
  IO.FS.writeFile (acc / "index.tsv") "npm/pkg-guard-test-accept\tMAL-2099-0911\t{\"all\":true}\n"
  IO.FS.writeFile (acc / "advisories.tsv") ""
  let accCode ← leanAudit c acc [accRoot] none_
  let items ← attentionItems acc
  check c "K: synthetic MAL lockfile raises one High attention item"
    (accCode == 0 && items.length == 1 && items.all fun i => (i.getObjValD "severity_id").compress == "4" &&
      ((i.getObjValD "entities").getArrVal? 0 |>.toOption |>.map (strAt · ["id"])) ==
        some "npm/pkg-guard-test-accept@1.2.3")
  let cli (args : List String) : IO UInt32 :=
    Cli.main (args.take 1 ++ ["--data", acc.toString] ++ args.drop 1) (pure (settings c "")) (pure none_)
  let uid := strAt (items.headD .null) ["uid"]
  check c "K: accept hides audit item across re-audit; reopen restores it"
    ((← cli ["accept", "--reason", "no fix yet", uid]) == 0 && (← attentionItems acc).isEmpty &&
     (← leanAudit c acc [accRoot] none_) == 0 && (← attentionItems acc).isEmpty &&
     (← cli ["reopen", uid]) == 0 && (← attentionItems acc).length == 1)
  IO.FS.removeFile (accRoot / "app" / "package-lock.json")
  check c "K: deleting lockfile resolves audit item"
    ((← leanAudit c acc [accRoot] none_) == 0 && (← attentionItems acc).isEmpty &&
     strAt (← lastRun acc) ["mode", "resolved"] == "1")

/-! ## L: honest coverage -/

/-- `n` synthetic records of crates.io from `first`: MAL records, or advisories. -/
def cratesRecords (mal : Bool) (first n : Nat) : List (String × ByteArray) :=
  (List.range n).flatMap fun i =>
    let k := first + i
    if mal then oneEco "crates.io" s!"MAL-2099-{50000 + k}" s!"pkg-guard-test-shrink-{k}"
    else oneEco "crates.io" s!"GHSA-2099-{10000 + k}" s!"pkg-guard-test-shrink-{k}"

def cratesZip (mal adv : Nat) : ByteArray :=
  zipOf (cratesRecords true 0 mal ++ cratesRecords false 0 adv)

def kevOf (n : Nat) : String :=
  let items := (List.range n).map fun i => s!"\{\"cveID\":\"CVE-2099-{100000 + i}\"}"
  s!"\{\"vulnerabilities\":[{",".intercalate items}]}"

def coverageSteps (c : Ctx) : IO Unit := do
  let f := c.fake
  let top := c.root / "coverage"
  let update (dir : System.FilePath) (extra : List String := []) (s := settings c "") : IO UInt32 :=
    Cli.main (["update", "--data", dir.toString, "--full"] ++ extra) (pure s) (pure (noHost c.root))
  let errorOf (dir : System.FilePath) : IO String := return strAt (← lastRun dir) ["error"]

  -- https only: plain http only to the loopback, where this fake server listens.
  let allowed := ["https://osv-vulnerabilities.storage.googleapis.com", "https://x/y?z",
    "http://127.0.0.1:8080", "http://127.0.0.1/a", "http://localhost:1/kev.json", "http://[::1]:9"]
  let refused := ["http://osv-vulnerabilities.storage.googleapis.com", "http://127.0.0.1@example.org/",
    "http://127.0.0.1.example.org/", "http://localhost:80x/", "http://localhost:/", "ftp://127.0.0.1/",
    "HTTPS://x", "", "127.0.0.1:8080"]
  check c "L: allowedUrl permits https/loopback http and refuses other schemes/hosts"
    (allowed.all Update.allowedUrl && !refused.any Update.allowedUrl)
  let plain := top / "plain"
  check c "L: plain http OSV or KEV source fails update naming https with no index"
    ((← update plain [] { settings c "" with base := "http://example.invalid" }) == 1 &&
     (← leanStatus plain) == ("failed", "failed") && ((← errorOf plain).splitOn "https").length > 1 &&
     !(← (plain / "index.tsv").pathExists) &&
     (← update plain [] { settings c "" with kevUrl := "http://example.invalid/kev.json" }) == 1 &&
     ((← errorOf plain).splitOn "https").length > 1)

  -- The shrink guard: a build that loses more than a tenth of a count of 1,000 or more.
  let dir := top / "shrink"
  let records : IO String := metaField dir ["sources", "crates.io", "records"]
  f.put "crates.io/all.zip" (cratesZip 1100 1100)
  check c "L: shrink guard baseline build (1100 records)" ((← update dir) == 0 && (← records) == "1100")
  let before ← readOr (dir / "index.tsv")
  let advBefore ← readOr (dir / "advisories.tsv")
  f.put "crates.io/all.zip" (cratesZip 850 1100)
  check c "L: >10% MAL record shrink fails, keeps files, and sets status failed"
    ((← update dir) == 1 &&
     ((← errorOf dir).splitOn "crates.io malicious-package records would shrink from 1100 to 850").length > 1 &&
     (← readOr (dir / "index.tsv")) == before && (← readOr (dir / "advisories.tsv")) == advBefore &&
     (← records) == "1100" && (← leanStatus dir) == ("failed", "failed"))
  f.put "crates.io/all.zip" (cratesZip 1100 850)
  check c "L: >10% advisory line shrink fails and keeps advisories"
    ((← update dir) == 1 && ((← errorOf dir).splitOn "advisory lines would shrink").length > 1 &&
     (← readOr (dir / "advisories.tsv")) == advBefore)
  f.put "crates.io/all.zip" (cratesZip 1000 1000)
  let tenPctOk := (← update dir) == 0 && (← records) == "1000"
  f.put "crates.io/all.zip" (cratesZip 850 1000)
  check c "L: <=10% drop passes; >10% drop requires --accept-shrink"
    (tenPctOk && (← update dir) == 1 && (← update dir ["--accept-shrink"]) == 0 && (← records) == "850")
  -- The KEV list: failed or shrunk KEV during --full must keep prior KEV count in index.meta.json.
  f.putText "kev/catalogue.json" (kevOf 1200)
  let kev1200 := (← update dir) == 0 && (← metaField dir ["kev", "cves"]) == "1200"
  let kevBefore ← readOr (dir / "kev.txt")
  f.failing.set ["kev/catalogue.json"]
  let kevFailPreserves := (← update dir) == 1 &&
    (← metaField dir ["kev", "cves"]) == "1200" && (← readOr (dir / "kev.txt")) == kevBefore
  f.failing.set []
  f.putText "kev/catalogue.json" kevCatalogue
  let kevShrink1 := (← update dir) == 1 &&
    ((← errorOf dir).splitOn "KEV CVEs would shrink from 1200 to 2").length > 1 &&
    (← metaField dir ["kev", "cves"]) == "1200" && (← readOr (dir / "kev.txt")) == kevBefore
  let kevShrink2 := (← update dir) == 1 &&
    ((← errorOf dir).splitOn "KEV CVEs would shrink from 1200 to 2").length > 1 &&
    (← metaField dir ["kev", "cves"]) == "1200" && (← readOr (dir / "kev.txt")) == kevBefore
  check c "L: KEV fail/shrink keeps prior KEV count across repeated --full runs; --accept-shrink takes it; audit rejects flag"
    (kev1200 && kevFailPreserves && kevShrink1 && kevShrink2 &&
     (← update dir ["--accept-shrink"]) == 0 && (← lines (dir / "kev.txt")).length == 2 &&
     (← Cli.main ["audit", "--accept-shrink"] (pure (settings c "")) (pure (noHost c.root))) == 2)
  f.put "crates.io/all.zip" (zipOf (oneEco "crates.io" "MAL-2099-0201" "pkg_guard_Test"))

  -- Unsupported lockfiles count as unread, and hold no finding open.
  let data := top / "audit"
  let projects := top / "projects"
  auditData data
  writeAt (projects / "js" / "package-lock.json") (npmLock ["pkg-guard-test-mal"])
  writeAt (projects / "js" / "yarn.lock") "# yarn lockfile v1\n"
  writeAt (projects / "js" / "pnpm-lock.yaml") "lockfileVersion: '9.0'\n"
  writeAt (projects / "py" / "requirements.txt") "pkg-guard-test-req==3.1.0\n"
  writeAt (projects / "rb" / "Gemfile.lock") "GEM\n"
  let audit := leanAudit c data [projects] (noHost top)
  let mode (k : String) : IO String := return strAt (← lastRun data) ["mode", k]
  let aud1 ← audit
  let r ← lastRun data
  let fs ← auditFindings data
  check c "L: unsupported lockfiles counted as unread alongside read lockfile findings"
    (aud1 == 0 && (← mode "unsupported") == "3" && (← mode "unread") == "3" &&
     (at? r ["lockfiles"]).compress == "5" &&
     ((← json (data / "audit.json")).getObjValD "unread").compress == "3" &&
     (findingAt fs (projects / "js").toString "package-lock.json" "pkg-guard-test-mal").isSome &&
     (findingAt fs (projects / "py").toString "requirements.txt" "pkg-guard-test-req").isSome)
  -- The malicious package upgraded away; the pin loosened to a range.
  writeAt (projects / "js" / "package-lock.json") (npmLock [])
  writeAt (projects / "py" / "requirements.txt") "# loose\n-r base.txt\npkg-guard-test-req>=3.1.0\n"
  let aud2 ← audit
  let fs ← auditFindings data
  check c "L: unpinned requirements.txt keeps its finding open; unsupported beside read closes fixed finding"
    (aud2 == 0 && (← mode "unsupported") == "4" && (← mode "unread") == "4" &&
     (findingAt fs (projects / "py").toString "requirements.txt" "pkg-guard-test-req").isSome &&
     (findingAt fs (projects / "js").toString "package-lock.json" "pkg-guard-test-mal").isNone &&
     (← mode "resolved") == "1")
  let one := top / "one"
  auditData one
  let oneCode ← leanAudit c one [projects / "js" / "yarn.lock"] (noHost top)
  let unreadItems := (← attentionItems one).filter (strAt · ["rule"] == Reads.ruleUnreadLockfiles)
  check c "L: single unsupported lockfile root emits one path-free attention item"
    (oneCode == 0 && strAt (← lastRun one) ["mode", "unsupported"] == "1" &&
     unreadItems.length == 1 && unreadItems.all fun i =>
       has (strAt i ["title"]) "could not read 1 lockfiles (1 of a format" && !has i.compress "/")

/-! ## N: the shims, the reads and the commands

The installed binary, run through its symlinks: `lake build` builds it first. -/

def binary : IO System.FilePath := do
  let p := (← IO.currentDir) / ".lake" / "build" / "bin" / "pkg-guard"
  unless ← p.pathExists do throw (IO.userError "no .lake/build/bin/pkg-guard: run lake build first")
  return p

structure Box where
  top : System.FilePath
  shims : System.FilePath
  real : System.FilePath
  xdg : System.FilePath
  data : System.FilePath
  mark : System.FilePath

def Box.env (b : Box) (extra : Array (String × Option String) := #[]) :
    Array (String × Option String) :=
  -- Only the box's own directories: a real npm on the host must never be reached.
  #[("PATH", some s!"{b.shims}:{b.real}"), ("HOME", some b.top.toString),
    ("XDG_DATA_HOME", some b.xdg.toString), ("XDG_CONFIG_HOME", none),
    ("MARK", some b.mark.toString), ("PKG_GUARD_TEST", none),
    ("PKG_GUARD_NO_COOLDOWN", none), ("npm_config_before", none),
    ("NPM_CONFIG_BEFORE", none), ("npm_config_userconfig", none),
    ("NPM_CONFIG_USERCONFIG", none), ("npm_config_globalconfig", none),
    ("NPM_CONFIG_GLOBALCONFIG", none), ("npm_config_registry", none),
    ("NPM_CONFIG_REGISTRY", none), ("PIP_UPLOADED_PRIOR_TO", none),
    ("PIP_CONFIG_FILE", none), ("PIP_NO_INDEX", none), ("PIP_FIND_LINKS", none),
    ("PIP_INDEX_URL", none), ("PIP_EXTRA_INDEX_URL", none), ("VIRTUAL_ENV", none),
    ("UV_EXCLUDE_NEWER", none), ("UV_CONFIG_FILE", none), ("UV_NO_CONFIG", none),
    ("UV_NO_INDEX", none), ("UV_FIND_LINKS", none), ("UV_INDEX_URL", none),
    ("UV_EXTRA_INDEX_URL", none), ("UV_DEFAULT_INDEX", none), ("UV_INDEX", none)] ++ extra

def Box.run (b : Box) (tool : String) (args : List String)
    (extra : Array (String × Option String) := #[]) (cwd : Option System.FilePath := none) :
    IO (UInt32 × String) := do
  let out ← IO.Process.output { cmd := (b.shims / tool).toString, args := args.toArray, env := b.env extra,
                                cwd := some (cwd.getD b.top) }
  return (out.exitCode, out.stdout ++ out.stderr)

def Box.ran (b : Box) : IO Nat := do
  if ← b.mark.pathExists then return (← lines b.mark).length else return 0

def newBox (top : System.FilePath) : IO Box := do
  let b : Box := { top, shims := top / "shims", real := top / "real", xdg := top / "xdg",
                   data := top / "xdg" / "pkg-guard", mark := top / "ran" }
  IO.FS.createDirAll b.real
  IO.FS.createDirAll b.data
  for tool in Shim.tools do
    IO.FS.writeFile (b.real / tool) "#!/bin/sh\necho \"$0 $*\" >> \"$MARK\"\n"
    IO.setAccessRights (b.real / tool) { user := { read := true, write := true, execution := true } }
  return b

def metaAt (updated : String) : String :=
  s!"\{\"format\":2,\"updated\":\"{updated}\",\"index\":\{\"entries\":1,\"records\":1,\"keys\":1},\"sources\":\{}}"

def shimSteps (c : Ctx) : IO Unit := do
  let bin ← binary
  let b ← newBox (c.root / "shims")
  let o1 ← IO.Process.output { cmd := bin.toString, args := #["shims", "install", "--dir", b.shims.toString], env := b.env }
  let o2 ← IO.Process.output { cmd := bin.toString, args := #["shims", "install", "--dir", b.shims.toString], env := b.env }
  check c "N: shims install creates symlinks and replaces them idempotently"
    (o1.exitCode == 0 && o2.exitCode == 0 && has o1.stdout "shims npm, pip, pip3, uv, cargo in" &&
     has o1.stdout s!"export PATH=\"{b.shims}:$PATH\"")
  let o ← IO.Process.output { cmd := bin.toString, args := #["--version"], env := b.env }
  let git (args : Array String) : IO (Option String) := do
    let out ← IO.Process.output { cmd := "git", args := #["--no-optional-locks"] ++ args }
    return if out.exitCode == 0 then some out.stdout.trimAscii.toString else none
  let commit ← match ← git #["rev-parse", "--short", "HEAD"] with
    | some head => pure (if (← git #["status", "--porcelain", "--untracked-files=no"]) == some "" then head
        else s!"{head}-dirty")
    | none => pure "unknown"
  check c "N: --version names the release and commit built"
    (o.exitCode == 0 && o.stdout == s!"pkg-guard {Store.release}+{commit}\n" &&
      Store.version == s!"{Store.release}+{commit}")
  let refuse := b.top / "refuse"
  IO.FS.createDirAll refuse
  IO.FS.writeFile (refuse / "npm") "not a shim"
  let o ← IO.Process.output { cmd := bin.toString, args := #["shims", "install", "--dir", refuse.toString], env := b.env }
  check c "N: shims install refuses a file it did not write"
    (o.exitCode == 1 && has o.stderr "exists and is not a pkg-guard shim; not replaced" &&
      (← IO.FS.readFile (refuse / "npm")) == "not a shim")

  -- No index: a warning, and the real tool runs; non-install skips check.
  let (code1, out1) ← b.run "npm" ["install", "pkg-guard-test-bad@1.0.0"]
  let (code2, _) ← b.run "npm" ["run", "build"]
  check c "N: missing index fails open and non-install skips check"
    (code1 == 0 && code2 == 0 && (← b.ran) == 2 &&
     has out1 "no malicious-package index (run pkg-guard update); npm install not checked")

  -- An index (sorted by key, as `update` writes it): a block on a match, and nothing else.
  IO.FS.writeFile (b.data / "index.tsv")
    ("crates.io/pkg-guard-test-crate\tMAL-2099-0003\t{\"ranges\":[{\"type\":\"SEMVER\",\"events\":[{\"introduced\":\"0\"},{\"fixed\":\"2.0.0\"}]}]}\n" ++
     "npm/pkg-guard-test-bad\tMAL-2099-0001\t{\"versions\":[\"1.0.0\"]}\n" ++
     "pypi/pkg-guard-test-py\tMAL-2099-0002\t{\"all\":true}\n")
  IO.FS.writeFile (b.data / "index.meta.json") (metaAt (← Time.now).format)
  let (cExact, oExact) ← b.run "npm" ["install", "pkg-guard-test-bad@1.0.0"]
  let ranAfterExact ← b.ran
  let (cSafe, _) ← b.run "npm" ["install", "pkg-guard-test-bad@1.0.1"]
  let ranAfterSafe ← b.ran
  let (cUnp, oUnp) ← b.run "npm" ["install", "pkg-guard-test-bad"]
  check c "N: npm shim blocks exact/unpinned matches and runs safe versions"
    (cExact == 1 && ranAfterExact == 2 &&
     has oExact "is a known-malicious npm package (MAL-2099-0001)" &&
     has oExact "npm was not run; nothing was downloaded." &&
     cSafe == 0 && ranAfterSafe == 3 &&
     cUnp == 1 && has oUnp "the version to install is not pinned" &&
     has oUnp "  MAL-2099-0001: versions 1.0.0")
  let (cPip, _) ← b.run "pip" ["install", "Pkg_Guard.Test-Py==3.0"]
  let (cCargoHit, oCargoHit) ← b.run "cargo" ["install", "pkg-guard-test-crate", "--version", "1.5.0"]
  let (cCargoOk, _) ← b.run "cargo" ["install", "pkg-guard-test-crate@2.0.0"]
  let (cAgain, oAgain) ← b.run "npm" ["install", "pkg-guard-test-bad@1.0.0"]
    #[("PKG_GUARD_TEST", some "1")]
  check c "N: pip normalization, cargo range hit/miss, and repeated block"
    (cPip == 1 && cCargoHit == 1 && has oCargoHit "MAL-2099-0003" &&
     cCargoOk == 0 && cAgain == 1 && has oAgain "finding pkg-")

  -- Real-binary `lookup` (match exits 1, miss exits 0, unknown ecosystem exits 2).
  let lHit ← IO.Process.output { cmd := bin.toString, args := #["lookup", "--data", b.data.toString, "npm", "pkg-guard-test-bad"] }
  let lMiss ← IO.Process.output { cmd := bin.toString, args := #["lookup", "--data", b.data.toString, "npm", "pkg-guard-test-missing"] }
  let lBadEco ← IO.Process.output { cmd := bin.toString, args := #["lookup", "--data", b.data.toString, "ruby", "pkg-guard-test-bad"] }
  check c "N: real-binary lookup exits 1 on match, 0 on miss, and 2 on unknown ecosystem"
    (lHit.exitCode == 1 && has lHit.stdout "MAL-2099-0001" &&
     lMiss.exitCode == 0 && has lMiss.stdout "\"matches\":[]" &&
     lBadEco.exitCode == 2 && has lBadEco.stderr "unknown ecosystem")

  -- The findings: attention, process_uid, fact_key, and no label from PKG_GUARD_TEST.
  let f ← Reads.readFold (Events.eventsPath b.data)
  let xs := Reads.installs f
  let items ← attentionItems b.data
  check c "N: four findings (one x2), process_uid, fact_key, and PKG_GUARD_TEST labels nothing"
    (xs.length == 4 && xs.any (·.count == 2) && xs.all (·.processUid.length == 36) &&
     xs.all (·.label.isEmpty) && items.length == 4 &&
     items.all (fun i => strAt i ["rule"] == Audit.ruleMalicious && !(strAt i ["next_step"]).isEmpty &&
       has (at? i ["entities"]).compress "\"process\"") &&
     items.any (fun i => strAt i ["fact_key"] == "npm/pkg-guard-test-bad@1.0.0"))

  -- The marker only an acceptance harness writes.
  IO.FS.writeFile (b.data / "test-records") "MAL-2099-0002\n"
  let (code, _) ← b.run "pip" ["install", "pkg-guard-test-py"]
  let f ← Reads.readFold (Events.eventsPath b.data)
  check c "N: test-records labels only listed synthetic records"
    (code == 1 &&
     (Reads.installs f).any (fun r => r.malIds == ["MAL-2099-0002"] && r.label == Safehouse.Ocsf.Label.test) &&
     (Reads.installs f).all (fun r => r.malIds == ["MAL-2099-0002"] || r.label.isEmpty))

  -- accept and reopen (including double-accept, bad reason, and unknown uid refusals).
  let some x := xs.head? | check c "N: a finding to accept" false
  let cli (args : List String) : IO UInt32 :=
    Cli.main (args.take 1 ++ ["--data", b.data.toString] ++ args.drop 1) (pure (settings c "")) (pure (noHost c.root))
  let accOk := (← cli ["accept", "--reason", "synthetic", x.uid]) == 0
  let accDup := (← cli ["accept", x.uid]) == 1
  let fAcc ← Reads.readFold (Events.eventsPath b.data)
  let badReason := (← cli ["accept", "--reason", "two\nlines", x.uid]) == 1
  let reopenOk := (← cli ["reopen", x.uid]) == 0
  let fReopen ← Reads.readFold (Events.eventsPath b.data)
  let missingUid := (← cli ["reopen", "pkg-00000000000000000000000000000000"]) == 1
  check c "N: accept/reopen lifecycle and invalid-input refusals"
    (accOk && accDup && badReason && reopenOk && missingUid &&
     (fAcc.records.get? x.uid).any (fun r => r.status == 3 && r.comment == "synthetic") &&
     (fReopen.records.get? x.uid).any (·.status == 1))

  -- The index older than 7 days: a warning, an item, a waiting status and a signal over.
  let old := ({ (← Time.now) with secs := (← Time.now).secs - 8 * 86400 } : Time).format
  IO.FS.writeFile (b.data / "index.meta.json") (metaAt old)
  let (_, out) ← b.run "npm" ["install", "pkg-guard-test-fine@1.0.0"]
  let items ← attentionItems b.data
  let st := Reads.status (← Reads.seen b.data) [← Reads.readFold (Events.eventsPath b.data)]
  let today := ((← Time.now).format.take 10).toString
  check c "N: stale index warns, raises attention item, degrades status, and counts today's rules"
    (has out "older than 7 days (run pkg-guard update)" &&
     items.any (strAt · ["rule"] == Reads.ruleIndexStale) &&
     st.own == .waiting && st.state == .degraded &&
     st.waiting.any (·.what == "malicious-package index older than 7 days") &&
     (st.coverage.getD #[]).any (fun s => s.name == "index_age" && s.over) &&
     (Lean.fromJson? (α := Safehouse.Status.Batch) (Lean.toJson st)).isOk &&
     (st.ruleCounts.getD #[]).any (fun r => r.rule == Audit.ruleMalicious && r.day == today))

  -- A run still running two hours on died; run records stay bounded to 100 a kind.
  IO.FS.createDirAll (b.data / "runs")
  let started := ({ (← Time.now) with secs := (← Time.now).secs - 3 * 3600 } : Time)
  IO.FS.writeFile (b.data / "runs" / s!"{started.runId}-audit.json")
    s!"\{\"id\":\"{started.runId}-audit\",\"started\":\"{started.format}\",\"finished\":null,\"outcome\":\"running\",\"cost_usd\":null,\"record\":\"x\",\"kind\":\"audit\"}"
  let staleStatus ← leanStatus b.data
  let staleRec := (Reads.status (← Reads.seen b.data) []).lastRun.map (·.record)
  for i in List.range 105 do
    let t := ({ started with secs := started.secs - 86400 - i } : Time)
    IO.FS.writeFile (b.data / "runs" / s!"{t.runId}-audit.json") "{}"
  Reads.pruneRuns b.data
  check c "N: 3h running record reads failed with file path, and pruneRuns caps at 100"
    (staleStatus == ("failed", "failed") &&
     staleRec == some (b.data / "runs" / s!"{started.runId}-audit.json").toString &&
     (← (b.data / "runs").readDir).size == 100)

  -- No real tool after the shims.
  IO.FS.removeFile (b.real / "npm")
  let (code, out) ← b.run "npm" ["install", "x"]
  check c "N: no real tool exits 127" (code == 127 && has out "no npm found on PATH after the pkg-guard shims")

def lockOf (pkgs : List (String × Option String)) : String :=
  let entry : String × Option String → String
    | (n, some v) => s!",\"node_modules/{n}\":\{\"version\":\"{v}\"}"
    | (n, none) => s!",\"node_modules/{n}\":\{\"resolved\":\"https://h.invalid/{n}.tgz\"}"
  s!"\{\"lockfileVersion\":3,\"packages\":\{\"\":\{\"name\":\"app\"}{String.join (pkgs.map entry)}}}"

def formSteps (c : Ctx) : IO Unit := do
  let bin ← binary
  let b ← newBox (c.root / "forms")
  let o ← IO.Process.output { cmd := bin.toString, args := #["shims", "install", "--dir", b.shims.toString], env := b.env }
  if o.exitCode != 0 then throw (IO.userError s!"T: shims install failed: {o.stderr}")
  IO.FS.writeFile (b.data / "index.tsv")
    ("npm/pkg-guard-test-all\tMAL-2099-0004\t{\"all\":true}\n" ++
     "npm/pkg-guard-test-bad\tMAL-2099-0001\t{\"versions\":[\"1.0.0\"]}\n" ++
     "pypi/pkg-guard-test-py\tMAL-2099-0002\t{\"all\":true}\n")
  IO.FS.writeFile (b.data / "index.meta.json") (metaAt (← Time.now).format)
  let blocked (out : String) (id : String) : Bool := has out s!"({id})" || has out s!"  {id}: "
  let mut ran := 0
  let runs (code : UInt32) (n : Nat) : IO Bool := do
    return code == 0 && (← b.ran) == n

  writeAt (b.top / "req.txt") "# deps\n--index-url https://h.invalid/simple\nflask==3.0.0 # web\npkg-guard-test-py==1.0 \\\n    --hash=sha256:00\n"
  writeAt (b.top / "reqs" / "outer.txt") "-r nested/inner.txt\n"
  writeAt (b.top / "reqs" / "nested" / "inner.txt") "pkg-guard-test-py>=1\n"
  writeAt (b.top / "py" / "pyproject.toml") "[project]\nname = \"app\"\ndependencies = [\"pkg-guard-test-py\"]\n"
  writeAt (b.top / "clean.txt") "pkg-guard-test-fine==1.0\n"
  let (c1, o1) ← b.run "pip" ["install", "-r", "req.txt"]
  let (c2, o2) ← b.run "pip" ["install", "--requirement=reqs/outer.txt"]
  let (c3, o3) ← b.run "uv" ["pip", "install", "-r", "req.txt"]
  let (c4, o4) ← b.run "uv" ["--directory", "py", "pip", "install", "-r", "pyproject.toml"]
  let (c5, _) ← b.run "pip" ["install", "-r", "clean.txt"]
  check c "T: pip/uv -r, nested --requirement=, --directory pyproject.toml block; clean runs"
    (c1 == 1 && blocked o1 "MAL-2099-0002" && c2 == 1 && blocked o2 "MAL-2099-0002" &&
     c3 == 1 && blocked o3 "MAL-2099-0002" && c4 == 1 && blocked o4 "MAL-2099-0002" &&
     (← runs c5 (ran + 1)))
  ran := ran + 1

  writeAt (b.top / "app1" / "package.json") "{\"name\":\"app\",\"dependencies\":{\"pkg-guard-test-bad\":\"1.0.0\"}}"
  IO.FS.createDirAll (b.top / "app1" / "src")
  let (cb1, ob1) ← b.run "npm" ["install"] (cwd := some (b.top / "app1" / "src"))
  writeAt (b.top / "app2" / "package.json") "{\"name\":\"app\",\"dependencies\":{\"pkg-guard-test-dep\":\"^2\"}}"
  writeAt (b.top / "app2" / "package-lock.json")
    (lockOf [("pkg-guard-test-dep", some "2.0.0"), ("pkg-guard-test-bad", some "1.0.0")])
  let (cb2, ob2) ← b.run "npm" ["ci"] (cwd := some (b.top / "app2"))
  writeAt (b.top / "app2" / "package-lock.json")
    (lockOf [("pkg-guard-test-dep", some "2.0.0"), ("pkg-guard-test-bad", some "1.0.1")])
  let (cb3, _) ← b.run "npm" ["ci"] (cwd := some (b.top / "app2"))
  let cb3Ran ← runs cb3 (ran + 1)
  ran := ran + 1
  writeAt (b.top / "app2" / "package-lock.json") (lockOf [("pkg-guard-test-all", none)])
  let (cb4, ob4) ← b.run "npm" ["ci", "--prefix", (b.top / "app2").toString]
  check c "T: bare npm install from subfolder, npm ci lockfile pins/safe/versionless tarball"
    (cb1 == 1 && blocked ob1 "MAL-2099-0001" &&
     cb2 == 1 && blocked ob2 "MAL-2099-0001" && !has ob2 "not pinned" &&
     cb3Ran && cb4 == 1 && blocked ob4 "MAL-2099-0004")

  let (cu, ou) ← b.run "npm" ["install", "https://h.invalid/x.tgz", "git+https://h.invalid/r.git", "github:u/r"]
  let cuRan ← runs cu (ran + 1)
  ran := ran + 1
  let (cn1, on1) ← b.run "npm" ["install", "pkg-guard-test-bad@https://t:k@h.invalid/x.tgz"]
  let (cn2, on2) ← b.run "pip" ["install", "pkg-guard-test-py @ https://h.invalid/x.whl"]
  let (cn3, on3) ← b.run "npm" ["install", "pkg-guard.test@npm:pkg-guard-test-bad@1.0.0"]
  check c "T: nameless URL/git/github sources warn and run; name@url, name @ url, dotted alias block without leaking URL"
    (cuRan && has ou "npm install: 3 source(s) not checked: a URL, git or archive source" &&
     cn1 == 1 && has on1 "not pinned" && !has on1 "h.invalid" &&
     cn2 == 1 && blocked on2 "MAL-2099-0002" && cn3 == 1 && blocked on3 "MAL-2099-0001")

  let ln (target link : System.FilePath) : IO Unit := do
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
  writeAt (b.top / "sym" / "sub" / "real.txt") "-r base.txt\n"
  writeAt (b.top / "sym" / "sub" / "base.txt") "pkg-guard-test-fine==1.0\n"
  writeAt (b.top / "sym" / "base.txt") "pkg-guard-test-py==1.0\n"
  ln "sub/real.txt" (b.top / "sym" / "requirements.txt")
  let (cs1, os1) ← b.run "pip" ["install", "-r", "requirements.txt"] (cwd := some (b.top / "sym"))
  writeAt (b.top / "dots" / "decoy" / "sub" / "x") ""
  writeAt (b.top / "dots" / "decoy" / "base.txt") "pkg-guard-test-fine==1.0\n"
  writeAt (b.top / "dots" / "base.txt") "pkg-guard-test-py==1.0\n"
  writeAt (b.top / "dots" / "top.txt") "-r link/../base.txt\n"
  ln "decoy/sub" (b.top / "dots" / "link")
  let (cs2, os2) ← b.run "pip" ["install", "-r", "top.txt"] (cwd := some (b.top / "dots"))
  check c "T: linked nested -r and link/../ follow pip and uv folder resolution"
    (cs1 == 1 && blocked os1 "MAL-2099-0002" && cs2 == 1 && blocked os2 "MAL-2099-0002")

  writeAt (b.top / "bom.txt") "\uFEFFpkg-guard-test-py==1.0\n"
  writeAt (b.top / "comment.txt") "# deps \\\npkg-guard-test-py==1.0\n"
  writeAt (b.top / "abbrev.txt") "--requirem reqs/nested/inner.txt\n"
  writeAt (b.top / "r1" / "cont.txt") "flask==3.0.0 # note \\\npkg-guard-test-py==1.0\n"
  writeAt (b.top / "r1" / "cr.txt") "# deps\rpkg-guard-test-py==1.0\n"
  writeAt (b.top / "r1" / "ff.txt") "flask==3.0.0 # web\x0cpkg-guard-test-py==1.0\n"
  writeAt (b.top / "r1" / "my reqs.txt") "pkg-guard-test-py==1.0\n"
  writeAt (b.top / "r1" / "dq.txt") "-r \"my reqs.txt\"\n"
  writeAt (b.top / "r1" / "sq.txt") "--requirement='my reqs.txt'\n"
  writeAt (b.top / "r1" / "esc.txt") "-r my\\ reqs.txt\n"
  writeAt (b.top / "r1" / "eq.txt") "-r=cr.txt\n"
  let mut reqFormsOk := true
  for (dir, file) in [(b.top, "bom.txt"), (b.top, "comment.txt"), (b.top, "abbrev.txt"),
      (b.top / "r1", "cont.txt"), (b.top / "r1", "cr.txt"), (b.top / "r1", "ff.txt"),
      (b.top / "r1", "dq.txt"), (b.top / "r1", "sq.txt"), (b.top / "r1", "esc.txt"),
      (b.top / "r1", "eq.txt")] do
    let (code, out) ← b.run "pip" ["install", "-r", file] (cwd := some dir)
    unless code == 1 && blocked out "MAL-2099-0002" do
      IO.println s!"     failed requirement form: {file}"
      reqFormsOk := false
  let (cuv1, ouv1) ← b.run "uv" ["pip", "install", "-r=cr.txt"] (cwd := some (b.top / "r1"))
  let (cuv2, ouv2) ← b.run "uv" ["add", "-r=cr.txt"] (cwd := some (b.top / "r1"))
  check c "T: BOM, comment-continuation, abbreviations, CR/FF breaks, shlex quotes, and uv -r=FILE all block"
    (reqFormsOk && cuv1 == 1 && blocked ouv1 "MAL-2099-0002" && cuv2 == 1 && blocked ouv2 "MAL-2099-0002")

  writeAt (b.top / "r1" / "edit.txt") "-e \"github:u/r\"\n"
  let (code, out) ← b.run "pip" ["install", "-r", "edit.txt"] (cwd := some (b.top / "r1"))
  check c "T: quoted -e source runs, warned"
    ((← runs code (ran + 1)) && has out "pip install: 1 source(s) not checked")
  ran := ran + 1

  writeAt (b.top / "r1" / "shared.txt") "-r dep.txt\n"
  writeAt (b.top / "r1" / "a" / "dep.txt") "pkg-guard-test-fine==1.0\n"
  writeAt (b.top / "r1" / "b" / "dep.txt") "pkg-guard-test-py==1.0\n"
  ln "../shared.txt" (b.top / "r1" / "a" / "link.txt")
  ln "../shared.txt" (b.top / "r1" / "a" / "link.toml")
  ln "../shared.txt" (b.top / "r1" / "b" / "link.txt")
  writeAt (b.top / "r1" / "two.txt") "-r a/link.txt\n-r b/link.txt\n"
  writeAt (b.top / "r1" / "toml.txt") "-r a/link.toml\n-r b/link.txt\n"
  let (ct1, ot1) ← b.run "pip" ["install", "-r", "two.txt"] (cwd := some (b.top / "r1"))
  let (ct2, ot2) ← b.run "pip" ["install", "-r", "toml.txt"] (cwd := some (b.top / "r1"))
  writeAt (b.top / "r1" / "loop" / "loop.txt")
    (String.join ((List.range 8).map fun i => s!"-r d{i}/loop.txt\n"))
  for i in List.range 8 do ln "." (b.top / "r1" / "loop" / s!"d{i}")
  let (cloop, oloop) ← b.run "pip" ["install", "-r", "loop.txt"] (cwd := some (b.top / "r1" / "loop"))
  let loopRan ← runs cloop (ran + 1)
  ran := ran + 1
  check c "T: shared symlink read per folder/mode; cyclic includes stop at 256-file cap"
    (ct1 == 1 && blocked ot1 "MAL-2099-0002" && ct2 == 1 && blocked ot2 "MAL-2099-0002" &&
     loopRan && has oloop "loop.txt was not read")

  writeAt (b.top / "r1" / "run" / "req.txt") "pkg-guard-test-py==1.0\n"
  IO.FS.createDirAll (b.top / "r1" / "run" / "sub")
  let (cd1, od1) ← b.run "uv" ["run", "--with-requirements", "req.txt", "make", "--directory", "sub"]
    (cwd := some (b.top / "r1" / "run"))
  let (cd2, od2) ← b.run "uv" ["tool", "run", "--with-requirements", "req.txt", "tool", "--directory", "sub"]
    (cwd := some (b.top / "r1" / "run"))
  check c "T: uv run/tool run ignore wrapped command's --directory"
    (cd1 == 1 && blocked od1 "MAL-2099-0002" && cd2 == 1 && blocked od2 "MAL-2099-0002")

  writeAt (b.top / "app3" / "package.json") "{\"name\":\"app\",\"dependencies\":{\"pkg-guard-test-bad\":\"1.0.0\"}}"
  writeAt (b.top / "app3" / "package-lock.json") (lockOf [("pkg-guard-test-bad", some "1.0.1")])
  let (cp1, op1) ← b.run "npm" ["install"] (cwd := some (b.top / "app3"))
  writeAt (b.top / "app3" / "package-lock.json") (lockOf [("x/node_modules/pkg-guard-test-bad", some "1.0.1")])
  let (cp2, op2) ← b.run "npm" ["install"] (cwd := some (b.top / "app3"))
  let app (dir lock deps : String) : IO (UInt32 × String) := do
    writeAt (b.top / "r1" / dir / "package.json") s!"\{\"name\":\"app\",\"dependencies\":\{{deps}}}"
    writeAt (b.top / "r1" / dir / "package-lock.json") lock
    b.run "npm" ["install"] (cwd := some (b.top / "r1" / dir))
  let lock3 (entry : String) : String := s!"\{\"lockfileVersion\":3,\"packages\":\{\"\":\{},{entry}}}"
  let (cp3, op3) ← app "link" (lock3 "\"node_modules/pkg-guard-test-bad\":{\"version\":\"1.0.0\",\"link\":true}")
    "\"pkg-guard-test-bad\":\"1.0.0\""
  let (cp4, op4) ← app "alias" (lock3 "\"node_modules/foo\":{\"version\":\"1.0.0\"}")
    "\"foo\":\"npm:pkg-guard-test-bad@1.0.0\""
  let (cp5, op5) ← app "url" (lock3 "\"node_modules/pkg-guard-test-bad\":{\"version\":\"1.0.1\"}")
    "\"pkg-guard-test-bad\":\"https://h.invalid/x.tgz\""
  let (cp6, op6) ← app "deep" ("{\"packages\":" ++ String.ofList (List.replicate 100000 '[') ++ "}")
    "\"pkg-guard-test-fine\":\"1.0.0\""
  let cp6Ran ← runs cp6 (ran + 1)
  ran := ran + 1
  check c "T: package.json overrides over lockfile (version, nested, link, alias, URL) and deep lockfile cap"
    (cp1 == 1 && blocked op1 "MAL-2099-0001" && cp2 == 1 && blocked op2 "MAL-2099-0001" &&
     cp3 == 1 && blocked op3 "MAL-2099-0001" && cp4 == 1 && blocked op4 "MAL-2099-0001" &&
     cp5 == 1 && has op5 "not pinned" && !has op5 "h.invalid" &&
     cp6Ran && has op6 "package-lock.json was not read")

  let (cm, om) ← b.run "pip" ["install", "-r", "missing.txt"]
  let cmRan ← runs cm (ran + 1)
  ran := ran + 1
  let fifo := b.top / "fifo.txt"
  let _ ← IO.Process.output { cmd := "mkfifo", args := #[fifo.toString] }
  let (cf, of_) ← b.run "pip" ["install", "-r", fifo.toString]
  let cfRan ← runs cf (ran + 1)
  ran := ran + 1
  check c "T: missing requirement file and FIFO fail open without blocking"
    (cmRan && has om "missing.txt was not read" && cfRan && has of_ "fifo.txt was not read")

  let data := c.root / "forms-audit"
  let projects := data / "projects"
  auditData data
  writeAt (projects / "tgz" / "package-lock.json") (lockOf [("pkg-guard-test-mal", none)])
  check c "T: versionless lockfile entry produces High audit finding"
    ((← leanAudit c data [projects] (noHost data)) == 0 &&
     (findingAt (← auditFindings data) (projects / "tgz").toString "package-lock.json" "pkg-guard-test-mal").any
       fun f => (f.getObjValD "severity_id").compress == "4")

/-! ## O: the logs rotate -/

def rotationSteps (c : Ctx) : IO Unit := do
  let dir := c.root / "rotation"
  IO.FS.createDirAll dir
  let log := Events.eventsPath dir
  let p (name : String) : Shim.Pkg :=
    { tool := "npm", command := "install", eco := .npm, name, requested := "1.0.0", kind := .version,
      malIds := ["MAL-2099-0001"] }
  let self : Shim.Self := { pid := 1, processUid := none, hostname := "box" }
  let mut t ← Time.now
  -- Room for twelve events: four findings' kept lines and a rotation every few appends.
  let oneSize := (Shim.blocked self "00000000-0000-7000-8000-00" (p "pkg-guard-test-0") t false).compress.utf8ByteSize + 1
  let cap := 12 * oneSize
  for i in List.range 40 do
    t := { t with secs := t.secs + 1 }
    Events.append log [Shim.blocked self s!"00000000-0000-7000-8000-{i}" (p s!"pkg-guard-test-{i % 4}") t false] (cap := cap)
  let accepted := (p "pkg-guard-test-0").uid
  let f ← Reads.readFold log
  let e ← IO.ofExcept ((Events.statusUpdate ((f.records.get? accepted).get!).statusLine.2 .suppressed "ok"
    "00000000-0000-7000-8000-x" t).mapError IO.userError)
  Events.append log [e] (cap := cap)
  let before := (Reads.installs (← Reads.readFold log)).map fun r => (r.uid, r.status, r.lastSeen, r.count)
  let kept := Events.kept (Events.fold (← Events.readLog log))
  check c "O: log rotates with 0600 lockfile, compaction check passes, and <= log_keep_files archives"
    ((← (Safehouse.LogCap.rotated log 1).pathExists) &&
     (← modeOf (Events.lockPath log)) == "600" &&
     (← Safehouse.LogCap.checkCompaction log cap kept).isNone && !kept.isEmpty &&
     !(← (Safehouse.LogCap.rotated log (Safehouse.logKeepFiles + 1)).pathExists))
  -- Every rotated file gone: the live file alone keeps each finding's state, count (10), and closed_at.
  for n in List.range Safehouse.logKeepFiles do
    let r := Safehouse.LogCap.rotated log (n + 1)
    if ← r.pathExists then IO.FS.removeFile r
  let afterInstalls := Reads.installs (← Reads.readFold log)
  let after := afterInstalls.map fun r => (r.uid, r.status, r.lastSeen, r.count)
  check c "O: live file preserves all 4 findings, counts (10), accepted status, and closed_at after archive removal"
    (before == after && before.length == 4 && afterInstalls.all (·.count == 10) &&
     afterInstalls.any fun r => r.uid == accepted && r.status == 3 && !r.closedAt.isEmpty)
  -- Spin-rotate guard: many distinct findings exceeding cap stay bounded <= cap.
  let spinLog := dir / "spin.jsonl"
  let tightCap := 4 * oneSize
  for i in List.range 20 do
    let pk := p s!"pkg-guard-test-spin-{i}"
    let ts : Time := { t with secs := t.secs + i }
    Events.append spinLog
      [Shim.blocked self s!"00000000-0000-7000-8000-0000000002{i}" pk ts false] (cap := tightCap)
  check c "O: spin-rotate guard keeps live log <= cap" ((← spinLog.metadata).byteSize.toNat ≤ tightCap)

/-! ## Hostile input -/

def hostileSteps (c : Ctx) : IO Unit := do
  let top := c.root / "hostile"
  -- Each would overflow the stack or split a line before; each is now one unread lockfile.
  let deep := String.ofList (List.replicate 100000 '[')
  let data := top / "audit"
  let projects := top / "projects"
  auditData data
  writeAt (projects / "ok" / "package-lock.json") (npmLock ["pkg-guard-test-mal"])
  writeAt (projects / "json" / "package-lock.json")
    ("{\"lockfileVersion\":3,\"packages\":{\"node_modules/x\":{\"version\":" ++ deep ++ "}}}")
  writeAt (projects / "toml" / "Cargo.lock") ("version = 4\nx = " ++ deep ++ "\n")
  writeAt (projects / "uv" / "uv.lock") ("version = 1\nx = \"\"\" \" \"\"\"\ny = " ++ deep ++ "\n")
  writeAt (projects / "tab" / "package-lock.json") (npmLock ["pkg-guard-test-mal\\tx"])
  writeAt (projects / "bidi" / "requirements.txt") "pkg-guard-test-req==3.1.0‮\n"
  writeAt (projects / "long" / "requirements.txt")
    ("pkg-guard-test-req==" ++ String.ofList (List.replicate 257 '1') ++ "\n")
  check c "M: the audit of hostile lockfiles exits 0" ((← leanAudit c data [projects] (noHost top)) == 0)
  let r ← lastRun data
  check c "M: six hostile lockfiles unread, one read"
    (strAt r ["mode", "unread"] == "6" && (at? r ["lockfiles"]).compress == "7")
  check c "M: the read lockfile's finding"
    ((findingAt (← auditFindings data) (projects / "ok").toString "package-lock.json"
      "pkg-guard-test-mal").isSome)
  -- A long version no longer recurses once per character.
  let long := String.ofList (List.replicate 1000000 'a')
  let dots := String.intercalate "." (List.replicate 300000 "a")
  check c "M: a million-character version parses"
    ((SemVer.parse ("1.0.0-" ++ dots)).pre.length == 300000 &&
      (match Pep440.parse (dots ++ long) with | .legacy _ => true | .std _ => false))
  -- An OSV record whose name or ID holds a tab or a newline writes no line.
  let dir := top / "update"
  c.fake.put "crates.io/all.zip" (zipOf (oneEco "crates.io" "MAL-2099-0201" "pkg_guard_Test" ++
    oneEco "crates.io" "MAL-2099-0202" "pkg_guard_tab\\tx" ++ oneEco "crates.io" "MAL-2099-0203\\nx" "pkg_guard_nl" ++
    oneEco "crates.io" "MAL-2099-0204" "pkg_guard_bidi\\u202e"))
  check c "M: update" ((← Cli.main ["update", "--data", dir.toString, "--full"] (pure (settings c ""))
    (pure (noHost c.root))) == 0)
  let ls ← lines (dir / "index.tsv")
  let has (id : String) : Bool := ls.any fun l => (l.splitOn id).length > 1
  check c "M: only the clean record's line, three fields each"
    (has "MAL-2099-0201" && !has "MAL-2099-0202" && !has "MAL-2099-0203" && !has "MAL-2099-0204" &&
      ls.all fun l => (l.splitOn "\t").length == 3)
  c.fake.put "crates.io/all.zip" (zipOf (oneEco "crates.io" "MAL-2099-0201" "pkg_guard_Test"))

/-! ## P: the shipped unit

The update unit's lines, run as a oneshot service runs them with the built binary in place of
`%h/.local/bin/pkg-guard`: in order, stopping at the first failure not marked `-`. A scratch
HOME and a PATH of one empty directory keep the audit's host sources off this machine. -/

/-- One `ExecStart=` of a unit: its argv and whether systemd ignores its failure (a `-`). -/
def unitLines (path : System.FilePath) : IO (List (List String × Bool)) := do
  return (← lines path).filterMap fun l =>
    let l := l.trimAscii.toString
    if l.startsWith "ExecStart=" then
      let cmd := (l.drop "ExecStart=".length).toString
      let ignore := cmd.startsWith "-"
      let cmd := if ignore then (cmd.drop 1).toString else cmd
      some ((cmd.splitOn " ").filter (!·.isEmpty), ignore)
    else none

def unitSteps (c : Ctx) : IO Unit := do
  let bin ← binary
  let top := c.root / "unit"
  let home := top / "home"
  let config := top / "config"
  let data := home / ".local" / "share" / "pkg-guard"
  IO.FS.createDirAll home
  let env : Array (String × Option String) := #[("HOME", some home.toString), ("PATH", some home.toString),
    ("XDG_CONFIG_HOME", some config.toString), ("XDG_DATA_HOME", none), ("NVM_DIR", none),
    ("PKG_GUARD_UBUNTU_RELEASE", some ""), ("PKG_GUARD_OSV_URL", some c.fake.url),
    ("PKG_GUARD_KEV_URL", some s!"{c.fake.url}/kev/catalogue.json"), ("PKG_GUARD_TEST", none)]
  let unitFile ← lines ("../deploy/systemd/pkg-guard-update.service" : System.FilePath)
  let unitVal (k : String) : Option String :=
    unitFile.findSome? fun l => if l.startsWith (k ++ "=") then some (l.drop (k.length + 1)).toString else none
  let finite : Option String → Bool
    | some v => !v.isEmpty && v != "infinity" && v != "0"
    | none => false
  let ls ← unitLines "../deploy/systemd/pkg-guard-update.service"
  check c "P: shipped unit runs -update then audit with TimeoutStartSec, MemoryMax, and LimitCORE=0"
    (ls.map (·.1) == [["%h/.local/bin/pkg-guard", "update"], ["%h/.local/bin/pkg-guard", "audit"]] &&
     ls.map (·.2) == [true, false] &&
     finite (unitVal "TimeoutStartSec") && finite (unitVal "MemoryMax") &&
     unitVal "LimitCORE" == some "0" && unitVal "CoredumpFilter" == some "0")
  let runUnit : IO (Bool × List String) := do
    let mut out := []
    for (args, ignore) in ls do
      let o ← IO.Process.output { cmd := bin.toString, args := (args.drop 1).toArray,
                                  env, cwd := some home }
      out := out ++ [o.stdout ++ o.stderr]
      if o.exitCode != 0 && !ignore then return (false, out)
    return (true, out)
  c.fake.put "npm/all.zip" (zipOf (oneEco "npm" "MAL-2099-0401" "pkg-guard-test-evil"))
  let root := top / "projects"
  writeAt (root / "app" / "package-lock.json") (npmLock ["pkg-guard-test-evil"])
  writeAt (config / "pkg-guard" / "audit-roots") (root.toString ++ "\n")
  let (ok, out) ← runUnit
  check c "P: the first timer run" (ok && out.length == 2)
  c.fake.failing.modify ("npm/modified_id.csv" :: ·)
  let (ok, out) ← runUnit
  check c "P: a failing download leaves the audit to run"
    (ok && out.length == 2 && (out.getD 1 "").startsWith "audit succeeded:" && has (out.getD 1 "") "1 findings (1 high")
  let rs ← Reads.runs data
  let outcome (k : String) := (rs.find? fun (n, j) => Reads.kindOf n j == k).map fun (_, j) => strAt j ["outcome"]
  check c "P: the update failed, the audit after it succeeded"
    (outcome "update" == some "failed" && outcome "audit" == some "succeeded" &&
      (rs.head?.map fun (n, j) => Reads.kindOf n j) == some "audit")
  check c "P: status shows the failed update" ((← leanStatus data).1 == "failed")
  c.fake.failing.set []
  writeAt (config / "pkg-guard" / "audit-roots") ((root / "gone").toString ++ "\n")
  let (ok, out) ← runUnit
  check c "P: a failing audit fails the unit" (!ok && has (out.getLast?.getD "") "audit root 1 cannot be read")

/-! ## Q: Hardening regressions -/

def hardeningSteps (c : Ctx) : IO Unit := do
  let top := c.root / "hardening"
  IO.FS.createDirAll top

  -- 1. Lockfile.parse validation runs on Cargo.lock and uv.lock (no early return bypass).
  let badCargoTab := "version = 4\n\n[[package]]\nname = \"evil\\tname\"\nversion = \"1.0.0\"\n" ++
    "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n"
  let badCargoBidi := "version = 4\n\n[[package]]\nname = \"evil\"\nversion = \"1.0.0\u202e\"\n" ++
    "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n"
  let badCargoLong := "version = 4\n\n[[package]]\nname = \"evil\"\nversion = \"" ++
    String.ofList (List.replicate 257 '1') ++ "\"\n" ++
    "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n"
  let badUvTab := "version = 1\n\n[[package]]\nname = \"evil\\tname\"\nversion = \"1.0.0\"\n" ++
    "source = { registry = \"https://pypi.org/simple\" }\n"
  let badUvBidi := "version = 1\n\n[[package]]\nname = \"evil\"\nversion = \"1.0.0\u202e\"\n" ++
    "source = { registry = \"https://pypi.org/simple\" }\n"
  let badUvLong := "version = 1\n\n[[package]]\nname = \"evil\"\nversion = \"" ++
    String.ofList (List.replicate 257 '1') ++ "\"\n" ++
    "source = { registry = \"https://pypi.org/simple\" }\n"
  check c "Q: Cargo.lock and uv.lock reject hostile tab/bidi/long entries"
    (!(← Lockfile.parse .cargo badCargoTab).isOk &&
     !(← Lockfile.parse .cargo badCargoBidi).isOk &&
     !(← Lockfile.parse .cargo badCargoLong).isOk &&
     (← Lockfile.parse .cargo cargoLock).isOk &&
     !(← Lockfile.parse .uv badUvTab).isOk &&
     !(← Lockfile.parse .uv badUvBidi).isOk &&
     !(← Lockfile.parse .uv badUvLong).isOk &&
     (← Lockfile.parse .uv uvLock).isOk)

  -- 2. Reads.lean: paging (cursor/limit), closed_at, Item.kind, fact_key bounds, waiting[].what.
  let self : Shim.Self := { pid := 1, processUid := none, hostname := "box" }
  let p1 : Shim.Pkg :=
    { tool := "npm", command := "install", eco := .npm, name := "pkg-guard-test-base",
      requested := "1.0.0", kind := .version, malIds := ["MAL-2099-0001"] }
  let now ← Time.now
  let readDir := top / "reads"
  IO.FS.createDirAll (readDir / "runs")
  let fortyDaysAgo : Time := { now with secs := now.secs - 40 * 86400 }
  let thirtyOneDaysAgo : Time := { now with secs := now.secs - 31 * 86400 }
  let oldPkg : Shim.Pkg := { p1 with name := "pkg-guard-test-old-accepted" }
  let expiredPkg : Shim.Pkg := { p1 with name := "pkg-guard-test-expired-accepted" }
  let unpinnedPkg : Shim.Pkg := { p1 with name := "pkg-guard-test-unpinned", requested := "^1.0", kind := .unpinned }
  let longName := String.ofList (List.replicate 210 'a')
  let longPkg : Shim.Pkg := { p1 with name := longName, requested := "1.0.0", kind := .version }
  let evOld := Shim.blocked self "00000000-0000-7000-8000-000000000301" oldPkg fortyDaysAgo false
  let updToday ← IO.ofExcept ((Events.statusUpdate evOld.compress .suppressed "accepted today"
    "00000000-0000-7000-8000-000000000302" now).mapError IO.userError)
  let evExp := Shim.blocked self "00000000-0000-7000-8000-000000000303" expiredPkg fortyDaysAgo false
  let updOld ← IO.ofExcept ((Events.statusUpdate evExp.compress .suppressed "accepted 31d ago"
    "00000000-0000-7000-8000-000000000304" thirtyOneDaysAgo).mapError IO.userError)
  let evUnp := Shim.blocked self "00000000-0000-7000-8000-000000000305" unpinnedPkg now false
  let evLong := Shim.blocked self "00000000-0000-7000-8000-000000000306" longPkg now false
  Events.append (Events.eventsPath readDir) [evOld, updToday, evExp, updOld, evUnp, evLong]
  IO.FS.writeFile (readDir / "index.meta.json") (metaAt ({ now with secs := now.secs - 8 * 86400 } : Time).format)
  IO.FS.writeFile (readDir / "runs" / s!"{now.runId}-audit.json")
    s!"\{\"id\":\"{now.runId}-audit\",\"started\":\"{now.format}\",\"finished\":\"{now.format}\",\"outcome\":\"waiting\",\"cost_usd\":null,\"record\":\"x\",\"kind\":\"audit\",\"error\":\"\",\"mode\":\{\"unread\":\"2\",\"unsupported\":\"1\"}}"
  let hostMalF : Audit.Finding := {
    uid := findingUid "host" .npm "pkg-guard-test-hostmal" "1.0.0" .high, severity := .high,
    title := "Known-malicious package on the host: npm/pkg-guard-test-hostmal@1.0.0",
    eco := .npm, name := "pkg-guard-test-hostmal", version := "1.0.0",
    project := "host", lockfile := "npm global", malIds := ["MAL-2099-0001"],
    firstSeen := now.format, lastSeen := now.format }
  let lockMalF : Audit.Finding := {
    uid := findingUid "/tmp/p" .npm "pkg-guard-test-lockmal" "1.0.0" .high, severity := .high,
    title := "Known-malicious package in a lockfile: npm/pkg-guard-test-lockmal@1.0.0",
    eco := .npm, name := "pkg-guard-test-lockmal", version := "1.0.0",
    project := "/tmp/p", lockfile := "package-lock.json", malIds := ["MAL-2099-0002"],
    firstSeen := now.format, lastSeen := now.format }
  let kevF : Audit.Finding := {
    uid := findingUid "/tmp/p" .pypi "pkg-guard-test-kev" "1.0.0" .high, severity := .high,
    title := "Known-exploited vulnerability: pypi/pkg-guard-test-kev@1.0.0",
    eco := .pypi, name := "pkg-guard-test-kev", version := "1.0.0",
    project := "/tmp/p", lockfile := "requirements.txt", kev := ["CVE-2099-0001"],
    firstSeen := now.format, lastSeen := now.format }
  let auditFile : Audit.File := { checked := now.format, lockfiles := 2, unread := 2, packages := 3,
                                  findings := [hostMalF, lockMalF, kevF] }
  Store.writeJson (Store.auditPath readDir) auditFile.toJson

  let sReads ← Reads.seen readDir
  let instFold ← Reads.readFold (Events.eventsPath readDir)
  let audFold ← Reads.readFold (Store.auditEventsPath readDir)
  let allItems := Reads.items sReads instFold audFold auditFile
  let stReads := Reads.status sReads [instFold, audFold]
  check c "Q: closed_at retention/expiry, Item.kind families, fact_key hashing, and non-empty waiting[].what"
    (allItems.any (fun x => x.uid == oldPkg.uid && x.closedAt.isSome && x.kind == some "pkg.blocked") &&
     !allItems.any (fun x => x.uid == expiredPkg.uid) &&
     allItems.any (fun x => x.uid == unpinnedPkg.uid && x.kind == some "pkg.unpinned") &&
     allItems.any (fun x => x.uid == hostMalF.uid && x.kind == some "pkg.installed") &&
     allItems.any (fun x => x.uid == lockMalF.uid && x.kind == some "pkg.lockfile") &&
     allItems.any (fun x => x.uid == kevF.uid && x.kind == some "pkg.exploited") &&
     allItems.any (fun x => x.rule == some Reads.ruleIndexStale && x.kind == some Reads.ruleIndexStale) &&
     allItems.any (fun x => x.rule == some Reads.ruleUnreadLockfiles && x.kind == some Reads.ruleUnreadLockfiles) &&
     allItems.all (fun x => match x.factKey with | some k => Safehouse.Attention.validCursor k | none => true) &&
     allItems.any (fun x => x.uid == longPkg.uid && x.factKey.any fun k => k.startsWith "pkg-" && Safehouse.Attention.validCursor k) &&
     Safehouse.Attention.validCursor (Reads.factKeyOf "npm/foo@>= 1.0") &&
     (Reads.factKeyOf "npm/foo@>= 1.0").startsWith "pkg-" &&
     stReads.waiting.all (fun w => !w.what.isEmpty) &&
     (Lean.fromJson? (α := Safehouse.Status.Batch) (Lean.toJson stReads)).isOk)

  -- Walk all pages via built binary using SAFEHOUSE_READ_LIMIT=2 and SAFEHOUSE_READ_CURSOR.
  let bin ← binary
  let mut cursor : Option String := none
  let mut walkedUids : Array String := #[]
  let mut pageCount : Nat := 0
  let mut pagingOk := true
  repeat do
    let env : Array (String × Option String) :=
      #[("SAFEHOUSE_READ_LIMIT", some "2"), ("SAFEHOUSE_READ_CURSOR", cursor)]
    let o ← IO.Process.output {
      cmd := bin.toString, args := #["attention", "--json", "--data", readDir.toString], env }
    if o.exitCode != 0 then pagingOk := false; break
    match Lean.Json.parse o.stdout >>= Lean.fromJson? (α := Safehouse.Attention.Page) with
    | .error _ => pagingOk := false; break
    | .ok page =>
      pageCount := pageCount + 1
      if page.items.size > 2 then pagingOk := false; break
      for it in page.items do walkedUids := walkedUids.push it.uid
      cursor := page.nextCursor
      if cursor.isNone || pageCount > 20 then break
  let badCur ← IO.Process.output {
    cmd := bin.toString, args := #["attention", "--json", "--data", readDir.toString],
    env := #[("SAFEHOUSE_READ_CURSOR", some "not-a-cursor")] }
  let badLim ← IO.Process.output {
    cmd := bin.toString, args := #["attention", "--json", "--data", readDir.toString],
    env := #[("SAFEHOUSE_READ_LIMIT", some "0")] }
  check c "Q: real-binary attention cursor pagination walks all items and rejects bad cursor/limit"
    (pagingOk && pageCount ≥ 4 && cursor.isNone && walkedUids.toList == allItems.map (·.uid) &&
     badCur.exitCode == 1 && has badCur.stderr "cursor" &&
     badLim.exitCode == 1 && has badLim.stderr "limit")

  -- 3. Update.lean, Store.lean, Net.lean & Osv.lean hardening: capped/no-follow readBinFile, zip/http caps, kev.json depth/controls, ch.id traversal, Record.hostile, RawJson.
  let capFile := top / "capped"
  IO.FS.writeBinFile capFile (ByteArray.mk (Array.replicate 128 0x41))
  let capRejected ← try
      let _ ← Store.readBinFileCapped capFile 64
      pure false
    catch _ => pure true
  let capOk := (← Store.readBinFileCapped capFile 128).size == 128
  let capLink := top / "capped-link"
  Net.symlink capFile.toString capLink.toString
  let capLinkRejected ← try
      let _ ← Store.readBinFileCapped capLink 256
      pure false
    catch _ => pure true
  let capFifo := top / "capped-fifo"
  let mkFifo ← IO.Process.output { cmd := "mkfifo", args := #[capFifo.toString] }
  let capFifoRejected ← try
      let _ ← Store.readBinFileCapped capFifo 256
      pure false
    catch _ => pure true
  let capDirRejected ← try
      let _ ← Store.readBinFileCapped top 256
      pure false
    catch _ => pure true
  let lockLinkErr := match ← AuditRun.readLockfile .requirements capLink.toString with
    | .error _ => true
    | .ok _ => false
  let lockFifoErr := match ← AuditRun.readLockfile .requirements capFifo.toString with
    | .error _ => true
    | .ok _ => false
  let testZip := top / "cap.zip"
  IO.FS.writeBinFile testZip (zipOf [("a.json", "{}".toUTF8), ("b.json", "{\"x\":1}".toUTF8)])
  let zipEntryCapRejected ← try
      let _ ← Net.zipOpen testZip.toString 1 1024
      pure false
    catch _ => pure true
  let zipBytesCapRejected ← try
      let _ ← Net.zipOpen testZip.toString 10 8
      pure false
    catch _ => pure true
  let zipCapOk ← try
      let z ← Net.zipOpen testZip.toString 2 9
      let n ← Net.zipCount z
      pure (n == 2)
    catch _ => pure false
  c.fake.putText "cap-check.txt" "0123456789"
  let httpCapOut := top / "http-cap.out"
  let httpCapRejected ← try
      let _ ← Net.httpGet s!"{c.fake.url}/cap-check.txt" Update.userAgent "" "" httpCapOut.toString 9
      pure false
    catch _ => pure true
  let httpCapOk ← try
      let r ← Net.httpGet s!"{c.fake.url}/cap-check.txt" Update.userAgent "" "" httpCapOut.toString 10
      pure (r.status == 200)
    catch _ => pure false
  let deepKev := String.ofList (List.replicate 70 '[') ++ String.ofList (List.replicate 70 ']')
  let checkHostile (jsonStr : String) (rel : String := "") : Bool :=
    match Osv.fileOf jsonStr.toUTF8 with
    | .ok r => r.hostile jsonStr.toUTF8 rel
    | .error _ => false
  let trickyEscaped := match Osv.memberOf tricky >>= (fun r => Osv.linesOf "" tricky r false) with
    | .ok ls => ls.size == 1 && (String.fromUTF8? ls[0]!.spec).any fun s =>
        has s "\\u003cb\\u003e\\u0026\\u2028\\u2029" && has s "tab\\there\\b\\f\\r\\n/" && has s "nul\\u0000\\u001f"
    | .error _ => false
  check c "Q: readBinFileCapped (O_NOFOLLOW/O_NONBLOCK/fstat), zip/http caps, kevCves, Osv.changesSince, Record.hostile, RawJson"
    (capRejected && capOk && capLinkRejected && mkFifo.exitCode == 0 && capFifoRejected &&
     capDirRejected && lockLinkErr && lockFifoErr &&
     zipEntryCapRejected && zipBytesCapRejected && zipCapOk &&
     httpCapRejected && httpCapOk &&
     !(Update.kevCves deepKev).isOk &&
     !(Update.kevCves "{\"vulnerabilities\":[{\"cveID\":\"CVE-2099-0001\\nCVE-2099-0002\"}]}").isOk &&
     !(Update.kevCves "{\"vulnerabilities\":[{\"cveID\":\"CVE-2099-0001\\u202e\"}]}").isOk &&
     !(Osv.changesSince "2099-01-02T00:00:00Z,../evil\n" Time.zero).isOk &&
     !(Osv.changesSince "2099-01-02T00:00:00Z,a/b\n" Time.zero).isOk &&
     !(Osv.changesSince "2099-01-02T00:00:00Z,MAL-2099-0001?x=1\n" Time.zero).isOk &&
     checkHostile (rec_ "MAL-2099-9001" "2099-01-01T00:00:00Z"
       (",\"affected\":[" ++ aff "npm" "pkg-guard-test-v" ",\"versions\":[\"1.0\\u202e\"]" ++ "]")) &&
     checkHostile (rec_ "GHSA-2099-9001" "2099-01-01T00:00:00Z"
       (",\"database_specific\":{\"severity\":\"high\\tbad\"},\"affected\":[" ++ aff "npm" "pkg-guard-test-s" all0 ++ "]")) &&
     checkHostile (rec_ "UBUNTU-CVE-2099-9001" "2099-01-01T00:00:00Z"
       (",\"upstream\":[\"CVE-2099-0001\\nbad\"],\"affected\":[" ++ aff "Ubuntu:26.04:LTS" "pkg-guard-test-u" all0 ++ "]")) "26.04" &&
     checkHostile (rec_ "UBUNTU-CVE-2099-9002" "2099-01-01T00:00:00Z"
       (",\"severity\":[{\"type\":\"Ubuntu\",\"score\":\"high\\u202e\"}],\"affected\":[" ++ aff "Ubuntu:26.04:LTS" "pkg-guard-test-u" all0 ++ "]")) "26.04" &&
     trickyEscaped)

  -- 4. Shim bypasses and remote-specifier stripping end-to-end via built binary.
  let b ← newBox (top / "shim-bypass")
  let _ ← IO.Process.output { cmd := bin.toString, args := #["shims", "install", "--dir", b.shims.toString], env := b.env }
  IO.FS.writeFile (b.data / "index.tsv")
    ("crates.io/pkg-guard-test-crate\tMAL-2099-0003\t{\"ranges\":[{\"type\":\"SEMVER\",\"events\":[{\"introduced\":\"0\"},{\"limit\":\"*\"}]}]}\n" ++
     "npm/create-pkg-guard-test-init\tMAL-2099-0004\t{\"all\":true}\n" ++
     "npm/pkg-guard-test-bad\tMAL-2099-0001\t{\"versions\":[\"1.0.0\"]}\n" ++
     "pypi/pkg-guard-test-py\tMAL-2099-0002\t{\"all\":true}\n")
  IO.FS.writeFile (b.data / "index.meta.json") (metaAt now.format)
  let (c1, _) ← b.run "uv" ["tool", "install", "benign", "--with", "pkg-guard-test-py"]
  let (c2, _) ← b.run "uv" ["run", "--with", "pkg-guard-test-py", "python", "-c", "1"]
  let (c3, _) ← b.run "pip" ["install", "pkg-guard-test-py==1.0; os_name != '/'"]
  let (c4, _) ← b.run "cargo" ["install", "--registry", "crates-io", "pkg-guard-test-crate@1.5.0"]
  let (c5, _) ← b.run "npm" ["--fetch-retries", "1", "install", "pkg-guard-test-bad@1.0.0"]
  let (c6, _) ← b.run "npm" ["exec", "pkg-guard-test-bad@1.0.0"]
  let (c7, _) ← b.run "npm" ["create", "pkg-guard-test-init"]
  let (c8, o8) ← b.run "npm" ["create", "x@npm:pkg-guard-test-bad@1.0.0"]
  let (c9, o9) ← b.run "npm" ["create", "@s@npm:pkg-guard-test-bad"]
  let (c10, o10) ← b.run "npm" ["create", "x@npm:pkg-guard-test-bad@https://t:k@h.invalid/x.tgz"]
  let (c11, o11) ← b.run "cargo" ["install", "pkg-guard-test-crate@https://t:k@h.invalid/x"]
  let ranBeforeWarn ← b.ran
  let (cw1, ow1) ← b.run "npm" ["create", "https://t:k@h.invalid/x.tgz"]
  let (cw2, ow2) ← b.run "npm" ["create", "github:u/r"]
  let (cw3, ow3) ← b.run "npm" ["create", "git@h.invalid:u/r.git"]
  let (cw4, ow4) ← b.run "npm" ["create", "pkg-guard-test-init@github:u/r"]
  let (cw5, ow5) ← b.run "npm" ["create", "pkg-guard-test-init@https://t:k@h.invalid/x.tgz"]
  let (cw6, ow6) ← b.run "npm" ["create", "u/r#semver:^1"]
  let evLog ← IO.FS.readFile (Events.eventsPath b.data)
  check c "Q: shim bypasses, npm create @npm: aliases, and URL stripping block without leaking; remote/hosted npm create specs warn"
    (c1 == 1 && c2 == 1 && c3 == 1 && c4 == 1 && c5 == 1 && c6 == 1 && c7 == 1 &&
     c8 == 1 && has o8 "MAL-2099-0001" &&
     c9 == 1 && has o9 "MAL-2099-0001" &&
     c10 == 1 && has o10 "MAL-2099-0001" && !has o10 "h.invalid" &&
     c11 == 1 && has o11 "MAL-2099-0003" && !has o11 "h.invalid" &&
     ranBeforeWarn == 0 &&
     cw1 == 0 && has ow1 "npm create: 1 source(s) not checked" && !has ow1 "h.invalid" &&
     cw2 == 0 && has ow2 "npm create: 1 source(s) not checked" && !has ow2 "github:" &&
     cw3 == 0 && has ow3 "npm create: 1 source(s) not checked" && !has ow3 "h.invalid" &&
     cw4 == 0 && has ow4 "npm create: 1 source(s) not checked" && !has ow4 "github:" &&
     cw5 == 0 && has ow5 "npm create: 1 source(s) not checked" && !has ow5 "h.invalid" &&
     cw6 == 0 && has ow6 "npm create: 1 source(s) not checked" && !has ow6 "semver" &&
     (← b.ran) == 6 && !has evLog "h.invalid" && !has evLog "github:")

  -- 5. Static C FFI check negative cases (positive run on repo is step 1 of check.sh).
  let ffiScript := "../scripts/check-ffi.py"
  let badW := top / "ffi-bad-w"
  writeAt (badW / "lean" / "c" / "bad.c")
    "#include <lean/lean.h>\nLEAN_EXPORT lean_obj_res bad_fn(b_lean_obj_arg x, lean_obj_arg w) { (void)x; (void)w; return lean_io_result_mk_ok(lean_box(0)); }\n"
  writeAt (badW / "lean" / "Bad.lean")
    "@[extern \"bad_fn\"] opaque badFn (x : @& String) : IO Unit\n"
  let ffiBadW ← IO.Process.output { cmd := "python3", args := #[ffiScript, "--root", badW.toString] }
  let badPure := top / "ffi-bad-pure"
  writeAt (badPure / "lean" / "c" / "bad.c")
    "#include <lean/lean.h>\nLEAN_EXPORT lean_obj_res bad_read(b_lean_obj_arg h) { (void)h; return lean_box(0); }\n"
  writeAt (badPure / "lean" / "Bad.lean")
    ("private opaque HandlePointed : NonemptyType\ndef Handle : Type := HandlePointed.type\n" ++
     "@[extern \"bad_read\"] opaque badRead (h : @& Handle) : Nat\n")
  let ffiBadPure ← IO.Process.output { cmd := "python3", args := #[ffiScript, "--root", badPure.toString] }
  let badAbi := top / "ffi-bad-abi"
  writeAt (badAbi / "lean" / "c" / "bad.c")
    "#include <lean/lean.h>\nLEAN_EXPORT uint8_t bad_notify(b_lean_obj_arg x) { (void)x; return lean_io_result_mk_ok(lean_box(0)); }\n"
  writeAt (badAbi / "lean" / "Bad.lean")
    "@[extern \"bad_notify\"] opaque badNotify (x : @& String) : BaseIO UInt8\n"
  let ffiBadAbi ← IO.Process.output { cmd := "python3", args := #[ffiScript, "--root", badAbi.toString] }
  check c "Q: check-ffi.py rejects lean_obj_arg w, pure handle @[extern], and scalar boxed lean_io_result"
    (ffiBadW.exitCode != 0 && has ffiBadW.stderr "lean_obj_arg w" &&
     ffiBadPure.exitCode != 0 && has ffiBadPure.stderr "pure @[extern" &&
     ffiBadAbi.exitCode != 0 && has ffiBadAbi.stderr "boxed lean_io_result")

  -- 6. Row 168 (P1 & P2): invalid UTF-8 in upstream OSV `ranges`, >64 JSON nesting depth,
  -- range field stripping, and oversized `spec` line cap across update -> shim lookup & audit.
  let osvTop := top / "osv-p1-p2"
  let bOsv ← newBox (osvTop / "box")
  let _ ← IO.Process.output { cmd := bin.toString, args := #["shims", "install", "--dir", bOsv.shims.toString], env := bOsv.env }
  let badBytes : ByteArray := ByteArray.mk #[0xff, 0xc0, 0xaf, 0xed, 0xa0, 0x80, 0xe2, 0x82]
  let badUtf8Mal : ByteArray :=
    ("{\"id\":\"MAL-2099-9101\",\"modified\":\"2099-01-01T00:00:00Z\",\"affected\":[{\"package\":{\"ecosystem\":\"npm\",\"name\":\"pkg-guard-test-bad\"},\"ranges\":[{\"type\":\"SEMVER\",\"events\":[{\"introduced\":\"1.0.0\"},{\"fixed\":\"2.0.0-").toUTF8
    ++ badBytes
    ++ "é\"}],\"database_specific\":{\"junk\":\"".toUTF8
    ++ badBytes
    ++ "\"}}]}]}".toUTF8
  let badUtf8Adv : ByteArray :=
    "{\"id\":\"GHSA-2099-9102\",\"modified\":\"2099-01-01T00:00:00Z\",\"database_specific\":{\"severity\":\"HIGH\"},\"affected\":[{\"package\":{\"ecosystem\":\"npm\",\"name\":\"pkg-guard-test-vuln\"},\"ranges\":[{\"type\":\"SEMVER\",\"repo\":\"https://example.invalid/r\",\"events\":[{\"introduced\":\"1.0.0\"},{\"fixed\":\"2.0.0-".toUTF8
    ++ badBytes
    ++ "\"}]}]}]}".toUTF8
  let badUtf8NonArr : ByteArray :=
    "{\"id\":\"MAL-2099-9103\",\"modified\":\"2099-01-01T00:00:00Z\",\"affected\":[{\"package\":{\"ecosystem\":\"npm\",\"name\":\"pkg-guard-test-mal\"},\"ranges\":{\"x\":\"".toUTF8
    ++ badBytes
    ++ "\"}}]}".toUTF8
  let setBaseZips (npmMembers : List (String × ByteArray)) : IO Unit := do
    c.fake.put "npm/all.zip" (zipOf npmMembers)
    c.fake.put "PyPI/all.zip" (zipOf (oneEco "PyPI" "MAL-2099-0101" "Pkg.Guard__Test"))
    c.fake.put "crates.io/all.zip" (zipOf (oneEco "crates.io" "MAL-2099-0201" "pkg_guard_Test"))
    c.fake.put "Go/all.zip" (zipOf (oneEco "Go" "MAL-2099-0301" "github.com/Pkg-Guard/Test"))
    c.fake.put "Ubuntu/all.zip" (zipOf ubuntuRecords)
    c.fake.putText "npm/modified_id.csv" (csv [("2099-01-01T00:00:00Z", "MAL-2099-9101")])
    for eco in ["PyPI", "crates.io", "Go", "Ubuntu"] do
      c.fake.putText s!"{eco}/modified_id.csv" (csv [("2099-01-01T00:00:00Z", "X-2099-0000")])
    c.fake.putText "kev/catalogue.json" kevCatalogue
  setBaseZips [
    ("MAL-2099-9101.json", badUtf8Mal),
    ("GHSA-2099-9102.json", badUtf8Adv),
    ("MAL-2099-9103.json", badUtf8NonArr)]
  let updP1 ← leanRun c bOsv.data "" true
  let idxBytesP1 ← IO.FS.readBinFile (bOsv.data / "index.tsv")
  let advBytesP1 ← IO.FS.readBinFile (bOsv.data / "advisories.tsv")
  let idxTextP1 := (String.fromUTF8? idxBytesP1).getD ""
  let advTextP1 := (String.fromUTF8? advBytesP1).getD ""
  let p1DecodeOk := (← lines (bOsv.data / "index.tsv")).all (fun l => (Line.decode l).isOk) &&
    (← lines (bOsv.data / "advisories.tsv")).all (fun l => (Line.decode l).isOk)
  let (shimP1a, outP1a) ← bOsv.run "npm" ["install", "pkg-guard-test-bad@1.0.0"]
  let (shimP1b, outP1b) ← bOsv.run "npm" ["install", "pkg-guard-test-mal@1.0.0"]
  let p1Proj := osvTop / "proj"
  writeAt (p1Proj / "package-lock.json")
    ("{\"lockfileVersion\":3,\"packages\":{\"\":{},\"node_modules/pkg-guard-test-bad\":{\"version\":\"1.0.0\"}," ++
     "\"node_modules/pkg-guard-test-vuln\":{\"version\":\"1.2.3\"}}}")
  let audP1 ← leanAudit c bOsv.data [p1Proj] (noHost osvTop)
  let audFsP1 ← auditFindings bOsv.data
  let lkpP1 ← IO.Process.output {
    cmd := bin.toString, args := #["lookup", "--data", bOsv.data.toString, "npm", "pkg-guard-test-bad"],
    env := bOsv.env }
  let lkpP1b ← IO.Process.output {
    cmd := bin.toString, args := #["lookup", "--data", bOsv.data.toString, "npm", "pkg-guard-test-mal"],
    env := bOsv.env }
  let fffds := String.ofList (List.replicate 8 '\ufffd')
  check c "Q: P1 invalid UTF-8 in OSV ranges sanitized to U+FFFD across update -> shim block, audit & lookup (no EILSEQ)"
    (updP1 == 0 && RawJson.isValidUtf8 idxBytesP1 && RawJson.isValidUtf8 advBytesP1 &&
     (String.fromUTF8? idxBytesP1).isSome && (String.fromUTF8? advBytesP1).isSome &&
     has idxTextP1 ("2.0.0-" ++ fffds ++ "é") && !has idxTextP1 "database_specific" &&
     has advTextP1 ("2.0.0-" ++ fffds) && !has advTextP1 "example.invalid" &&
     p1DecodeOk &&
     shimP1a == 1 && has outP1a "MAL-2099-9101" &&
     shimP1b == 1 && has outP1b "MAL-2099-9103" &&
     (← bOsv.ran) == 0 &&
     audP1 == 0 &&
     (findingAt audFsP1 p1Proj.toString "package-lock.json" "pkg-guard-test-bad").isSome &&
     (findingAt audFsP1 p1Proj.toString "package-lock.json" "pkg-guard-test-vuln").isSome &&
     lkpP1.exitCode == 1 && has lkpP1.stdout "MAL-2099-9101" &&
     lkpP1b.exitCode == 1 && has lkpP1b.stdout "MAL-2099-9103")

  -- P2a: deeply nested (>64) OSV ranges rejected in full rebuild & delta, preserving valid index;
  -- Line.decode, Reads.lookupJson & Update.readLines guard >64 (and 100,000) nesting without stack overflow.
  let savedIdx ← IO.FS.readBinFile (bOsv.data / "index.tsv")
  let nest (n : Nat) : String := String.ofList (List.replicate n '[' ++ List.replicate n ']')
  let deep70 := nest 70
  let deepRec := (rec_ "MAL-2099-9201" "2099-01-01T00:00:00Z"
    (",\"affected\":[" ++ aff "npm" "pkg-guard-test-bad" s!",\"ranges\":{deep70}" ++ "]")).toUTF8
  setBaseZips [("MAL-2099-9201.json", deepRec)]
  let updDeepFull ← leanRun c bOsv.data "" true
  let idxAfterDeepFull ← IO.FS.readBinFile (bOsv.data / "index.tsv")
  let deepDeltaRec := (rec_ "MAL-2099-9202" "2099-01-02T00:00:00Z"
    (",\"affected\":[" ++ aff "npm" "pkg-guard-test-bad"
      s!",\"ranges\":[\{\"type\":\"SEMVER\",\"events\":{deep70}}]" ++ "]")).toUTF8
  c.fake.putText "npm/modified_id.csv" (csv [("2099-01-02T00:00:00Z", "MAL-2099-9202")])
  c.fake.put "npm/MAL-2099-9202.json" deepDeltaRec
  let updDeepDelta ← leanRun c bOsv.data "" false
  let idxAfterDeepDelta ← IO.FS.readBinFile (bOsv.data / "index.tsv")
  let deep100k := String.ofList (List.replicate 100000 '[')
  let deepLine70 := s!"npm/pkg-guard-test-bad\tMAL-2099-9201\t\{\"ranges\":{deep70}}"
  let deepLine100k := s!"npm/pkg-guard-test-bad\tMAL-2099-9201\t\{\"ranges\":{deep100k}"
  let deepIdxFile := osvTop / "deep-index.tsv"
  IO.FS.writeFile deepIdxFile (deepLine70 ++ "\n")
  let lkpDeep ← Reads.lookupJson deepIdxFile "npm" "pkg-guard-test-bad"
  let lkpDeepNull := match lkpDeep with
    | .ok j => (at? j ["matches"]).compress == "[{\"id\":\"MAL-2099-9201\",\"spec\":null}]"
    | .error _ => false
  let readDeepRejected ← try
      let _ ← Update.readLines deepIdxFile
      pure false
    catch _ => pure true
  let badUtf8IdxFile := osvTop / "badutf8-index.tsv"
  IO.FS.writeBinFile badUtf8IdxFile
    ("npm/pkg-guard-test-bad\tMAL-2099-9101\t{\"ranges\":[\"".toUTF8 ++ ByteArray.mk #[0xff] ++ "\"]}\n".toUTF8)
  let readUtf8Rejected ← try
      let _ ← Update.readLines badUtf8IdxFile
      pure false
    catch _ => pure true
  let (shimAfterDeep, outAfterDeep) ← bOsv.run "npm" ["install", "pkg-guard-test-bad@1.0.0"]
  let audAfterDeep ← leanAudit c bOsv.data [p1Proj] (noHost osvTop)
  check c "Q: P2 deep (>64) ranges rejected in update/delta/Line.decode/lookupJson/readLines; valid index kept"
    (updDeepFull == 1 && idxAfterDeepFull == savedIdx &&
     updDeepDelta == 1 && idxAfterDeepDelta == savedIdx &&
     !(Osv.memberOf deepRec).isOk && !(Osv.fileOf deepDeltaRec).isOk &&
     !(Line.decode deepLine70).isOk && !(Line.decode deepLine100k).isOk &&
     Reads.parseLookupSpec ("{\"ranges\":" ++ deep100k) == Lean.Json.null &&
     lkpDeepNull && readDeepRejected && readUtf8Rejected &&
     shimAfterDeep == 1 && has outAfterDeep "MAL-2099-9101" && audAfterDeep == 0)

  -- P2b: unneeded huge `database_specific` in ranges is stripped cleanly, whereas an oversized
  -- emitted `spec` line (> 16 MiB, strictly below TSV_MAX_LINE 64 MiB) is rejected by update.
  let threeMiBLt := String.ofList (List.replicate (3 * 1024 * 1024) '<')
  let strippedRec := (rec_ "MAL-2099-9203" "2099-01-03T00:00:00Z"
    (",\"affected\":[" ++ aff "npm" "pkg-guard-test-bad"
      (",\"ranges\":[{\"type\":\"SEMVER\",\"events\":[{\"introduced\":\"0\"},{\"fixed\":\"2.0.0\"}],\"repo\":\"https://example.invalid/x\",\"database_specific\":{\"blob\":\""
        ++ threeMiBLt ++ "\"}}]") ++ "]")).toUTF8
  setBaseZips [("MAL-2099-9203.json", strippedRec)]
  let updStripped ← leanRun c bOsv.data "" true
  let strippedIdxBytes ← IO.FS.readBinFile (bOsv.data / "index.tsv")
  let (shimStripped, outStripped) ← bOsv.run "npm" ["install", "pkg-guard-test-bad@1.0.0"]
  let audStripped ← leanAudit c bOsv.data [p1Proj] (noHost osvTop)
  let oversizedRec := (rec_ "MAL-2099-9301" "2099-01-04T00:00:00Z"
    (",\"affected\":[" ++ aff "npm" "pkg-guard-test-bad"
      (",\"ranges\":[{\"type\":\"SEMVER\",\"events\":[{\"introduced\":\"0\"},{\"fixed\":\""
        ++ threeMiBLt ++ "\"}]}]") ++ "]")).toUTF8
  setBaseZips [("MAL-2099-9301.json", oversizedRec)]
  let updOversized ← leanRun c bOsv.data "" true
  let idxAfterOversized ← IO.FS.readBinFile (bOsv.data / "index.tsv")
  let smallRecBytes := (rec_ "MAL-2099-9302" "2099-01-01T00:00:00Z"
    (",\"affected\":[" ++ aff "npm" "pkg-guard-test-bad" ",\"versions\":[\"1.0.0\",\"2.0.0\"]" ++ "]")).toUTF8
  let smallCapErr := match Osv.fileOf smallRecBytes with
    | .ok r => !(Osv.linesOf "" smallRecBytes r false 32).isOk
    | .error _ => false
  let checkLineGuards :=
    !(Osv.checkLine 16 { key := "npm/x", id := "MAL-2099-1", spec := "{\"all\":true}".toUTF8 }).isOk &&
    !(Osv.checkLine 1024 { key := "npm/x", id := "MAL-2099-1", spec := ByteArray.mk #[0x7b, 0xff, 0x7d] }).isOk &&
    !(Osv.checkLine 1024 { key := "npm/x", id := "MAL-2099-1", spec := ("{\"ranges\":" ++ deep70 ++ "}").toUTF8 }).isOk
  let (shimAfterOversized, outAfterOversized) ← bOsv.run "npm" ["install", "pkg-guard-test-bad@1.0.0"]
  let audAfterOversized ← leanAudit c bOsv.data [p1Proj] (noHost osvTop)
  check c "Q: P2 bloated range database_specific stripped; oversized (>16 MiB) spec rejected, preserving working index"
    (updStripped == 0 && strippedIdxBytes.size < 1024 &&
     shimStripped == 1 && has outStripped "MAL-2099-9203" && audStripped == 0 &&
     updOversized == 1 && idxAfterOversized == strippedIdxBytes &&
     smallCapErr && checkLineGuards &&
     shimAfterOversized == 1 && has outAfterOversized "MAL-2099-9203" &&
     audAfterOversized == 0 && (← bOsv.ran) == 0)

  -- Upgrade self-heal: a pre-168 index.tsv/advisories.tsv holding raw invalid UTF-8 or >64 nesting
  -- automatically falls back from delta (both 0-change/304 and delta-change paths) to a full rebuild.
  setBaseZips [("MAL-2099-9203.json", strippedRec)]
  -- 1) 0-change / unchanged delta path with legacy invalid UTF-8 line in index.tsv
  IO.FS.writeBinFile (bOsv.data / "index.tsv")
    ("npm/pkg-guard-test-bad\tMAL-2099-9203\t{\"ranges\":[\"".toUTF8 ++ ByteArray.mk #[0xff] ++ "\"]}\n".toUTF8)
  let updHealUtf8 ← leanRun c bOsv.data "" false
  let healedUtf8Bytes ← IO.FS.readBinFile (bOsv.data / "index.tsv")
  let healUtf8Mode ← lastMode bOsv.data "npm"
  -- 2) delta-change path with legacy >64-deep line in advisories.tsv
  c.fake.putText "npm/modified_id.csv" (csv [("2099-01-05T00:00:00Z", "MAL-2099-9203")])
  c.fake.put "npm/MAL-2099-9203.json" strippedRec
  IO.FS.writeFile (bOsv.data / "advisories.tsv")
    s!"npm/pkg-guard-test-vuln\tGHSA-2099-9102\t\{\"ranges\":{deep70}}\n"
  let updHealDeep ← leanRun c bOsv.data "" false
  let healedAdvBytes ← IO.FS.readBinFile (bOsv.data / "advisories.tsv")
  let healDeepMode ← lastMode bOsv.data "npm"
  let (shimAfterHeal, outAfterHeal) ← bOsv.run "npm" ["install", "pkg-guard-test-bad@1.0.0"]
  let audAfterHeal ← leanAudit c bOsv.data [p1Proj] (noHost osvTop)
  check c "Q: legacy invalid UTF-8 or >64-deep index/advisories triggers automatic full rebuild from delta"
    (updHealUtf8 == 0 && healUtf8Mode == "full" && RawJson.isValidUtf8 healedUtf8Bytes &&
     (String.fromUTF8? healedUtf8Bytes).isSome &&
     updHealDeep == 0 && healDeepMode == "full" && healedAdvBytes.size < 1024 &&
     shimAfterHeal == 1 && has outAfterHeal "MAL-2099-9203" && audAfterHeal == 0 && (← bOsv.ran) == 0)

/-! ## R: Lean ELF `.go.buildinfo` reader -/

def findGoBinary : IO (Option String) := do
  for cand in ["go", "/snap/bin/go", "/usr/local/go/bin/go"] do
    let ok ← try
        let o ← IO.Process.output {
          cmd := cand, args := #["version"], env := #[("GOTOOLCHAIN", some "local")] }
        pure (o.exitCode == 0)
      catch _ => pure false
    if ok then return some cand
  return none

/-- Writes one synthetic module version into a local `GOPROXY=file://` directory. -/
def putProxyMod (proxyDir : System.FilePath) (modPath ver pkgName : String) : IO Unit := do
  let vDir := proxyDir / modPath / "@v"
  IO.FS.createDirAll vDir
  let goMod := s!"module {modPath}\n\ngo 1.21\n"
  let goSrc := s!"package {pkgName}\n\nfunc Tag() string \{ return \"{ver}\" }\n"
  let prefix_ := s!"{modPath}@{ver}/"
  IO.FS.writeFile (vDir / s!"{ver}.info") s!"\{\"Version\":\"{ver}\",\"Time\":\"2099-01-01T00:00:00Z\"}\n"
  IO.FS.writeFile (vDir / s!"{ver}.mod") goMod
  IO.FS.writeBinFile (vDir / s!"{ver}.zip")
    (zipOf [(prefix_ ++ "go.mod", goMod.toUTF8), (prefix_ ++ s!"{pkgName}.go", goSrc.toUTF8)])

def goBuildInfoSteps (c : Ctx) : IO Unit := do
  let top := c.root / "gobuildinfo"
  IO.FS.createDirAll top

  let sampleMod :=
    "path\texample.com/pkg-guard-test-app\n" ++
    "mod\texample.com/pkg-guard-test-app\t(devel)\t\n" ++
    "=>\t../app\n" ++
    "dep\texample.com/pkg-guard-test-dep\tv1.2.3\th1:abc=\n" ++
    "dep\texample.com/pkg-guard-test-old\tv0.1.0\n" ++
    "=>\texample.com/pkg-guard-test-new\tv0.2.0\th1:def=\n" ++
    "dep\texample.com/pkg-guard-test-local\t(devel)\n" ++
    "=>\t../local\n" ++
    "dep\texample.com/pkg-guard-test-devel-rep\t(devel)\n" ++
    "=>\texample.com/pkg-guard-test-rep2\tv2.0.0\th1:ghi=\n" ++
    "build\t-compiler=gc\n"
  let wantPkgs : List (String × String) :=
    [("stdlib", "1.23.4"), ("example.com/pkg-guard-test-dep", "1.2.3"),
     ("example.com/pkg-guard-test-new", "0.2.0"), ("example.com/pkg-guard-test-rep2", "2.0.0")]
  let wantPre118 : List (String × String) :=
    [("stdlib", "1.17.9"), ("example.com/pkg-guard-test-dep", "1.2.3"),
     ("example.com/pkg-guard-test-new", "0.2.0"), ("example.com/pkg-guard-test-rep2", "2.0.0")]
  let pkgPairs (bi? : Option GoBuildInfo.BuildInfo) : List (String × String) :=
    match bi?.bind Host.goBuildInfoPackages with
    | some ps => ps.toList.map fun p => (p.name, p.version)
    | none => []

  -- 1. Synthetic ELF variants: ELF64 LE+experiment, ELF64 BE, ELF32 LE, pre-1.18 PT_LOAD, stripped PT_LOAD, empty modinfo.
  let elf64Le := elfWithSection true true ".go.buildinfo"
    (inlineBuildInfo 8 true "go1.23.4 X:boringcrypto" sampleMod)
  let elf64Be := elfWithSection true false ".go.buildinfo"
    (inlineBuildInfo 8 false "go1.23.4" sampleMod)
  let elf32Le := elfWithSection false true ".go.buildinfo"
    (inlineBuildInfo 4 true "go1.23.4" sampleMod)
  let pre118 := elf64Pre118 true "go1.17.9" sampleMod
  let stripped := elf64StrippedLoad true 0x500000
    (ByteArray.mk (Array.replicate 64 0) ++ inlineBuildInfo 8 true "go1.23.4" sampleMod)
  let noMod := elfWithSection true true ".go.buildinfo"
    (inlineBuildInfo 8 true "go1.22.1" "")
  check c "R: synthetic ELF64 LE/BE, ELF32, pre-1.18, stripped PT_LOAD, and empty-modinfo parse cleanly"
    (pkgPairs (GoBuildInfo.parseBytes elf64Le) == wantPkgs &&
     pkgPairs (GoBuildInfo.parseBytes elf64Be) == wantPkgs &&
     pkgPairs (GoBuildInfo.parseBytes elf32Le) == wantPkgs &&
     pkgPairs (GoBuildInfo.parseBytes pre118) == wantPre118 &&
     pkgPairs (GoBuildInfo.parseBytes stripped) == wantPkgs &&
     pkgPairs (GoBuildInfo.parseBytes noMod) == [("stdlib", "1.22.1")])

  -- 2. Hostile, truncated, malformed, and non-Go inputs rejected without panicking.
  let badTrunc := elf64Le.extract 0 40
  let badMagic := ByteArray.mk #[0x7f, 0x45, 0x4c, 0x47] ++ elf64Le.extract 4 elf64Le.size
  -- SHT_NOBITS (8) on .go.buildinfo
  let badNobits := elfWithSection true true ".go.buildinfo"
    (inlineBuildInfo 8 true "go1.23.4" sampleMod) (shType := 8)
  -- Huge overflowing e_shoff (0xffffffffffffffff)
  let badShoff : ByteArray := Id.run do
    let mut b := elf64Le
    for i in [40:48] do b := b.set! i 0xff
    return b
  -- Unterminated varint (10 bytes of 0xff) after valid 32-byte buildinfo header
  let badVarintPayload := GoBuildInfo.magic |>.push 8 |>.push 2
    |>.append (ByteArray.mk (Array.replicate 16 0))
    |>.append (ByteArray.mk (Array.replicate 12 0xff))
  let badVarint := elfWithSection true true ".go.buildinfo" badVarintPayload
  -- Invalid UTF-8 in vers string
  let badUtf8Payload := GoBuildInfo.magic |>.push 8 |>.push 2
    |>.append (ByteArray.mk (Array.replicate 16 0))
    |>.push 4 |>.append (ByteArray.mk #[0xff, 0xfe, 0x31, 0x2e]) |>.push 0
  let badUtf8 := elfWithSection true true ".go.buildinfo" badUtf8Payload
  -- Non-Go ELF (e.g. our own Lean `pkg-guard` binary!)
  let ownBin ← binary
  check c "R: hostile/truncated/malformed/non-Go ELF inputs cleanly rejected"
    ((GoBuildInfo.parseBytes ByteArray.empty).isNone &&
     (GoBuildInfo.parseBytes "#!/bin/sh\necho hi\n".toUTF8).isNone &&
     (GoBuildInfo.parseBytes badTrunc).isNone &&
     (GoBuildInfo.parseBytes badMagic).isNone &&
     (GoBuildInfo.parseBytes badNobits).isNone &&
     (GoBuildInfo.parseBytes badShoff).isNone &&
     (GoBuildInfo.parseBytes badVarint).isNone &&
     (GoBuildInfo.parseBytes badUtf8).isNone &&
     (← GoBuildInfo.readFile ownBin).isNone)

  -- 3. Directory scan skips non-Go files, symlinks (O_NOFOLLOW), and FIFOs (S_ISREG).
  let scanDir := top / "scan"
  IO.FS.createDirAll scanDir
  IO.FS.writeBinFile (scanDir / "real-go") elf64Le
  IO.FS.writeFile (scanDir / "plain.txt") "not an elf\n"
  IO.FS.writeBinFile (scanDir / "trunc.elf") badTrunc
  Net.symlink (scanDir / "real-go").toString (scanDir / "symlink-go").toString
  let fifo := scanDir / "pipe.fifo"
  let _ ← IO.Process.output { cmd := "mkfifo", args := #["-m", "0600", fifo.toString] }
  let scanned ← Host.readGoDir scanDir
  check c "R: Host.readGoDir counts only regular Go ELF binaries (skips non-Go, symlinks, FIFOs)"
    (match scanned with
      | .ok [b] => b.path == (scanDir / "real-go").toString &&
          b.pkgs.toList.map (fun p => (p.name, p.version)) == wantPkgs
      | _ => false)

  -- 4. Live parity against `go version -m` on a real Go binary compiled offline in this test.
  match ← findGoBinary with
  | none =>
    IO.println "skip R: go toolchain not runnable in this environment (synthetic ELF vectors passed)"
  | some goCmd =>
    let liveDir := top / "live-go"
    let proxy := liveDir / "proxy"
    let modCache := liveDir / "modcache"
    let goCache := liveDir / "gocache"
    let localMod := liveDir / "localmod"
    let appDir := liveDir / "app"
    let outDir := liveDir / "bin"
    IO.FS.createDirAll modCache
    IO.FS.createDirAll goCache
    IO.FS.createDirAll localMod
    IO.FS.createDirAll appDir
    IO.FS.createDirAll outDir
    putProxyMod proxy "example.com/pkg-guard-test-dep" "v1.2.3" "dep"
    putProxyMod proxy "example.com/pkg-guard-test-old" "v0.1.0" "old"
    putProxyMod proxy "example.com/pkg-guard-test-new" "v0.2.0" "old"
    IO.FS.writeFile (localMod / "go.mod") "module example.com/pkg-guard-test-local\n\ngo 1.21\n"
    IO.FS.writeFile (localMod / "loc.go") "package local\n\nfunc Tag() string { return \"loc\" }\n"
    IO.FS.writeFile (appDir / "go.mod")
      ("module example.com/pkg-guard-test-app\n\ngo 1.21\n\n" ++
       "require (\n" ++
       "\texample.com/pkg-guard-test-dep v1.2.3\n" ++
       "\texample.com/pkg-guard-test-old v0.1.0\n" ++
       "\texample.com/pkg-guard-test-local v0.0.0\n" ++
       ")\n\n" ++
       "replace example.com/pkg-guard-test-old v0.1.0 => example.com/pkg-guard-test-new v0.2.0\n" ++
       "replace example.com/pkg-guard-test-local v0.0.0 => ../localmod\n")
    IO.FS.writeFile (appDir / "main.go")
      ("package main\n\nimport (\n" ++
       "\t\"fmt\"\n" ++
       "\t\"example.com/pkg-guard-test-dep\"\n" ++
       "\t\"example.com/pkg-guard-test-old\"\n" ++
       "\t\"example.com/pkg-guard-test-local\"\n" ++
       ")\n\nfunc main() { fmt.Println(dep.Tag(), old.Tag(), local.Tag()) }\n")
    let goEnv : Array (String × Option String) :=
      #[("GOPROXY", some s!"file://{proxy}"), ("GOSUMDB", some "off"),
        ("GOTOOLCHAIN", some "local"), ("GOMODCACHE", some modCache.toString),
        ("GOCACHE", some goCache.toString), ("CGO_ENABLED", some "0")]
    let outBin := outDir / "live-app"
    let bRes ← IO.Process.output {
      cmd := goCmd, args := #["build", "-mod=mod", "-o", outBin.toString, "."],
      cwd := some appDir, env := goEnv }
    check c s!"R: live go build succeeded (exit {bRes.exitCode})" (bRes.exitCode == 0)
    if bRes.exitCode == 0 then
      let vmRes ← IO.Process.output {
        cmd := goCmd, args := #["version", "-m", outBin.toString], env := goEnv }
      let refBins := Host.goBinaries vmRes.stdout
      let gotBins ← Host.readGoDir outDir
      let norm (bs : List Host.Binary) : List (String × List (Ecosystem × String × String)) :=
        bs.map fun b => (b.path, b.pkgs.toList.map fun p => (p.eco, p.name, p.version))
      let refNorm := norm refBins
      let gotNorm := match gotBins with | .ok bs => norm bs | .error _ => []
      let gotNames := (gotNorm.head?.map fun (_, ps) => ps.map fun (_, n, v) => (n, v)).getD []
      check c "R: Lean ELF reader matches `go version -m` exactly on real compiled Go binary"
        (vmRes.exitCode == 0 && !refNorm.isEmpty && gotNorm == refNorm &&
         gotNames.any (·.1 == "stdlib") &&
         gotNames.contains ("example.com/pkg-guard-test-dep", "1.2.3") &&
         gotNames.contains ("example.com/pkg-guard-test-new", "0.2.0") &&
         !gotNames.any (·.1 == "example.com/pkg-guard-test-old") &&
         !gotNames.any (·.1 == "example.com/pkg-guard-test-local"))
    -- Go marks extracted GOMODCACHE entries read-only (0555/0444); restore write bits before cleanup.
    let _ ← IO.Process.output { cmd := "chmod", args := #["-R", "u+w", modCache.toString] }

/-! ## S: `list --json` optional `rule` and `label` -/

/-- Validates a `list --json` document against `docs/list.schema.json` (required fields,
`additionalProperties: false`, enums, `rule` key pattern, and `label` enum). -/
def listMatchesSchema (schema doc : Lean.Json) : Bool :=
  let props := match at? schema ["properties", "findings", "items", "properties"] with
    | .obj kv => kv.toList.map fun ((k : String), (_ : Lean.Json)) => k
    | _ => []
  let required := match at? schema ["properties", "findings", "items", "required"] with
    | .arr a => a.toList.filterMap (fun (j : Lean.Json) => j.getStr?.toOption)
    | _ => []
  let labelEnum := match at? schema ["properties", "findings", "items", "properties", "label", "enum"] with
    | .arr a => a.toList.filterMap (fun (j : Lean.Json) => j.getStr?.toOption)
    | _ => []
  let topOk :=
    strAt doc ["contract_version"] == "0.1" &&
    strAt doc ["module"] == "pkg-guard" &&
    !(strAt doc ["version"]).isEmpty &&
    (match doc with
      | .obj kv => kv.toList.all fun (k, _) =>
          ["contract_version", "module", "version", "skipped_lines", "findings"].contains k
      | _ => false)
  let rowsOk := match doc.getObjValD "findings" with
    | .arr a => a.toList.all fun r => match r with
      | .obj kv =>
        let keys := kv.toList.map fun ((k : String), (_ : Lean.Json)) => k
        let ruleOk := match r.getObjValD "rule" with
          | .null => true
          | .str s => Safehouse.Attention.validCursor s
          | _ => false
        let labelOk := match r.getObjValD "label" with
          | .null => true
          | .str s => labelEnum.contains s
          | _ => false
        let statusOk := match (r.getObjValD "status_id").getNat? with
          | .ok 1 | .ok 3 => true
          | _ => false
        keys.all (props.contains ·) && required.all (keys.contains ·) &&
          ruleOk && labelOk && statusOk
      | _ => false
    | _ => false
  !props.isEmpty && !labelEnum.isEmpty && topOk && rowsOk

def listRuleLabelSteps (c : Ctx) : IO Unit := do
  let bin ← binary
  let top := c.root / "pkg-3-11"
  let b ← newBox top
  let _ ← IO.Process.output { cmd := bin.toString, args := #["shims", "install", "--dir", b.shims.toString], env := b.env }
  let now ← Time.now
  IO.FS.writeFile (b.data / "index.tsv")
    ("npm/pkg-guard-test-normal\tMAL-2099-1101\t{\"all\":true}\n" ++
     "pypi/pkg-guard-test-harness\tMAL-2099-1102\t{\"all\":true}\n")
  IO.FS.writeFile (b.data / "index.meta.json") (metaAt now.format)
  IO.FS.writeFile (b.data / "test-records") "MAL-2099-1102\n"

  -- 1. Schema declares `rule` and `label` as optional; block normal and harness `test` packages.
  let schema ← json "../docs/list.schema.json"
  let props := match at? schema ["properties", "findings", "items", "properties"] with
    | .obj kv => kv.toList.map fun ((k : String), (_ : Lean.Json)) => k
    | _ => []
  let required := match at? schema ["properties", "findings", "items", "required"] with
    | .arr a => a.toList.filterMap (fun (j : Lean.Json) => j.getStr?.toOption)
    | _ => []
  let (c1, _) ← b.run "npm" ["install", "pkg-guard-test-normal@1.0.0"]
  let (c2, _) ← b.run "pip" ["install", "pkg-guard-test-harness==1.0.0"]

  let runList : IO Lean.Json := do
    let o ← IO.Process.output { cmd := bin.toString, args := #["list", "--json", "--data", b.data.toString] }
    if o.exitCode != 0 then throw (IO.userError s!"list --json failed: {o.stderr}")
    IO.ofExcept ((Lean.Json.parse o.stdout).mapError IO.userError)
  let byName (doc : Lean.Json) (name : String) : Option Lean.Json :=
    match doc.getObjValD "findings" with
    | .arr a => a.toList.find? fun r => strAt r ["name"] == name
    | _ => none

  let doc1 ← runList
  let norm1 := byName doc1 "pkg-guard-test-normal"
  let test1 := byName doc1 "pkg-guard-test-harness"
  check c "S: open list --json matches schema (optional rule/label; unlabelled omits label, harness has test)"
    (props.contains "rule" && props.contains "label" &&
     !required.contains "rule" && !required.contains "label" &&
     c1 == 1 && c2 == 1 && listMatchesSchema schema doc1 &&
     norm1.any (fun r => strAt r ["rule"] == Audit.ruleMalicious && r.getObjValD "label" == .null) &&
     test1.any (fun r => strAt r ["rule"] == Audit.ruleMalicious && strAt r ["label"] == "test"))

  -- 2. Accept both findings: normal gets label `benign`, harness test keeps label `test`.
  let normUid := (norm1.map (strAt · ["uid"])).getD ""
  let testUid := (test1.map (strAt · ["uid"])).getD ""
  let cli (args : List String) : IO UInt32 :=
    Cli.main (args.take 1 ++ ["--data", b.data.toString] ++ args.drop 1)
      (pure (settings c "")) (pure (noHost c.root))
  let accOk := (← cli ["accept", "--reason", "accepted normal", normUid]) == 0 &&
    (← cli ["accept", "--reason", "accepted test", testUid]) == 0
  let doc2 ← runList
  check c "S: accepted list --json matches schema (normal=benign, harness keeps test)"
    (accOk && listMatchesSchema schema doc2 &&
     (byName doc2 "pkg-guard-test-normal").any (fun r =>
       (r.getObjValD "status_id").compress == "3" &&
       strAt r ["rule"] == Audit.ruleMalicious && strAt r ["label"] == "benign") &&
     (byName doc2 "pkg-guard-test-harness").any (fun r =>
       (r.getObjValD "status_id").compress == "3" &&
       strAt r ["rule"] == Audit.ruleMalicious && strAt r ["label"] == "test"))

  -- 3. Reopen normal finding: label disappears while rule stays.
  let reopenOk := (← cli ["reopen", normUid]) == 0
  let doc3 ← runList
  check c "S: reopened normal record drops label, keeps rule, and matches schema"
    (reopenOk && listMatchesSchema schema doc3 &&
     (byName doc3 "pkg-guard-test-normal").any fun r =>
       (r.getObjValD "status_id").compress == "1" &&
       strAt r ["rule"] == Audit.ruleMalicious && r.getObjValD "label" == .null)

  -- 4. Legacy event without `finding_info.analytic.uid` derives `rule` from `finding_info.types`.
  let legacyLine :=
    "{\"class_uid\":2004,\"activity_id\":1,\"status_id\":1,\"severity_id\":4," ++
    "\"time\":1700000000000,\"time_dt\":\"2026-11-01T00:00:00Z\"," ++
    "\"finding_info\":{\"uid\":\"pkg-0123456789abcdef0123456789abcdef\"," ++
    "\"title\":\"Known-malicious npm package blocked: pkg-guard-test-legacy\"," ++
    "\"types\":[\"malicious-package\"]}," ++
    "\"unmapped\":{\"pkg\":{\"ecosystem\":\"npm\",\"name\":\"pkg-guard-test-legacy\"," ++
    "\"requested\":\"1.0.0\",\"match\":\"version\",\"mal_ids\":[\"MAL-2099-1199\"]," ++
    "\"tool\":\"npm\",\"command\":\"install\",\"action\":\"blocked\"}}}"
  let legacyDoc := Reads.listJson (Events.fold #[legacyLine])
  check c "S: legacy event without analytic.uid derives rule via ruleOfTypes and matches schema"
    (listMatchesSchema schema legacyDoc &&
     (byName legacyDoc "pkg-guard-test-legacy").any fun r =>
       strAt r ["rule"] == Audit.ruleMalicious && r.getObjValD "label" == .null)

private def parseCapturedEnv (text key : String) : String :=
  ((text.splitOn "\n").findSome? fun line =>
    if line.startsWith (key ++ "=") then some (line.drop (key.length + 1)).toString else none).getD ""

private def withinCooldownHours (got : String) (now : Time) (hours : Nat) : Bool :=
  match Time.parse? got with
  | none => false
  | some t =>
    let want := (Cooldown.cutoff now hours).secs
    let diff := (t.secs - want).natAbs
    got.endsWith "Z" && t.nanos == 0 && diff ≤ 60

private def runCooldownCapture (b : Box) (tool : String) (args : List String)
    (extra : Array (String × Option String) := #[]) (cwd : Option System.FilePath := none) :
    IO (UInt32 × String × String) := do
  let envOut := b.top / "env.out"
  if ← envOut.pathExists then IO.FS.removeFile envOut
  let (code, out) ← b.run tool args (#[("ENV_OUT", some envOut.toString)] ++ extra) cwd
  let captured ← if ← envOut.pathExists then IO.FS.readFile envOut else pure ""
  return (code, out, captured)

private def cooldownBasicSteps (c : Ctx) (b : Box) (now : Time) : IO Unit := do
  let parseEnv := parseCapturedEnv
  let withinHours := withinCooldownHours
  let runCapture (tool : String) (args : List String)
      (extra : Array (String × Option String) := #[]) (cwd : Option System.FilePath := none) :=
    runCooldownCapture b tool args extra cwd

  -- 1. Default 72 h active across npm, pip, pip3, and uv pip/tool; argv preserved.
  let (cNpmI, oNpmI, capNpmI) ← runCapture "npm" ["install", "pkg-guard-test-fine@1.0.0"]
  let (cNpmU, _, capNpmU) ← runCapture "npm" ["up", "pkg-guard-test-fine"]
  let (cPipI, _, capPipI) ← runCapture "pip" ["install", "pkg-guard-test-fine==1.0.0"]
  let (cPip3D, _, capPip3D) ← runCapture "pip3" ["download", "pkg-guard-test-fine==1.0.0"]
  let (cUvPip, _, capUvPip) ← runCapture "uv" ["pip", "install", "pkg-guard-test-fine==1.0.0"]
  let (cUvTool, _, capUvTool) ← runCapture "uv" ["tool", "install", "pkg-guard-test-fine"]
  let (cUvRun, _, capUvRun) ← runCapture "uv" ["tool", "run", "pkg-guard-test-fine", "--exclude-newer", "false"]
  let (cUvPkg, _, capUvPkg) ← runCapture "uv" ["pip", "install", "--exclude-newer-package", "pkg-guard-test-fine=false", "pkg-guard-test-fine"]
  check c "U: default 72h cutoff injected for npm/pip/pip3/uv pip/uv tool (argv kept, wrapped/per-pkg flags ignored)"
    (cNpmI == 0 && oNpmI.isEmpty && withinHours (parseEnv capNpmI "npm_config_before") now 72 &&
     parseEnv capNpmI "args" == "install pkg-guard-test-fine@1.0.0" &&
     (parseEnv capNpmI "PIP_UPLOADED_PRIOR_TO").isEmpty && (parseEnv capNpmI "UV_EXCLUDE_NEWER").isEmpty &&
     cNpmU == 0 && withinHours (parseEnv capNpmU "npm_config_before") now 72 &&
     cPipI == 0 && withinHours (parseEnv capPipI "PIP_UPLOADED_PRIOR_TO") now 72 && (parseEnv capPipI "npm_config_before").isEmpty &&
     cPip3D == 0 && withinHours (parseEnv capPip3D "PIP_UPLOADED_PRIOR_TO") now 72 &&
     cUvPip == 0 && withinHours (parseEnv capUvPip "UV_EXCLUDE_NEWER") now 72 &&
     cUvTool == 0 && withinHours (parseEnv capUvTool "UV_EXCLUDE_NEWER") now 72 &&
     cUvRun == 0 && withinHours (parseEnv capUvRun "UV_EXCLUDE_NEWER") now 72 &&
     cUvPkg == 0 && withinHours (parseEnv capUvPkg "UV_EXCLUDE_NEWER") now 72)

  -- 2. uv project/lockfile commands, cargo, and non-installs stay passive.
  let mut uvProjOk := true
  for uvArgs in [["add", "pkg-guard-test-fine"], ["run", "script.py"], ["sync", "--locked"], ["lock"]] do
    let (code, _, cap) ← runCapture "uv" uvArgs
    uvProjOk := uvProjOk && code == 0 && (parseEnv cap "UV_EXCLUDE_NEWER").isEmpty
  let (cCargo, oCargo, capCargo) ← runCapture "cargo" ["install", "pkg-guard-test-fine"]
  let (cNpmR, _, capNpmR) ← runCapture "npm" ["run", "build"]
  let (cPipL, _, capPipL) ← runCapture "pip" ["list"]
  let (cUvL, _, capUvL) ← runCapture "uv" ["pip", "list"]
  check c "U: uv project/lock commands, cargo, and non-install commands receive no cooldown env"
    (uvProjOk && cCargo == 0 && oCargo.isEmpty &&
     (parseEnv capCargo "npm_config_before").isEmpty && (parseEnv capCargo "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     (parseEnv capCargo "UV_EXCLUDE_NEWER").isEmpty &&
     cNpmR == 0 && (parseEnv capNpmR "npm_config_before").isEmpty &&
     cPipL == 0 && (parseEnv capPipL "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     cUvL == 0 && (parseEnv capUvL "UV_EXCLUDE_NEWER").isEmpty)

  -- 3. Explicit override PKG_GUARD_NO_COOLDOWN=1 disables injection; =0 keeps it active.
  let (cOff, _, capOff) ← runCapture "npm" ["install", "pkg-guard-test-fine"] #[("PKG_GUARD_NO_COOLDOWN", some "1")]
  let (cOn, _, capOn) ← runCapture "pip" ["install", "pkg-guard-test-fine"] #[("PKG_GUARD_NO_COOLDOWN", some "0")]
  check c "U: PKG_GUARD_NO_COOLDOWN=1 disables injection and =0 keeps it active"
    (cOff == 0 && (parseEnv capOff "npm_config_before").isEmpty &&
     cOn == 0 && withinHours (parseEnv capOn "PIP_UPLOADED_PRIOR_TO") now 72)

  -- 4. User-supplied cutoff flags and env vars take precedence; value/post-`--` flags do not bypass.
  let (cn1, _, capn1) ← runCapture "npm" ["install", "--before", "2099-01-01", "pkg-guard-test-fine"]
  let (cn2, _, capn2) ← runCapture "npm" ["install", "--no-before", "pkg-guard-test-fine"]
  let (cn3, _, capn3) ← runCapture "npm" ["install", "--tag", "--before", "pkg-guard-test-fine"]
  let (cn4, _, capn4) ← runCapture "npm" ["exec", "--", "cmd", "--before=2099-01-01"]
  let (cn5, _, capn5) ← runCapture "npm" ["install", "pkg-guard-test-fine"] #[("npm_config_before", some "2099-01-01T00:00:00Z")]
  let (cn6, _, capn6) ← runCapture "npm" ["install", "pkg-guard-test-fine"] #[("NPM_CONFIG_BEFORE", some "2099-01-01T00:00:00Z")]
  check c "U: npm user flags/env suppress injection while --tag --before and post-`--` do not bypass"
    (cn1 == 0 && (parseEnv capn1 "npm_config_before").isEmpty &&
     cn2 == 0 && (parseEnv capn2 "npm_config_before").isEmpty &&
     cn3 == 0 && withinHours (parseEnv capn3 "npm_config_before") now 72 &&
     cn4 == 0 && withinHours (parseEnv capn4 "npm_config_before") now 72 &&
     cn5 == 0 && parseEnv capn5 "npm_config_before" == "2099-01-01T00:00:00Z" &&
     cn6 == 0 && (parseEnv capn6 "npm_config_before").isEmpty && parseEnv capn6 "NPM_CONFIG_BEFORE" == "2099-01-01T00:00:00Z")

  let (cp1, _, capp1) ← runCapture "pip" ["install", "--uploaded-prior-to=P1D", "pkg-guard-test-fine"]
  let (cp2, _, capp2) ← runCapture "pip" ["install", "pkg-guard-test-fine"] #[("PIP_UPLOADED_PRIOR_TO", some "P1D")]
  let (cu1, _, capu1) ← runCapture "uv" ["pip", "install", "--exclude-newer", "false", "pkg-guard-test-fine"]
  let (cu2, _, capu2) ← runCapture "uv" ["pip", "install", "pkg-guard-test-fine"] #[("UV_EXCLUDE_NEWER", some "false")]
  check c "U: pip and uv user cutoff flags and env vars take precedence"
    (cp1 == 0 && (parseEnv capp1 "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     cp2 == 0 && parseEnv capp2 "PIP_UPLOADED_PRIOR_TO" == "P1D" &&
     cu1 == 0 && (parseEnv capu1 "UV_EXCLUDE_NEWER").isEmpty &&
     cu2 == 0 && parseEnv capu2 "UV_EXCLUDE_NEWER" == "false")

private def cooldownConfigAndIndexSteps (c : Ctx) (b : Box) (now : Time) : IO Unit := do
  let parseEnv := parseCapturedEnv
  let withinHours := withinCooldownHours
  let runCapture (tool : String) (args : List String)
      (extra : Array (String × Option String) := #[]) (cwd : Option System.FilePath := none) :=
    runCooldownCapture b tool args extra cwd

  -- 5. Config file under ~/.config/pkg-guard/cooldown and XDG_CONFIG_HOME/pkg-guard/cooldown.
  let homeCfg := b.top / ".config" / "pkg-guard" / "cooldown"
  writeAt homeCfg "# custom cooldown\n24h\n"
  let (c24, o24, cap24) ← runCapture "npm" ["install", "pkg-guard-test-fine"]
  let xdgCfgDir := b.top / "xdg-cfg"
  writeAt (xdgCfgDir / "pkg-guard" / "cooldown") "0\n"
  let (cZero, oZero, capZero) ← runCapture "npm" ["install", "pkg-guard-test-fine"]
    #[("XDG_CONFIG_HOME", some xdgCfgDir.toString)]
  writeAt (xdgCfgDir / "pkg-guard" / "cooldown") "not-a-duration\n"
  let (cBad, oBad, capBad) ← runCapture "npm" ["install", "pkg-guard-test-fine"]
    #[("XDG_CONFIG_HOME", some xdgCfgDir.toString)]
  let symCfgDir := b.top / "sym-cfg"
  IO.FS.createDirAll (symCfgDir / "pkg-guard")
  writeAt (b.top / "zero-target") "0\n"
  Net.symlink (b.top / "zero-target").toString (symCfgDir / "pkg-guard" / "cooldown").toString
  let (cSym, oSym, capSym) ← runCapture "npm" ["install", "pkg-guard-test-fine"]
    #[("XDG_CONFIG_HOME", some symCfgDir.toString)]
  IO.FS.removeFile homeCfg
  check c "U: cooldown config handles 24h, XDG 0, invalid fallback (no host path), and symlink refusal"
    (c24 == 0 && o24.isEmpty && withinHours (parseEnv cap24 "npm_config_before") now 24 &&
     cZero == 0 && oZero.isEmpty && (parseEnv capZero "npm_config_before").isEmpty &&
     cBad == 0 && has oBad "cooldown config invalid" && has oBad "using default 72h" &&
       !has oBad xdgCfgDir.toString && withinHours (parseEnv capBad "npm_config_before") now 72 &&
     cSym == 0 && has oSym "cooldown config could not be read" &&
       withinHours (parseEnv capSym "npm_config_before") now 72)

  -- 6a. TOML parser edge checks for uv.toml and pyproject.toml.
  check c "U: uvTomlHasCutoff and pyprojectUvHasCutoff handle datetime, bool, inline table, [pip] scope, and multiline strings"
    ((← Shim.uvTomlHasCutoff false "exclude-newer = \"2099-01-01T00:00:00Z\"\n") &&
     (← Shim.uvTomlHasCutoff false "exclude-newer = 2099-01-01T00:00:00Z\n") &&
     (← Shim.uvTomlHasCutoff false "exclude-newer = false\n") &&
     (← Shim.uvTomlHasCutoff true "[pip]\nexclude-newer = \"72 hours\"\n") &&
     !(← Shim.uvTomlHasCutoff false "[pip]\nexclude-newer = \"72 hours\"\n") &&
     !(← Shim.uvTomlHasCutoff false "exclude-newer = \"\"\n") &&
     (← Shim.pyprojectUvHasCutoff false "[tool.uv]\nexclude-newer = \"2099-01-01\"\n") &&
     (← Shim.pyprojectUvHasCutoff true "[tool.uv.pip]\nexclude-newer = \"2099-01-01\"\n") &&
     !(← Shim.pyprojectUvHasCutoff false "[tool.uv.pip]\nexclude-newer = \"2099-01-01\"\n") &&
     (← Shim.pyprojectUvHasCutoff false "tool = { uv = { exclude-newer = \"2099-01-01\" } }\n") &&
     !(← Shim.pyprojectUvHasCutoff false "[project]\ndescription = \"\"\"\n[tool.uv]\nexclude-newer = \"2099-01-01\"\n\"\"\"\n"))

  -- 6b. .npmrc in project dir, ancestor dir, NPM_CONFIG_USERCONFIG, and commented/null negative control.
  let npmProj := b.top / "proj-npm"
  let npmSub := npmProj / "packages" / "sub"
  IO.FS.createDirAll npmSub
  writeAt (npmProj / ".npmrc") "before = 2099-01-01T00:00:00Z\n"
  let (cn1, _, capn1) ← runCapture "npm" ["install", "pkg-guard-test-fine@1.0.0"] #[] (some npmProj)
  let (cn2, _, capn2) ← runCapture "npm" ["install", "pkg-guard-test-fine@1.0.0"] #[] (some npmSub)
  let npmUserCfg := b.top / "cfg" / "user.npmrc"
  writeAt npmUserCfg "before=2099-01-01\n"
  let (cn3, _, capn3) ← runCapture "npm" ["install", "pkg-guard-test-fine@1.0.0"]
    #[("NPM_CONFIG_USERCONFIG", some npmUserCfg.toString)]
  let npmNullProj := b.top / "proj-npm-null"
  writeAt (npmNullProj / ".npmrc") "# before = 2099-01-01\nbefore = null\n"
  let (cn4, _, capn4) ← runCapture "npm" ["install", "pkg-guard-test-fine@1.0.0"] #[] (some npmNullProj)
  check c "U: .npmrc (project, ancestor, NPM_CONFIG_USERCONFIG) suppresses injection; commented/null does not"
    (cn1 == 0 && (parseEnv capn1 "npm_config_before").isEmpty &&
     cn2 == 0 && (parseEnv capn2 "npm_config_before").isEmpty &&
     cn3 == 0 && (parseEnv capn3 "npm_config_before").isEmpty &&
     cn4 == 0 && withinHours (parseEnv capn4 "npm_config_before") now 72)

  -- 6c. pip.conf via PIP_CONFIG_FILE, XDG_CONFIG_HOME/pip/pip.conf, and section scoping.
  let pipCfg := b.top / "cfg" / "pip.conf"
  writeAt pipCfg "[global]\nuploaded-prior-to = 2099-01-01T00:00:00Z\n"
  let (cp1, _, capp1) ← runCapture "pip" ["install", "pkg-guard-test-fine==1.0.0"] #[("PIP_CONFIG_FILE", some pipCfg.toString)]
  let pipDownloadOnly := b.top / "cfg" / "pip-download.conf"
  writeAt pipDownloadOnly "[download]\nuploaded-prior-to = P7D\n"
  let (cp2, _, capp2) ← runCapture "pip" ["install", "pkg-guard-test-fine==1.0.0"] #[("PIP_CONFIG_FILE", some pipDownloadOnly.toString)]
  let (cp3, _, capp3) ← runCapture "pip" ["download", "pkg-guard-test-fine==1.0.0"] #[("PIP_CONFIG_FILE", some pipDownloadOnly.toString)]
  let pipXdg := b.top / "pip-xdg"
  writeAt (pipXdg / "pip" / "pip.conf") "[install]\nuploaded_prior_to = P7D\n"
  let (cp4, _, capp4) ← runCapture "pip3" ["install", "pkg-guard-test-fine==1.0.0"] #[("XDG_CONFIG_HOME", some pipXdg.toString)]
  check c "U: pip.conf honors [global], per-subcommand sections, and XDG_CONFIG_HOME"
    (cp1 == 0 && (parseEnv capp1 "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     cp2 == 0 && withinHours (parseEnv capp2 "PIP_UPLOADED_PRIOR_TO") now 72 &&
     cp3 == 0 && (parseEnv capp3 "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     cp4 == 0 && (parseEnv capp4 "PIP_UPLOADED_PRIOR_TO").isEmpty)

  -- 6d. uv.toml and pyproject.toml [tool.uv] (including --no-config / ancestor / [pip] scoping).
  let uvProj := b.top / "proj-uv"
  let uvSub := uvProj / "sub"
  IO.FS.createDirAll uvSub
  writeAt (uvProj / "pyproject.toml") "[tool.uv]\nexclude-newer = \"2099-01-01T00:00:00Z\"\n"
  let (cu1, _, capu1) ← runCapture "uv" ["pip", "install", "pkg-guard-test-fine==1.0.0"] #[] (some uvSub)
  let (cu2, _, capu2) ← runCapture "uv" ["pip", "install", "--no-config", "pkg-guard-test-fine==1.0.0"] #[] (some uvSub)
  let uvTomlCfg := b.top / "cfg" / "uv.toml"
  writeAt uvTomlCfg "exclude-newer = \"2099-01-01T00:00:00Z\"\n"
  let (cu3, _, capu3) ← runCapture "uv" ["pip", "install", "pkg-guard-test-fine==1.0.0"] #[("UV_CONFIG_FILE", some uvTomlCfg.toString)]
  let uvXdg := b.top / "uv-xdg"
  writeAt (uvXdg / "uv" / "uv.toml") "[pip]\nexclude-newer = \"72 hours\"\n"
  let (cu4, _, capu4) ← runCapture "uv" ["pip", "install", "pkg-guard-test-fine==1.0.0"] #[("XDG_CONFIG_HOME", some uvXdg.toString)]
  let (cu5, _, capu5) ← runCapture "uv" ["tool", "install", "pkg-guard-test-fine"] #[("XDG_CONFIG_HOME", some uvXdg.toString)]
  check c "U: uv.toml/pyproject.toml honor ancestor discovery, --no-config, UV_CONFIG_FILE, and [pip] scoping"
    (cu1 == 0 && (parseEnv capu1 "UV_EXCLUDE_NEWER").isEmpty &&
     cu2 == 0 && withinHours (parseEnv capu2 "UV_EXCLUDE_NEWER") now 72 &&
     cu3 == 0 && (parseEnv capu3 "UV_EXCLUDE_NEWER").isEmpty &&
     cu4 == 0 && (parseEnv capu4 "UV_EXCLUDE_NEWER").isEmpty &&
     cu5 == 0 && withinHours (parseEnv capu5 "UV_EXCLUDE_NEWER") now 72)

private def cooldownIndexAndMalSteps (c : Ctx) (b : Box) (now : Time) : IO Unit := do
  let parseEnv := parseCapturedEnv
  let withinHours := withinCooldownHours
  let runCapture (tool : String) (args : List String)
      (extra : Array (String × Option String) := #[]) (cwd : Option System.FilePath := none) :=
    runCooldownCapture b tool args extra cwd

  -- 6e. Offline and custom-index flags/env vars skip cooldown injection.
  let (cp1, _, capp1) ← runCapture "pip" ["install", "--no-index", "--find-links", "./wheels", "pkg-guard-test-fine==1.0.0"]
  let (cp2, _, capp2) ← runCapture "pip" ["install", "-f./wheels", "pkg-guard-test-fine==1.0.0"]
  let (cp3, _, capp3) ← runCapture "pip" ["install", "-i", "https://mirror.example/simple", "pkg-guard-test-fine==1.0.0"]
  let (cp4, _, capp4) ← runCapture "pip" ["install", "pkg-guard-test-fine==1.0.0"] #[("PIP_NO_INDEX", some "1")]
  let (cp5, _, capp5) ← runCapture "pip" ["install", "pkg-guard-test-fine==1.0.0"] #[("PIP_NO_INDEX", some "0")]
  let (cu1, _, capu1) ← runCapture "uv" ["pip", "install", "--no-index", "--find-links", "./wheels", "pkg-guard-test-fine==1.0.0"]
  let (cu2, _, capu2) ← runCapture "uv" ["pip", "install", "--default-index", "https://mirror.example/simple", "pkg-guard-test-fine==1.0.0"]
  let (cu3, _, capu3) ← runCapture "uv" ["tool", "run", "pkg-guard-test-fine", "--find-links", "./wheels"]
  let (cn1, _, capn1) ← runCapture "npm" ["install", "--registry", "https://mirror.example", "pkg-guard-test-fine@1.0.0"]
  let (cn2, _, capn2) ← runCapture "npm" ["install", "pkg-guard-test-fine@1.0.0"] #[("npm_config_registry", some "https://mirror.example")]
  check c "U: offline and custom-index flags/envs skip cooldown; PIP_NO_INDEX=0 and wrapped --find-links keep it"
    (cp1 == 0 && (parseEnv capp1 "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     cp2 == 0 && (parseEnv capp2 "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     cp3 == 0 && (parseEnv capp3 "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     cp4 == 0 && (parseEnv capp4 "PIP_UPLOADED_PRIOR_TO").isEmpty &&
     cp5 == 0 && withinHours (parseEnv capp5 "PIP_UPLOADED_PRIOR_TO") now 72 &&
     cu1 == 0 && (parseEnv capu1 "UV_EXCLUDE_NEWER").isEmpty &&
     cu2 == 0 && (parseEnv capu2 "UV_EXCLUDE_NEWER").isEmpty &&
     cu3 == 0 && withinHours (parseEnv capu3 "UV_EXCLUDE_NEWER") now 72 &&
     cn1 == 0 && (parseEnv capn1 "npm_config_before").isEmpty &&
     cn2 == 0 && (parseEnv capn2 "npm_config_before").isEmpty)

  -- 7. Interaction with MAL check: MAL block still stops before exec; missing index still injects cooldown.
  let (cMal, oMal, capMal) ← runCapture "npm" ["install", "pkg-guard-test-bad@1.0.0"]
    #[("PKG_GUARD_NO_COOLDOWN", some "1")]
  let emptyXdg := b.top / "no-index-xdg"
  IO.FS.createDirAll emptyXdg
  let (cNoIdx, oNoIdx, capNoIdx) ← runCapture "uv" ["pip", "install", "pkg-guard-test-fine"]
    #[("XDG_DATA_HOME", some emptyXdg.toString)]
  check c "U: MAL block still fires with PKG_GUARD_NO_COOLDOWN=1; missing index still injects cooldown"
    (cMal == 1 && has oMal "MAL-2099-0001" && capMal.isEmpty &&
     cNoIdx == 0 && has oNoIdx "no malicious-package index" && withinHours (parseEnv capNoIdx "UV_EXCLUDE_NEWER") now 72)

def cooldownSteps (c : Ctx) : IO Unit := do
  let bin ← binary
  let b ← newBox (c.root / "cooldown")
  let o ← IO.Process.output { cmd := bin.toString, args := #["shims", "install", "--dir", b.shims.toString], env := b.env }
  if o.exitCode != 0 then throw (IO.userError s!"U: shims install failed: {o.stderr}")
  IO.FS.writeFile (b.data / "index.tsv") "npm/pkg-guard-test-bad\tMAL-2099-0001\t{\"all\":true}\n"
  IO.FS.writeFile (b.data / "index.meta.json") (metaAt (← Time.now).format)

  -- Fake tools that record argv and the injected cutoff env vars.
  let fakeScript :=
    "#!/bin/sh\n" ++
    "printf 'args=%s\\nnpm_config_before=%s\\nNPM_CONFIG_BEFORE=%s\\nPIP_UPLOADED_PRIOR_TO=%s\\nUV_EXCLUDE_NEWER=%s\\n' " ++
      "\"$*\" \"${npm_config_before:-}\" \"${NPM_CONFIG_BEFORE:-}\" \"${PIP_UPLOADED_PRIOR_TO:-}\" \"${UV_EXCLUDE_NEWER:-}\" > \"$ENV_OUT\"\n" ++
    "echo \"$0 $*\" >> \"$MARK\"\n"
  for tool in Shim.tools do
    IO.FS.writeFile (b.real / tool) fakeScript
    IO.setAccessRights (b.real / tool) { user := { read := true, write := true, execution := true } }

  let now ← Time.now
  cooldownBasicSteps c b now
  cooldownConfigAndIndexSteps c b now
  cooldownIndexAndMalSteps c b now

/-! ## V: Direct Lean nvm global `node_modules` audit -/

def nvmAuditSteps (c : Ctx) : IO Unit := do
  let top := c.root / "nvm-audit"
  let nvmRoot := top / "nvm"
  let v20 := nvmRoot / "versions" / "node" / "v20.19.0" / "lib" / "node_modules"
  let v22 := nvmRoot / "versions" / "node" / "v22.12.0" / "lib" / "node_modules"
  writeAt (v20 / "pkg-guard-test-mal" / "package.json")
    "{\"name\":\"pkg-guard-test-mal\",\"version\":\"1.0.0\"}\n"
  writeAt (v20 / "@scope" / "pkg-guard-test-scoped" / "package.json")
    "{\"name\":\"@scope/pkg-guard-test-scoped\",\"version\":\"2.0.0\"}\n"
  writeAt (v20 / ".bin" / "pkg-guard-test-mal" / "package.json")
    "{\"name\":\"pkg-guard-test-mal\",\"version\":\"9.9.9\"}\n"
  writeAt (v20 / "meta-only" / "package.json") "{\"type\":\"module\"}\n"
  -- Duplicate of pkg-guard-test-mal@1.0.0 in a second node version must be deduplicated.
  writeAt (v22 / "pkg-guard-test-mal" / "package.json")
    "{\"name\":\"pkg-guard-test-mal\",\"version\":\"1.0.0\"}\n"
  writeAt (v22 / "pkg-guard-test-fine" / "package.json")
    "{\"name\":\"pkg-guard-test-fine\",\"version\":\"1.0.0\"}\n"
  -- Symlinks (version alias and symlinked package) must never be followed.
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (nvmRoot / "versions" / "node" / "v22.12.0").toString,
    (nvmRoot / "versions" / "node" / "current").toString] }
  let externalPkg := top / "external-pkg"
  writeAt (externalPkg / "package.json") "{\"name\":\"pkg-guard-test-hostmal\",\"version\":\"1.0.0\"}\n"
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", externalPkg.toString, (v22 / "linked-pkg").toString] }

  let data := top / "data"
  IO.FS.createDirAll (data / "runs")
  IO.FS.writeFile (data / "index.tsv")
    ("npm/@scope/pkg-guard-test-scoped\tMAL-2099-0802\t{\"versions\":[\"2.0.0\"]}\n" ++
     "npm/pkg-guard-test-hostmal\tMAL-2099-0803\t{\"all\":true}\n" ++
     "npm/pkg-guard-test-mal\tMAL-2099-0801\t{\"all\":true}\n")
  IO.FS.writeFile (data / "advisories.tsv") ""
  IO.FS.writeFile (data / "kev.txt") ""
  IO.FS.writeFile (data / "index.meta.json") (metaAt (← Time.now).format)
  let empty := top / "empty"
  IO.FS.createDirAll empty

  -- Run with NO `npm` binary available (missing-npm), mirroring systemd PATH.
  let hs : Host.Settings := {
    dpkgStatus := top / "missing-dpkg", kernelRelease := top / "missing-kernel",
    goDirs := [], nvmDirs := [nvmRoot / "versions" / "node"],
    uv := (top / "missing-uv").toString, npm := (top / "missing-npm").toString }
  let code1 ← leanAudit c data [empty] hs
  let fs1 ← auditFindings data
  let r1 ← lastRun data
  let att1 ← attentionItems data
  let auditRaw ← if ← (data / "audit.json").pathExists then IO.FS.readFile (data / "audit.json") else pure ""
  let evRaw ← if ← (data / "audit-events.jsonl").pathExists then IO.FS.readFile (data / "audit-events.jsonl") else pure ""
  let attRaw := (Lean.Json.arr att1.toArray).compress
  let noHostPath (s : String) : Bool :=
    !has s nvmRoot.toString && !has s "versions/node" && !has s top.toString
  check c "V: direct Lean nvm audit finds unscoped/scoped MAL without npm on PATH and leaks zero host paths"
    (code1 == 0 && fs1.length == 2 &&
     strAt r1 ["mode", "npm_global"] == "3" &&
     (findingAt fs1 "host" "npm global" "pkg-guard-test-mal").isSome &&
     (findingAt fs1 "host" "npm global" "@scope/pkg-guard-test-scoped").isSome &&
     (findingAt fs1 "host" "npm global" "pkg-guard-test-hostmal").isNone &&
     att1.length == 2 &&
     noHostPath auditRaw && noHostPath evRaw && noHostPath attRaw)

  -- Corrupt package.json fails the nvm source and keeps existing findings open (P21).
  writeAt (v22 / "broken" / "package.json") "{"
  let code2 ← leanAudit c data [empty] hs
  let fs2 ← auditFindings data
  let r2 ← lastRun data
  check c "V: corrupt nvm package.json skips npm_global and holds open findings"
    (code2 == 0 && strAt r2 ["mode", "npm_global"] == "skipped" && fs2.length == 2)

  -- Removing broken and pkg-guard-test-mal closes only pkg-guard-test-mal.
  IO.FS.removeDirAll (v22 / "broken")
  IO.FS.removeDirAll (v20 / "pkg-guard-test-mal")
  IO.FS.removeDirAll (v22 / "pkg-guard-test-mal")
  let code3 ← leanAudit c data [empty] hs
  let fs3 ← auditFindings data
  let r3 ← lastRun data
  check c "V: removing nvm global package resolves its finding cleanly"
    (code3 == 0 && strAt r3 ["mode", "npm_global"] == "2" &&
     strAt r3 ["mode", "resolved"] == "1" && fs3.length == 1 &&
     (findingAt fs3 "host" "npm global" "@scope/pkg-guard-test-scoped").isSome)

  -- Real-binary check: NVM_DIR with empty PATH (no npm executable) audits nvm directly.
  let bin ← binary
  let dataBin := top / "data-bin"
  IO.FS.createDirAll (dataBin / "runs")
  IO.FS.writeFile (dataBin / "index.tsv")
    "npm/@scope/pkg-guard-test-scoped\tMAL-2099-0802\t{\"versions\":[\"2.0.0\"]}\n"
  IO.FS.writeFile (dataBin / "advisories.tsv") ""
  IO.FS.writeFile (dataBin / "kev.txt") ""
  IO.FS.writeFile (dataBin / "index.meta.json") (metaAt (← Time.now).format)
  let o ← IO.Process.output {
    cmd := bin.toString,
    args := #["audit", "--data", dataBin.toString, "--root", empty.toString],
    env := #[("HOME", some (top / "no-home").toString), ("PATH", some empty.toString),
             ("NVM_DIR", some nvmRoot.toString)] }
  let rBin ← lastRun dataBin
  check c "V: real binary audits NVM_DIR without npm on PATH"
    (o.exitCode == 0 && strAt rBin ["mode", "npm_global"] == "2" &&
     (← auditFindings dataBin).length == 1 && !has o.stdout nvmRoot.toString)

/-! ## W: `fixture_recall` in `status --json` & contract schema validation -/

private partial def tomlValueToJson : Lake.Toml.Value → Except String Lean.Json
  | .string _ s => .ok (.str s)
  | .integer _ n => .ok (Lean.Json.num (Lean.JsonNumber.fromInt n))
  | .float _ x =>
    match Lean.JsonNumber.fromFloat? x with
    | .inr n => .ok (.num n)
    | .inl _ => .error "non-finite float in TOML"
  | .boolean _ b => .ok (.bool b)
  | .dateTime _ dt => .ok (.str (toString dt))
  | .array _ xs => .arr <$> xs.mapM tomlValueToJson
  | .table' _ t => tomlTableToJson t
where
  tomlTableToJson (t : Lake.Toml.Table) : Except String Lean.Json := do
    let pairs ← t.items.toList.mapM fun (k, v) => do
      let key ← match k with
        | .str .anonymous s => .ok s
        | _ => .error "invalid TOML key"
      return (key, ← tomlValueToJson v)
    return Lean.Json.mkObj pairs

private def parseTomlJson (fileName text : String) : IO (Except String Lean.Json) := do
  let ictx := Lean.Parser.mkInputContext text fileName
  match ← (Lake.Toml.loadToml ictx).toBaseIO with
  | .error _ => return .error "not TOML"
  | .ok table => return tomlValueToJson (.table' .missing table)

def fixtureRecallSteps (c : Ctx) : IO Unit := do
  let bin ← binary
  let top := c.root / "recall"
  let data := top / "data"
  IO.FS.createDirAll (data / "runs")
  IO.FS.writeFile (data / "index.meta.json") (metaAt (← Time.now).format)
  let o ← IO.Process.output { cmd := bin.toString, args := #["status", "--json", "--data", data.toString] }
  let parsed := Lean.Json.parse o.stdout
  let batch := parsed >>= Lean.fromJson? (α := Safehouse.Status.Batch)
  let schemaCompiled := Safehouse.Schema.Validate.compile Safehouse.Schema.batchStatusSchema
  let schemaOk := match parsed, schemaCompiled with
    | .ok doc, .ok sch => Safehouse.Schema.Validate.isValid sch doc
    | _, _ => false
  let recallOk := match batch with
    | .ok b =>
      match b.fixtureRecall with
      | some rows =>
        Safehouse.Status.fixtureRecallProblem rows == none &&
          rows.size == 3 &&
          rows.any (fun r => r.rule == Audit.ruleMalicious && r.fired == r.fixtures && 1 ≤ r.fixtures) &&
          rows.any (fun r => r.rule == Audit.ruleVulnerable && r.fired == r.fixtures && 1 ≤ r.fixtures) &&
          rows.any (fun r => r.rule == Observe.ruleInstalled && r.fired == r.fixtures && 1 ≤ r.fixtures) &&
          rows.all (fun r => match r.checkedAt with | some t => t.endsWith "Z" | none => false)
      | none => false
    | .error _ => false
  check c "W: status --json emits contract-valid fixture_recall passing v0.25.0 batch-status schema"
    (o.exitCode == 0 && schemaOk && recallOk)

  -- Validate safehouse.module.toml (including [commands.observe]) against core v0.25.0 manifest schema.
  let coreSchemas := [
    (".lake/packages/safehouse-core/contract/schemas/manifest.schema.json" : System.FilePath),
    ("../../core/contract/schemas/manifest.schema.json" : System.FilePath)
  ]
  let mut manifestSchema? : Option System.FilePath := none
  for p in coreSchemas do
    if ← p.pathExists then manifestSchema? := some p; break
  match manifestSchema? with
  | none => check c "W: manifest.schema.json located" false
  | some sp =>
    let tomlText ← IO.FS.readFile "../safehouse.module.toml"
    let manifestOk := match ← parseTomlJson "../safehouse.module.toml" tomlText,
        Lean.Json.parse (← IO.FS.readFile sp) >>= Safehouse.Schema.Validate.compile with
      | .ok doc, .ok sch => Safehouse.Schema.Validate.isValid sch doc
      | _, _ => false
    check c "W: safehouse.module.toml (with [commands.observe]) passes core v0.25.0 manifest.schema.json"
      manifestOk

/-! ## X: Split-UID shim-bypass watch (`observe`, `watch` over pinned `SO_PEERCRED` `AF_UNIX`, and systemd units) -/

private def fakeWatchServerPy : String :=
  "import http.server, json, os, socketserver, subprocess, sys, threading\n" ++
  "sock_dir, mode, bin_path, data_dir, token, req_log, gw_log = sys.argv[1:8]\n" ++
  "STOP_EV = threading.Event()\n" ++
  "sniff_sock = os.path.join(sock_dir, 'sniff-api.sock')\n" ++
  "gw_sock = os.path.join(sock_dir, 'gateway.sock')\n" ++
  "PAIR_CODE = 'a' * 64\n" ++
  "PROOF_HEX = 'b' * 64\n" ++
  "COOKIE_VAL = 'v1.test.9999999999.deadbeef'\n" ++
  "SHIM_UID = '11111111-1111-5111-8111-111111111111'\n" ++
  "MAL_UID  = '22222222-2222-5222-8222-222222222222'\n" ++
  "AGT_UID  = '33333333-3333-5333-8333-333333333333'\n" ++
  "NPX_UID  = '44444444-4444-5444-8444-444444444444'\n" ++
  "HUM_UID  = '55555555-5555-5555-8555-555555555555'\n" ++
  "PAGE1 = [\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T10:00:01Z',\n" ++
  "   'process': {'pid': 101, 'uid': SHIM_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'human'}}},\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T10:00:02Z',\n" ++
  "   'process': {'pid': 102, 'uid': MAL_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install --registry=https://mirror.invalid/registry-path pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'program'}}},\n" ++
  "]\n" ++
  "PAGE2 = [\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T10:00:03Z',\n" ++
  "   'process': {'pid': 103, 'uid': AGT_UID, 'file': {'path': '/usr/bin/python3'},\n" ++
  "               'cmd_line': '/usr/bin/python3 -m pip install pkg-guard-test-fine==1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}},\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T10:00:04Z',\n" ++
  "   'process': {'pid': 104, 'uid': NPX_UID, 'file': {'path': '/usr/bin/npx'},\n" ++
  "               'cmd_line': 'npx -y pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'human'}}},\n" ++
  "  {'activity_id': 1, 'time_dt': '2099-12-31T23:59:59Z',\n" ++
  "   'process': {'pid': 105, 'uid': HUM_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-fine@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'human'}}},\n" ++
  "]\n" ++
  "PROCS = {\n" ++
  "  SHIM_UID: [{'activity_id': 1, 'process': {'file': {'path': '/home/u/.local/lib/pkg-guard/bin/npm'}}},\n" ++
  "             {'activity_id': 1, 'process': {'file': {'path': '/usr/bin/npm'}}}],\n" ++
  "  MAL_UID:  [{'activity_id': 1, 'process': {'file': {'path': '/usr/bin/npm'}}}],\n" ++
  "  AGT_UID:  [{'activity_id': 1, 'process': {'file': {'path': '/usr/bin/python3'}}}],\n" ++
  "  NPX_UID:  [{'activity_id': 1, 'process': {'file': {'path': '/home/u/.local/lib/pkg-guard/bin/npm', 'path_truncated': True}}},\n" ++
  "             {'activity_id': 1, 'process': {'file': {'path': '/usr/bin/npx'}}}],\n" ++
  "  HUM_UID:  [{'activity_id': 1, 'process': {'file': {'path': '/usr/bin/npm'}}}],\n" ++
  "}\n" ++
  "SPOOF_UID    = '61111111-1111-5111-8111-111111111111'\n" ++
  "NONADJ_UID   = '62222222-2222-5222-8222-222222222222'\n" ++
  "LATER_UID    = '63333333-3333-5333-8333-333333333333'\n" ++
  "REALSHIM_UID = '64444444-4444-5444-8444-444444444444'\n" ++
  "SYSSHIM_UID  = '65555555-5555-5555-8555-555555555555'\n" ++
  "CUSTOM_UID   = '66666666-6666-5666-8666-666666666666'\n" ++
  "BYPASS_ITEMS = [\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T11:00:01Z',\n" ++
  "   'process': {'pid': 201, 'uid': SPOOF_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}},\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T11:00:02Z',\n" ++
  "   'process': {'pid': 202, 'uid': NONADJ_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}},\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T11:00:03Z',\n" ++
  "   'process': {'pid': 203, 'uid': LATER_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}},\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T11:00:04Z',\n" ++
  "   'process': {'pid': 204, 'uid': REALSHIM_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}},\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T11:00:05Z',\n" ++
  "   'process': {'pid': 205, 'uid': SYSSHIM_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}},\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T11:00:06Z',\n" ++
  "   'process': {'pid': 206, 'uid': CUSTOM_UID, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}},\n" ++
  "]\n" ++
  "PROCS.update({\n" ++
  "  SPOOF_UID:    [{'activity_id': 1, 'time_dt': '2026-12-17T11:00:00Z', 'process': {'file': {'path': '/tmp/x/pkg-guard'}}},\n" ++
  "                 {'activity_id': 1, 'time_dt': '2026-12-17T11:00:01Z', 'process': {'file': {'path': '/usr/bin/npm'}, 'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'}}],\n" ++
  "  NONADJ_UID:   [{'activity_id': 1, 'time_dt': '2026-12-17T11:00:00Z', 'process': {'file': {'path': '/home/u/.local/lib/pkg-guard/bin/npm'}}},\n" ++
  "                 {'activity_id': 1, 'time_dt': '2026-12-17T11:00:01Z', 'process': {'file': {'path': '/usr/bin/env'}}},\n" ++
  "                 {'activity_id': 1, 'time_dt': '2026-12-17T11:00:02Z', 'process': {'file': {'path': '/usr/bin/npm'}, 'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'}}],\n" ++
  "  LATER_UID:    [{'activity_id': 1, 'time_dt': '2026-12-17T11:00:00Z', 'process': {'file': {'path': '/home/u/.local/bin/pkg-guard'}}},\n" ++
  "                 {'activity_id': 1, 'time_dt': '2026-12-17T11:00:01Z', 'process': {'file': {'path': '/usr/bin/npm'}, 'cmd_line': '/usr/bin/npm --version'}},\n" ++
  "                 {'activity_id': 1, 'time_dt': '2026-12-17T11:00:03Z', 'process': {'file': {'path': '/usr/bin/npm'}, 'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'}}],\n" ++
  "  REALSHIM_UID: [{'activity_id': 1, 'time_dt': '2026-12-17T11:00:03Z', 'process': {'file': {'path': '/home/u/.local/lib/pkg-guard/bin/npm'}}},\n" ++
  "                 {'activity_id': 1, 'time_dt': '2026-12-17T11:00:04Z', 'process': {'file': {'path': '/usr/bin/npm'}, 'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'}}],\n" ++
  "  SYSSHIM_UID:  [{'activity_id': 1, 'time_dt': '2026-12-17T11:00:04Z', 'process': {'file': {'path': '/usr/local/libexec/pkg-guard'}}},\n" ++
  "                 {'activity_id': 1, 'time_dt': '2026-12-17T11:00:05Z', 'process': {'file': {'path': '/usr/bin/npm'}, 'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'}}],\n" ++
  "  CUSTOM_UID:   [{'activity_id': 1, 'time_dt': '2026-12-17T11:00:05Z', 'process': {'file': {'path': '/opt/alice/.local/bin/pkg-guard'}}},\n" ++
  "                 {'activity_id': 1, 'time_dt': '2026-12-17T11:00:06Z', 'process': {'file': {'path': '/usr/bin/npm'}, 'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'}}],\n" ++
  "})\n" ++
  "B_UIDS = [f'7{i}000000-0000-5000-8000-00000000000{i}' for i in range(1, 6)]\n" ++
  "for u in B_UIDS:\n" ++
  "  PROCS[u] = [{'activity_id': 1, 'process': {'file': {'path': '/usr/bin/npm'}}}]\n" ++
  "SAME_MS_ITEMS = [\n" ++
  "  {'activity_id': 1, 'time_dt': '2026-12-17T12:00:01Z',\n" ++
  "   'process': {'pid': 300 + i, 'uid': u, 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}}\n" ++
  "  for i, u in enumerate(B_UIDS)\n" ++
  "]\n" ++
  "BACKLOG_PAGES = {\n" ++
  "  '':   ([{'activity_id': 1, 'time_dt': '2026-12-17T12:01:01Z',\n" ++
  "           'process': {'pid': 401, 'uid': B_UIDS[0], 'file': {'path': '/usr/bin/npm'},\n" ++
  "                       'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "           'unmapped': {'sniff': {'origin': 'agent'}}}], 'bp2'),\n" ++
  "  'bp2': ([{'activity_id': 1, 'time_dt': '2026-12-17T12:01:02Z',\n" ++
  "            'process': {'pid': 402, 'uid': B_UIDS[1], 'file': {'path': '/usr/bin/npm'},\n" ++
  "                        'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "            'unmapped': {'sniff': {'origin': 'agent'}}}], 'bp3'),\n" ++
  "  'bp3': ([{'activity_id': 1, 'time_dt': '2026-12-17T12:01:03Z',\n" ++
  "            'process': {'pid': 403, 'uid': B_UIDS[2], 'file': {'path': '/usr/bin/npm'},\n" ++
  "                        'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "            'unmapped': {'sniff': {'origin': 'agent'}}}], None),\n" ++
  "}\n" ++
  "ORDERED_3_ITEMS = [\n" ++
  "  {'activity_id': 1, 'time_dt': f'2026-12-17T12:02:0{i+1}Z',\n" ++
  "   'process': {'pid': 500 + i, 'uid': B_UIDS[i], 'file': {'path': '/usr/bin/npm'},\n" ++
  "               'cmd_line': '/usr/bin/npm install pkg-guard-test-mal@1.0.0'},\n" ++
  "   'unmapped': {'sniff': {'origin': 'agent'}}}\n" ++
  "  for i in range(3)\n" ++
  "]\n" ++
  "class UnixServer(socketserver.ThreadingUnixStreamServer):\n" ++
  "  allow_reuse_address = True\n" ++
  "class SniffHandler(http.server.BaseHTTPRequestHandler):\n" ++
  "  protocol_version = 'HTTP/1.1'\n" ++
  "  def log_message(self, *a): pass\n" ++
  "  def do_GET(self):\n" ++
  "    with open(req_log, 'a') as f: f.write(self.path + '\\n')\n" ++
  "    if self.headers.get('Authorization') != 'Bearer ' + token:\n" ++
  "      self.send_response(401); self.send_header('Content-Length', '0'); self.end_headers(); return\n" ++
  "    if self.path.startswith('/processes?'):\n" ++
  "      if mode == 'quiet':\n" ++
  "        doc = {'items': [], 'next_cursor': None}\n" ++
  "      elif mode == 'shim_bypass':\n" ++
  "        doc = {'items': BYPASS_ITEMS, 'next_cursor': None}\n" ++
  "      elif mode == 'backlog_submits':\n" ++
  "        doc = {'items': SAME_MS_ITEMS, 'next_cursor': None}\n" ++
  "      elif mode == 'backlog_pages':\n" ++
  "        cur = ''\n" ++
  "        if 'cursor=bp2' in self.path: cur = 'bp2'\n" ++
  "        elif 'cursor=bp3' in self.path: cur = 'bp3'\n" ++
  "        its, nxt = BACKLOG_PAGES[cur]\n" ++
  "        doc = {'items': its, 'next_cursor': nxt}\n" ++
  "      elif mode == 'slow_page2':\n" ++
  "        cur = ''\n" ++
  "        if 'cursor=bp2' in self.path:\n" ++
  "          STOP_EV.wait(2.0)\n" ++
  "          if STOP_EV.is_set(): return\n" ++
  "          cur = 'bp2'\n" ++
  "        elif 'cursor=bp3' in self.path: cur = 'bp3'\n" ++
  "        its, nxt = BACKLOG_PAGES[cur]\n" ++
  "        doc = {'items': its, 'next_cursor': nxt}\n" ++
  "      elif mode in ('backlog_lookups', 'fail_second', 'fail_second_ok', 'missing_index'):\n" ++
  "        doc = {'items': ORDERED_3_ITEMS, 'next_cursor': None}\n" ++
  "      elif 'cursor=p2' in self.path:\n" ++
  "        doc = {'items': PAGE2, 'next_cursor': None}\n" ++
  "      else:\n" ++
  "        doc = {'items': PAGE1, 'next_cursor': 'p2'}\n" ++
  "      raw = json.dumps(doc).encode()\n" ++
  "      self.send_response(200); self.send_header('Content-Type', 'application/json')\n" ++
  "      self.send_header('Content-Length', str(len(raw))); self.end_headers(); self.wfile.write(raw)\n" ++
  "    elif self.path.startswith('/processes/'):\n" ++
  "      uid = self.path.split('/processes/', 1)[1]\n" ++
  "      if uid in PROCS:\n" ++
  "        raw = json.dumps({'events': PROCS[uid]}).encode()\n" ++
  "        self.send_response(200); self.send_header('Content-Type', 'application/json')\n" ++
  "        self.send_header('Content-Length', str(len(raw))); self.end_headers(); self.wfile.write(raw)\n" ++
  "      else:\n" ++
  "        self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers()\n" ++
  "    else:\n" ++
  "      self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers()\n" ++
  "class GwHandler(http.server.BaseHTTPRequestHandler):\n" ++
  "  protocol_version = 'HTTP/1.1'\n" ++
  "  def log_message(self, *a): pass\n" ++
  "  def do_POST(self):\n" ++
  "    n = int(self.headers.get('Content-Length', '0'))\n" ++
  "    body = self.rfile.read(n) if n > 0 else b''\n" ++
  "    with open(gw_log, 'a') as f: f.write(self.path + ' ' + body.decode('utf-8', 'replace') + '\\n')\n" ++
  "    if self.path == '/pair':\n" ++
  "      if self.headers.get('Authorization') != 'Bearer ' + token:\n" ++
  "        self.send_response(401); self.send_header('Content-Length', '0'); self.end_headers(); return\n" ++
  "      raw = json.dumps({'code': PAIR_CODE}).encode()\n" ++
  "      self.send_response(200); self.send_header('Content-Type', 'application/json')\n" ++
  "      self.send_header('Content-Length', str(len(raw))); self.end_headers(); self.wfile.write(raw)\n" ++
  "    elif self.path == '/m/pkg-guard/commands/observe':\n" ++
  "      if self.headers.get('Cookie') != 'safehouse_session=' + COOKIE_VAL or self.headers.get('X-Safehouse-Proof') != PROOF_HEX:\n" ++
  "        self.send_response(401); self.send_header('Content-Length', '0'); self.end_headers(); return\n" ++
  "      params = json.loads(body.decode())['params']\n" ++
  "      if mode == 'fail_second' and params['process_uid'] == B_UIDS[1]:\n" ++
  "        self.send_response(502); self.send_header('Content-Length', '0'); self.end_headers(); return\n" ++
  "      cmd = [bin_path, 'observe', '--data', data_dir,\n" ++
  "             '--process-uid', params['process_uid'], '--observed-at', params['observed_at'],\n" ++
  "             '--tool', params['tool'], '--command', params['command'],\n" ++
  "             '--package', params['package'], '--version', params['version'],\n" ++
  "             '--origin', params['origin'], '--pid', params['pid']]\n" ++
  "      res = subprocess.run(cmd, capture_output=True, text=True)\n" ++
  "      if res.returncode != 0:\n" ++
  "        self.send_response(502); self.send_header('Content-Length', '0'); self.end_headers(); return\n" ++
  "      raw = json.dumps({'exit_code': 0, 'output': res.stdout}).encode()\n" ++
  "      self.send_response(200); self.send_header('Content-Type', 'application/json')\n" ++
  "      self.send_header('Content-Length', str(len(raw))); self.end_headers(); self.wfile.write(raw)\n" ++
  "    else:\n" ++
  "      self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers()\n" ++
  "  def do_GET(self):\n" ++
  "    with open(gw_log, 'a') as f: f.write(self.path + '\\n')\n" ++
  "    if self.path == '/pair/' + PAIR_CODE:\n" ++
  "      self.send_response(303)\n" ++
  "      self.send_header('Set-Cookie', 'safehouse_session=' + COOKIE_VAL + '; HttpOnly; SameSite=Strict')\n" ++
  "      self.send_header('Location', '/#proof=' + PROOF_HEX)\n" ++
  "      self.send_header('Content-Length', '0')\n" ++
  "      self.end_headers()\n" ++
  "    else:\n" ++
  "      self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers()\n" ++
  "s1 = UnixServer(sniff_sock, SniffHandler)\n" ++
  "s2 = UnixServer(gw_sock, GwHandler)\n" ++
  "os.chmod(sniff_sock, 0o660)\n" ++
  "os.chmod(gw_sock, 0o660)\n" ++
  "t1 = threading.Thread(target=s1.serve_forever, daemon=True)\n" ++
  "t2 = threading.Thread(target=s2.serve_forever, daemon=True)\n" ++
  "t1.start(); t2.start()\n" ++
  "print('READY', flush=True)\n" ++
  "sys.stdin.read()\n" ++
  "STOP_EV.set()\n" ++
  "s1.shutdown(); s2.shutdown()\n" ++
  "s1.server_close(); s2.server_close()\n"

def pkg19Steps (c : Ctx) : IO Unit := do
  let bin ← binary
  let top := c.root / "pkg19"
  IO.FS.createDirAll top

  -- 1. Shipped split-UID watch service and 15-min timer checks.
  let svcLines ← lines ("../deploy/systemd/pkg-guard-watch.service" : System.FilePath)
  let tmrLines ← lines ("../deploy/systemd/pkg-guard-watch.timer" : System.FilePath)
  let kv (ls : List String) (k : String) : Option String :=
    ls.findSome? fun l => if l.startsWith (k ++ "=") then some (l.drop (k.length + 1)).toString else none
  check c "X: shipped pkg-guard-watch.{service,timer} enforce User=safehouse, ProtectHome=yes, AF_UNIX, 15min"
    (kv svcLines "User" == some "safehouse" &&
     kv svcLines "Group" == some "safehouse" &&
     kv svcLines "Type" == some "oneshot" &&
     kv svcLines "ExecStart" == some "/usr/local/libexec/pkg-guard watch" &&
     kv svcLines "ProtectHome" == some "yes" &&
     kv svcLines "ProtectSystem" == some "strict" &&
     kv svcLines "RestrictAddressFamilies" == some "AF_UNIX" &&
     kv svcLines "IPAddressDeny" == some "any" &&
     kv svcLines "NoNewPrivileges" == some "yes" &&
     kv svcLines "LimitCORE" == some "0" &&
     kv svcLines "CoredumpFilter" == some "0" &&
     kv svcLines "StateDirectory" == some "pkg-guard-watch" &&
     kv svcLines "StateDirectoryMode" == some "0700" &&
     kv tmrLines "OnUnitActiveSec" == some "15min")

  -- 2. Direct `pkg-guard observe` CLI checks (OSV High, unpinned Medium, agent Medium, human ignored, dedupe, schema).
  let obsData := top / "obs-data"
  IO.FS.createDirAll obsData
  IO.FS.writeFile (obsData / "index.tsv")
    ("npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n" ++
     "pypi/pkg-guard-test-pin\tMAL-2099-0902\t{\"versions\":[\"1.0.0\"]}\n")
  IO.FS.writeFile (obsData / "index.meta.json") (metaAt (← Time.now).format)
  IO.FS.writeFile (obsData / "test-records") "MAL-2099-0901\n"
  let runObs (extra : Array String) : IO IO.Process.Output :=
    IO.Process.output { cmd := bin.toString, args := #["observe", "--data", obsData.toString] ++ extra }
  let oHigh ← runObs #[
    "--process-uid", "aaaaaaaa-aaaa-5aaa-8aaa-aaaaaaaaaaaa",
    "--observed-at", "2026-12-17T10:00:00Z", "--tool", "npm", "--command", "install",
    "--package", "npm/pkg-guard-test-mal", "--version", "pin:1.0.0",
    "--origin", "program", "--pid", "4242"]
  let oDup ← runObs #[
    "--process-uid", "aaaaaaaa-aaaa-5aaa-8aaa-aaaaaaaaaaaa",
    "--observed-at", "2026-12-17T10:00:00Z", "--tool", "npm", "--command", "install",
    "--package", "npm/pkg-guard-test-mal", "--version", "pin:1.0.0",
    "--origin", "program", "--pid", "4242"]
  let oUnp ← runObs #[
    "--process-uid", "bbbbbbbb-bbbb-5bbb-8bbb-bbbbbbbbbbbb",
    "--observed-at", "2026-12-17T10:00:01Z", "--tool", "pip", "--command", "install",
    "--package", "pypi/pkg-guard-test-pin", "--version", "none",
    "--origin", "human", "--pid", "4243"]
  let oAgent ← runObs #[
    "--process-uid", "cccccccc-cccc-5ccc-8ccc-cccccccccccc",
    "--observed-at", "2026-12-17T10:00:02Z", "--tool", "pip3", "--command", "install",
    "--package", "pypi/pkg-guard-test-fine", "--version", "pin:1.0.0",
    "--origin", "agent", "--pid", "4244"]
  let oHuman ← runObs #[
    "--process-uid", "dddddddd-dddd-5ddd-8ddd-dddddddddddd",
    "--observed-at", "2026-12-17T10:00:03Z", "--tool", "npm", "--command", "install",
    "--package", "npm/pkg-guard-test-fine", "--version", "pin:1.0.0",
    "--origin", "human", "--pid", "4245"]
  let oBadUrl ← runObs #[
    "--process-uid", "eeeeeeee-eeee-5eee-8eee-eeeeeeeeeeee",
    "--observed-at", "2026-12-17T10:00:04Z", "--tool", "npm", "--command", "install",
    "--package", "npm/https://mirror.invalid/a.tgz", "--version", "none",
    "--origin", "agent", "--pid", "4246"]
  let oBadVer ← runObs #[
    "--process-uid", "eeeeeeee-eeee-5eee-8eee-eeeeeeeeeeee",
    "--observed-at", "2026-12-17T10:00:04Z", "--tool", "npm", "--command", "install",
    "--package", "npm/pkg-guard-test-fine", "--version", "pin:https://mirror.invalid/a.tgz",
    "--origin", "agent", "--pid", "4246"]
  let oList ← IO.Process.output { cmd := bin.toString, args := #["list", "--json", "--data", obsData.toString] }
  let listSchema ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile "../docs/list.schema.json") >>=
    Safehouse.Schema.Validate.compile).mapError IO.userError)
  let listSchemaOk := match Lean.Json.parse oList.stdout with
    | .ok doc => Safehouse.Schema.Validate.isValid listSchema doc
    | .error _ => false
  let obsFold ← Reads.readFold (Events.eventsPath obsData)
  let obsRecs := Reads.installs obsFold
  let obsAtt ← attentionItems obsData
  let obsUid := (obsRecs.find? (·.processUid == "cccccccc-cccc-5ccc-8ccc-cccccccccccc")).map (·.uid) |>.getD ""
  let accObs ← IO.Process.output { cmd := bin.toString, args := #["accept", "--reason", "reviewed", "--data", obsData.toString, obsUid] }
  let reoObs ← IO.Process.output { cmd := bin.toString, args := #["reopen", "--data", obsData.toString, obsUid] }
  check c "X: observe records High OSV, Medium unpinned, Medium agent unshimmed, ignores clean human, dedupes, validates list.schema.json"
    (oHigh.exitCode == 0 && oHigh.stdout.startsWith "recorded pkg-" &&
     oDup.exitCode == 0 && oDup.stdout.startsWith "duplicate pkg-" &&
     oUnp.exitCode == 0 && oUnp.stdout.startsWith "recorded pkg-" &&
     oAgent.exitCode == 0 && oAgent.stdout.startsWith "recorded pkg-" &&
     oHuman.exitCode == 0 && oHuman.stdout.trimAscii.toString == "ignored" &&
     oBadUrl.exitCode == 2 && oBadVer.exitCode == 2 &&
     oList.exitCode == 0 && listSchemaOk &&
     obsRecs.length == 3 &&
     obsRecs.any (fun r => r.processUid == "aaaaaaaa-aaaa-5aaa-8aaa-aaaaaaaaaaaa" && r.severity == 4 &&
       r.count == 1 && r.rule == Observe.ruleInstalled && r.label == Safehouse.Ocsf.Label.test && r.action == "observed") &&
     obsRecs.any (fun r => r.processUid == "bbbbbbbb-bbbb-5bbb-8bbb-bbbbbbbbbbbb" && r.severity == 3 &&
       r.matchKind == .unpinned && r.action == "observed") &&
     obsRecs.any (fun r => r.processUid == "cccccccc-cccc-5ccc-8ccc-cccccccccccc" && r.severity == 3 &&
       r.matchKind == .miss && r.malIds.isEmpty && r.label.isEmpty && r.action == "observed") &&
     obsAtt.length == 3 &&
     obsAtt.all (fun i => strAt i ["kind"] == "pkg.installed" && strAt i ["rule"] == Observe.ruleInstalled &&
       !(strAt i ["next_step"]).isEmpty) &&
     accObs.exitCode == 0 && reoObs.exitCode == 0)

  -- 2b. Unit checks for clamped observed_at, trusted shim paths & adjacency, and cursor resume state.
  let nowUnit ← Time.now
  let futureTime := (Time.parse? "2099-12-31T23:59:59Z").getD nowUnit
  let pastTime := (Time.parse? "2026-12-17T10:00:00Z").getD nowUnit
  let clampedFuture := Observe.eventTime futureTime nowUnit
  let keptPast := Observe.eventTime pastTime nowUnit
  let futureInp : Observe.Input := {
    processUid := "ffffffff-ffff-5fff-8fff-ffffffffffff",
    observedAt := futureTime, tool := "npm", command := "install",
    eco := .npm, name := "pkg-guard-test-fine", requested := "1.0.0", exact := true,
    origin := .agent, pid := 9001 }
  let futureFinding := Observe.observedFinding "testhost" "01900000-0000-7000-8000-000000000001"
    futureInp nowUnit .medium .miss [] false
  let futureFold := Events.fold #[(Lean.toJson futureFinding).compress]
  let futureCounts := Reads.ruleCounts [futureFold] nowUnit
  let resumeSample : Watch.CursorState := {
    lastTime := some pastTime,
    resume := some {
      since := "2026-12-17T09:50:00Z",
      pos := { pageCursor := some "bp2", skipItems := 3, skipCands := 1 },
      highWater := some pastTime } }
  let partialSt := Watch.partialCursorState {} "2026-12-17T09:50:00Z"
    { pageCursor := some "bp2", skipItems := 2, skipCands := 0 } (some futureTime) nowUnit
  let clearedSt := Watch.completeCursorState resumeSample (some pastTime) nowUnit
  check c "X: unit checks for observed_at clamping, trusted adjacent shim paths, and partial cursor state"
    (!Time.after clampedFuture nowUnit && clampedFuture.secs == nowUnit.secs &&
     keptPast.secs == pastTime.secs &&
     futureCounts.any (fun r => r.rule == Observe.ruleInstalled && r.count == 1) &&
     Watch.isShimPath "/usr/local/libexec/pkg-guard" &&
     Watch.isShimPath "/home/alice/.local/bin/pkg-guard" &&
     Watch.isShimPath "/home/alice/.local/lib/pkg-guard/bin/npm" &&
     !Watch.isShimPath "/tmp/x/pkg-guard" &&
     !Watch.isShimPath "/tmp/x/pkg-guard/bin/npm" &&
     !Watch.isShimPath "pkg-guard" &&
     !Watch.isShimPath "/home/../tmp/pkg-guard" &&
     !Watch.isShimPath "/home/alice/.local/lib/pkg-guard/bin/unknown" &&
     Watch.validShimRoot "/opt/alice" &&
     !Watch.validShimRoot "/" && !Watch.validShimRoot "/opt/alice/" &&
     !Watch.validShimRoot "opt/alice" && !Watch.validShimRoot "/opt/../tmp" &&
     Watch.isShimPathWith (some "/opt/alice") "/opt/alice/.local/bin/pkg-guard" &&
     !Watch.isShimPathWith (some "/opt/alice") "/home/alice/.local/bin/pkg-guard" &&
     Watch.isPrecededByTrustedShim
       #[{ exePath := "/home/u/.local/lib/pkg-guard/bin/npm" }, { exePath := "/usr/bin/npm" }]
       { exePath := "/usr/bin/npm" } &&
     !Watch.isPrecededByTrustedShim
       #[{ exePath := "/tmp/x/pkg-guard" }, { exePath := "/usr/bin/npm" }]
       { exePath := "/usr/bin/npm" } &&
     !Watch.isPrecededByTrustedShim
       #[{ exePath := "/home/u/.local/lib/pkg-guard/bin/npm" }, { exePath := "/usr/bin/env" },
         { exePath := "/usr/bin/npm" }]
       { exePath := "/usr/bin/npm" } &&
     (Watch.parseCursorState resumeSample.toJson.compress).toOption == some resumeSample &&
     (match partialSt.lastTime, partialSt.resume with
       | some lt, some r => !Time.after lt nowUnit && r.pos.pageCursor == some "bp2" &&
           r.pos.skipItems == 2 && (match r.highWater with | some hw => !Time.after hw nowUnit | none => false)
       | _, _ => false) &&
     (match clearedSt with | some st => st.resume.isNone && st.lastTime == some pastTime | none => false))

  -- 2c. E2E `observe` with future-dated `observed_at` clamps time <= now and counts in `status --json` rule_counts.
  let futData := top / "obs-future"
  IO.FS.createDirAll futData
  IO.FS.writeFile (futData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
  IO.FS.writeFile (futData / "index.meta.json") (metaAt (← Time.now).format)
  let beforeFut ← Time.now
  let oFut ← IO.Process.output {
    cmd := bin.toString,
    args := #["observe", "--data", futData.toString,
      "--process-uid", "f1111111-1111-5111-8111-111111111111",
      "--observed-at", "2099-12-31T23:59:59Z", "--tool", "npm", "--command", "install",
      "--package", "npm/pkg-guard-test-mal", "--version", "pin:1.0.0",
      "--origin", "program", "--pid", "4301"] }
  let afterFut ← Time.now
  let futRecs := Reads.installs (← Reads.readFold (Events.eventsPath futData))
  let futTimeOk := match futRecs with
    | [r] =>
      match Time.parse? r.firstSeen with
      | some ft =>
        r.firstSeen != "2099-12-31T23:59:59Z" &&
        !Time.after ft { afterFut with secs := afterFut.secs + 2 } &&
        !Time.after beforeFut { ft with secs := ft.secs + 5 }
      | none => false
    | _ => false
  let oFutStat ← IO.Process.output { cmd := bin.toString, args := #["status", "--json", "--data", futData.toString] }
  let futRuleCountOk := match Lean.Json.parse oFutStat.stdout >>= Lean.fromJson? (α := Safehouse.Status.Batch) with
    | .ok b =>
      match b.ruleCounts with
      | some rows => rows.any fun r => r.rule == Observe.ruleInstalled && r.count == 1
      | none => false
    | .error _ => false
  check c "X: observe clamps future observed_at to <= now and status --json rule_counts counts it"
    (oFut.exitCode == 0 && oFut.stdout.startsWith "recorded pkg-" && futTimeOk &&
     oFutStat.exitCode == 0 && futRuleCountOk)

  -- 2d. E2E `observe` fails closed (exit 1, zero host paths in stderr) when index.tsv is missing,
  -- non-regular (directory, rejected by S_ISREG even under UID 0), unreadable (mode 0000 when non-root), or symlink.
  let missData := top / "obs-missing-idx"
  let unreadData := top / "obs-unread-idx"
  let linkData := top / "obs-link-idx"
  IO.FS.createDirAll missData
  IO.FS.createDirAll (unreadData / "index.tsv")
  IO.FS.createDirAll linkData
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", (obsData / "index.tsv").toString, (linkData / "index.tsv").toString] }
  let obsCommonArgs : Array String := #[
    "--process-uid", "f2222222-2222-5222-8222-222222222222",
    "--observed-at", "2026-12-17T10:00:00Z", "--tool", "npm", "--command", "install",
    "--package", "npm/pkg-guard-test-mal", "--version", "pin:1.0.0",
    "--origin", "human", "--pid", "4302"]
  let oMissIdx ← IO.Process.output { cmd := bin.toString, args := #["observe", "--data", missData.toString] ++ obsCommonArgs }
  let oUnreadIdx ← IO.Process.output { cmd := bin.toString, args := #["observe", "--data", unreadData.toString] ++ obsCommonArgs }
  let oLinkIdx ← IO.Process.output { cmd := bin.toString, args := #["observe", "--data", linkData.toString] ++ obsCommonArgs }
  let unreadPermOk ← do
    if (← Safehouse.UnixPeer.ownUid) == 0 then
      pure true
    else
      let unreadPermData := top / "obs-unread-perm-idx"
      IO.FS.createDirAll unreadPermData
      let permIdx := unreadPermData / "index.tsv"
      IO.FS.writeFile permIdx "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
      let _ ← IO.Process.output { cmd := "chmod", args := #["0000", permIdx.toString] }
      try
        let oUnreadPermIdx ← IO.Process.output { cmd := bin.toString, args := #["observe", "--data", unreadPermData.toString] ++ obsCommonArgs }
        pure (oUnreadPermIdx.exitCode == 1 && has oUnreadPermIdx.stderr "unreadable" &&
          !has oUnreadPermIdx.stderr top.toString &&
          !(← (Events.eventsPath unreadPermData).pathExists))
      finally
        let _ ← IO.Process.output { cmd := "chmod", args := #["0600", permIdx.toString] }
  check c "X: observe fails closed (exit 1, zero host paths) on missing, unreadable, or symlink index.tsv"
    (oMissIdx.exitCode == 1 && has oMissIdx.stderr "missing" && !has oMissIdx.stderr top.toString &&
     !(← (Events.eventsPath missData).pathExists) &&
     oUnreadIdx.exitCode == 1 && has oUnreadIdx.stderr "unreadable" && !has oUnreadIdx.stderr top.toString &&
     !(← (Events.eventsPath unreadData).pathExists) &&
     unreadPermOk &&
     oLinkIdx.exitCode == 1 && has oLinkIdx.stderr "unreadable" && !has oLinkIdx.stderr top.toString &&
     !(← (Events.eventsPath linkData).pathExists))

  -- 3. End-to-end `pkg-guard watch` over real pinned 0750/0660 AF_UNIX sockets + SO_PEERCRED + 0600 token.
  -- Keep socket paths under /tmp to stay well below Linux's 107-byte sun_path limit.
  let watchDir := top / "watch"
  let mkTmp ← IO.Process.output { cmd := "mktemp", args := #["-d", "/tmp/pkg19.XXXXXX"] }
  if mkTmp.exitCode != 0 then throw (IO.userError s!"mktemp failed: {mkTmp.stderr}")
  let sockBase : System.FilePath := mkTmp.stdout.trimAscii.toString
  let sockDir := sockBase / "a"
  let sockDirQ := sockBase / "q"
  let sockDirBad := sockBase / "b"
  let watchData := watchDir / "data"
  let stateFile := watchDir / "state" / "cursor.json"
  let tokenFile := watchDir / "write.token"
  let srvScript := watchDir / "fake_srv.py"
  let reqLog := watchDir / "sniff.log"
  let gwLog := watchDir / "gw.log"
  IO.FS.createDirAll sockDir
  IO.FS.createDirAll sockDirQ
  IO.FS.createDirAll sockDirBad
  IO.FS.createDirAll watchData
  try
    let _ ← IO.Process.output { cmd := "chmod", args := #["0750", sockBase.toString, sockDir.toString, sockDirQ.toString, sockDirBad.toString] }
    let fakeTok := String.ofList (List.replicate 44 'A')
    IO.FS.writeFile tokenFile (fakeTok ++ "\n")
    let _ ← IO.Process.output { cmd := "chmod", args := #["0600", tokenFile.toString] }
    IO.FS.writeFile (watchData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    IO.FS.writeFile (watchData / "index.meta.json") (metaAt (← Time.now).format)
    IO.FS.writeFile srvScript fakeWatchServerPy

    let startSrv (mode : String) (sDir dDir rLog gLog : System.FilePath) : IO (IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .piped }) := do
      IO.FS.createDirAll sDir
      let _ ← IO.Process.output { cmd := "chmod", args := #["0750", sDir.toString] }
      let child ← IO.Process.spawn {
        cmd := "python3",
        args := #[srvScript.toString, sDir.toString, mode, bin.toString, dDir.toString,
                  fakeTok, rLog.toString, gLog.toString],
        stdin := .piped, stdout := .piped, stderr := .piped }
      let line ← child.stdout.getLine
      if !line.startsWith "READY" then
        let err ← child.stderr.readToEnd
        throw (IO.userError s!"fake watch server failed to start: {err}")
      return child

    let stopSrv (srv : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .piped }) : IO Unit := do
      let (_, srv) ← srv.takeStdin
      let _ ← srv.wait

    let runWatch (sDir stFile : System.FilePath) (extra : Array String := #[]) : IO IO.Process.Output :=
      IO.Process.output {
        cmd := bin.toString,
        args := #["watch",
          "--sniffer-socket", (sDir / "sniff-api.sock").toString,
          "--gateway-socket", (sDir / "gateway.sock").toString,
          "--token", tokenFile.toString,
          "--state", stFile.toString] ++ extra }

    let srv1 ← startSrv "active" sockDir watchData reqLog gwLog
    let beforePass ← Time.now
    let w1 ← runWatch sockDir stateFile
    let afterPass ← Time.now
    stopSrv srv1
    let gwLogText ← if ← gwLog.pathExists then IO.FS.readFile gwLog else pure ""
    let evLogText ← if ← (Events.eventsPath watchData).pathExists then IO.FS.readFile (Events.eventsPath watchData) else pure ""
    let wFold ← Reads.readFold (Events.eventsPath watchData)
    let wRecs := Reads.installs wFold
    let cursorRaw ← if ← stateFile.pathExists then IO.FS.readFile stateFile else pure ""
    let cursorTime? := (Lean.Json.parse cursorRaw).toOption.bind fun j =>
      Time.parse? (Events.str j ["last_time"])
    let cursorClamped := match cursorTime? with
      | some ct => !Time.after ct { afterPass with secs := afterPass.secs + 2 } &&
                   !Time.after beforePass { ct with secs := ct.secs + 5 }
      | none => false
    check c "X: watch polls AF_UNIX sniffer, skips shimmed, submits unshimmed/agent/npx via gateway, clamps cursor, leaks zero URLs"
      (w1.exitCode == 0 && has w1.stdout "5 launches, 4 unshimmed installs, 4 submitted" &&
       wRecs.length == 3 &&
       wRecs.any (fun r => r.processUid == "22222222-2222-5222-8222-222222222222" && r.severity == 4) &&
       wRecs.any (fun r => r.processUid == "33333333-3333-5333-8333-333333333333" && r.severity == 3 && r.malIds.isEmpty) &&
       wRecs.any (fun r => r.processUid == "44444444-4444-5444-8444-444444444444" && r.severity == 4) &&
       !wRecs.any (fun r => r.processUid == "11111111-1111-5111-8111-111111111111") &&
       !has gwLogText "mirror.invalid" && !has gwLogText "registry-path" &&
       !has evLogText "mirror.invalid" && !has evLogText "registry-path" &&
       (← modeOf stateFile) == "600" && cursorClamped)

    -- 4. Quiet pass makes ZERO calls to gateway.sock.
    let reqLogQ := watchDir / "sniff-q.log"
    let gwLogQ := watchDir / "gw-q.log"
    let srvQ ← startSrv "quiet" sockDirQ watchData reqLogQ gwLogQ
    let wQ ← runWatch sockDirQ stateFile
    stopSrv srvQ
    check c "X: quiet watch pass makes zero requests to gateway.sock"
      (wQ.exitCode == 0 && !(← gwLogQ.pathExists))

    -- 5. Widened socket directory mode (0777) and widened token mode (0644) refused before sending a byte.
    let reqLogBad := watchDir / "sniff-bad.log"
    let gwLogBad := watchDir / "gw-bad.log"
    let srvBad ← startSrv "quiet" sockDirBad watchData reqLogBad gwLogBad
    let _ ← IO.Process.output { cmd := "chmod", args := #["0777", sockDirBad.toString] }
    let wBadDir ← runWatch sockDirBad stateFile
    let _ ← IO.Process.output { cmd := "chmod", args := #["0750", sockDirBad.toString] }
    let _ ← IO.Process.output { cmd := "chmod", args := #["0644", tokenFile.toString] }
    let wBadTok ← runWatch sockDirBad stateFile
    let _ ← IO.Process.output { cmd := "chmod", args := #["0600", tokenFile.toString] }
    stopSrv srvBad
    check c "X: watch refuses 0777 socket dir and 0644 token file before sending a byte"
      (wBadDir.exitCode == 1 && has wBadDir.stderr "0750" &&
       wBadTok.exitCode == 1 && has wBadTok.stderr "mode" &&
       !(← reqLogBad.pathExists) && !(← gwLogBad.pathExists))

    -- 6. Finding 2 E2E: /tmp/x/pkg-guard spoof & non-adjacent earlier shim launches do NOT suppress;
    -- genuine adjacent trusted shim launches & --shim-root DO suppress.
    let bypassData := watchDir / "data-bypass"
    let bypassDataCustom := watchDir / "data-bypass-custom"
    IO.FS.createDirAll bypassData
    IO.FS.createDirAll bypassDataCustom
    IO.FS.writeFile (bypassData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    IO.FS.writeFile (bypassDataCustom / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    let srvByp ← startSrv "shim_bypass" (sockBase / "y") bypassData (watchDir / "sniff-y.log") (watchDir / "gw-y.log")
    let wByp ← runWatch (sockBase / "y") (watchDir / "state-y.json")
    stopSrv srvByp
    let bypRecs := Reads.installs (← Reads.readFold (Events.eventsPath bypassData))
    let srvBypC ← startSrv "shim_bypass" (sockBase / "c") bypassDataCustom (watchDir / "sniff-c.log") (watchDir / "gw-c.log")
    let wBypC ← runWatch (sockBase / "c") (watchDir / "state-c.json") #["--shim-root", "/opt/alice"]
    let wBadRoot ← runWatch (sockBase / "c") (watchDir / "state-c2.json") #["--shim-root", "/tmp/../bad"]
    stopSrv srvBypC
    let bypCRecs := Reads.installs (← Reads.readFold (Events.eventsPath bypassDataCustom))
    check c "X: spoofed /tmp/x/pkg-guard and non-adjacent shims do not suppress; adjacent trusted shims and --shim-root do"
      (wByp.exitCode == 0 && bypRecs.length == 4 &&
       bypRecs.any (·.processUid == "61111111-1111-5111-8111-111111111111") &&
       bypRecs.any (·.processUid == "62222222-2222-5222-8222-222222222222") &&
       bypRecs.any (·.processUid == "63333333-3333-5333-8333-333333333333") &&
       bypRecs.any (·.processUid == "66666666-6666-5666-8666-666666666666") &&
       !bypRecs.any (·.processUid == "64444444-4444-5444-8444-444444444444") &&
       !bypRecs.any (·.processUid == "65555555-5555-5555-8555-555555555555") &&
       wBypC.exitCode == 0 && bypCRecs.length == 4 &&
       bypCRecs.any (·.processUid == "64444444-4444-5444-8444-444444444444") &&
       !bypCRecs.any (·.processUid == "66666666-6666-5666-8666-666666666666") &&
       !bypCRecs.any (·.processUid == "65555555-5555-5555-8555-555555555555") &&
       wBadRoot.exitCode == 2)

    -- 7. Finding 3 E2E: when observe fails closed on missing index.tsv, watch exits 1, does not advance cursor,
    -- and retries + records once index.tsv is restored.
    let noIdxData := watchDir / "data-noidx"
    let noIdxState := watchDir / "state-noidx.json"
    IO.FS.createDirAll noIdxData
    let srvNoIdx ← startSrv "missing_index" (sockBase / "n") noIdxData (watchDir / "sniff-n.log") (watchDir / "gw-n.log")
    let wNoIdx1 ← runWatch (sockBase / "n") noIdxState
    let stateAfterFail ← noIdxState.pathExists
    let evsAfterFail ← (Events.eventsPath noIdxData).pathExists
    IO.FS.writeFile (noIdxData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    let wNoIdx2 ← runWatch (sockBase / "n") noIdxState
    stopSrv srvNoIdx
    let noIdxRecs := Reads.installs (← Reads.readFold (Events.eventsPath noIdxData))
    check c "X: watch fails without advancing cursor on missing index.tsv, then retries and records after restore"
      (wNoIdx1.exitCode == 1 && !stateAfterFail && !evsAfterFail &&
       wNoIdx2.exitCode == 0 && noIdxRecs.length == 3 && (← noIdxState.pathExists))

    -- 8. Finding 1 E2E (a): backlog exceeding maxSubmits at the exact same timestamp drains cleanly across 3 passes.
    let subData := watchDir / "data-sub"
    let subState := watchDir / "state-sub.json"
    IO.FS.createDirAll subData
    IO.FS.writeFile (subData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    let srvSub ← startSrv "backlog_submits" (sockBase / "s") subData (watchDir / "sniff-s.log") (watchDir / "gw-s.log")
    let wSub1 ← runWatch (sockBase / "s") subState #["--max-submits", "2"]
    let subSt1 := (Watch.parseCursorState (← IO.FS.readFile subState)).toOption
    let wSub2 ← runWatch (sockBase / "s") subState #["--max-submits", "2"]
    let subSt2 := (Watch.parseCursorState (← IO.FS.readFile subState)).toOption
    let wSub3 ← runWatch (sockBase / "s") subState #["--max-submits", "2"]
    let subSt3 := (Watch.parseCursorState (← IO.FS.readFile subState)).toOption
    stopSrv srvSub
    let subRecs := Reads.installs (← Reads.readFold (Events.eventsPath subData))
    check c "X: maxSubmits backlog at identical timestamp drains across 3 passes without livelock or skips"
      (wSub1.exitCode == 0 && has wSub1.stdout "watch partial (max_submits)" &&
       wSub2.exitCode == 0 && has wSub2.stdout "watch partial (max_submits)" &&
       wSub3.exitCode == 0 && has wSub3.stdout "watch ok:" &&
       (subSt1.bind (·.resume)).isSome && (subSt2.bind (·.resume)).isSome &&
       (subSt3.bind (·.resume)).isNone && subRecs.length == 5)

    -- 9. Finding 1 E2E (b): backlog exceeding maxPages drains across 3 passes via persisted page_cursor.
    let pgData := watchDir / "data-pg"
    let pgState := watchDir / "state-pg.json"
    IO.FS.createDirAll pgData
    IO.FS.writeFile (pgData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    let srvPg ← startSrv "backlog_pages" (sockBase / "p") pgData (watchDir / "sniff-p.log") (watchDir / "gw-p.log")
    let wPg1 ← runWatch (sockBase / "p") pgState #["--max-pages", "1"]
    let pgSt1 := (Watch.parseCursorState (← IO.FS.readFile pgState)).toOption
    let wPg2 ← runWatch (sockBase / "p") pgState #["--max-pages", "1"]
    let pgSt2 := (Watch.parseCursorState (← IO.FS.readFile pgState)).toOption
    let wPg3 ← runWatch (sockBase / "p") pgState #["--max-pages", "1"]
    let pgSt3 := (Watch.parseCursorState (← IO.FS.readFile pgState)).toOption
    stopSrv srvPg
    let pgRecs := Reads.installs (← Reads.readFold (Events.eventsPath pgData))
    check c "X: maxPages backlog drains cleanly across 3 passes using persisted page_cursor"
      (wPg1.exitCode == 0 && has wPg1.stdout "watch partial (max_pages)" &&
       (pgSt1.bind (·.resume) |>.bind (·.pos.pageCursor)) == some "bp2" &&
       wPg2.exitCode == 0 && has wPg2.stdout "watch partial (max_pages)" &&
       (pgSt2.bind (·.resume) |>.bind (·.pos.pageCursor)) == some "bp3" &&
       wPg3.exitCode == 0 && has wPg3.stdout "watch ok:" &&
       (pgSt3.bind (·.resume)).isNone && pgRecs.length == 3)

    -- 10. Finding 1 E2E (c): backlog exceeding maxLookups drains across 3 passes without re-looking up prior processes.
    let lkData := watchDir / "data-lk"
    let lkState := watchDir / "state-lk.json"
    let lkReqLog := watchDir / "sniff-k.log"
    IO.FS.createDirAll lkData
    IO.FS.writeFile (lkData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    let srvLk ← startSrv "backlog_lookups" (sockBase / "k") lkData lkReqLog (watchDir / "gw-k.log")
    let wLk1 ← runWatch (sockBase / "k") lkState #["--max-lookups", "1"]
    let wLk2 ← runWatch (sockBase / "k") lkState #["--max-lookups", "1"]
    let wLk3 ← runWatch (sockBase / "k") lkState #["--max-lookups", "1"]
    stopSrv srvLk
    let lkSt3 := (Watch.parseCursorState (← IO.FS.readFile lkState)).toOption
    let lkRecs := Reads.installs (← Reads.readFold (Events.eventsPath lkData))
    let lkReqs ← lines lkReqLog
    let procLookups := lkReqs.filter (·.startsWith "/processes/7")
    check c "X: maxLookups backlog drains cleanly across 3 passes with exactly 1 lookup per process"
      (wLk1.exitCode == 0 && has wLk1.stdout "watch partial (max_lookups)" &&
       wLk2.exitCode == 0 && has wLk2.stdout "watch partial (max_lookups)" &&
       wLk3.exitCode == 0 && has wLk3.stdout "watch ok:" &&
       (lkSt3.bind (·.resume)).isNone && lkRecs.length == 3 && procLookups.length == 3)

    -- 11. Finding 1 E2E (d): mid-batch submit failure persists strictly prior progress without advancing past
    -- the failed candidate, and the next pass retries the failed candidate and finishes.
    let failData := watchDir / "data-fail"
    let failState := watchDir / "state-fail.json"
    IO.FS.createDirAll failData
    IO.FS.writeFile (failData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    let srvFail1 ← startSrv "fail_second" (sockBase / "f1") failData (watchDir / "sniff-f1.log") (watchDir / "gw-f1.log")
    let wFail1 ← runWatch (sockBase / "f1") failState
    stopSrv srvFail1
    let failSt1 := (Watch.parseCursorState (← IO.FS.readFile failState)).toOption
    let failRecs1 := Reads.installs (← Reads.readFold (Events.eventsPath failData))
    let srvFail2 ← startSrv "fail_second_ok" (sockBase / "f2") failData (watchDir / "sniff-f2.log") (watchDir / "gw-f2.log")
    let wFail2 ← runWatch (sockBase / "f2") failState
    stopSrv srvFail2
    let failSt2 := (Watch.parseCursorState (← IO.FS.readFile failState)).toOption
    let failRecs2 := Reads.installs (← Reads.readFold (Events.eventsPath failData))
    let gwFail2Text ← IO.FS.readFile (watchDir / "gw-f2.log")
    check c "X: mid-batch submit failure never advances past failed candidate and next pass retries it"
      (wFail1.exitCode == 1 && failRecs1.length == 1 &&
       failRecs1.any (·.processUid == "71000000-0000-5000-8000-000000000001") &&
       (failSt1.bind (·.lastTime) |>.map Time.format) == some "2026-12-17T12:02:01Z" &&
       (failSt1.bind (·.resume) |>.map (·.pos.skipItems)) == some 1 &&
       wFail2.exitCode == 0 && has wFail2.stdout "watch ok:" &&
       !has gwFail2Text "71000000-0000-5000-8000-000000000001" &&
       (failSt2.bind (·.resume)).isNone &&
       (failSt2.bind (·.lastTime) |>.map Time.format) == some "2026-12-17T12:02:03Z" &&
       failRecs2.length == 3)

    -- 12. Finding 1 E2E (e): time budget exceeded mid-sweep saves partial progress and next pass drains rest.
    let budData := watchDir / "data-bud"
    let budState := watchDir / "state-bud.json"
    IO.FS.createDirAll budData
    IO.FS.writeFile (budData / "index.tsv") "npm/pkg-guard-test-mal\tMAL-2099-0901\t{\"all\":true}\n"
    let srvBud1 ← startSrv "slow_page2" (sockBase / "t1") budData (watchDir / "sniff-t1.log") (watchDir / "gw-t1.log")
    let wBud1 ← runWatch (sockBase / "t1") budState #["--budget-secs", "2"]
    stopSrv srvBud1
    let budSt1 := (Watch.parseCursorState (← IO.FS.readFile budState)).toOption
    let srvBud2 ← startSrv "backlog_pages" (sockBase / "t2") budData (watchDir / "sniff-t2.log") (watchDir / "gw-t2.log")
    let wBud2 ← runWatch (sockBase / "t2") budState
    stopSrv srvBud2
    let budSt2 := (Watch.parseCursorState (← IO.FS.readFile budState)).toOption
    let budRecs := Reads.installs (← Reads.readFold (Events.eventsPath budData))
    check c "X: budget timeout saves partial progress at unfinished page and next pass completes drain"
      (wBud1.exitCode == 0 && has wBud1.stdout "watch partial (budget)" &&
       (budSt1.bind (·.resume) |>.bind (·.pos.pageCursor)) == some "bp2" &&
       wBud2.exitCode == 0 && has wBud2.stdout "watch ok:" &&
       (budSt2.bind (·.resume)).isNone && budRecs.length == 3)
  finally
    try IO.FS.removeDirAll sockBase catch _ => pure ()

end PkgGuardTest

open PkgGuardTest in
def main : IO UInt32 := do
  let root := (← IO.currentDir) / ".lake" / s!"test-{(← IO.monoNanosNow)}"
  IO.FS.createDirAll root
  let c : Ctx := {
    fake := ← Fake.start, root,
    failures := ← IO.mkRef [] }
  try
    steps c
    ridersSteps c
    auditSteps c
    coverageSteps c
    hostileSteps c
    shimSteps c
    formSteps c
    rotationSteps c
    unitSteps c
    hardeningSteps c
    goBuildInfoSteps c
    listRuleLabelSteps c
    cooldownSteps c
    nvmAuditSteps c
    fixtureRecallSteps c
    pkg19Steps c
  catch e => c.failures.modify (s!"threw: {e}" :: ·)
  let failed ← c.failures.get
  IO.FS.removeDirAll root
  if failed.isEmpty then
    IO.println "all passed"
    IO.Process.exit 0
  IO.println s!"{failed.length} failed: {failed.reverse}"
  IO.Process.exit 1
