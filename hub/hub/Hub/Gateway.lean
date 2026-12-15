import Hub.Anchors
import Hub.Json
import Hub.Unix
import Hub.Writes
import Safehouse.UnixPeer

/-!
The gateway, over a hand-written HTTP/1.1 client on an `AF_UNIX` stream socket (plan D24, D47):
one `GET` per connection, at most 60 seconds and 64 MiB. Before any request bytes (including the
write token) leave the hub, `Safehouse.UnixPeer.connectVerified` pins the socket directory (`<= 0750`,
not a symlink) and socket inode (`<= 0660`, not a symlink), verifies ownership against the hub's own
UID/GID, connects directly via `/proc/self/fd/<fd>`, and checks kernel `SO_PEERCRED`.
-/

namespace Hub

structure Gateway where
  socketPath : String
  /-- A pass's deadline, in the one clock's seconds (D33): a request asked at or after it is refused
  without a connection, so a pass that runs long reads nothing more (plan D40). -/
  deadline : Option Int := none
  /-- The write token's file, the one the writes check against: read again for each request, so a
  new token is sent without a restart. A file refused, or none given, sends the request without the
  header, and a gateway that asks for it answers 401: a failed read, never an empty one (plan D42). -/
  token : Option String := none

/-- The words of a request refused by the pass's deadline. -/
def Gateway.pastDeadline : String := "the pass ran past its deadline"

private def maxBody : Nat := 64 * 1024 * 1024
private def maxHead : Nat := 64 * 1024
private def deadlineMs : Nat := 60000

/-- Only what a path may hold: nothing that could end the request line. -/
private def safePath (path : String) : Bool :=
  path.toUTF8.toList.all fun b => 0x20 < b && b < 0x7f

/-- Only what a single HTTP header value may hold: visible ASCII and space/tab, never CR or LF. -/
private def safeHeader (value : String) : Bool :=
  value.toUTF8.toList.all fun b => b == 9 || (0x20 ≤ b && b < 0x7f)

/-- Validates an absolute `AF_UNIX` socket path for the gateway (at most 107 printable bytes, no
`.` / `..` segments or control characters). -/
def Gateway.parse? (path : String) : Option Gateway :=
  if Safehouse.UnixPeer.validateSocketPath path && safePath path then
    some { socketPath := path }
  else
    none

private partial def indexOfCrlfCrlf (s : ByteArray) (i : Nat := 0) : Option Nat :=
  if i + 4 > s.size then none
  else if s[i]! == 13 && s[i + 1]! == 10 && s[i + 2]! == 13 && s[i + 3]! == 10 then some i
  else indexOfCrlfCrlf s (i + 1)

private partial def indexOfCrlf (s : ByteArray) (i : Nat) : Option Nat :=
  if i + 2 > s.size then none
  else if s[i]! == 13 && s[i + 1]! == 10 then some i
  else indexOfCrlf s (i + 1)

private def hexValue (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48).toNat
  else if 97 ≤ b && b ≤ 102 then some (b - 87).toNat
  else if 65 ≤ b && b ≤ 70 then some (b - 55).toNat
  else none

/-- A chunked body, to the end of its last chunk, checking every trailing `\r\n`. -/
private partial def unchunk (s : ByteArray) (i : Nat) (out : ByteArray := .empty) :
    Except String ByteArray := do
  let some end' := indexOfCrlf s i | throw "a chunked body cut short"
  let mut size := 0
  let mut seen := false
  for j in [i:end'] do
    match hexValue s[j]! with
    | some v =>
      size := size * 16 + v
      seen := true
      if size > maxBody then throw "the body is over 64 MiB"
    | none =>
      if s[j]! == 59 || s[j]! == 32 then break  -- a chunk extension
      throw "a chunk's size does not read"
  if !seen then throw "a chunk's size does not read"
  let start := end' + 2
  if size == 0 then
    if start + 2 ≤ s.size && s[start]! == 13 && s[start + 1]! == 10 then
      return out
    else if (indexOfCrlfCrlf s end').isSome then
      return out
    else
      throw "a chunked body cut short"
  if out.size + size > maxBody then throw "the body is over 64 MiB"
  if start + size + 2 > s.size then throw "a chunked body cut short"
  if s[start + size]! != 13 || s[start + size + 1]! != 10 then
    throw "a chunk lacks its trailing CRLF"
  unchunk s (start + size + 2) (s.copySlice start out out.size size)

#guard (unchunk "5\r\nhello\r\n0\r\n\r\n".toUTF8 0).toOption.map (·.toList) == some "hello".toUTF8.toList
#guard ["5\r\nhelloXX0\r\n\r\n", "5\r\nhello\r\n0\r\n", "5\r\nhel"].all fun s =>
  match unchunk s.toUTF8 0 with | .error _ => true | .ok _ => false
#guard (Gateway.parse? "/run/safehouse/gateway.sock").isSome
  && ["http://127.0.0.1:7800", "gateway.sock", "/run/safehouse/../gateway.sock",
    "/run/safehouse/gw\r\n.sock"].all fun p => (Gateway.parse? p).isNone

private structure Answer where
  status : Nat
  body : ByteArray

private def parseAnswer (raw : ByteArray) : Except String Answer := do
  let some headEnd := indexOfCrlfCrlf raw | throw "no HTTP answer"
  let some head := String.fromUTF8? (raw.extract 0 headEnd) | throw "headers are not UTF-8"
  let lines := head.splitOn "\r\n"
  let statusLine := lines.headD ""
  let some status := (statusLine.splitOn " ").getD 1 "" |>.toNat? | throw "no HTTP status"
  if !statusLine.startsWith "HTTP/1." then throw "no HTTP status"
  let value (name : String) : Option String :=
    (lines.drop 1).findSome? fun line =>
      match line.splitOn ":" with
      | key :: rest =>
        if key.trimAscii.toString.toLower == name then
          some (":".intercalate rest).trimAscii.toString
        else none
      | [] => none
  let start := headEnd + 4
  if (value "transfer-encoding").any (·.toLower == "chunked") then
    return { status, body := ← unchunk raw start }
  match value "content-length" with
  | some text =>
    let some size := text.toNat? | throw "a content length that does not read"
    if start + size > raw.size then throw "a body cut short"
    return { status, body := raw.extract start (start + size) }
  | none => return { status, body := raw.extract start raw.size }

private def concatBytes (chunks : Array ByteArray) (total : Nat) : ByteArray := Id.run do
  if chunks.size == 0 then return ByteArray.empty
  if chunks.size == 1 then return chunks[0]!
  let mut out := ByteArray.emptyWithCapacity total
  for c in chunks do
    out := c.copySlice 0 out out.size c.size
  return out

/-- `bearer` is `WriteToken.bearer` (`"Bearer <token>"`): base64url only, checked again against
CR/LF before building the request. Connects only after `Safehouse.UnixPeer.connectVerified`
verifies the pinned socket directory, socket inode, and kernel `SO_PEERCRED`. -/
private def fetch (g : Gateway) (path : String) (bearer : Option String) : IO Answer := do
  if !safePath path then
    throw (.userError "a path a request cannot hold")
  if let some header := bearer then
    if !safeHeader header then throw (.userError "a header a request cannot hold")
  let started ← IO.monoMsNow
  let left : IO Nat := do return deadlineMs - ((← IO.monoMsNow) - started)
  let uid ← Safehouse.UnixPeer.ownUid
  let gid ← Safehouse.UnixPeer.ownGid
  let conn ← match ← Safehouse.UnixPeer.connectVerified g.socketPath uid gid uid gid (.ofUidGid uid gid) with
    | .ok (c, _) => pure c
    | .error err => throw (.userError (toString err))
  Hub.Unix.withConn conn fun fd => do
    let authHeader := match bearer with
      | some value => "Authorization" ++ ": " ++ value ++ "\r\n"
      | none => ""
    let request :=
      s!"GET {path} HTTP/1.1\r\nHost: localhost\r\nAccept: */*\r\n" ++
      authHeader ++ "User-Agent: safehouse-hub\r\nConnection: close\r\n\r\n"
    let sendTime ← left
    if sendTime == 0 then throw (.userError "timed out sending")
    Hub.Unix.fdWrite fd request.toUTF8 sendTime.toUInt32
    let mut chunks : Array ByteArray := #[]
    let mut totalBytes : Nat := 0
    repeat
      let time ← left
      if time == 0 then throw (.userError "timed out reading")
      let bytes ← Hub.Unix.fdRead fd 65536 time.toUInt32
      if bytes.isEmpty then break
      if totalBytes + bytes.size > maxBody + maxHead then
        throw (.userError "the body is over 64 MiB")
      chunks := chunks.push bytes
      totalBytes := totalBytes + bytes.size
    let raw := concatBytes chunks totalBytes
    IO.ofExcept (parseAnswer raw |>.mapError IO.userError)

/-- The document at `path`; `none` when the gateway answers 404. -/
def Gateway.get? (g : Gateway) (path : String) : IO (Option Json) := do
  if let some deadline := g.deadline then
    if (← Hub.Time.now).sec ≥ deadline then throw (.userError Gateway.pastDeadline)
  let bearer ← match g.token with
    | some file =>
      match ← Writes.load file with
      | .ok token => pure (some token.bearer)
      | .error _ => pure none
    | none => pure none
  let answer ← fetch g path bearer
  if answer.status == 404 then return none
  if answer.status < 200 || answer.status ≥ 300 then
    -- Why the file was refused is said once at the start (`writes off`, `reads without`); this
    -- says only that no token went, so a refused read is not taken for the gateway being down.
    let without := if bearer.isNone && answer.status == 401 then ", sent without the write token" else ""
    throw (.userError s!"http status: {answer.status}{without}")
  let some text := String.fromUTF8? answer.body
    | throw (.userError "the body is not UTF-8")
  match Json.parse? text with
  | some doc => return some doc
  | none => throw (.userError "the body is not JSON")

def Gateway.get (g : Gateway) (path : String) : IO Json := do
  match ← g.get? path with
  | some doc => return doc
  | none => throw (.userError "http status: 404")

/-- ASCII letters, digits and `-._~` stay; each other byte is `%XX`. -/
def encode (text : String) : String :=
  text.toUTF8.foldl (init := "") fun out b =>
    if (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
        || b == 45 || b == 46 || b == 95 || b == 126 then
      out.push (Char.ofNat b.toNat)
    else
      let digit (n : UInt8) := Char.ofNat (if n < 10 then 48 + n.toNat else 55 + n.toNat)
      (out.push '%').push (digit (b >>> 4)) |>.push (digit (b &&& 15))

/-- What the anchors ask, through the gateway. -/
def Gateway.sniffer (g : Gateway) : Anchors.Sniffer where
  launch process := do
    let some doc ← g.get? s!"/m/{Module.sniffer}/api/processes/{encode process}" | return none
    let events := ((doc.field "events").asArr?).getD #[]
    let launches := events.filter fun e => (e.field "activity_id").asI64? == some Ocsf.activityLaunch
    let some e := launches.back? | return none
    let text (p : String) := e.strAt? p
    -- A process whose uid is outside the shape is one the sniffer does not know.
    let some uid := (text "/process/uid").bind Anchors.processUid | return none
    let agent := text "/unmapped/sniff/origin" == some "agent"
    return some {
      uid
      pid := (e.ptr? "/process/pid").bind Json.asI64?
      parent := (text "/process/parent_process/uid").bind Anchors.processUid
      name := text "/process/name"
      agent
      session := (text "/process/session/uid").bind Anchors.sessionId
      boot := text "/device/boot_uid"
      -- The replay runs from its timer: only a single non-agent shell launch with an exact,
      -- untruncated absolute path inside the run's window counts (D44, row 167).
      replay := Replay.fetchLaunch? launches }
  eventProcess event := do
    let some e ← g.get? s!"/m/{Module.sniffer}/api/events/{encode event}" | return none
    let at' :=
      if (e.field "class_uid").asI64? == some Ocsf.classProcess then "/process/uid"
      else "/actor/process/uid"
    return (e.strAt? at').bind Anchors.processUid

end Hub
