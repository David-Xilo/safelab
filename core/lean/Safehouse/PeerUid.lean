module

public import Std.Net

/-!
Loopback peer and listener UID verification via `/proc/net/tcp` and `/proc/net/tcp6`.

A loopback port is not an identity: another local user can bind a stopped service's port
and wait for credentials or spoof a health check. Before sending a credential or trusting
a local port, callers verify the socket at the far end of their connection (or the
listener bound to the target address) against the expected UID.
-/

public section

namespace Safehouse.PeerUid

open Std.Net

/-- An address in canonical form: 4 bytes for IPv4 and IPv4-mapped IPv6, 16 for any other
IPv6, plus the port. -/
structure Addr where
  bytes : List UInt8
  port : UInt16
  deriving BEq, Repr, DecidableEq

/-- Canonicalizes an IPv4-mapped IPv6 address (`::ffff:a.b.c.d`) to its 4-byte IPv4 form. -/
def Addr.canonical (bytes : List UInt8) (port : UInt16) : Addr :=
  if bytes.length == 16 && bytes.take 12 == List.replicate 10 0 ++ [0xff, 0xff] then
    { bytes := bytes.drop 12, port }
  else { bytes, port }

def Addr.v4 (a b c d : UInt8) (port : UInt16) : Addr :=
  { bytes := [a, b, c, d], port }

def Addr.loopback4 (port : UInt16) : Addr := Addr.v4 127 0 0 1 port

def Addr.loopback6 (port : UInt16) : Addr :=
  { bytes := List.replicate 15 0 ++ [1], port }

def Addr.ofSocket : SocketAddress → Addr
  | .v4 a => Addr.canonical a.addr.octets.toList a.port
  | .v6 a => Addr.canonical
      (a.addr.segments.toList.flatMap fun (s : UInt16) => [(s >>> 8).toUInt8, s.toUInt8])
      a.port

def Addr.isUnspecified (a : Addr) : Bool :=
  (a.bytes.length == 4 || a.bytes.length == 16) && a.bytes.all (· == 0)

/-- One parsed socket row of `/proc/net/tcp` or `/proc/net/tcp6`. -/
structure Row where
  local' : Addr
  remote : Addr
  state : Nat
  uid : Nat
  deriving BEq, Repr

/-- TCP socket states printed in hex by `/proc/net/tcp{,6}`. -/
def established : Nat := 0x01
def synRecv : Nat := 0x03
def listen : Nat := 0x0A

private def hex? (text : String) : Option Nat :=
  if text.isEmpty then none
  else text.foldl (init := some 0) fun acc c =>
    acc.bind fun n =>
      if c.isDigit then some (n * 16 + (c.toNat - '0'.toNat))
      else if 'A' ≤ c && c ≤ 'F' then some (n * 16 + (c.toNat - 'A'.toNat + 10))
      else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 'a'.toNat + 10))
      else none

/-- Parses `0100007F:1E78` or a 32-hex-digit IPv6 address from `/proc/net/tcp{,6}`: 32-bit
words in little-endian host byte order (x86-64/arm64 Linux) and port in hex. -/
def parseAddr? (field : String) : Option Addr := do
  let [ip, port] := field.splitOn ":" | none
  let port ← hex? port
  if port > 65535 then none
  if ip.length != 8 && ip.length != 32 then none
  let words ← (List.range (ip.length / 8)).mapM fun i =>
    hex? ((ip.drop (i * 8)).take 8).toString
  let bytes := words.flatMap fun w =>
    [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216].map (·.toUInt8)
  return Addr.canonical bytes port.toUInt16

/-- Parses one non-header line of `/proc/net/tcp` or `/proc/net/tcp6`. -/
def parseRow? (line : String) : Option Row := do
  let fields := (line.splitOn " ").filter (!·.isEmpty)
  let [_, l, r, st, _, _, _, uid] := fields.take 8 | none
  return {
    local' := ← parseAddr? l
    remote := ← parseAddr? r
    state := ← hex? st
    uid := ← uid.toNat?
  }

/-- Whether a listening socket bound to `listener` accepts connections to `target`: exact IP
match, or a matching wildcard (`0.0.0.0` for IPv4; `[::]` for IPv6 and dual-stack IPv4).
Another specific loopback address such as `127.0.0.2` never matches `127.0.0.1`. -/
def listenerMatches (listener target : Addr) : Bool :=
  let l := Addr.canonical listener.bytes listener.port
  let t := Addr.canonical target.bytes target.port
  if l.port != t.port then false
  else if l.bytes == t.bytes then true
  else if l.bytes.length == 4 && t.bytes.length == 4 then l.isUnspecified
  else if l.bytes.length == 16 then l.isUnspecified
  else false

private def parseTables (tables : List String) : List Row :=
  tables.flatMap fun text => ((text.splitOn "\n").drop 1).filterMap parseRow?

/-- In the tables' text, the UID of the socket whose own address is `remote` and whose peer
is `local'`: the far end of this host's connection from `local'` to `remote`. -/
def farUidIn (tables : List String) (local' remote : Addr) : Option Nat :=
  let l := Addr.canonical local'.bytes local'.port
  let r := Addr.canonical remote.bytes remote.port
  (parseTables tables |>.find? fun row =>
    row.local' == r && row.remote == l &&
    (row.state == established || row.state == synRecv)).map (·.uid)

/-- Deduplicated UIDs of listening sockets matching `target` in the provided table text. -/
def listenerUidsIn (tables : List String) (target : Addr) : List Nat :=
  (parseTables tables).foldl (init := []) fun acc row =>
    if row.state == listen && listenerMatches row.local' target && !acc.contains row.uid then
      acc ++ [row.uid]
    else acc

/-- Whether a socket owned by `uid` is listening on `target` in the provided table text. -/
def listensOnIn (tables : List String) (target : Addr) (uid : Nat) : Bool :=
  (listenerUidsIn tables target).contains uid

/-- Why a connection whose far end is not `expected` was refused, naming port and UIDs only. -/
def refusal (port : UInt16) (expected : Nat) (far : Option Nat) : Option String :=
  match far with
  | some uid =>
    if uid == expected then none
    else some s!"port {port} is held by uid {uid}, expected uid {expected}: nothing was sent"
  | none =>
    some s!"port {port}: no matching socket of this host at the far end: nothing was sent"

/-- Verifies in the provided table text that `expected` is listening on `target` and no
foreign UID is also bound to `target`. -/
def verifyListenerIn (tables : List String) (target : Addr) (expected : Nat) : Option String :=
  let uids := listenerUidsIn tables target
  match uids.find? (· != expected) with
  | some foreign =>
    some s!"port {target.port} is held by uid {foreign}, expected uid {expected}: nothing was sent"
  | none =>
    if uids.contains expected then none
    else some s!"port {target.port}: no matching listener of this host: nothing was sent"

private def procTables : List System.FilePath := ["/proc/net/tcp", "/proc/net/tcp6"]

/-- Reads every listed `/proc/net/tcp*` table; fails closed (`[]`) whenever any table cannot
be read so an unreadable IPv4 or IPv6 table never hides a foreign listener on the other stack. -/
def readTablesFrom (paths : List System.FilePath) : IO (List String) := do
  let mut out : List String := []
  for path in paths do
    match ← (IO.FS.readFile path).toBaseIO with
    | .ok text => out := out ++ [text]
    | .error _ => return []
  return out

private def readTables : IO (List String) :=
  readTablesFrom procTables

/-- Effective UID of the calling process, from `Uid:` in `/proc/self/status`. -/
def ownUid : IO Nat := do
  let text ← IO.FS.readFile "/proc/self/status"
  let line := (text.splitOn "\n").find? (·.startsWith "Uid:")
  let fields := ((line.getD "").splitOn "\t").filter (!·.isEmpty)
  match fields[2]?.bind String.toNat? with
  | some uid => return uid
  | none => throw (.userError "/proc/self/status names no effective uid")

private def looks : Nat := 5

/-- The far end's UID, looked up up to 5 times 2 ms apart; `none` when no socket of this
host matches. -/
def farUid (local' remote : Addr) : IO (Option Nat) := do
  for i in [:looks] do
    if let some uid := farUidIn (← readTables) local' remote then return some uid
    if i + 1 < looks then IO.sleep 2
  return none

/-- Convenience overload taking `Std.Net.SocketAddress`. -/
def farUidSocket (local' remote : SocketAddress) : IO (Option Nat) :=
  farUid (Addr.ofSocket local') (Addr.ofSocket remote)

/-- Deduplicated UIDs of listening sockets matching `target` in `/proc/net/tcp{,6}`. -/
def listenerUids (target : Addr) : IO (List Nat) := do
  return listenerUidsIn (← readTables) target

/-- Whether a socket owned by `uid` is listening on `target` in `/proc/net/tcp{,6}`. -/
def listensOn (target : Addr) (uid : Nat) : IO Bool := do
  return listensOnIn (← readTables) target uid

/-- Verifies against `/proc/net/tcp{,6}` that `expected` is listening on `target` and no
foreign UID is also bound to `target`. -/
def verifyListener (target : Addr) (expected : Nat) : IO (Option String) := do
  return verifyListenerIn (← readTables) target expected

end Safehouse.PeerUid
