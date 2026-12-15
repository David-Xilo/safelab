import Safehouse.UnixPeer

/-!
`AF_UNIX` stream server binding, accept, deadline-bounded descriptor I/O, and user/group lookup
backed by `c/unix.c`. Peer credential verification (`SO_PEERCRED`) and pinned client connects
come from `safehouse-core`'s `Safehouse.UnixPeer`.
-/

namespace Hub.Unix

open Safehouse.UnixPeer

opaque ListenerPointed : NonemptyType
def Listener : Type := ListenerPointed.type
instance : Nonempty Listener := ListenerPointed.property

opaque StreamPointed : NonemptyType
def Stream : Type := StreamPointed.type
instance : Nonempty Stream := StreamPointed.property

@[extern "hub_unix_listen"]
private opaque listenRaw (dir : @& String) (name : @& String) (mode : UInt32)
    (gid : UInt32) (hasGid : UInt8) : IO Listener

/-- Adopts a systemd socket-activated `AF_UNIX` stream listener on fd 3 when `LISTEN_PID` matches
this process and `LISTEN_FDS=1`; returns `none` otherwise. -/
@[extern "hub_unix_listen_inherited"]
opaque listenInherited : IO (Option Listener)

@[extern "hub_unix_listener_close"]
opaque Listener.close (l : @& Listener) : IO Unit

@[extern "hub_unix_accept"]
opaque Listener.accept (l : @& Listener) : IO Stream

@[extern "hub_unix_stream_fd"]
private opaque streamFdRaw (s : @& Stream) : IO Nat

@[extern "hub_unix_stream_close"]
opaque Stream.close (s : @& Stream) : IO Unit

@[extern "hub_unix_fd_read"]
opaque fdRead (fd : UInt32) (maxBytes : USize) (timeoutMs : UInt32) : IO ByteArray

@[extern "hub_unix_fd_write"]
opaque fdWrite (fd : UInt32) (data : @& ByteArray) (timeoutMs : UInt32) : IO Unit

@[extern "hub_unix_lookup_uid"]
opaque lookupUid (spec : @& String) : IO Nat

@[extern "hub_unix_lookup_gid"]
opaque lookupGid (spec : @& String) : IO Nat

/-- Splits a validated absolute `AF_UNIX` socket path into `(parentDir, entryName)`. -/
def splitSocketPath (path : String) : Option (String × String) :=
  if !Safehouse.UnixPeer.validateSocketPath path then none
  else
    let segs := (path.drop 1).toString.splitOn "/"
    match segs.reverse with
    | [] => none
    | [name] => some ("/", name)
    | name :: parentRev => some ("/" ++ "/".intercalate parentRev.reverse, name)

/-- Binds and listens on an `AF_UNIX` stream socket at `path`, refusing symlinks, directories
wider than `0750`, existing non-sockets, and active listeners. Mode is capped at `0660`. -/
def listen (path : String) (mode : UInt32 := 0o660) (gid : Option Nat := none) : IO Listener := do
  let some (dir, name) := splitSocketPath path
    | throw (.userError "unix socket: invalid path")
  let (g, hasG) : UInt32 × UInt8 := match gid with
    | some n =>
      if n ≥ 2 ^ 32 then (0, 0) else (n.toUInt32, 1)
    | none => (0, 0)
  if let some n := gid then
    if n ≥ 2 ^ 32 then throw (.userError "unix socket: group id out of range")
  listenRaw dir name mode g hasG

def Stream.fd (s : Stream) : IO (Option UInt32) := do
  let n ← streamFdRaw s
  return if n == 0 then none else some (n - 1).toUInt32

def Stream.peerCred (s : Stream) : IO (Except Safehouse.UnixPeer.Error PeerCred) := do
  match ← s.fd with
  | none => return .error .notConnected
  | some fd => Safehouse.UnixPeer.peerCredFd fd

/-- Runs `k` with `s` kept open and deterministically closed on return or exception. -/
def withStream {α} (s : Stream) (k : UInt32 → IO α) : IO α := do
  try
    match ← s.fd with
    | none => throw (.userError "unix socket: stream closed")
    | some fd => k fd
  finally
    s.close

/-- Runs `k` with a verified `Safehouse.UnixPeer.Conn` kept alive and deterministically closed. -/
def withConn {α} (c : Conn) (k : UInt32 → IO α) : IO α := do
  try
    match ← c.fd with
    | none => throw (.userError "unix socket: connection closed")
    | some fd => k fd
  finally
    c.close

/-- Reads a single newline-terminated UTF-8 line up to `maxBytes` within `timeoutMs`. -/
def readLine (fd : UInt32) (maxBytes : Nat) (timeoutMs : UInt32) : IO (Option String) := do
  let started ← IO.monoMsNow
  let mut buf := ByteArray.empty
  repeat
    let elapsed := (← IO.monoMsNow) - started
    if elapsed ≥ timeoutMs.toNat then
      throw (.userError "timed out reading")
    let rem := (timeoutMs.toNat - elapsed).toUInt32
    let want := maxBytes + 1 - buf.size
    let chunk ← fdRead fd want.toUSize rem
    if chunk.isEmpty then
      return if buf.isEmpty then none else String.fromUTF8? buf
    buf := buf ++ chunk
    let mut foundNl : Option Nat := none
    for i in [:buf.size] do
      if buf[i]! == 10 then
        foundNl := some i
        break
    if let some idx := foundNl then
      if idx < maxBytes && idx + 1 == buf.size then
        return String.fromUTF8? (buf.extract 0 (idx + 1))
      else
        return none
    if buf.size ≥ maxBytes then
      return none
  return none

#guard splitSocketPath "/run/safehouse/hub.sock" == some ("/run/safehouse", "hub.sock")
  && splitSocketPath "/hub.sock" == some ("/", "hub.sock")
#guard ["hub.sock", "/run/safehouse/../hub.sock", "/run/safehouse/"].all fun p =>
  (splitSocketPath p).isNone

end Hub.Unix
