import Hub.Api
import Hub.Unix
import Safehouse.UnixPeer
import Std.Http.Protocol.H1
import Std.Http.Server.Config
import Std.Sync.Mutex

/-!
HTTP/1.1 server over an `AF_UNIX` stream socket with kernel `SO_PEERCRED` peer checks.

Each accepted connection verifies the peer's kernel UID before reading a single byte:
- the daemon's own UID may call all routes (still checked by `Origin`/`Host` and the write token);
- UID 0 (`root`, for the system health probe) may call `GET`/`HEAD /healthz` only;
- any other UID is closed immediately without parsing HTTP input.
-/

namespace Hub.Server

open Hub.Unix Safehouse.UnixPeer Std.Http Std.Http.Protocol

private def maxConnections : Nat := 64
private def headerTimeoutMs : UInt32 := 5000
private def keepAliveTimeoutMs : UInt32 := 12000
private def writeTimeoutMs : UInt32 := 10000
private def recvChunkBytes : USize := 8192

/-- Whether a peer with kernel UID `peerUid` is permitted to connect at all. -/
def peerAccepted (ownUid peerUid : Nat) : Bool :=
  peerUid == ownUid || peerUid == 0

private def toResponseHead (r : Api.Reply) : Response.Head :=
  let head := Response.withStatus r.status |>.header! "Content-Type" r.contentType
  let head := match r.allow with
    | some allow => head.header! "Allow" allow
    | none => head
  let head := if r.bearer then head.header! "WWW-Authenticate" "Bearer" else head
  head.line

private def writeChunks (fd : UInt32) (chunks : Array ByteArray) : IO Bool := do
  for c in chunks do
    if !c.isEmpty then
      try
        fdWrite fd c writeTimeoutMs
      catch _ =>
        return false
  return true

/-- Drives one accepted `AF_UNIX` HTTP/1.1 connection through `Std.Http.Protocol.H1.Machine`. -/
private def handleConnection (app : Api.App) (ownUid : Nat) (stream : Stream) : IO Unit :=
  withStream stream fun fd => do
    let .ok cred ← Safehouse.UnixPeer.peerCredFd fd | return ()
    if !peerAccepted ownUid cred.uid then
      return ()
    let h1Config : H1.Config :=
      ({ serverName := none, maxBodySize := 65536 } : Std.Http.Config).toH1Config
    let mut machine : H1.Machine .receiving := { config := h1Config }
    let mut idle := true
    while !machine.halted do
      let (next, step) := machine.step
      machine := next
      if step.output.size > 0 then
        if !(← writeChunks fd step.output.data) then
          break
      let mut needMore := false
      let mut pendingHead : Option Request.Head := none
      let mut shouldClose := false
      for ev in step.events do
        match ev with
        | .needMoreData _ => needMore := true
        | .endHeaders head =>
          idle := false
          pendingHead := some head
        | .«continue» =>
          machine := machine.canContinue .«continue»
        | .next =>
          idle := true
        | .failed _ =>
          needMore := false
          pendingHead := none
        | .close =>
          shouldClose := true
        | .needAnswer | .closeBody => pure ()
      if let some head := pendingHead then
        let headers := head.headers
        let value (name : Header.Name) := (headers.get? name).map (·.value)
        let reply ← Api.answer app ownUid cred.uid head.method (toString head.uri)
          (value Header.Name.origin) (value Header.Name.host)
          ((value Header.Name.authorization).map String.toUTF8)
        let bodyBytes := reply.body.toUTF8
        machine := machine.setKnownSize (.fixed bodyBytes.size)
        machine := machine.send (toResponseHead reply)
        if !machine.writer.omitBody then
          if !bodyBytes.isEmpty then
            machine := machine.sendData #[{ data := bodyBytes, extensions := #[] }]
          machine := machine.userClosedBody
      else if shouldClose then
        break
      else if needMore then
        let timeout := if idle then keepAliveTimeoutMs else headerTimeoutMs
        let bytes ← try
          pure (some (← fdRead fd recvChunkBytes timeout))
        catch _ =>
          pure none
        match bytes with
        | none =>
          if idle then break
          machine := machine.closeWithError .requestTimeout
        | some b =>
          if b.isEmpty then
            machine := machine.noMoreInput
          else
            idle := false
            machine := machine.feed b
      else if machine.canPullBody then
        let (m', _) := machine.pullBody
        machine := m'
        if machine.pullBodyStalled then
          let bytes ← try
            pure (some (← fdRead fd recvChunkBytes headerTimeoutMs))
          catch _ =>
            pure none
          match bytes with
          | none => machine := machine.closeWithError .requestTimeout
          | some b =>
            if b.isEmpty then machine := machine.noMoreInput
            else machine := machine.feed b
      else
        break

private partial def waitSlot (active : Std.Mutex Nat) : IO Unit := do
  let got ← active.atomically do
    let n ← get
    if n < maxConnections then
      set (n + 1)
      return true
    return false
  if !got then
    IO.sleep 10
    waitSlot active

/-- Serves the hub API on an already-bound `AF_UNIX` stream `listener`. -/
def serve (app : Api.App) (listener : Listener) (socketPath : String) : IO Unit := do
  let ownUid ← Safehouse.UnixPeer.ownUid
  let active ← Std.Mutex.new 0
  IO.eprintln s!"safehouse-hub: api on unix://{socketPath}"
  IO.eprintln "safehouse-hub: ready"
  repeat
    waitSlot active
    let stream ← try
      listener.accept
    catch e =>
      active.atomically (modify (· - 1))
      throw e
    discard <| IO.asTask (prio := .dedicated) do
      try
        handleConnection app ownUid stream
      catch _ =>
        pure ()
      finally
        active.atomically (modify (· - 1))

#guard peerAccepted 999 999 && peerAccepted 999 0 && !peerAccepted 999 1000

end Hub.Server
