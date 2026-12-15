import Safehouse.Token
import Std.Sync.Mutex

/-!
The write token, backed by `safehouse-core`'s `Safehouse.Token.WriteToken`: read from
a file only its owner can read (with `O_NOFOLLOW`, `O_NONBLOCK`, `fstat` and a short-read/`EINTR`
loop), verified by hashing both sides with SHA-256 and comparing in constant time via
`CRYPTO_memcmp`, and the refusals counted by reason. Every write, read and `/status` reads the file
again, so the old token is refused as soon as `token rotate` has written the new one, and a file
removed or refused turns writes off at once (root row 99). The token never leaves `WriteToken` and
no error names its text.
-/

namespace Hub.Writes

open Safehouse.Token (WriteToken)

inductive Refused where
  | missing | malformed | wrong | noToken
deriving BEq, Inhabited

def Refused.label : Refused → String
  | .missing => "missing"
  | .malformed => "malformed"
  | .wrong => "wrong"
  | .noToken => "no_token"

def Refused.index : Refused → Nat
  | .missing => 0
  | .malformed => 1
  | .wrong => 2
  | .noToken => 3

def Refused.all : List Refused := [.missing, .malformed, .wrong, .noToken]

private def mapRefused : Safehouse.Token.Refused → Refused
  | .missing => .missing
  | .malformed => .malformed
  | .wrong => .wrong

/-- `WriteToken.load`: the checks run on the opened file, so a swap after them changes nothing. -/
def load (path : String) : IO (Except String WriteToken) := do
  return (← WriteToken.load path).mapError toString

private def checkBearer (token : WriteToken) (header : Option ByteArray) :
    Except Refused Unit :=
  (token.checkBearer header).mapError mapRefused

/-- What a check needs between requests: why writes are off, if they are, and the refusals. -/
structure Inner where
  off : Option String
  refused : Array Nat := #[0, 0, 0, 0]
  unsaved : Nat := 0

structure Writes where
  path : String
  inner : Std.Mutex Inner

def Writes.load (path : String) : IO Writes := do
  let off := match ← Hub.Writes.load path with
    | .ok _ => none
    | .error why => some why
  return { path, inner := ← Std.Mutex.new { off } }

/-- Reads the file and keeps why writes are off; a change says so once on stderr, in the words
the start uses, never with the path or the text. -/
private def Inner.reread (i : Inner) (path : String) : IO (Option WriteToken × Inner) := do
  match ← Hub.Writes.load path with
  | .ok token =>
    if i.off.isSome then IO.eprintln "safehouse-hub: write token loaded"
    return (some token, { i with off := none })
  | .error why =>
    if i.off != some why then IO.eprintln s!"safehouse-hub: writes off: {why}"
    return (none, { i with off := some why })

def Writes.check (w : Writes) (header : Option ByteArray) : IO (Except Refused Unit) :=
  w.inner.atomically do
    let (token, inner) ← (← get).reread w.path
    let checked := match token with
      | some token => checkBearer token header
      | none => .error .noToken
    set <| match checked with
      | .error why => { inner with
          refused := inner.refused.modify why.index (· + 1), unsaved := inner.unsaved + 1 }
      | .ok () => inner
    return checked

/-- A read's token: the same file and the same bearer as a write, but a
refused read is not a refused write, so it counts nowhere. -/
def Writes.checkRead (w : Writes) (header : Option ByteArray) : IO (Except Refused Unit) :=
  w.inner.atomically do
    let (token, inner) ← (← get).reread w.path
    set inner
    return match token with
      | some token => checkBearer token header
      | none => .error .noToken

def Writes.off (w : Writes) : IO (Option String) :=
  w.inner.atomically do
    let (_, inner) ← (← get).reread w.path
    set inner
    return inner.off

def Writes.refused (w : Writes) : IO (List (Refused × Nat)) :=
  w.inner.atomically do
    let inner ← get
    return Refused.all.map fun why => (why, inner.refused[why.index]!)

def Writes.takeUnsaved (w : Writes) : IO Nat :=
  w.inner.atomically do
    let inner ← get
    set { inner with unsaved := 0 }
    return inner.unsaved

def Writes.keepUnsaved (w : Writes) (n : Nat) : IO Unit :=
  w.inner.atomically do
    let inner ← get
    set { inner with unsaved := inner.unsaved + n }

/-- Default system write-token path (`/etc/safehouse/write.token`). -/
def defaultPath : IO String :=
  pure "/etc/safehouse/write.token"

end Hub.Writes
