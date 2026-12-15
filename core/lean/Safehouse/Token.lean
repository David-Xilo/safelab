module

public import Safehouse.Hash

/-!
The local write token: one random secret in a file that only its owner can read. A daemon
refuses a write without `Authorization: Bearer <token>`; the gateway, the only caller that
sends the token, also signs its console's session cookie with it, so a new token ends every
session.

The token never leaves a `WriteToken`: no `ToString`, no `ToJson`, and `Repr` prints nothing
of it. Errors name the reason only, never the file's text or a path. Only `bearer` hands it
out, for the one caller that sends it.
-/

public section

namespace Safehouse.Token

/-- The shortest token: 43 base64url characters hold 32 random bytes. -/
def minTokenLen : Nat := 43
/-- The longest token. -/
def maxTokenLen : Nat := 256
/-- The session cookie's name. -/
def sessionCookie : String := "safehouse_session"
/-- The per-origin session proof header paired with `sessionCookie` so a service on another
loopback port cannot reuse a host-scoped cookie. -/
def sessionProofHeader : String := "X-Safehouse-Proof"

private def maxFileBytes : Nat := 1024
/-- Separates the session key from any other use of the token. -/
private def sessionKeyLabel : ByteArray := "safehouse-core session cookie v1".toUTF8
/-- Separates the origin-bound session proof key from the cookie MAC key. -/
private def proofKeyLabel : ByteArray := "safehouse-core session proof v1".toUTF8
private def sessionVersion : String := "v1"
private def proofVersion : String := "v1"
private def macHexLen : Nat := 64
private def maxSessionIdLen : Nat := 64
private def maxOriginLen : Nat := 256
private def maxU64 : Nat := 2 ^ 64 - 1

/-- Why a token file was refused. -/
inductive LoadError where
  | open (errno : Nat)
  | read (errno : Nat)
  | notRegular
  | notOwned (owner caller : Nat)
  | mode (mode : Nat)
  | tooLarge
  | format
  deriving Repr, BEq

instance : ToString LoadError where
  toString
    | .open e => s!"token file: open: errno {e}"
    | .read e => s!"token file: read: errno {e}"
    | .notRegular => "token file: not a regular file"
    | .notOwned o c => s!"token file: owned by uid {o}, not by the caller ({c})"
    | .mode m => s!"token file: mode {String.ofList (Nat.toDigits 8 m)} gives group or others access; want 600 or 400"
    | .tooLarge => "token file: larger than 1024 bytes"
    | .format => "token: want 43 to 256 characters of A-Z, a-z, 0-9, '-' and '_', and at most one final newline"

/-- Why a write's `Authorization` header was refused. A daemon answers 401 to each and counts
them; none says which part of the token was wrong. -/
inductive Refused where
  | missing | malformed | wrong
  deriving Repr, BEq, DecidableEq

/-- Why a session cookie was refused. -/
inductive SessionRefused where
  | missing | malformed | forged | expired
  deriving Repr, BEq, DecidableEq

/-- One console session. The id is not secret: it names the session in an audit event. -/
structure Session where
  /-- A UUIDv7 in simple form (32 lowercase hex digits) for a session made here. -/
  id : String
  /-- Seconds since the Unix epoch; the session ends at this second. -/
  expiresAt : Nat
  deriving Repr, BEq

/-- The write token, loaded once at start. -/
structure WriteToken where
  private mk ::
  private token : String
  private bearerDigest : ByteArray
  private sessionKey : ByteArray
  private proofKey : ByteArray

instance : Repr WriteToken := ⟨fun _ _ => "WriteToken(..)"⟩

private def isBase64urlByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 45 || b == 95

/-- A token from its text, as the file holds it: 43 to 256 characters of the base64url
alphabet (hex is a subset), and at most one final newline. For tests and for a caller that
read the file itself. -/
def WriteToken.parse (text : String) : Except LoadError WriteToken :=
  let token := if text.endsWith "\n" then (text.dropEnd 1).toString else text
  let bytes := token.toUTF8
  if minTokenLen ≤ bytes.size && bytes.size ≤ maxTokenLen && bytes.toList.all isBase64urlByte then
    .ok ⟨token, Hash.sha256 bytes, Hash.hmacSha256 bytes sessionKeyLabel, Hash.hmacSha256 bytes proofKeyLabel⟩
  else
    .error .format

/-- What the C side saw of an opened file. -/
private structure Facts where
  failure : Nat
  regular : Nat
  owner : Nat
  caller : Nat
  mode : Nat
  size : Nat
  deriving Inhabited

@[extern "safehouse_open_private"]
private opaque openPrivate (path : @& String) (limit : USize) : IO (Facts × ByteArray)

/-- Loads the token file. Refuses a symlink, anything but a regular file, a file not owned by
the effective uid, and one with any group or other permission bit. The checks run on the
opened file, so a swap after them changes nothing. -/
def WriteToken.load (path : System.FilePath) : IO (Except LoadError WriteToken) := do
  let (facts, bytes) ← openPrivate path.toString maxFileBytes.toUSize
  return decide facts bytes
where
  decide (facts : Facts) (bytes : ByteArray) : Except LoadError WriteToken :=
    if facts.failure ≥ 1000000 then .error (.read (facts.failure - 1000000))
    else if facts.failure > 0 then .error (.open (facts.failure - 1))
    else if facts.regular == 0 then .error .notRegular
    else if facts.owner != facts.caller then .error (.notOwned facts.owner facts.caller)
    else if facts.mode &&& 0o077 != 0 then .error (.mode (facts.mode &&& 0o7777))
    else if facts.size > maxFileBytes || bytes.size > maxFileBytes then .error .tooLarge
    else match String.fromUTF8? bytes with
      | some text => WriteToken.parse text
      | none => .error .format

/-- The `Authorization` header value that carries the token. Only the caller that sends
writes needs it; never log it. -/
def WriteToken.bearer (t : WriteToken) : String := s!"Bearer {t.token}"

private def isAsciiSpace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 12 || b == 13

private def trimAscii (bytes : List UInt8) : List UInt8 :=
  ((bytes.dropWhile isAsciiSpace).reverse.dropWhile isAsciiSpace).reverse

private def splitOnce (bytes : List UInt8) (sep : UInt8) : Option (List UInt8 × List UInt8) :=
  match bytes.span (· != sep) with
  | (_, []) => none
  | (before, _ :: after) => some (before, after)

private def lowerAscii (b : UInt8) : UInt8 := if 65 ≤ b && b ≤ 90 then b + 32 else b

private def bytesOf (s : String) : List UInt8 := s.toUTF8.toList

private def toBytes (l : List UInt8) : ByteArray := ByteArray.mk l.toArray

/-- Checks a write's `Authorization` header value. The token comparison takes the same time
whatever the presented value: both sides are hashed first, then compared in constant time. -/
def WriteToken.checkBearer (t : WriteToken) (authorization : Option ByteArray) :
    Except Refused Unit :=
  match authorization with
  | none => .error .missing
  | some value =>
    match splitOnce value.toList 32 with
    | none => .error .malformed
    | some (scheme, rest) =>
      if scheme.map lowerAscii != bytesOf "bearer" then .error .malformed
      else
        let presented := trimAscii rest
        if presented.isEmpty then .error .malformed
        else if presented.length > maxTokenLen then .error .wrong
        else if Hash.ctEq (Hash.sha256 (toBytes presented)) t.bearerDigest then .ok ()
        else .error .wrong

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def hex (bytes : List UInt8) : String :=
  String.ofList (bytes.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

private def sessionMac (t : WriteToken) (signed : String) : ByteArray :=
  Hash.hmacSha256 t.sessionKey signed.toUTF8

private def signSession (t : WriteToken) (s : Session) : String :=
  let signed := s!"{sessionVersion}.{s.id}.{s.expiresAt}"
  s!"{signed}.{hex (sessionMac t signed).toList}"

/-- A UUIDv7 in simple form, with its time from `nowSeconds`. -/
private def newId (nowSeconds : Nat) : IO String := do
  let random ← IO.getRandomBytes 10
  let ms := nowSeconds * 1000
  let time := (List.range 6).reverse.map fun i => (ms / 256 ^ i).toUInt8
  let r := random.toList
  let high := (r.getD 0 0 &&& 0x0f) ||| 0x70
  let variant := (r.getD 2 0 &&& 0x3f) ||| 0x80
  return hex (time ++ [high, r.getD 1 0, variant] ++ r.drop 3)

/-- A new session that ends `ttl` seconds after `now`, and its signed cookie value. Times are
seconds since the Unix epoch. -/
def WriteToken.newSession (t : WriteToken) (now ttl : Nat) : IO (Session × String) := do
  let session : Session := { id := ← newId now, expiresAt := min (now + ttl) maxU64 }
  return (session, signSession t session)

private def isSessionId (id : String) : Bool :=
  let bytes := id.toUTF8
  1 ≤ bytes.size && bytes.size ≤ maxSessionIdLen && bytes.toList.all isBase64urlByte

/-- Checks whether `origin` is a canonical `http://host:port` or `https://host:port` origin
with an explicit TCP port (`1..=65535`), lowercase ASCII host (or bracketed IPv6 literal), and
no path, query, fragment, userinfo or control characters. -/
def isValidOrigin (origin : String) : Bool := Id.run do
  let bytes := origin.toUTF8
  if bytes.isEmpty || bytes.size > maxOriginLen then return false
  if bytes.toList.any (· ≥ 128) then return false
  let authority ←
    if origin.startsWith "http://" then pure (origin.drop 7).toString
    else if origin.startsWith "https://" then pure (origin.drop 8).toString
    else return false
  let authBytes := authority.toUTF8
  let mut lastColon : Option Nat := none
  for i in [:authBytes.size] do
    if authBytes[i]! == 58 then lastColon := some i
  let some colonIdx := lastColon | return false
  let host := (authority.take colonIdx).toString
  let portStr := (authority.drop (colonIdx + 1)).toString
  let portBytes := portStr.toUTF8
  if portBytes.isEmpty || portBytes.size > 5 || portBytes[0]! == 48 then return false
  if !portBytes.toList.all (fun b => 48 ≤ b && b ≤ 57) then return false
  let some port := portStr.toNat? | return false
  if port == 0 || port > 65535 then return false
  if host.startsWith "[" && host.endsWith "]" then
    let inner := ((host.drop 1).dropEnd 1).toString
    if inner.utf8ByteSize < 2 then return false
    if (inner.splitOn ":").length < 2 then return false
    if (inner.splitOn ":::").length > 1 then return false
    if (inner.splitOn "::").length > 2 then return false
    return inner.toUTF8.toList.all fun b =>
      (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102) || b == 58
  let hb := host.toUTF8
  if hb.isEmpty || (host.splitOn "..").length > 1 then return false
  let isAlnum (b : UInt8) : Bool := (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57)
  if !isAlnum hb[0]! || !isAlnum hb[hb.size - 1]! then return false
  return hb.toList.all fun b => isAlnum b || b == 46 || b == 45

private def proofMac (t : WriteToken) (s : Session) (origin : String) : ByteArray :=
  let nul := ByteArray.mk #[0]
  let payload := proofVersion.toUTF8 ++ nul ++ s.id.toUTF8 ++ nul ++
    (toString s.expiresAt).toUTF8 ++ nul ++ origin.toUTF8
  Hash.hmacSha256 t.proofKey payload

/-- The `Set-Cookie` header value for a session: HttpOnly so no script reads it,
SameSite=Strict so no other site's page sends it, and Max-Age to its end. No `Secure`: the
console is served over plain HTTP on a loopback address. Because browser cookies are
host-scoped rather than port-scoped, callers serving loopback origins should pair this cookie
with `sessionProof` and verify both via `checkCookieWithProof`. Refuses a malformed
`session.id` so an untrusted id cannot inject cookie attributes or header lines. -/
def WriteToken.setCookie (t : WriteToken) (session : Session) (now : Nat) :
    Except SessionRefused String := do
  if !isSessionId session.id then throw .malformed
  return s!"{sessionCookie}={signSession t session}; Max-Age={session.expiresAt - now}; Path=/; HttpOnly; SameSite=Strict"

private def decodeHex (text : String) : Option ByteArray := do
  let bytes := text.toUTF8.toList
  guard (bytes.length == macHexLen)
  let digit (b : UInt8) : Option UInt8 :=
    if 48 ≤ b && b ≤ 57 then some (b - 48)
    else if 97 ≤ b && b ≤ 102 then some (b - 87)
    else none
  let rec go : List UInt8 → Option (List UInt8)
    | a :: b :: rest => do
      let hi ← digit a
      let lo ← digit b
      return ((hi <<< 4) ||| lo) :: (← go rest)
    | _ => some []
  return toBytes (← go bytes)

/-- Checks one session cookie value, `v1.<id>.<expires_at>.<mac>`. The MAC is checked in
constant time before the expiry is read. -/
def WriteToken.checkSession (t : WriteToken) (value : ByteArray) (now : Nat) :
    Except SessionRefused Session := do
  let some text := String.fromUTF8? value | throw .malformed
  let parts := text.splitOn "."
  let [version, id, expires, macHex] := parts | throw .malformed
  if version != sessionVersion || !isSessionId id || expires.isEmpty || !expires.all Char.isDigit then
    throw .malformed
  let some expiresAt := expires.toNat? | throw .malformed
  if expiresAt > maxU64 then throw .malformed
  let some mac := decodeHex macHex | throw .malformed
  if !Hash.ctEq (sessionMac t s!"{version}.{id}.{expires}") mac then throw .forged
  if now ≥ expiresAt then throw .expired
  return { id, expiresAt }

/-- The session in a request's `Cookie` header value, if its cookie is signed by this token
and has not ended at `now`. -/
def WriteToken.checkCookie (t : WriteToken) (header : Option ByteArray) (now : Nat) :
    Except SessionRefused Session := do
  let some value := header | throw .missing
  let name := bytesOf sessionCookie
  let mut found : Option (List UInt8) := none
  for pair in value.toList.splitOn 59 do
    let some (key, v) := splitOnce (trimAscii pair) 61 | continue
    if key == name then
      -- Two cookies of one name: a page on the same site may have set one.
      if found.isSome then throw .malformed
      found := some v
  let some v := found | throw .missing
  t.checkSession (toBytes v) now

/-- Computes the port/origin-bound proof (`v1.<mac>`) for `session` and `origin` (for example
`http://127.0.0.1:7800`), to be sent in `sessionProofHeader`. Binds session id, expiry and
canonical `scheme://host:port` origin under a domain-separated key so another loopback port
sharing the cookie jar cannot reuse or forge a session. -/
def WriteToken.sessionProof (t : WriteToken) (session : Session) (origin : String) :
    Except SessionRefused String := do
  if !isSessionId session.id || !isValidOrigin origin then throw .malformed
  return s!"{proofVersion}.{hex (proofMac t session origin).toList}"

/-- Verifies a `sessionProofHeader` value against `session` and `origin` in constant time. -/
def WriteToken.checkSessionProof (t : WriteToken) (session : Session) (origin : String)
    (proof : Option ByteArray) : Except SessionRefused Unit := do
  let some raw := proof | throw .missing
  if !isSessionId session.id || !isValidOrigin origin then throw .malformed
  let some text := String.fromUTF8? raw | throw .malformed
  let [version, macHex] := text.splitOn "." | throw .malformed
  if version != proofVersion then throw .malformed
  let some mac := decodeHex macHex | throw .malformed
  if !Hash.ctEq (proofMac t session origin) mac then throw .forged
  return ()

/-- Verifies both the `Cookie` header and the port/origin-bound `sessionProofHeader` for
`origin` at `now`. -/
def WriteToken.checkCookieWithProof (t : WriteToken) (cookieHeader : Option ByteArray)
    (proofHeader : Option ByteArray) (origin : String) (now : Nat) :
    Except SessionRefused Session := do
  if !isValidOrigin origin then throw .malformed
  let session ← t.checkCookie cookieHeader now
  t.checkSessionProof session origin proofHeader
  return session

end Safehouse.Token
