module

public import Safehouse.Contract

/-!
`AF_UNIX` `SO_PEERCRED` peer UID/GID verification and socket-directory (`0750`) / socket-file
(`0660`) ownership and mode checks.

Daemons communicating over local Unix domain sockets verify both the kernel peer credentials
(`SO_PEERCRED` on the connected stream socket itself, avoiding `/proc` races) and that the
socket directory and socket inode are not symlinks, belong to the expected UID/GID, and grant
no permission bits wider than `0750` (directory) or `0660` (socket).

`connectVerified` pins the immediate socket directory (`O_DIRECTORY | O_NOFOLLOW`) and socket
inode (`openat(..., O_PATH | O_NOFOLLOW)`), verifies their `fstat` metadata before connecting
directly via `/proc/self/fd/<fd>`, verifies `SO_PEERCRED` on the connected stream, and returns
that live closeable `Conn` handle together with its `PeerCred` so the caller communicates over
the exact verified connection.
-/

public section

namespace Safehouse.UnixPeer

/-- Kernel peer credentials returned by `SO_PEERCRED` on a connected `AF_UNIX` socket. -/
structure PeerCred where
  pid : Nat
  uid : Nat
  gid : Nat
  deriving BEq, Repr, DecidableEq

/-- Expected peer identity for an `AF_UNIX` `SO_PEERCRED` check. -/
structure Policy where
  uid : Nat
  gid : Option Nat := none
  deriving BEq, Repr, DecidableEq

def Policy.ofUid (uid : Nat) : Policy := { uid }

def Policy.ofUidGid (uid gid : Nat) : Policy := { uid, gid := some gid }

opaque ConnPointed : NonemptyType

/-- A live connected `AF_UNIX` stream socket handle backed by `lean_external_class`.
Call `Conn.close` to close the descriptor explicitly; the finalizer closes it on GC if
still open. -/
def Conn : Type := ConnPointed.type

instance : Nonempty Conn := ConnPointed.property

/-- Refusal from an `AF_UNIX` peer credential or socket-path check. Messages name the
reason, UIDs/GIDs and octal modes only, never file paths. -/
inductive Error where
  | os (errno : Nat)
  | invalidPath
  | notUnixSocket
  | notConnected
  | invalidCred
  | wrongUid (uid expected : Nat)
  | wrongGid (gid expected : Nat)
  | unauthorizedPeer (uid gid : Nat)
  | symlink
  | notDirectory
  | notSocket
  | wrongOwner (uid expected : Nat)
  | wrongGroup (gid expected : Nat)
  | dirMode (mode : Nat)
  | socketMode (mode : Nat)
  deriving Repr, BEq, DecidableEq

instance : ToString Error where
  toString
    | .os e => s!"unix socket: errno {e}"
    | .invalidPath => "unix socket: invalid socket path"
    | .notUnixSocket => "unix socket: file descriptor is not a Unix domain stream socket"
    | .notConnected => "unix socket: socket is not connected"
    | .invalidCred => "unix socket: kernel reported no valid peer credentials"
    | .wrongUid u e => s!"unix socket: peer uid {u}, expected uid {e}: nothing was sent"
    | .wrongGid g e => s!"unix socket: peer gid {g}, expected gid {e}: nothing was sent"
    | .unauthorizedPeer u g => s!"unix socket: peer uid {u} gid {g} is not allowed: nothing was sent"
    | .symlink => "unix socket: symlink refused"
    | .notDirectory => "unix socket: path is not a directory"
    | .notSocket => "unix socket: path is not a Unix socket"
    | .wrongOwner u e => s!"unix socket: owned by uid {u}, expected uid {e}"
    | .wrongGroup g e => s!"unix socket: group gid {g}, expected gid {e}"
    | .dirMode m =>
      let s := String.ofList (Nat.toDigits 8 m)
      let pad := if s.length < 4 then String.ofList (List.replicate (4 - s.length) '0') ++ s else s
      s!"unix socket: directory mode {pad} widens 0750"
    | .socketMode m =>
      let s := String.ofList (Nat.toDigits 8 m)
      let pad := if s.length < 4 then String.ofList (List.replicate (4 - s.length) '0') ++ s else s
      s!"unix socket: socket mode {pad} widens 0660"

def modeMask : Nat := 0o7777
def dirForbiddenMask : Nat := 0o7027
def socketForbiddenMask : Nat := 0o7117

/-- Whether `mode` sets no bits wider than `0750` (forbids special bits `07000`, group write
`0020`, and all world bits `0007`). -/
def dirModeAllowed (mode : Nat) : Bool :=
  (mode &&& dirForbiddenMask) == 0

/-- Whether `mode` sets no bits wider than `0660` (forbids special bits `07000`, execute bits
`0111`, and all world bits `0007`). -/
def socketModeAllowed (mode : Nat) : Bool :=
  (mode &&& socketForbiddenMask) == 0

private theorem and_submask_eq_zero {mode mask sub : Nat}
    (hsub : sub &&& mask = sub)
    (h : mode &&& mask = 0) : mode &&& sub = 0 := by
  rw [← hsub, ← Nat.and_assoc, Nat.and_comm mode sub, Nat.and_assoc, h, Nat.and_zero]

theorem dirForbiddenMask_eq : dirForbiddenMask = (modeMask ^^^ Safehouse.unixSocketDirMode) := by
  decide

theorem socketForbiddenMask_eq : socketForbiddenMask = (modeMask ^^^ Safehouse.unixSocketMode) := by
  decide

theorem dirModeAllowed_0750 : dirModeAllowed 0o750 = true := by decide
theorem dirModeAllowed_0700 : dirModeAllowed 0o700 = true := by decide
theorem socketModeAllowed_0660 : socketModeAllowed 0o660 = true := by decide
theorem socketModeAllowed_0600 : socketModeAllowed 0o600 = true := by decide

theorem dirModeAllowed_no_world_bits (mode : Nat) (h : dirModeAllowed mode = true) :
    mode &&& 0o007 = 0 :=
  and_submask_eq_zero (by decide) (beq_iff_eq.mp h)

theorem dirModeAllowed_no_group_write (mode : Nat) (h : dirModeAllowed mode = true) :
    mode &&& 0o020 = 0 :=
  and_submask_eq_zero (by decide) (beq_iff_eq.mp h)

theorem dirModeAllowed_no_special_bits (mode : Nat) (h : dirModeAllowed mode = true) :
    mode &&& 0o7000 = 0 :=
  and_submask_eq_zero (by decide) (beq_iff_eq.mp h)

theorem socketModeAllowed_no_world_bits (mode : Nat) (h : socketModeAllowed mode = true) :
    mode &&& 0o007 = 0 :=
  and_submask_eq_zero (by decide) (beq_iff_eq.mp h)

theorem socketModeAllowed_no_exec_bits (mode : Nat) (h : socketModeAllowed mode = true) :
    mode &&& 0o111 = 0 :=
  and_submask_eq_zero (by decide) (beq_iff_eq.mp h)

theorem socketModeAllowed_no_special_bits (mode : Nat) (h : socketModeAllowed mode = true) :
    mode &&& 0o7000 = 0 :=
  and_submask_eq_zero (by decide) (beq_iff_eq.mp h)

/-- Pure check against already-read peer credentials. -/
def checkCred (policy : Policy) (cred : PeerCred) : Except Error PeerCred :=
  if cred.uid != policy.uid then
    .error (.wrongUid cred.uid policy.uid)
  else
    match policy.gid with
    | some g => if cred.gid != g then .error (.wrongGid cred.gid g) else .ok cred
    | none => .ok cred

/-- Verifies `cred` matches at least one policy in `allowed`; an empty list fails closed. -/
def checkCredAny (allowed : List Policy) (cred : PeerCred) : Except Error PeerCred :=
  if allowed.any (fun p => (checkCred p cred).isOk) then
    .ok cred
  else
    .error (.unauthorizedPeer cred.uid cred.gid)

theorem checkCred_ok_iff (p : Policy) (c : PeerCred) :
    checkCred p c = .ok c ↔ c.uid = p.uid ∧ (∀ g, p.gid = some g → c.gid = g) := by
  unfold checkCred
  cases hp : p.gid with
  | none =>
    by_cases hu : c.uid = p.uid
    · simp [hu]
    · simp [hu]
  | some g =>
    by_cases hu : c.uid = p.uid
    · by_cases hg : c.gid = g
      · simp [hu, hg]
      · simp [hu, hg]
    · simp [hu]

theorem checkCredAny_nil (c : PeerCred) :
    checkCredAny [] c = .error (.unauthorizedPeer c.uid c.gid) := by
  rfl

theorem checkCredAny_ok_iff (ps : List Policy) (c : PeerCred) :
    checkCredAny ps c = .ok c ↔ ∃ p ∈ ps, checkCred p c = .ok c := by
  have hok_iff : ∀ p : Policy, (checkCred p c).isOk = true ↔ checkCred p c = .ok c := by
    intro p
    unfold checkCred
    by_cases hu : c.uid = p.uid
    · cases hp : p.gid with
      | none => simp [hu, Except.isOk, Except.toBool]
      | some g =>
        by_cases hg : c.gid = g <;> simp [hu, hg, Except.isOk, Except.toBool]
    · simp [hu, Except.isOk, Except.toBool]
  unfold checkCredAny
  by_cases hany : ps.any (fun p => (checkCred p c).isOk) = true
  · simp only [hany, ↓reduceIte, true_iff]
    rcases List.any_eq_true.mp hany with ⟨p, hmem, hok⟩
    exact ⟨p, hmem, (hok_iff p).mp hok⟩
  · simp only [hany, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
    intro p hmem hok
    exact hany (List.any_eq_true.mpr ⟨p, hmem, (hok_iff p).mpr hok⟩)

/-- Checks that `path` is an absolute Unix socket path within Linux's 107-byte `sun_path`
limit, with no embedded NUL, trailing slash, empty segment, or `.` / `..` segment. -/
def validateSocketPath (path : String) : Bool :=
  let bytes := path.toUTF8
  if bytes.size < 2 || bytes.size > Safehouse.unixSocketMaxBytes then false
  else if bytes[0]! != 47 || bytes[bytes.size - 1]! == 47 then false
  else if bytes.toList.any (· == 0) then false
  else
    let segs := (path.drop 1).toString.splitOn "/"
    segs.all fun seg => !seg.isEmpty && seg != "." && seg != ".."

/-- Checks that `path` is an absolute directory path with no embedded NUL, trailing slash
(except `"/"`), empty segment, or `.` / `..` segment. -/
def validateDirPath (path : String) : Bool :=
  if path == "/" then true
  else
    let bytes := path.toUTF8
    if bytes.size < 2 || bytes[0]! != 47 || bytes[bytes.size - 1]! == 47 then false
    else if bytes.toList.any (· == 0) then false
    else
      let segs := (path.drop 1).toString.splitOn "/"
      segs.all fun seg => !seg.isEmpty && seg != "." && seg != ".."

/-- Checks that `path` is an absolute non-root file path with no embedded NUL, trailing slash,
empty segment, or `.` / `..` segment. -/
def validateSocketFilePath (path : String) : Bool :=
  path != "/" && validateDirPath path

private def splitSocketPath (path : String) : Option (String × String) :=
  if !validateSocketPath path then none
  else
    let segs := (path.drop 1).toString.splitOn "/"
    match segs.reverse with
    | [] => none
    | [name] => some ("/", name)
    | name :: parentRev =>
      some ("/" ++ "/".intercalate parentRev.reverse, name)

private structure PeerCredRaw where
  status : Nat
  pid : Nat
  uid : Nat
  gid : Nat
  deriving Inhabited

private structure StatFacts where
  status : Nat
  kind : Nat
  uid : Nat
  gid : Nat
  mode : Nat
  deriving Inhabited

private structure ConnectRaw where
  dir : StatFacts
  sock : StatFacts
  cred : PeerCredRaw
  conn : Option Conn
  deriving Inhabited

@[extern "safehouse_unix_own_id"]
private opaque ownIdRaw (wantGid : UInt8) : IO Nat

@[extern "safehouse_unix_peercred"]
private opaque peerCredRaw (fd : UInt32) : IO PeerCredRaw

@[extern "safehouse_unix_conn_fd"]
private opaque connFdRaw (conn : @& Conn) : IO Nat

@[extern "safehouse_unix_conn_close"]
private opaque connCloseRaw (conn : @& Conn) : IO Unit

@[extern "safehouse_unix_connect"]
private opaque connectRaw (path : @& String) : IO (PeerCredRaw × Option Conn)

@[extern "safehouse_unix_stat_entry"]
private opaque statEntryRaw (dirPath : @& String) (name : @& String) : IO (StatFacts × StatFacts)

@[extern "safehouse_unix_connect_pinned"]
private opaque connectPinnedRaw (dirPath : @& String) (name : @& String)
    (dirUid dirGid sockUid sockGid : UInt32) : IO ConnectRaw

/-- Effective UID of the calling process. -/
def ownUid : IO Nat := ownIdRaw 0

/-- Effective GID of the calling process. -/
def ownGid : IO Nat := ownIdRaw 1

/-- The underlying socket file descriptor of `conn`, or `none` once closed. -/
def Conn.fd (conn : Conn) : IO (Option UInt32) := do
  let n ← connFdRaw conn
  return if n == 0 then none else some (n - 1).toUInt32

/-- Explicitly closes `conn`. Idempotent: closing an already-closed handle is a no-op. -/
def Conn.close (conn : Conn) : IO Unit := connCloseRaw conn

private def decodeCred (raw : PeerCredRaw) : Except Error PeerCred :=
  match raw.status with
  | 0 => .ok { pid := raw.pid, uid := raw.uid, gid := raw.gid }
  | 1 => .error .notUnixSocket
  | 2 => .error .notConnected
  | 3 => .error .invalidCred
  | 4 => .error .invalidPath
  | n => .error (.os (n - 100))

private def decodeDirFacts (f : StatFacts) (expectedUid expectedGid : Nat) : Except Error Unit :=
  match f.status with
  | 0 =>
    if f.kind == 3 then .error .symlink
    else if f.kind != 1 then .error .notDirectory
    else if f.uid != expectedUid then .error (.wrongOwner f.uid expectedUid)
    else if f.gid != expectedGid then .error (.wrongGroup f.gid expectedGid)
    else if !dirModeAllowed f.mode then .error (.dirMode (f.mode &&& modeMask))
    else .ok ()
  | 1 => .error .symlink
  | 2 => .error .notDirectory
  | 3 => .error .invalidPath
  | n => .error (.os (n - 100))

private def decodeSocketFacts (f : StatFacts) (expectedUid expectedGid : Nat) : Except Error Unit :=
  match f.status with
  | 0 =>
    if f.kind == 3 then .error .symlink
    else if f.kind != 2 then .error .notSocket
    else if f.uid != expectedUid then .error (.wrongOwner f.uid expectedUid)
    else if f.gid != expectedGid then .error (.wrongGroup f.gid expectedGid)
    else if !socketModeAllowed f.mode then .error (.socketMode (f.mode &&& modeMask))
    else .ok ()
  | 1 => .error .symlink
  | 2 => .error .notSocket
  | 3 => .error .invalidPath
  | n => .error (.os (n - 100))

/-- Reads kernel `SO_PEERCRED` from a connected `AF_UNIX` stream or seqpacket descriptor. -/
def peerCredFd (fd : UInt32) : IO (Except Error PeerCred) :=
  return decodeCred (← peerCredRaw fd)

/-- Reads kernel `SO_PEERCRED` on an open `Conn`; returns `.error .notConnected` if closed. -/
def Conn.peerCred (conn : Conn) : IO (Except Error PeerCred) := do
  match ← conn.fd with
  | none => return .error .notConnected
  | some fd => peerCredFd fd

/-- Verifies that the peer of a connected `AF_UNIX` socket descriptor runs as `expectedUid`. -/
def checkPeerUidFd (fd : UInt32) (expectedUid : Nat) : IO (Except Error PeerCred) := do
  match ← peerCredFd fd with
  | .error e => return .error e
  | .ok cred => return checkCred (Policy.ofUid expectedUid) cred

/-- Verifies that the peer of a connected `AF_UNIX` socket descriptor runs as `expectedUid`
and `expectedGid`. -/
def checkPeerUidGidFd (fd : UInt32) (expectedUid expectedGid : Nat) : IO (Except Error PeerCred) := do
  match ← peerCredFd fd with
  | .error e => return .error e
  | .ok cred => return checkCred (Policy.ofUidGid expectedUid expectedGid) cred

/-- Verifies that the peer of a connected `AF_UNIX` socket descriptor satisfies at least one
policy in `allowed`; an empty list fails closed. -/
def checkPeerAnyFd (fd : UInt32) (allowed : List Policy) : IO (Except Error PeerCred) := do
  match ← peerCredFd fd with
  | .error e => return .error e
  | .ok cred => return checkCredAny allowed cred

/-- Connects to an `AF_UNIX` stream socket at `path`, reads its listener's `SO_PEERCRED`,
and returns the live `Conn` handle together with its `PeerCred`. -/
def connectPeerCred (path : System.FilePath) : IO (Except Error (Conn × PeerCred)) := do
  let s := path.toString
  if !validateSocketPath s then return .error .invalidPath
  let (raw, mconn) ← connectRaw s
  match decodeCred raw, mconn with
  | .ok cred, some conn => return .ok (conn, cred)
  | .error e, some conn =>
    conn.close
    return .error e
  | .error e, none => return .error e
  | .ok _, none => return .error .notConnected

private def connectChecked (path : System.FilePath) (check : PeerCred → Except Error PeerCred) :
    IO (Except Error (Conn × PeerCred)) := do
  match ← connectPeerCred path with
  | .error e => return .error e
  | .ok (conn, cred) =>
    match check cred with
    | .ok c => return .ok (conn, c)
    | .error e =>
      conn.close
      return .error e

/-- Connects to `path`, verifies its listener runs as `expectedUid`, and returns the live
verified `Conn` handle together with its `PeerCred` (closing on refusal). -/
def connectUid (path : System.FilePath) (expectedUid : Nat) :
    IO (Except Error (Conn × PeerCred)) :=
  connectChecked path (checkCred (Policy.ofUid expectedUid))

/-- Connects to `path`, verifies its listener runs as `expectedUid` and `expectedGid`, and
returns the live verified `Conn` handle together with its `PeerCred` (closing on refusal). -/
def connectUidGid (path : System.FilePath) (expectedUid expectedGid : Nat) :
    IO (Except Error (Conn × PeerCred)) :=
  connectChecked path (checkCred (Policy.ofUidGid expectedUid expectedGid))

/-- Connects to `path`, verifies its listener satisfies at least one policy in `allowed`,
and returns the live verified `Conn` handle together with its `PeerCred` (closing on refusal). -/
def connectAny (path : System.FilePath) (allowed : List Policy) :
    IO (Except Error (Conn × PeerCred)) :=
  connectChecked path (checkCredAny allowed)

/-- Checks that `dir` is a real directory (not a symlink, and with no symlink ancestor)
owned by `expectedUid:expectedGid` with mode no wider than `0750`. -/
def checkSocketDir (dir : System.FilePath) (expectedUid expectedGid : Nat) :
    IO (Except Error Unit) := do
  let s := dir.toString
  if !validateDirPath s then return .error .invalidPath
  let (df, _) ← statEntryRaw s ""
  return decodeDirFacts df expectedUid expectedGid

/-- Checks that `path` is a Unix domain socket inode (not a symlink, and with no symlink
ancestor) owned by `expectedUid:expectedGid` with mode no wider than `0660`. -/
def checkSocketFile (path : System.FilePath) (expectedUid expectedGid : Nat) :
    IO (Except Error Unit) := do
  let s := path.toString
  if !validateSocketFilePath s then return .error .invalidPath
  let (_, ef) ← statEntryRaw "" s
  return decodeSocketFacts ef expectedUid expectedGid

/-- Pins the immediate parent directory via `openat2(RESOLVE_NO_SYMLINKS)` (`O_DIRECTORY |
O_NOFOLLOW`), checks its ownership and `0750` mode via `fstat`, and checks the socket entry
inside that pinned directory (`0660`) via `fstatat(..., AT_SYMLINK_NOFOLLOW)`.

Every ancestor directory above the immediate parent is verified symlink-free. To connect
without re-resolving `path` between this check and `connect(2)`, use `connectVerified`. -/
def checkSocketPathOwners (path : System.FilePath) (dirUid dirGid sockUid sockGid : Nat) :
    IO (Except Error Unit) := do
  let some (parent, name) := splitSocketPath path.toString | return .error .invalidPath
  let (df, ef) ← statEntryRaw parent name
  match decodeDirFacts df dirUid dirGid with
  | .error e => return .error e
  | .ok () => return decodeSocketFacts ef sockUid sockGid

/-- Checks that `path`'s immediate parent directory (`0750`) and pinned socket entry (`0660`)
are non-symlinks owned by `expectedUid:expectedGid`. -/
def checkSocketPath (path : System.FilePath) (expectedUid expectedGid : Nat) :
    IO (Except Error Unit) :=
  checkSocketPathOwners path expectedUid expectedGid expectedUid expectedGid

/-- Pins the immediate socket directory via `openat2(RESOLVE_NO_SYMLINKS)` (`O_DIRECTORY |
O_NOFOLLOW`, `0750`, `dirUid:dirGid`) and socket inode (`openat(..., O_PATH | O_NOFOLLOW)`,
`0660`, `sockUid:sockGid`), connects directly to that pinned inode via `/proc/self/fd/<fd>`
without re-resolving `path`, verifies the peer's kernel `SO_PEERCRED` against `policy`, and
returns the live verified `Conn` handle together with its `PeerCred`.

Every ancestor directory above the immediate parent is verified symlink-free. No connection is
attempted if the directory or socket checks fail, and `Conn` is closed immediately if
`SO_PEERCRED` does not match `policy`. -/
def connectVerified (path : System.FilePath) (dirUid dirGid sockUid sockGid : Nat)
    (policy : Policy) : IO (Except Error (Conn × PeerCred)) := do
  let some (parent, name) := splitSocketPath path.toString | return .error .invalidPath
  if dirUid ≥ 2 ^ 32 || dirGid ≥ 2 ^ 32 || sockUid ≥ 2 ^ 32 || sockGid ≥ 2 ^ 32 then
    match ← checkSocketPathOwners path dirUid dirGid sockUid sockGid with
    | .error e => return .error e
    | .ok () => return .error .invalidPath
  let res ← connectPinnedRaw parent name dirUid.toUInt32 dirGid.toUInt32 sockUid.toUInt32 sockGid.toUInt32
  match decodeDirFacts res.dir dirUid dirGid with
  | .error e =>
    if let some c := res.conn then c.close
    return .error e
  | .ok () =>
    match decodeSocketFacts res.sock sockUid sockGid with
    | .error e =>
      if let some c := res.conn then c.close
      return .error e
    | .ok () =>
      match decodeCred res.cred, res.conn with
      | .ok cred, some conn =>
        match checkCred policy cred with
        | .ok c => return .ok (conn, c)
        | .error e =>
          conn.close
          return .error e
      | .error e, some conn =>
        conn.close
        return .error e
      | .error e, none => return .error e
      | .ok _, none => return .error .notConnected

end Safehouse.UnixPeer
