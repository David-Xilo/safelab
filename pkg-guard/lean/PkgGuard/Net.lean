/-!
# The C shims

`c/curl.c`, `c/zip.c`, `c/file.c`, `c/exec.c` and `c/unix.c`, each tens of lines; everything above them is Lean.
-/

namespace PkgGuard.Net

/-- A response's status and its validators; the body is in the file named in the call. -/
structure Response where
  status : Nat
  etag : String
  lastModified : String
  deriving Inhabited

/-- HTTPS GET, the body to `path`, capped at `maxBytes`; an empty validator sends no header. It
throws on a transport error, disallowed redirect/IP target, or size-limit breach, not on a status. -/
@[extern "pkg_guard_http_get"]
opaque httpGet (url userAgent etag lastModified path : @& String) (maxBytes : UInt64) : IO Response

private opaque ArchivePointed : NonemptyType
def Archive : Type := ArchivePointed.type
instance : Nonempty Archive := ArchivePointed.property

/-- Opens a read-only zip archive, refusing archives exceeding `maxEntries` or `maxTotalBytes`
cumulative uncompressed size. -/
@[extern "pkg_guard_zip_open"]
opaque zipOpen (path : @& String) (maxEntries maxTotalBytes : UInt64) : IO Archive
@[extern "pkg_guard_zip_count"] opaque zipCount (archive : @& Archive) : IO Nat
@[extern "pkg_guard_zip_name"] opaque zipName (archive : @& Archive) (index : USize) : IO String
/-- A member's bytes; a larger member than `limit` throws. -/
@[extern "pkg_guard_zip_read"]
opaque zipRead (archive : @& Archive) (index limit : USize) : IO ByteArray

/-- A temporary file in the same directory, mode 0600, synced, then a rename. -/
@[extern "pkg_guard_write_atomic"]
opaque writeAtomic (path : @& String) (data : @& ByteArray) : IO Unit

/-- Enforces mode 0600, fsyncs `src`, renames `src` over `dst`, and fsyncs `dst`'s parent dir. -/
@[extern "pkg_guard_install_atomic"]
opaque installAtomic (src dst : @& String) : IO Unit

/-- Appended in one write loop to a file created mode 0600 (`O_NOFOLLOW`), then synced. -/
@[extern "pkg_guard_append_sync"]
opaque appendSync (path : @& String) (data : @& ByteArray) : IO Unit

private opaque LockPointed : NonemptyType
def Lock : Type := LockPointed.type
instance : Nonempty Lock := LockPointed.property

/-- Opens or creates a mode 0600 lockfile (`O_NOFOLLOW`) and acquires `LOCK_EX` or `LOCK_SH`. -/
@[extern "pkg_guard_lock_open"]
opaque lockOpen (path : @& String) (exclusive : Bool) : IO Lock

/-- Releases and closes a lock acquired by `lockOpen`. -/
@[extern "pkg_guard_lock_close"]
opaque lockClose (lock : @& Lock) : IO Unit

/-- Binary search on a sorted TSV file (`<key>\t...`), returning all lines matching `key`. Refuses a
symlink (`O_NOFOLLOW`) and anything but a regular file, without waiting on a FIFO (`O_NONBLOCK`). -/
@[extern "pkg_guard_tsv_lookup"]
opaque tsvLookup (path : @& String) (key : @& String) : IO (Array String)

/-- Batched lookup on a sorted TSV file from one open regular fd (page-cached binary search for
small batches, C hash-table streaming scan for large batches), returning all matching lines. -/
@[extern "pkg_guard_tsv_lookup_many"]
opaque tsvLookupMany (path : @& String) (keys : @& Array String) : IO (Array String)

/-- Bounded random-access read of a regular file (`O_NOFOLLOW | O_NONBLOCK`, capped at 4 MiB).
Refuses symlinks, directories, FIFOs, and special files. -/
@[extern "pkg_guard_pread_regular"]
opaque preadRegular (path : @& String) (offset : UInt64) (limit : USize) : IO ByteArray

private opaque RegularPointed : NonemptyType
/-- A regular file opened once: every read is of that file, even after a rename over its path. -/
def Regular : Type := RegularPointed.type
instance : Nonempty Regular := RegularPointed.property

/-- Opens a regular file to read (`O_NOFOLLOW | O_NONBLOCK`). Refuses symlinks, directories, FIFOs,
and special files. -/
@[extern "pkg_guard_regular_open"]
opaque openRegular (path : @& String) : IO Regular

/-- Up to `limit` bytes of the open file from `offset`, capped at 4 MiB; fewer only at its end. -/
@[extern "pkg_guard_regular_read"]
opaque readAt (file : @& Regular) (offset : UInt64) (limit : USize) : IO ByteArray

/-- Replaces this process with `path`, `args` as its argv, and this environment with `extraEnv`
(`KEY=VALUE` entries) added or replaced; returns only by throwing why `execv`/`execve` failed. -/
@[extern "pkg_guard_execv"]
opaque execv (path : @& String) (args extraEnv : @& Array String) : IO Unit

/-- Exists, is a regular file, and is executable by the current user (following symlinks). -/
@[extern "pkg_guard_executable"]
opaque executable (path : @& String) : IO Bool

/-- The path itself is a symlink. -/
@[extern "pkg_guard_is_symlink"]
opaque isSymlink (path : @& String) : IO Bool

/-- Something is at the path, a dangling symlink included. -/
@[extern "pkg_guard_lexists"]
opaque lexists (path : @& String) : IO Bool

@[extern "pkg_guard_symlink"]
opaque symlink (target link : @& String) : IO Unit

/-- The commit the binary was built from: the short hash, `-dirty` after it for a tree
with changes, or `unknown`. -/
@[extern "pkg_guard_build_commit"]
opaque buildCommit : Unit → String

/-- Reads up to `maxBytes` (clamped to `[1, 1 MiB]`) from a connected `AF_UNIX` stream fd
within `timeoutMs`; empty `ByteArray` signals clean EOF. -/
@[extern "pkg_guard_fd_read"]
opaque fdRead (fd : UInt32) (maxBytes : USize) (timeoutMs : UInt32) : IO ByteArray

/-- Writes all of `data` to a connected `AF_UNIX` stream fd within `timeoutMs`. -/
@[extern "pkg_guard_fd_write"]
opaque fdWrite (fd : UInt32) (data : @& ByteArray) (timeoutMs : UInt32) : IO Unit

end PkgGuard.Net
