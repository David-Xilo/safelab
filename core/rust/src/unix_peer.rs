//! `AF_UNIX` `SO_PEERCRED` peer UID/GID verification and socket-directory (`0750`) /
//! socket-file (`0660`) ownership and mode checks.
//!
//! Daemons communicating over local Unix domain sockets verify both the kernel peer
//! credentials (`SO_PEERCRED` on the connected stream socket itself, avoiding `/proc`
//! races) and that the socket directory and socket inode are not symlinks, belong to the
//! expected UID/GID, and grant no permission bits wider than `0750` (directory) or `0660`
//! (socket).
//!
//! [`connect_verified`] and [`UnixPeer::connect_verified`] pin the immediate socket
//! directory (`O_DIRECTORY | O_NOFOLLOW`) and socket inode (`openat(..., O_PATH |
//! O_NOFOLLOW)`), verify their `fstat` metadata before connecting directly via
//! `/proc/self/fd/<fd>`, verify `SO_PEERCRED` on the connected stream, and return that
//! live [`UnixStream`] together with its [`PeerCred`] so the caller communicates over the
//! exact verified connection.

use std::ffi::OsStr;
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::net::UnixStream;
use std::path::Path;

use rustix::fs::{AtFlags, CWD, FileType, Mode, OFlags, ResolveFlags};
use rustix::io::Errno;
use rustix::net::{AddressFamily, SocketType};

/// Maximum byte length of a Linux `sockaddr_un.sun_path` socket path (excluding NUL).
pub const MAX_SOCKET_PATH_BYTES: usize = 107;

/// Maximum allowed permission bits on a socket directory (`rwxr-x---`).
pub const SOCKET_DIR_MODE: u32 = 0o750;

/// Maximum allowed permission bits on an `AF_UNIX` socket file (`rw-rw----`).
pub const SOCKET_MODE: u32 = 0o660;

const MODE_MASK: u32 = 0o7777;

/// Kernel peer credentials returned by `SO_PEERCRED` on a connected `AF_UNIX` socket.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PeerCred {
    pub pid: u32,
    pub uid: u32,
    pub gid: u32,
}

/// Expected peer identity for an `AF_UNIX` `SO_PEERCRED` check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnixPeer {
    pub uid: u32,
    pub gid: Option<u32>,
}

/// Refusal from an `AF_UNIX` peer credential or socket-path check. Messages name the
/// reason, UIDs/GIDs and octal modes only, never file paths.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    #[error("unix socket: {0}")]
    Io(#[source] std::io::Error),
    #[error("unix socket: invalid socket path")]
    InvalidPath,
    #[error("unix socket: file descriptor is not a Unix domain stream socket")]
    NotUnixSocket,
    #[error("unix socket: socket is not connected")]
    NotConnected,
    #[error("unix socket: kernel reported no valid peer credentials")]
    InvalidCred,
    #[error("unix socket: peer uid {uid}, expected uid {expected}: nothing was sent")]
    WrongUid { uid: u32, expected: u32 },
    #[error("unix socket: peer gid {gid}, expected gid {expected}: nothing was sent")]
    WrongGid { gid: u32, expected: u32 },
    #[error("unix socket: peer uid {uid} gid {gid} is not allowed: nothing was sent")]
    UnauthorizedPeer { uid: u32, gid: u32 },
    #[error("unix socket: symlink refused")]
    Symlink,
    #[error("unix socket: path is not a directory")]
    NotDirectory,
    #[error("unix socket: path is not a Unix socket")]
    NotSocket,
    #[error("unix socket: owned by uid {uid}, expected uid {expected}")]
    WrongOwner { uid: u32, expected: u32 },
    #[error("unix socket: group gid {gid}, expected gid {expected}")]
    WrongGroup { gid: u32, expected: u32 },
    #[error("unix socket: directory mode {mode:04o} widens 0750")]
    DirMode { mode: u32 },
    #[error("unix socket: socket mode {mode:04o} widens 0660")]
    SocketMode { mode: u32 },
}

impl UnixPeer {
    /// Policy matching any peer running under `uid`.
    pub const fn uid(uid: u32) -> Self {
        Self { uid, gid: None }
    }

    /// Policy matching a peer running under both `uid` and primary `gid`.
    pub const fn uid_gid(uid: u32, gid: u32) -> Self {
        Self {
            uid,
            gid: Some(gid),
        }
    }

    /// Pure check against already-read peer credentials.
    pub fn check(self, cred: PeerCred) -> Result<PeerCred, Error> {
        if cred.uid != self.uid {
            return Err(Error::WrongUid {
                uid: cred.uid,
                expected: self.uid,
            });
        }
        if let Some(expected_gid) = self.gid
            && cred.gid != expected_gid
        {
            return Err(Error::WrongGid {
                gid: cred.gid,
                expected: expected_gid,
            });
        }
        Ok(cred)
    }

    /// Reads `SO_PEERCRED` from a connected `AF_UNIX` stream socket and verifies it
    /// against `self`.
    pub fn verify<Fd: AsFd>(self, fd: Fd) -> Result<PeerCred, Error> {
        let cred = peer_cred(fd)?;
        self.check(cred)
    }

    /// Connects to an `AF_UNIX` stream socket at `path`, verifies the listener's
    /// `SO_PEERCRED` against `self`, and returns the live verified [`UnixStream`] with
    /// its credentials. The stream is closed on refusal.
    pub fn connect(self, path: &Path) -> Result<(UnixStream, PeerCred), Error> {
        let (stream, cred) = connect_peer_cred(path)?;
        self.check(cred)?;
        Ok((stream, cred))
    }

    /// Pins and verifies the socket directory (`0750`) and socket inode (`0660`), connects
    /// directly to the pinned socket inode via `/proc/self/fd/<fd>`, verifies `SO_PEERCRED`
    /// against `self`, and returns the live verified [`UnixStream`] with its credentials.
    pub fn connect_verified(
        self,
        path: &Path,
        dir_owner: (u32, u32),
        socket_owner: (u32, u32),
    ) -> Result<(UnixStream, PeerCred), Error> {
        connect_verified(path, dir_owner, socket_owner, self)
    }
}

/// Effective UID of the calling process.
pub fn own_uid() -> u32 {
    rustix::process::geteuid().as_raw()
}

/// Effective GID of the calling process.
pub fn own_gid() -> u32 {
    rustix::process::getegid().as_raw()
}

/// Whether `mode` sets no bits wider than `0750` (forbids special bits `07000`, group
/// write `0020`, and all world bits `0007`).
pub const fn dir_mode_allowed(mode: u32) -> bool {
    (mode & MODE_MASK) & !SOCKET_DIR_MODE == 0
}

/// Whether `mode` sets no bits wider than `0660` (forbids special bits `07000`, execute
/// bits `0111`, and all world bits `0007`).
pub const fn socket_mode_allowed(mode: u32) -> bool {
    (mode & MODE_MASK) & !SOCKET_MODE == 0
}

/// Verifies `cred` matches at least one policy in `allowed`; an empty slice fails closed.
pub fn check_peer_any(cred: PeerCred, allowed: &[UnixPeer]) -> Result<PeerCred, Error> {
    if allowed.iter().any(|policy| policy.check(cred).is_ok()) {
        Ok(cred)
    } else {
        Err(Error::UnauthorizedPeer {
            uid: cred.uid,
            gid: cred.gid,
        })
    }
}

/// Checks that `path` is an absolute Unix socket path within Linux's 107-byte `sun_path`
/// limit, with no embedded NUL, trailing slash, empty segment, or `.` / `..` segment.
pub fn validate_socket_path(path: &Path) -> Result<(), Error> {
    let bytes = path.as_os_str().as_bytes();
    if bytes.len() < 2
        || bytes.len() > MAX_SOCKET_PATH_BYTES
        || !bytes.starts_with(b"/")
        || bytes.ends_with(b"/")
        || bytes.contains(&0)
    {
        return Err(Error::InvalidPath);
    }
    for seg in bytes[1..].split(|&b| b == b'/') {
        if seg.is_empty() || seg == b"." || seg == b".." {
            return Err(Error::InvalidPath);
        }
    }
    Ok(())
}

fn validate_abs_segments(bytes: &[u8], allow_root: bool) -> Result<(), Error> {
    if bytes.is_empty() || !bytes.starts_with(b"/") || bytes.contains(&0) {
        return Err(Error::InvalidPath);
    }
    if bytes.len() == 1 {
        return if allow_root {
            Ok(())
        } else {
            Err(Error::InvalidPath)
        };
    }
    if bytes.ends_with(b"/") {
        return Err(Error::InvalidPath);
    }
    for seg in bytes[1..].split(|&b| b == b'/') {
        if seg.is_empty() || seg == b"." || seg == b".." {
            return Err(Error::InvalidPath);
        }
    }
    Ok(())
}

fn validate_dir_path(path: &Path) -> Result<(), Error> {
    validate_abs_segments(path.as_os_str().as_bytes(), true)
}

fn validate_file_path(path: &Path) -> Result<(), Error> {
    validate_abs_segments(path.as_os_str().as_bytes(), false)
}

fn open_walk_nofollow(path: &Path, final_flags: OFlags) -> rustix::io::Result<OwnedFd> {
    let bytes = path.as_os_str().as_bytes();
    if bytes.is_empty() {
        return Err(Errno::NOENT);
    }
    if bytes.contains(&0) {
        return Err(Errno::INVAL);
    }
    let is_abs = bytes[0] == b'/';
    let trailing_slash = bytes.ends_with(b"/");
    let segs: Vec<&[u8]> = bytes
        .split(|&b| b == b'/')
        .filter(|s| !s.is_empty())
        .collect();
    if segs.is_empty() {
        return rustix::fs::open(if is_abs { "/" } else { "." }, final_flags, Mode::empty());
    }
    // O_PATH | O_DIRECTORY requires only search (x) permission on intermediate directories.
    let dir_flags = OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC;
    let mut cur = rustix::fs::open(if is_abs { "/" } else { "." }, dir_flags, Mode::empty())?;
    let last_idx = segs.len() - 1;
    for (idx, seg) in segs.into_iter().enumerate() {
        let is_last = idx == last_idx;
        let flags = if is_last {
            if trailing_slash {
                final_flags | OFlags::DIRECTORY
            } else {
                final_flags
            }
        } else {
            dir_flags | OFlags::NOFOLLOW
        };
        let seg_os = OsStr::from_bytes(seg);
        match rustix::fs::openat(&cur, seg_os, flags, Mode::empty()) {
            Ok(next) => cur = next,
            Err(Errno::NOTDIR) => {
                if rustix::fs::statat(&cur, seg_os, AtFlags::SYMLINK_NOFOLLOW)
                    .is_ok_and(|st| FileType::from_raw_mode(st.st_mode).is_symlink())
                {
                    return Err(Errno::LOOP);
                }
                return Err(Errno::NOTDIR);
            }
            Err(e) => return Err(e),
        }
    }
    Ok(cur)
}

/// Opens `path` rejecting symlinks in every ancestor component and the final component,
/// using Linux `openat2(RESOLVE_NO_SYMLINKS)` with a component-walk fallback when `openat2`
/// is unavailable or blocked by seccomp (`ENOSYS`, `EPERM`, `EINVAL`).
pub(crate) fn open_no_symlinks(path: &Path, flags: OFlags) -> rustix::io::Result<OwnedFd> {
    match rustix::fs::openat2(CWD, path, flags, Mode::empty(), ResolveFlags::NO_SYMLINKS) {
        Err(Errno::NOSYS | Errno::PERM | Errno::INVAL) => open_walk_nofollow(path, flags),
        other => other,
    }
}

#[allow(unsafe_code)]
fn raw_peercred(fd: BorrowedFd<'_>) -> Result<libc::ucred, Error> {
    let mut cred = libc::ucred {
        pid: 0,
        uid: u32::MAX,
        gid: u32::MAX,
    };
    let mut len = std::mem::size_of::<libc::ucred>() as libc::socklen_t;
    // SAFETY: `fd` is a valid borrowed descriptor; `cred` is an initialized writable
    // `libc::ucred` and `len` is its exact byte size. Reading into raw `libc::ucred`
    // avoids `rustix::net::sockopt::socket_peercred`'s unguarded `MaybeUninit::assume_init`
    // into `NonZeroI32` when the kernel returns `pid == 0` (e.g., cross-PID-namespace peer).
    let rc = unsafe {
        libc::getsockopt(
            fd.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_PEERCRED,
            (&raw mut cred).cast::<libc::c_void>(),
            &raw mut len,
        )
    };
    if rc != 0 {
        return Err(Error::Io(std::io::Error::last_os_error()));
    }
    if len as usize != std::mem::size_of::<libc::ucred>() {
        return Err(Error::InvalidCred);
    }
    Ok(cred)
}

/// Reads kernel `SO_PEERCRED` from a connected `AF_UNIX` stream or seqpacket socket.
///
/// Refuses non-sockets, non-`AF_UNIX` sockets, datagram sockets, unconnected or listening
/// sockets, and unset/unmapped kernel credentials (`pid <= 0`, `uid == u32::MAX`,
/// `gid == u32::MAX`).
pub fn peer_cred<Fd: AsFd>(fd: Fd) -> Result<PeerCred, Error> {
    let fd = fd.as_fd();
    match rustix::net::sockopt::socket_domain(fd) {
        Ok(AddressFamily::UNIX) => {}
        Ok(_) | Err(Errno::NOTSOCK) => return Err(Error::NotUnixSocket),
        Err(e) => return Err(Error::Io(e.into())),
    }
    match rustix::net::sockopt::socket_type(fd) {
        Ok(SocketType::STREAM | SocketType::SEQPACKET) => {}
        Ok(_) | Err(Errno::NOTSOCK) => return Err(Error::NotUnixSocket),
        Err(e) => return Err(Error::Io(e.into())),
    }
    match rustix::net::getpeername(fd) {
        Ok(_) => {}
        Err(Errno::NOTCONN | Errno::INVAL) => return Err(Error::NotConnected),
        Err(e) => return Err(Error::Io(e.into())),
    }
    let cred = raw_peercred(fd)?;
    if cred.pid <= 0 || cred.uid == u32::MAX || cred.gid == u32::MAX {
        return Err(Error::InvalidCred);
    }
    Ok(PeerCred {
        pid: cred.pid as u32,
        uid: cred.uid,
        gid: cred.gid,
    })
}

/// Verifies that the peer of a connected `AF_UNIX` socket runs as `expected_uid`.
pub fn check_peer_uid<Fd: AsFd>(fd: Fd, expected_uid: u32) -> Result<PeerCred, Error> {
    UnixPeer::uid(expected_uid).verify(fd)
}

/// Verifies that the peer of a connected `AF_UNIX` socket runs as `expected_uid` and
/// `expected_gid`.
pub fn check_peer_uid_gid<Fd: AsFd>(
    fd: Fd,
    expected_uid: u32,
    expected_gid: u32,
) -> Result<PeerCred, Error> {
    UnixPeer::uid_gid(expected_uid, expected_gid).verify(fd)
}

/// Verifies that the peer of a connected `AF_UNIX` socket satisfies at least one policy in
/// `allowed`; an empty slice fails closed.
pub fn verify_peer_any<Fd: AsFd>(fd: Fd, allowed: &[UnixPeer]) -> Result<PeerCred, Error> {
    let cred = peer_cred(fd)?;
    check_peer_any(cred, allowed)
}

/// Connects to an `AF_UNIX` stream socket at `path`, reads its listener's `SO_PEERCRED`,
/// and returns the live [`UnixStream`] together with its [`PeerCred`].
pub fn connect_peer_cred(path: &Path) -> Result<(UnixStream, PeerCred), Error> {
    validate_socket_path(path)?;
    let stream = UnixStream::connect(path).map_err(Error::Io)?;
    let cred = peer_cred(&stream)?;
    Ok((stream, cred))
}

fn open_dir_nofollow(dir: &Path) -> Result<OwnedFd, Error> {
    validate_dir_path(dir)?;
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    match open_no_symlinks(dir, flags) {
        Ok(fd) => Ok(fd),
        Err(Errno::LOOP) => Err(Error::Symlink),
        Err(Errno::NOTDIR) => {
            match open_no_symlinks(dir, OFlags::PATH | OFlags::NOFOLLOW | OFlags::CLOEXEC) {
                Ok(pfd) => {
                    if rustix::fs::fstat(&pfd)
                        .is_ok_and(|st| FileType::from_raw_mode(st.st_mode).is_symlink())
                    {
                        Err(Error::Symlink)
                    } else {
                        Err(Error::NotDirectory)
                    }
                }
                Err(Errno::LOOP) => Err(Error::Symlink),
                Err(_) => Err(Error::NotDirectory),
            }
        }
        Err(e) => Err(Error::Io(e.into())),
    }
}

fn check_dir_stat(
    st: &rustix::fs::Stat,
    expected_uid: u32,
    expected_gid: u32,
) -> Result<(), Error> {
    if !FileType::from_raw_mode(st.st_mode).is_dir() {
        return Err(Error::NotDirectory);
    }
    if st.st_uid != expected_uid {
        return Err(Error::WrongOwner {
            uid: st.st_uid,
            expected: expected_uid,
        });
    }
    if st.st_gid != expected_gid {
        return Err(Error::WrongGroup {
            gid: st.st_gid,
            expected: expected_gid,
        });
    }
    let mode = st.st_mode & MODE_MASK;
    if !dir_mode_allowed(mode) {
        return Err(Error::DirMode { mode });
    }
    Ok(())
}

fn check_socket_stat(
    st: &rustix::fs::Stat,
    expected_uid: u32,
    expected_gid: u32,
) -> Result<(), Error> {
    let ft = FileType::from_raw_mode(st.st_mode);
    if ft.is_symlink() {
        return Err(Error::Symlink);
    }
    if !ft.is_socket() {
        return Err(Error::NotSocket);
    }
    if st.st_uid != expected_uid {
        return Err(Error::WrongOwner {
            uid: st.st_uid,
            expected: expected_uid,
        });
    }
    if st.st_gid != expected_gid {
        return Err(Error::WrongGroup {
            gid: st.st_gid,
            expected: expected_gid,
        });
    }
    let mode = st.st_mode & MODE_MASK;
    if !socket_mode_allowed(mode) {
        return Err(Error::SocketMode { mode });
    }
    Ok(())
}

/// Checks that `dir` is a real directory (not a symlink, and with no symlink ancestor)
/// owned by `expected_uid:expected_gid` with mode no wider than `0750`.
pub fn check_socket_dir(dir: &Path, expected_uid: u32, expected_gid: u32) -> Result<(), Error> {
    let fd = open_dir_nofollow(dir)?;
    let st = rustix::fs::fstat(&fd).map_err(|e| Error::Io(e.into()))?;
    check_dir_stat(&st, expected_uid, expected_gid)
}

/// Checks that `path` is a Unix domain socket inode (not a symlink, and with no symlink
/// ancestor) owned by `expected_uid:expected_gid` with mode no wider than `0660`.
pub fn check_socket_file(path: &Path, expected_uid: u32, expected_gid: u32) -> Result<(), Error> {
    validate_file_path(path)?;
    let fd = match open_no_symlinks(path, OFlags::PATH | OFlags::NOFOLLOW | OFlags::CLOEXEC) {
        Ok(fd) => fd,
        Err(Errno::LOOP) => return Err(Error::Symlink),
        Err(e) => return Err(Error::Io(e.into())),
    };
    let st = rustix::fs::fstat(&fd).map_err(|e| Error::Io(e.into()))?;
    check_socket_stat(&st, expected_uid, expected_gid)
}

/// Pins the immediate parent directory via `openat2(RESOLVE_NO_SYMLINKS)` (`O_DIRECTORY |
/// O_NOFOLLOW`), checks its ownership and `0750` mode via `fstat`, and checks the socket
/// entry inside that pinned directory (`0660`, `socket_owner`) via
/// `fstatat(..., AT_SYMLINK_NOFOLLOW)`.
///
/// Every ancestor directory above `path.parent()` is verified symlink-free. To connect
/// without re-resolving `path` between this check and `connect(2)`, use [`connect_verified`].
pub fn check_socket_path_owners(
    path: &Path,
    dir_owner: (u32, u32),
    socket_owner: (u32, u32),
) -> Result<(), Error> {
    validate_socket_path(path)?;
    let parent = path.parent().ok_or(Error::InvalidPath)?;
    let name = path.file_name().ok_or(Error::InvalidPath)?;
    let dir_fd = open_dir_nofollow(parent)?;
    let dir_st = rustix::fs::fstat(&dir_fd).map_err(|e| Error::Io(e.into()))?;
    check_dir_stat(&dir_st, dir_owner.0, dir_owner.1)?;
    let sock_st = rustix::fs::statat(&dir_fd, name, AtFlags::SYMLINK_NOFOLLOW)
        .map_err(|e| Error::Io(e.into()))?;
    check_socket_stat(&sock_st, socket_owner.0, socket_owner.1)
}

/// Checks that `path`'s immediate parent directory (`0750`) and pinned socket entry (`0660`)
/// are non-symlinks owned by `expected_uid:expected_gid`.
pub fn check_socket_path(path: &Path, expected_uid: u32, expected_gid: u32) -> Result<(), Error> {
    check_socket_path_owners(
        path,
        (expected_uid, expected_gid),
        (expected_uid, expected_gid),
    )
}

/// Pins the immediate socket directory via `openat2(RESOLVE_NO_SYMLINKS)` (`O_DIRECTORY |
/// O_NOFOLLOW`, `0750`, `dir_owner`) and socket inode (`openat(..., O_PATH | O_NOFOLLOW)`,
/// `0660`, `socket_owner`), connects directly to that pinned inode via `/proc/self/fd/<fd>`
/// without re-resolving `path`, verifies the peer's kernel `SO_PEERCRED` against `peer`,
/// and returns the live verified [`UnixStream`] together with its [`PeerCred`].
///
/// Every ancestor directory above `path.parent()` is verified symlink-free.
/// No connection is attempted if the directory or socket checks fail, and the stream is
/// closed immediately if `SO_PEERCRED` does not match `peer`.
pub fn connect_verified(
    path: &Path,
    dir_owner: (u32, u32),
    socket_owner: (u32, u32),
    peer: UnixPeer,
) -> Result<(UnixStream, PeerCred), Error> {
    validate_socket_path(path)?;
    let parent = path.parent().ok_or(Error::InvalidPath)?;
    let name = path.file_name().ok_or(Error::InvalidPath)?;
    let dir_fd = open_dir_nofollow(parent)?;
    let dir_st = rustix::fs::fstat(&dir_fd).map_err(|e| Error::Io(e.into()))?;
    check_dir_stat(&dir_st, dir_owner.0, dir_owner.1)?;
    let sock_fd = rustix::fs::openat(
        &dir_fd,
        name,
        OFlags::PATH | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map_err(|e| Error::Io(e.into()))?;
    drop(dir_fd);
    let sock_st = rustix::fs::fstat(&sock_fd).map_err(|e| Error::Io(e.into()))?;
    check_socket_stat(&sock_st, socket_owner.0, socket_owner.1)?;
    let pinned = format!("/proc/self/fd/{}", sock_fd.as_raw_fd());
    let stream = UnixStream::connect(&pinned).map_err(Error::Io)?;
    drop(sock_fd);
    let cred = peer.verify(&stream)?;
    Ok((stream, cred))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use std::sync::atomic::{AtomicU32, Ordering};

    #[test]
    fn open_walk_nofollow_traverses_search_only_dir_and_refuses_symlinks() {
        static N: AtomicU32 = AtomicU32::new(0);
        let root = std::env::temp_dir().join(format!(
            "shc-walk-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        let search_only = root.join("xonly");
        let leaf_dir = search_only.join("inner");
        fs::create_dir_all(&leaf_dir).unwrap();
        let file = leaf_dir.join("data");
        fs::write(&file, b"ok").unwrap();
        let anc_link = root.join("anc");
        symlink(&search_only, &anc_link).unwrap();
        let leaf_link = leaf_dir.join("leaf-link");
        symlink(&file, &leaf_link).unwrap();

        // Restrict intermediate directory to search-only (0o111, no read permission).
        fs::set_permissions(&search_only, fs::Permissions::from_mode(0o111)).unwrap();

        let rd_flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        assert!(open_walk_nofollow(&file, rd_flags).is_ok());
        assert_eq!(
            open_walk_nofollow(&anc_link.join("inner/data"), rd_flags).unwrap_err(),
            Errno::LOOP
        );
        assert_eq!(
            open_walk_nofollow(&leaf_link, rd_flags).unwrap_err(),
            Errno::LOOP
        );
        assert!(
            open_walk_nofollow(
                Path::new("/"),
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC
            )
            .is_ok()
        );

        fs::set_permissions(&search_only, fs::Permissions::from_mode(0o700)).unwrap();
        let _ = fs::remove_dir_all(&root);
    }
}
