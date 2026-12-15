//! Tests for `AF_UNIX` `SO_PEERCRED` verification and `0750`/`0660` socket-path checks.

use std::ffi::OsStr;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::os::unix::net::{UnixDatagram, UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

use safehouse_core::unix_peer::{
    Error, MAX_SOCKET_PATH_BYTES, PeerCred, UnixPeer, check_peer_uid, check_peer_uid_gid,
    check_socket_dir, check_socket_file, check_socket_path, check_socket_path_owners,
    connect_peer_cred, connect_verified, dir_mode_allowed, own_gid, own_uid, peer_cred,
    socket_mode_allowed, validate_socket_path, verify_peer_any,
};

struct TempDir(PathBuf);

impl TempDir {
    fn new(mode: u32) -> Self {
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "shc-up-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(mode)).unwrap();
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn socket_path_validation() {
    assert!(validate_socket_path(Path::new("/run/safehouse/sniff-api.sock")).is_ok());
    let max_path = format!("/run/{}.sock", "a".repeat(MAX_SOCKET_PATH_BYTES - 10));
    assert_eq!(max_path.len(), MAX_SOCKET_PATH_BYTES);
    assert!(validate_socket_path(Path::new(&max_path)).is_ok());

    let too_long = format!("{max_path}x");
    assert_eq!(too_long.len(), MAX_SOCKET_PATH_BYTES + 1);
    for bad in [
        "",
        "/",
        "relative.sock",
        "run/safehouse/a.sock",
        "/run/safehouse/",
        "/run//safehouse/a.sock",
        "/run/./a.sock",
        "/run/../etc/passwd",
        "/run/..",
        too_long.as_str(),
    ] {
        assert!(
            matches!(
                validate_socket_path(Path::new(bad)),
                Err(Error::InvalidPath)
            ),
            "accepted {bad:?}"
        );
    }
    let with_nul = OsStr::from_bytes(b"/run/safehouse/a\0b.sock");
    assert!(matches!(
        validate_socket_path(Path::new(with_nul)),
        Err(Error::InvalidPath)
    ));
}

#[test]
fn live_af_unix_so_peercred_accept_and_refuse() {
    let dir = TempDir::new(0o750);
    let sock_path = dir.path().join("daemon.sock");
    let listener = UnixListener::bind(&sock_path).unwrap();
    fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o660)).unwrap();

    let me = own_uid();
    let grp = own_gid();
    let pid = std::process::id();
    let other_uid = me.wrapping_add(1);
    let other_gid = grp.wrapping_add(1);

    // Unconnected listening socket refuses SO_PEERCRED cleanly.
    assert!(matches!(peer_cred(&listener), Err(Error::NotConnected)));

    // Client connects and server accepts: both sides read kernel SO_PEERCRED.
    let client = UnixStream::connect(&sock_path).unwrap();
    let (server, _) = listener.accept().unwrap();

    for stream in [&client, &server] {
        let cred = peer_cred(stream).unwrap();
        assert_eq!(
            cred,
            PeerCred {
                pid,
                uid: me,
                gid: grp
            }
        );
        assert_eq!(check_peer_uid(stream, me).unwrap(), cred);
        assert_eq!(check_peer_uid_gid(stream, me, grp).unwrap(), cred);
        assert_eq!(
            verify_peer_any(
                stream,
                &[UnixPeer::uid(other_uid), UnixPeer::uid_gid(me, grp)]
            )
            .unwrap(),
            cred
        );

        assert!(matches!(
            check_peer_uid(stream, other_uid),
            Err(Error::WrongUid { uid, expected }) if uid == me && expected == other_uid
        ));
        assert!(matches!(
            check_peer_uid_gid(stream, me, other_gid),
            Err(Error::WrongGid { gid, expected }) if gid == grp && expected == other_gid
        ));
        assert!(matches!(
            verify_peer_any(stream, &[UnixPeer::uid(other_uid)]),
            Err(Error::UnauthorizedPeer { uid, gid }) if uid == me && gid == grp
        ));
        assert!(matches!(
            verify_peer_any(stream, &[]),
            Err(Error::UnauthorizedPeer { uid, gid }) if uid == me && gid == grp
        ));
    }

    // socketpair also reports valid peer credentials.
    let (a, b) = UnixStream::pair().unwrap();
    assert_eq!(check_peer_uid_gid(&a, me, grp).unwrap().pid, pid);
    assert_eq!(check_peer_uid_gid(&b, me, grp).unwrap().pid, pid);

    // connect_peer_cred and connect_verified return the live verified UnixStream.
    let (mut conn, got) = connect_peer_cred(&sock_path).unwrap();
    let (mut acc, _) = listener.accept().unwrap();
    assert_eq!(
        got,
        PeerCred {
            pid,
            uid: me,
            gid: grp
        }
    );
    conn.write_all(b"ping").unwrap();
    let mut buf = [0u8; 4];
    acc.read_exact(&mut buf).unwrap();
    assert_eq!(&buf, b"ping");

    let (mut verified, got2) =
        connect_verified(&sock_path, (me, grp), (me, grp), UnixPeer::uid_gid(me, grp)).unwrap();
    let (mut acc2, _) = listener.accept().unwrap();
    assert_eq!(got2, got);
    verified.write_all(b"ok!!").unwrap();
    acc2.read_exact(&mut buf).unwrap();
    assert_eq!(&buf, b"ok!!");

    let (verified3, got3) = UnixPeer::uid(me).connect(&sock_path).unwrap();
    let _ = listener.accept().unwrap();
    assert_eq!(got3, got);
    drop(verified3);

    // Refused peer closes the stream and returns an error.
    assert!(matches!(
        connect_verified(
            &sock_path,
            (me, grp),
            (me, grp),
            UnixPeer::uid(other_uid),
        ),
        Err(Error::WrongUid { uid, expected }) if uid == me && expected == other_uid
    ));
    assert!(matches!(
        UnixPeer::uid_gid(me, other_gid).connect_verified(&sock_path, (me, grp), (me, grp)),
        Err(Error::WrongGid { gid, expected }) if gid == grp && expected == other_gid
    ));

    // connect_verified refuses bad socket mode without returning a stream.
    fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o666)).unwrap();
    assert!(matches!(
        connect_verified(&sock_path, (me, grp), (me, grp), UnixPeer::uid_gid(me, grp)),
        Err(Error::SocketMode { mode: 0o666 })
    ));
    fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o660)).unwrap();

    // connect_verified refuses bad dir mode without returning a stream.
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o755)).unwrap();
    assert!(matches!(
        connect_verified(&sock_path, (me, grp), (me, grp), UnixPeer::uid_gid(me, grp)),
        Err(Error::DirMode { mode: 0o755 })
    ));
}

#[test]
fn peer_cred_refuses_tcp_datagram_and_regular_file() {
    let tcp_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = tcp_listener.local_addr().unwrap();
    let tcp_stream = TcpStream::connect(addr).unwrap();
    assert!(matches!(peer_cred(&tcp_stream), Err(Error::NotUnixSocket)));
    assert!(matches!(
        peer_cred(&tcp_listener),
        Err(Error::NotUnixSocket)
    ));

    // Connected AF_UNIX SOCK_DGRAM (where kernel SO_PEERCRED returns pid=0, uid/gid=-1)
    // is cleanly refused without triggering UB.
    let dir = TempDir::new(0o700);
    let dgram_path = dir.path().join("dgram.sock");
    let dgram_srv = UnixDatagram::bind(&dgram_path).unwrap();
    let dgram_cli = UnixDatagram::unbound().unwrap();
    dgram_cli.connect(&dgram_path).unwrap();
    assert!(matches!(peer_cred(&dgram_cli), Err(Error::NotUnixSocket)));
    assert!(matches!(peer_cred(&dgram_srv), Err(Error::NotUnixSocket)));

    let file_path = dir.path().join("plain");
    fs::write(&file_path, b"x").unwrap();
    let file = fs::File::open(&file_path).unwrap();
    assert!(matches!(peer_cred(&file), Err(Error::NotUnixSocket)));
}

#[test]
fn socket_dir_0750_and_socket_file_0660_checks() {
    for ok in [0o750, 0o700, 0o550, 0o710] {
        assert!(dir_mode_allowed(ok), "dir {ok:04o}");
    }
    for bad in [
        0o755, 0o770, 0o751, 0o752, 0o754, 0o777, 0o1750, 0o2750, 0o4750,
    ] {
        assert!(!dir_mode_allowed(bad), "dir {bad:04o}");
    }
    for ok in [0o660, 0o600, 0o400, 0o640] {
        assert!(socket_mode_allowed(ok), "sock {ok:04o}");
    }
    for bad in [
        0o666, 0o664, 0o662, 0o661, 0o760, 0o670, 0o770, 0o1660, 0o2660, 0o4660,
    ] {
        assert!(!socket_mode_allowed(bad), "sock {bad:04o}");
    }

    let me = own_uid();
    let grp = own_gid();
    let other_uid = me.wrapping_add(1);
    let other_gid = grp.wrapping_add(1);

    let dir = TempDir::new(0o750);
    let sock_path = dir.path().join("svc.sock");
    let _listener = UnixListener::bind(&sock_path).unwrap();
    fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o660)).unwrap();

    // Valid 0750 dir + 0660 socket.
    assert!(check_socket_dir(dir.path(), me, grp).is_ok());
    assert!(check_socket_file(&sock_path, me, grp).is_ok());
    assert!(check_socket_path(&sock_path, me, grp).is_ok());
    assert!(check_socket_path_owners(&sock_path, (me, grp), (me, grp)).is_ok());

    // Stricter modes (0700 dir, 0600 socket) are also accepted.
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(check_socket_path(&sock_path, me, grp).is_ok());

    // Wrong owner / wrong group refused on dir and socket.
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o750)).unwrap();
    fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o660)).unwrap();
    assert!(matches!(
        check_socket_dir(dir.path(), other_uid, grp),
        Err(Error::WrongOwner { uid, expected }) if uid == me && expected == other_uid
    ));
    assert!(matches!(
        check_socket_dir(dir.path(), me, other_gid),
        Err(Error::WrongGroup { gid, expected }) if gid == grp && expected == other_gid
    ));
    assert!(matches!(
        check_socket_file(&sock_path, other_uid, grp),
        Err(Error::WrongOwner { uid, expected }) if uid == me && expected == other_uid
    ));
    assert!(matches!(
        check_socket_file(&sock_path, me, other_gid),
        Err(Error::WrongGroup { gid, expected }) if gid == grp && expected == other_gid
    ));

    // Wider directory modes (world, group-write, special bits) refused live.
    for bad_dir_mode in [0o755, 0o770, 0o2750] {
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(bad_dir_mode)).unwrap();
        assert!(
            matches!(
                check_socket_dir(dir.path(), me, grp),
                Err(Error::DirMode { mode }) if mode == bad_dir_mode
            ),
            "dir mode {bad_dir_mode:04o}"
        );
        assert!(
            matches!(
                check_socket_path(&sock_path, me, grp),
                Err(Error::DirMode { mode }) if mode == bad_dir_mode
            ),
            "path dir mode {bad_dir_mode:04o}"
        );
    }
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o750)).unwrap();

    // Wider socket modes (world, exec, special bits) refused live.
    for bad_sock_mode in [0o666, 0o760, 0o1660] {
        fs::set_permissions(&sock_path, fs::Permissions::from_mode(bad_sock_mode)).unwrap();
        assert!(
            matches!(
                check_socket_file(&sock_path, me, grp),
                Err(Error::SocketMode { mode }) if mode == bad_sock_mode
            ),
            "sock mode {bad_sock_mode:04o}"
        );
        assert!(
            matches!(
                check_socket_path(&sock_path, me, grp),
                Err(Error::SocketMode { mode }) if mode == bad_sock_mode
            ),
            "path sock mode {bad_sock_mode:04o}"
        );
    }
    fs::set_permissions(&sock_path, fs::Permissions::from_mode(0o660)).unwrap();

    // Symlinks and wrong file types refused.
    let outer = TempDir::new(0o750);
    let dir_link = outer.path().join("dir-link");
    symlink(dir.path(), &dir_link).unwrap();
    assert!(matches!(
        check_socket_dir(&dir_link, me, grp),
        Err(Error::Symlink)
    ));
    assert!(matches!(
        check_socket_path(&dir_link.join("svc.sock"), me, grp),
        Err(Error::Symlink)
    ));
    assert!(matches!(
        connect_verified(
            &dir_link.join("svc.sock"),
            (me, grp),
            (me, grp),
            UnixPeer::uid_gid(me, grp)
        ),
        Err(Error::Symlink)
    ));

    let sock_link = dir.path().join("sock-link");
    symlink(&sock_path, &sock_link).unwrap();
    assert!(matches!(
        check_socket_file(&sock_link, me, grp),
        Err(Error::Symlink)
    ));
    assert!(matches!(
        check_socket_path(&sock_link, me, grp),
        Err(Error::Symlink)
    ));
    assert!(matches!(
        connect_verified(&sock_link, (me, grp), (me, grp), UnixPeer::uid_gid(me, grp)),
        Err(Error::Symlink)
    ));

    let regular = dir.path().join("not-a-sock");
    fs::write(&regular, b"x").unwrap();
    fs::set_permissions(&regular, fs::Permissions::from_mode(0o660)).unwrap();
    assert!(matches!(
        check_socket_file(&regular, me, grp),
        Err(Error::NotSocket)
    ));
    assert!(matches!(
        check_socket_path(&regular, me, grp),
        Err(Error::NotSocket)
    ));
    assert!(matches!(
        check_socket_dir(&regular, me, grp),
        Err(Error::NotDirectory)
    ));

    let file_link = dir.path().join("file-link");
    symlink(&regular, &file_link).unwrap();
    assert!(matches!(
        check_socket_dir(&file_link, me, grp),
        Err(Error::Symlink)
    ));

    // Error Display messages never leak file paths.
    let err = check_socket_path(&regular, me, grp)
        .unwrap_err()
        .to_string();
    assert!(!err.contains("not-a-sock"), "leaked path: {err}");
    assert!(!err.contains("shc-up-"), "leaked temp dir: {err}");

    // Ancestor symlink above the immediate parent directory is refused everywhere.
    let nested_root = TempDir::new(0o750);
    let real_parent = nested_root.path().join("real");
    let sock_dir = real_parent.join("sockdir");
    fs::create_dir_all(&sock_dir).unwrap();
    fs::set_permissions(&sock_dir, fs::Permissions::from_mode(0o750)).unwrap();
    let nested_sock = sock_dir.join("svc.sock");
    let _nested_listener = UnixListener::bind(&nested_sock).unwrap();
    fs::set_permissions(&nested_sock, fs::Permissions::from_mode(0o660)).unwrap();
    let anc_link = nested_root.path().join("anc");
    symlink(&real_parent, &anc_link).unwrap();

    let via_anc_dir = anc_link.join("sockdir");
    let via_anc_sock = via_anc_dir.join("svc.sock");
    assert!(matches!(
        check_socket_dir(&via_anc_dir, me, grp),
        Err(Error::Symlink)
    ));
    assert!(matches!(
        check_socket_file(&via_anc_sock, me, grp),
        Err(Error::Symlink)
    ));
    assert!(matches!(
        check_socket_path(&via_anc_sock, me, grp),
        Err(Error::Symlink)
    ));
    assert!(matches!(
        connect_verified(
            &via_anc_sock,
            (me, grp),
            (me, grp),
            UnixPeer::uid_gid(me, grp)
        ),
        Err(Error::Symlink)
    ));

    // Trailing slash, dot, parent traversal, double slash, and relative paths refused.
    for bad in [
        format!("{}/", dir.path().display()),
        format!("{}/.", dir.path().display()),
        format!("{}/..", dir.path().display()),
        format!(
            "//{}",
            dir.path().display().to_string().trim_start_matches('/')
        ),
        "relative/dir".to_string(),
    ] {
        assert!(
            matches!(
                check_socket_dir(Path::new(&bad), me, grp),
                Err(Error::InvalidPath)
            ),
            "check_socket_dir accepted {bad:?}"
        );
        assert!(
            matches!(
                check_socket_file(Path::new(&bad), me, grp),
                Err(Error::InvalidPath)
            ),
            "check_socket_file accepted {bad:?}"
        );
    }
    assert!(matches!(
        check_socket_file(Path::new("/"), me, grp),
        Err(Error::InvalidPath)
    ));
}
