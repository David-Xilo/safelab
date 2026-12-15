//! Loopback peer and listener UID verification via `/proc/net/tcp` and `/proc/net/tcp6`.
//!
//! A loopback port is not an identity: another local user can bind a stopped service's
//! port and wait for credentials or spoof a health check. Before sending a credential or
//! trusting a local port, look up the socket at the far end of the connection (or the
//! listener bound to the target address) in `/proc/net/tcp{,6}` and verify its UID.

use std::fmt;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::time::Duration;

const TABLES: [&str; 2] = ["/proc/net/tcp", "/proc/net/tcp6"];

/// TCP socket states printed in hex by `/proc/net/tcp{,6}`.
pub const ESTABLISHED: u8 = 0x01;
pub const SYN_RECV: u8 = 0x03;
pub const LISTEN: u8 = 0x0A;

/// Retry count and delay for [`check_peer`]: on loopback the server half of a freshly
/// connected socket may appear a moment after `connect` returns.
const LOOKS: u32 = 5;
const BETWEEN_LOOKS: Duration = Duration::from_millis(2);

/// Effective UID of the calling process.
pub fn own_uid() -> u32 {
    rustix::process::geteuid().as_raw()
}

/// One parsed row of `/proc/net/tcp` or `/proc/net/tcp6`, with addresses canonicalized so
/// an IPv4 peer of a dual-stack listener matches its IPv4 address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Row {
    pub local: SocketAddr,
    pub remote: SocketAddr,
    pub state: u8,
    pub uid: u32,
}

/// Refusal when a loopback peer or listener does not belong to the expected UID.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForeignPeer {
    pub port: u16,
    pub uid: Option<u32>,
    pub expected: u32,
}

impl fmt::Display for ForeignPeer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.uid {
            Some(uid) => write!(
                f,
                "port {} is held by uid {uid}, expected uid {}: nothing was sent",
                self.port, self.expected
            ),
            None => write!(
                f,
                "port {}: no matching socket of this host at the far end: nothing was sent",
                self.port
            ),
        }
    }
}

impl std::error::Error for ForeignPeer {}

/// Parses `0100007F:1E78` or an IPv6 32-hex-digit address from `/proc/net/tcp{,6}`: 32-bit
/// words in native byte order and port in hex, canonicalized via `IpAddr::to_canonical`.
pub fn parse_addr(field: &str) -> Option<SocketAddr> {
    let (ip, port) = field.split_once(':')?;
    let port = u16::from_str_radix(port, 16).ok()?;
    let word = |i: usize| -> Option<[u8; 4]> {
        let hex = ip.get(i * 8..i * 8 + 8)?;
        Some(u32::from_str_radix(hex, 16).ok()?.to_ne_bytes())
    };
    let ip = match ip.len() {
        8 => IpAddr::V4(Ipv4Addr::from(word(0)?)),
        32 => {
            let mut bytes = [0u8; 16];
            for i in 0..4 {
                bytes[i * 4..i * 4 + 4].copy_from_slice(&word(i)?);
            }
            IpAddr::V6(Ipv6Addr::from(bytes))
        }
        _ => return None,
    };
    Some(SocketAddr::new(ip.to_canonical(), port))
}

/// Parses one non-header line of `/proc/net/tcp` or `/proc/net/tcp6`.
pub fn parse_row(line: &str) -> Option<Row> {
    let mut fields = line.split_whitespace();
    let _sl = fields.next()?;
    let local = parse_addr(fields.next()?)?;
    let remote = parse_addr(fields.next()?)?;
    let state = u8::from_str_radix(fields.next()?, 16).ok()?;
    let _queues = fields.next()?;
    let _timers = fields.next()?;
    let _retrans = fields.next()?;
    let uid = fields.next()?.parse().ok()?;
    Some(Row {
        local,
        remote,
        state,
        uid,
    })
}

fn canonical(addr: SocketAddr) -> SocketAddr {
    SocketAddr::new(addr.ip().to_canonical(), addr.port())
}

fn parse_tables(tables: &[&str]) -> Vec<Row> {
    tables
        .iter()
        .flat_map(|text| text.lines().skip(1).filter_map(parse_row))
        .collect()
}

/// Reads every listed `/proc/net/tcp*` table; fails closed (empty) whenever any table
/// cannot be read so an unreadable IPv4 or IPv6 table never hides a foreign listener.
fn read_rows_from(paths: &[&std::path::Path]) -> Vec<Row> {
    let mut texts = Vec::with_capacity(paths.len());
    for path in paths {
        match std::fs::read_to_string(path) {
            Ok(text) => texts.push(text),
            Err(_) => return Vec::new(),
        }
    }
    let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
    parse_tables(&refs)
}

/// Reads `/proc/net/tcp` and `/proc/net/tcp6`, failing closed if either fails to read.
fn read_rows() -> Vec<Row> {
    let paths: Vec<&std::path::Path> = TABLES.iter().map(std::path::Path::new).collect();
    read_rows_from(&paths)
}

/// Whether a listening socket bound to `listener` accepts connections to `target`.
/// Exact IP matches, or a wildcard (`0.0.0.0` for IPv4, `[::]` for IPv6 and dual-stack
/// IPv4); another specific loopback address such as `127.0.0.2` never matches `127.0.0.1`.
fn listener_matches(listener: SocketAddr, target: SocketAddr) -> bool {
    let (listener, target) = (canonical(listener), canonical(target));
    if listener.port() != target.port() {
        return false;
    }
    if listener.ip() == target.ip() {
        return true;
    }
    match (listener.ip(), target.ip()) {
        (IpAddr::V4(ip), IpAddr::V4(_)) => ip.is_unspecified(),
        (IpAddr::V6(ip), IpAddr::V6(_)) | (IpAddr::V6(ip), IpAddr::V4(_)) => ip.is_unspecified(),
        _ => false,
    }
}

fn far_uid_in_rows(rows: Vec<Row>, local: SocketAddr, remote: SocketAddr) -> Option<u32> {
    let (local, remote) = (canonical(local), canonical(remote));
    rows.into_iter()
        .find(|row| {
            row.local == remote
                && row.remote == local
                && matches!(row.state, ESTABLISHED | SYN_RECV)
        })
        .map(|row| row.uid)
}

/// UID of the far-end socket of the host's connection from `local` to `remote` in the
/// provided `/proc/net/tcp{,6}` table text.
pub fn far_uid_in(tables: &[&str], local: SocketAddr, remote: SocketAddr) -> Option<u32> {
    far_uid_in_rows(parse_tables(tables), local, remote)
}

/// UID of the far-end socket of the host's connection from `local` to `remote`, reading
/// `/proc/net/tcp` and `/proc/net/tcp6` once.
pub fn far_uid(local: SocketAddr, remote: SocketAddr) -> Option<u32> {
    far_uid_in_rows(read_rows(), local, remote)
}

/// Verifies that the far end of the connection `(local, remote)` belongs to `expected_uid`,
/// retrying briefly for the server socket to appear on loopback.
pub fn check_peer(
    local: SocketAddr,
    remote: SocketAddr,
    expected_uid: u32,
) -> Result<(), ForeignPeer> {
    let mut last = None;
    for attempt in 0..LOOKS {
        match far_uid(local, remote) {
            Some(uid) if uid == expected_uid => return Ok(()),
            found => {
                last = found;
                if found.is_some() {
                    break;
                }
                if attempt + 1 < LOOKS {
                    std::thread::sleep(BETWEEN_LOOKS);
                }
            }
        }
    }
    Err(ForeignPeer {
        port: remote.port(),
        uid: last,
        expected: expected_uid,
    })
}

fn listener_uids_in_rows(rows: Vec<Row>, target: SocketAddr) -> Vec<u32> {
    let mut uids = Vec::new();
    for row in rows {
        if row.state == LISTEN && listener_matches(row.local, target) && !uids.contains(&row.uid) {
            uids.push(row.uid);
        }
    }
    uids
}

/// Deduplicated UIDs of listening sockets matching `target` in the provided table text.
pub fn listener_uids_in(tables: &[&str], target: SocketAddr) -> Vec<u32> {
    listener_uids_in_rows(parse_tables(tables), target)
}

/// Deduplicated UIDs of listening sockets matching `target` in `/proc/net/tcp{,6}`.
pub fn listener_uids(target: SocketAddr) -> Vec<u32> {
    listener_uids_in_rows(read_rows(), target)
}

/// Whether a socket owned by `uid` is listening on `target`.
pub fn listens_on(target: SocketAddr, uid: u32) -> bool {
    listener_uids(target).contains(&uid)
}

fn verify_uids(uids: &[u32], port: u16, expected_uid: u32) -> Result<(), ForeignPeer> {
    if let Some(&foreign) = uids.iter().find(|&&u| u != expected_uid) {
        return Err(ForeignPeer {
            port,
            uid: Some(foreign),
            expected: expected_uid,
        });
    }
    if uids.contains(&expected_uid) {
        Ok(())
    } else {
        Err(ForeignPeer {
            port,
            uid: None,
            expected: expected_uid,
        })
    }
}

/// Verifies in the provided table text that `expected_uid` is listening on `target` and
/// no foreign UID is also bound to `target`.
pub fn verify_listener_in(
    tables: &[&str],
    target: SocketAddr,
    expected_uid: u32,
) -> Result<(), ForeignPeer> {
    verify_uids(
        &listener_uids_in(tables, target),
        target.port(),
        expected_uid,
    )
}

/// Verifies against `/proc/net/tcp{,6}` that `expected_uid` is listening on `target` and
/// no foreign UID is also bound to `target`.
pub fn verify_listener(target: SocketAddr, expected_uid: u32) -> Result<(), ForeignPeer> {
    verify_uids(&listener_uids(target), target.port(), expected_uid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::sync::atomic::{AtomicU32, Ordering};

    #[test]
    fn read_rows_from_fails_closed_when_any_table_unreadable() {
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "shc-peeruid-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let row = "  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid\n   0: 0100007F:1E78 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 1\n";
        let t1 = dir.join("tcp");
        let t2 = dir.join("tcp6");
        let missing = dir.join("missing");
        fs::write(&t1, row).unwrap();
        fs::write(&t2, "  sl\n").unwrap();

        assert!(read_rows_from(&[&t1, &missing]).is_empty());
        assert!(read_rows_from(&[&missing, &t1]).is_empty());
        assert_eq!(read_rows_from(&[&t1, &t2]).len(), 1);

        let _ = fs::remove_dir_all(&dir);
    }
}
