//! Tests for loopback peer and listener UID verification (`peer_uid`).

use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, TcpStream};

use safehouse_core::peer_uid::{
    ESTABLISHED, ForeignPeer, LISTEN, check_peer, far_uid_in, listener_uids_in, listens_on,
    own_uid, parse_row, verify_listener, verify_listener_in,
};

fn hex6(ip: &Ipv6Addr) -> String {
    ip.octets()
        .chunks(4)
        .map(|w| format!("{:08X}", u32::from_ne_bytes(w.try_into().unwrap())))
        .collect()
}

#[test]
fn parses_kernel_tcp_and_tcp6_rows() {
    let v4 = "   0: 0100007F:1F40 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 98765 1";
    let row = parse_row(v4).unwrap();
    assert_eq!(row.local, "127.0.0.1:8000".parse().unwrap());
    assert_eq!(row.remote, "0.0.0.0:0".parse().unwrap());
    assert_eq!((row.state, row.uid), (LISTEN, 1000));

    let loop6 = format!("{}:1E7D", hex6(&Ipv6Addr::LOCALHOST));
    let mapped = format!("{}:D431", hex6(&Ipv4Addr::LOCALHOST.to_ipv6_mapped()));
    let v6 = format!(
        "   3: {loop6} {mapped} 01 00000000:00000000 00:00000000 00000000   999        0 4242 1"
    );
    let row = parse_row(&v6).unwrap();
    assert_eq!(row.local, "[::1]:7805".parse().unwrap());
    assert_eq!(row.remote, "127.0.0.1:54321".parse().unwrap());
    assert_eq!((row.state, row.uid), (ESTABLISHED, 999));

    for bad in [
        "  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid",
        "",
        "   0: 0100007F 00000000:0000 0A 0:0 0:0 0 1000",
        "   0: 0100007:1F40 00000000:0000 0A 0:0 0:0 0 1000",
        "   0: 0100007F:1F40 00000000:0000 0A 0:0 0:0 0 me",
    ] {
        assert_eq!(parse_row(bad), None, "{bad}");
    }
}

#[test]
fn far_uid_and_exact_listener_matching_in_tables() {
    let v4 = [
        "  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode",
        "   0: 0100007F:1E78 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 1",
        "   1: 0100007F:1E78 0100007F:A000 01 00000000:00000000 00:00000000 00000000  1000        0 2",
        "   2: 0200007F:1E7A 00000000:0000 0A 00000000:00000000 00:00000000 00000000  2000        0 3",
        "   3: 00000000:1E7D 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 4",
        "   4: 0100007F:A002 0100007F:1E78 01 00000000:00000000 00:00000000 00000000  1000        0 5",
    ]
    .join("\n");
    let v6 = [
        "  sl  local_address                         remote_address                        st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode".to_owned(),
        format!(
            "   0: {}:1E78 {}:A003 03 00000000:00000000 00:00000000 00000000   995        0 6",
            hex6(&Ipv6Addr::LOCALHOST),
            hex6(&Ipv6Addr::LOCALHOST)
        ),
        format!(
            "   1: {}:1F40 {}:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 7",
            hex6(&Ipv6Addr::UNSPECIFIED),
            hex6(&Ipv6Addr::UNSPECIFIED)
        ),
    ]
    .join("\n");
    let tables = [v4.as_str(), v6.as_str()];

    assert_eq!(
        far_uid_in(
            &tables,
            "127.0.0.1:40960".parse().unwrap(),
            "127.0.0.1:7800".parse().unwrap()
        ),
        Some(1000)
    );
    // Own half is not the far end.
    assert_eq!(
        far_uid_in(
            &tables,
            "127.0.0.1:40962".parse().unwrap(),
            "127.0.0.1:7800".parse().unwrap()
        ),
        None
    );
    // IPv6 SYN_RECV carries listener UID.
    assert_eq!(
        far_uid_in(
            &tables,
            "[::1]:40963".parse().unwrap(),
            "[::1]:7800".parse().unwrap()
        ),
        Some(995)
    );
    // Exact loopback IP: 127.0.0.2:7802 does not match 127.0.0.1:7802.
    assert!(listener_uids_in(&tables, "127.0.0.1:7802".parse().unwrap()).is_empty());
    assert_eq!(
        verify_listener_in(&tables, "127.0.0.2:7802".parse().unwrap(), 2000),
        Ok(())
    );
    // Wildcard 0.0.0.0 matches IPv4, not IPv6.
    assert_eq!(
        verify_listener_in(&tables, "127.0.0.1:7805".parse().unwrap(), 1000),
        Ok(())
    );
    assert!(verify_listener_in(&tables, "[::1]:7805".parse().unwrap(), 1000).is_err());
    // Wildcard [::] matches both IPv6 and dual-stack IPv4.
    assert_eq!(
        verify_listener_in(&tables, "[::1]:8000".parse().unwrap(), 1000),
        Ok(())
    );
    assert_eq!(
        verify_listener_in(&tables, "127.0.0.1:8000".parse().unwrap(), 1000),
        Ok(())
    );
    // Foreign UID refused.
    assert_eq!(
        verify_listener_in(&tables, "127.0.0.1:7800".parse().unwrap(), 2000),
        Err(ForeignPeer {
            port: 7800,
            uid: Some(1000),
            expected: 2000,
        })
    );
}

#[test]
fn live_loopback_peer_and_listener_verification() {
    let me = own_uid();
    for bind in ["127.0.0.1:0", "[::1]:0"] {
        let Ok(listener) = TcpListener::bind(bind) else {
            continue; // IPv6 may be unavailable
        };
        let addr: SocketAddr = listener.local_addr().unwrap();
        assert!(listens_on(addr, me), "{bind}");
        assert!(!listens_on(addr, me.wrapping_add(1)), "{bind}");
        assert_eq!(verify_listener(addr, me), Ok(()), "{bind}");
        assert_eq!(
            verify_listener(addr, me.wrapping_add(1)),
            Err(ForeignPeer {
                port: addr.port(),
                uid: Some(me),
                expected: me.wrapping_add(1),
            }),
            "{bind}"
        );

        let stream = TcpStream::connect(addr).unwrap();
        let (local, remote) = (stream.local_addr().unwrap(), stream.peer_addr().unwrap());
        assert_eq!(check_peer(local, remote, me), Ok(()), "{bind}");
        assert_eq!(
            check_peer(local, remote, me.wrapping_add(1)),
            Err(ForeignPeer {
                port: remote.port(),
                uid: Some(me),
                expected: me.wrapping_add(1),
            }),
            "{bind}"
        );
    }
}
