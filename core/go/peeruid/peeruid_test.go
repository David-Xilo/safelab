package peeruid_test

import (
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"net/netip"
	"strings"
	"testing"

	"github.com/David-Xilo/safelab/core/go/peeruid"
)

func hex6(ip netip.Addr) string {
	b := ip.As16()
	var sb strings.Builder
	for i := range 4 {
		w := binary.NativeEndian.Uint32(b[i*4 : (i+1)*4])
		fmt.Fprintf(&sb, "%08X", w)
	}
	return sb.String()
}

func TestParseRowAndAddr(t *testing.T) {
	v4 := "   0: 0100007F:1F40 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 98765 1"
	row, ok := peeruid.ParseRow(v4)
	if !ok {
		t.Fatal("failed to parse IPv4 row")
	}
	if row.Local != netip.MustParseAddrPort("127.0.0.1:8000") ||
		row.Remote != netip.MustParseAddrPort("0.0.0.0:0") ||
		row.State != peeruid.Listen || row.UID != 1000 {
		t.Fatalf("unexpected row: %+v", row)
	}

	loop6 := hex6(netip.MustParseAddr("::1")) + ":1E7D"
	mapped := hex6(netip.MustParseAddr("::ffff:127.0.0.1")) + ":D431"
	v6 := fmt.Sprintf("   3: %s %s 01 00000000:00000000 00:00000000 00000000   999        0 4242 1", loop6, mapped)
	row, ok = peeruid.ParseRow(v6)
	if !ok {
		t.Fatal("failed to parse IPv6 row")
	}
	if row.Local != netip.MustParseAddrPort("[::1]:7805") ||
		row.Remote != netip.MustParseAddrPort("127.0.0.1:54321") ||
		row.State != peeruid.Established || row.UID != 999 {
		t.Fatalf("unexpected IPv6 row: %+v", row)
	}

	for _, bad := range []string{
		"  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid",
		"",
		"   0: 0100007F 00000000:0000 0A 0:0 0:0 0 1000",
		"   0: 0100007:1F40 00000000:0000 0A 0:0 0:0 0 1000",
		"   0: 0100007F:1F40 00000000:0000 0A 0:0 0:0 0 me",
	} {
		if _, ok := peeruid.ParseRow(bad); ok {
			t.Errorf("accepted malformed row %q", bad)
		}
	}
}

func TestFarUIDInAndListenerExactIP(t *testing.T) {
	// 0100007F = 127.0.0.1, 0200007F = 127.0.0.2, 00000000 = 0.0.0.0
	// 1E78 = 7800, 1E7A = 7802, 1E7D = 7805
	v4 := strings.Join([]string{
		"  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode",
		"   0: 0100007F:1E78 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 1",
		"   1: 0100007F:1E78 0100007F:A000 01 00000000:00000000 00:00000000 00000000  1000        0 2",
		"   2: 0200007F:1E7A 00000000:0000 0A 00000000:00000000 00:00000000 00000000  2000        0 3",
		"   3: 00000000:1E7D 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 4",
		"   4: 0100007F:A002 0100007F:1E78 01 00000000:00000000 00:00000000 00000000  1000        0 5",
	}, "\n")
	v6 := strings.Join([]string{
		"  sl  local_address                         remote_address                        st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode",
		fmt.Sprintf("   0: %s:1E78 %s:A003 03 00000000:00000000 00:00000000 00000000   995        0 6", hex6(netip.MustParseAddr("::1")), hex6(netip.MustParseAddr("::1"))),
		fmt.Sprintf("   1: %s:1F40 %s:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 7", hex6(netip.MustParseAddr("::")), hex6(netip.MustParseAddr("::"))),
	}, "\n")
	tables := []string{v4, v6}

	uid, ok := peeruid.FarUIDIn(tables, netip.MustParseAddrPort("127.0.0.1:40960"), netip.MustParseAddrPort("127.0.0.1:7800"))
	if !ok || uid != 1000 {
		t.Fatalf("expected uid 1000, got %d (%v)", uid, ok)
	}
	// Own half (reverse direction) is not the far end.
	if _, ok := peeruid.FarUIDIn(tables, netip.MustParseAddrPort("127.0.0.1:40962"), netip.MustParseAddrPort("127.0.0.1:7800")); ok {
		t.Fatal("matched own half instead of far end")
	}
	// Half-open IPv6 SYN_RECV carries listener UID.
	uid, ok = peeruid.FarUIDIn(tables, netip.MustParseAddrPort("[::1]:40963"), netip.MustParseAddrPort("[::1]:7800"))
	if !ok || uid != 995 {
		t.Fatalf("expected IPv6 SYN_RECV uid 995, got %d (%v)", uid, ok)
	}

	// Exact IP match: 127.0.0.2:7802 does NOT match 127.0.0.1:7802.
	if got := peeruid.ListenerUIDsIn(tables, netip.MustParseAddrPort("127.0.0.1:7802")); len(got) != 0 {
		t.Fatalf("127.0.0.2 listener leaked into 127.0.0.1: %v", got)
	}
	if err := peeruid.VerifyListenerIn(tables, netip.MustParseAddrPort("127.0.0.2:7802"), 2000); err != nil {
		t.Fatalf("127.0.0.2 exact match failed: %v", err)
	}
	// Wildcard 0.0.0.0:7805 matches 127.0.0.1:7805, not [::1]:7805.
	if err := peeruid.VerifyListenerIn(tables, netip.MustParseAddrPort("127.0.0.1:7805"), 1000); err != nil {
		t.Fatalf("0.0.0.0 wildcard failed for IPv4 target: %v", err)
	}
	if err := peeruid.VerifyListenerIn(tables, netip.MustParseAddrPort("[::1]:7805"), 1000); err == nil {
		t.Fatal("0.0.0.0 wildcard should not match IPv6 target")
	}
	// Dual-stack wildcard [::]:8000 matches both [::1]:8000 and 127.0.0.1:8000.
	if err := peeruid.VerifyListenerIn(tables, netip.MustParseAddrPort("[::1]:8000"), 1000); err != nil {
		t.Fatalf(":: wildcard failed for IPv6 target: %v", err)
	}
	if err := peeruid.VerifyListenerIn(tables, netip.MustParseAddrPort("127.0.0.1:8000"), 1000); err != nil {
		t.Fatalf(":: wildcard failed for IPv4 target: %v", err)
	}
	// Foreign UID refused.
	err := peeruid.VerifyListenerIn(tables, netip.MustParseAddrPort("127.0.0.1:7800"), 2000)
	var fe *peeruid.ForeignError
	if !errors.As(err, &fe) || fe.UID == nil || *fe.UID != 1000 {
		t.Fatalf("expected ForeignError(uid=1000), got %v", err)
	}
}

func TestLiveLoopbackVerification(t *testing.T) {
	me := peeruid.OwnUID()
	for _, network := range []struct {
		net, addr string
	}{
		{"tcp4", "127.0.0.1:0"},
		{"tcp6", "[::1]:0"},
	} {
		ln, err := net.Listen(network.net, network.addr)
		if err != nil {
			continue // IPv6 may be unavailable in container
		}
		defer ln.Close()
		target := ln.Addr().(*net.TCPAddr).AddrPort()
		if !peeruid.ListensOn(target, me) {
			t.Fatalf("%s: ListensOn(%v, %d) = false", network.net, target, me)
		}
		if peeruid.ListensOn(target, me+1) {
			t.Fatalf("%s: ListensOn(%v, %d) = true", network.net, target, me+1)
		}
		if err := peeruid.VerifyListener(target, me); err != nil {
			t.Fatalf("%s: VerifyListener failed: %v", network.net, err)
		}
		if err := peeruid.VerifyListener(target, me+1); err == nil {
			t.Fatalf("%s: VerifyListener accepted wrong uid", network.net)
		}

		conn, err := net.Dial(network.net, ln.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		defer conn.Close()
		local := conn.LocalAddr().(*net.TCPAddr).AddrPort()
		remote := conn.RemoteAddr().(*net.TCPAddr).AddrPort()
		if err := peeruid.CheckPeer(local, remote, me); err != nil {
			t.Fatalf("%s: CheckPeer failed: %v", network.net, err)
		}
		if err := peeruid.CheckPeer(local, remote, me+1); err == nil {
			t.Fatalf("%s: CheckPeer accepted wrong uid", network.net)
		}
	}
}
