// Package peeruid verifies the UID of a loopback peer or listening socket via
// /proc/net/tcp and /proc/net/tcp6.
//
// A loopback port is not an identity: another local user can bind a stopped service's
// port and wait for credentials or spoof a health check. Before sending a credential or
// trusting a local port, callers verify the far end of the connection or the listener
// bound to the target address.
package peeruid

import (
	"encoding/binary"
	"fmt"
	"net/netip"
	"os"
	"slices"
	"strconv"
	"strings"
	"time"
)

// TCP socket states printed in hex by /proc/net/tcp and /proc/net/tcp6.
const (
	Established uint8 = 0x01
	SynRecv     uint8 = 0x03
	Listen      uint8 = 0x0A
)

var tables = []string{"/proc/net/tcp", "/proc/net/tcp6"}

const (
	looks        = 5
	betweenLooks = 2 * time.Millisecond
)

// Row is one parsed socket entry from /proc/net/tcp or /proc/net/tcp6, with addresses
// canonicalized so IPv4-mapped IPv6 addresses match their IPv4 form.
type Row struct {
	Local  netip.AddrPort
	Remote netip.AddrPort
	State  uint8
	UID    uint32
}

// ForeignError is returned when a loopback peer or listener does not belong to the
// expected UID or no matching local socket exists.
type ForeignError struct {
	Port     uint16
	UID      *uint32
	Expected uint32
}

func (e *ForeignError) Error() string {
	if e.UID != nil {
		return fmt.Sprintf("port %d is held by uid %d, expected uid %d: nothing was sent", e.Port, *e.UID, e.Expected)
	}
	return fmt.Sprintf("port %d: no matching socket of this host at the far end: nothing was sent", e.Port)
}

// OwnUID returns the effective UID of the calling process.
func OwnUID() uint32 {
	return uint32(os.Geteuid())
}

// ParseAddr parses a /proc/net/tcp or /proc/net/tcp6 address field (32-bit words in host
// byte order and port in hex) and canonicalizes IPv4-mapped IPv6 addresses.
func ParseAddr(field string) (netip.AddrPort, bool) {
	ipHex, portHex, ok := strings.Cut(field, ":")
	if !ok {
		return netip.AddrPort{}, false
	}
	portVal, err := strconv.ParseUint(portHex, 16, 16)
	if err != nil {
		return netip.AddrPort{}, false
	}
	port := uint16(portVal)
	switch len(ipHex) {
	case 8:
		w, err := strconv.ParseUint(ipHex, 16, 32)
		if err != nil {
			return netip.AddrPort{}, false
		}
		var b [4]byte
		binary.NativeEndian.PutUint32(b[:], uint32(w))
		return netip.AddrPortFrom(netip.AddrFrom4(b), port), true
	case 32:
		var b [16]byte
		for i := range 4 {
			w, err := strconv.ParseUint(ipHex[i*8:(i+1)*8], 16, 32)
			if err != nil {
				return netip.AddrPort{}, false
			}
			binary.NativeEndian.PutUint32(b[i*4:(i+1)*4], uint32(w))
		}
		return netip.AddrPortFrom(netip.AddrFrom16(b).Unmap(), port), true
	default:
		return netip.AddrPort{}, false
	}
}

// ParseRow parses one non-header line of /proc/net/tcp or /proc/net/tcp6.
func ParseRow(line string) (Row, bool) {
	fields := strings.Fields(line)
	if len(fields) < 8 {
		return Row{}, false
	}
	local, ok := ParseAddr(fields[1])
	if !ok {
		return Row{}, false
	}
	remote, ok := ParseAddr(fields[2])
	if !ok {
		return Row{}, false
	}
	st, err := strconv.ParseUint(fields[3], 16, 8)
	if err != nil {
		return Row{}, false
	}
	uid, err := strconv.ParseUint(fields[7], 10, 32)
	if err != nil {
		return Row{}, false
	}
	return Row{Local: local, Remote: remote, State: uint8(st), UID: uint32(uid)}, true
}

func canonical(ap netip.AddrPort) netip.AddrPort {
	return netip.AddrPortFrom(ap.Addr().Unmap(), ap.Port())
}

func parseTables(texts []string) []Row {
	var rows []Row
	for _, text := range texts {
		_, rest, ok := strings.Cut(text, "\n")
		if !ok {
			continue
		}
		for line := range strings.SplitSeq(rest, "\n") {
			if row, ok := ParseRow(line); ok {
				rows = append(rows, row)
			}
		}
	}
	return rows
}

// readTablesFrom reads every listed /proc/net/tcp* table, failing closed (nil) whenever
// any table cannot be read so an unreadable IPv4 or IPv6 table never hides a foreign listener.
func readTablesFrom(paths []string) []string {
	out := make([]string, 0, len(paths))
	for _, path := range paths {
		data, err := os.ReadFile(path)
		if err != nil {
			return nil
		}
		out = append(out, string(data))
	}
	return out
}

func readTables() []string {
	return readTablesFrom(tables)
}

// listenerMatches reports whether a listener bound to listener accepts connections to
// target: exact IP match, or a matching wildcard (0.0.0.0 for IPv4; :: for IPv6 and
// dual-stack IPv4). Another specific loopback IP such as 127.0.0.2 never matches 127.0.0.1.
func listenerMatches(listener, target netip.AddrPort) bool {
	listener, target = canonical(listener), canonical(target)
	if listener.Port() != target.Port() {
		return false
	}
	if listener.Addr() == target.Addr() {
		return true
	}
	if listener.Addr().Is4() && target.Addr().Is4() {
		return listener.Addr().IsUnspecified()
	}
	if listener.Addr().Is6() {
		return listener.Addr().IsUnspecified()
	}
	return false
}

// FarUIDIn returns the UID of the far-end socket for the connection from local to remote
// in the given /proc/net/tcp{,6} table texts.
func FarUIDIn(texts []string, local, remote netip.AddrPort) (uint32, bool) {
	local, remote = canonical(local), canonical(remote)
	for _, row := range parseTables(texts) {
		if row.Local == remote && row.Remote == local && (row.State == Established || row.State == SynRecv) {
			return row.UID, true
		}
	}
	return 0, false
}

// FarUID returns the UID of the far-end socket for the connection from local to remote by
// reading /proc/net/tcp and /proc/net/tcp6 once.
func FarUID(local, remote netip.AddrPort) (uint32, bool) {
	return FarUIDIn(readTables(), local, remote)
}

// CheckPeer verifies that the far end of the connection (local, remote) belongs to
// expectedUID, retrying briefly for the server socket to appear on loopback.
func CheckPeer(local, remote netip.AddrPort, expectedUID uint32) error {
	var last *uint32
	for attempt := range looks {
		uid, ok := FarUID(local, remote)
		if ok && uid == expectedUID {
			return nil
		}
		if ok {
			u := uid
			last = &u
			break
		}
		if attempt+1 < looks {
			time.Sleep(betweenLooks)
		}
	}
	return &ForeignError{Port: remote.Port(), UID: last, Expected: expectedUID}
}

// ListenerUIDsIn returns deduplicated UIDs of listening sockets matching target in texts.
func ListenerUIDsIn(texts []string, target netip.AddrPort) []uint32 {
	var uids []uint32
	for _, row := range parseTables(texts) {
		if row.State == Listen && listenerMatches(row.Local, target) && !slices.Contains(uids, row.UID) {
			uids = append(uids, row.UID)
		}
	}
	return uids
}

// ListenerUIDs returns deduplicated UIDs of listening sockets matching target in
// /proc/net/tcp and /proc/net/tcp6.
func ListenerUIDs(target netip.AddrPort) []uint32 {
	return ListenerUIDsIn(readTables(), target)
}

// ListensOn reports whether a socket owned by uid is listening on target.
func ListensOn(target netip.AddrPort, uid uint32) bool {
	return slices.Contains(ListenerUIDs(target), uid)
}

// VerifyListenerIn checks in texts that expectedUID is listening on target and no foreign
// UID is also bound to target.
func VerifyListenerIn(texts []string, target netip.AddrPort, expectedUID uint32) error {
	uids := ListenerUIDsIn(texts, target)
	for _, u := range uids {
		if u != expectedUID {
			foreign := u
			return &ForeignError{Port: target.Port(), UID: &foreign, Expected: expectedUID}
		}
	}
	if slices.Contains(uids, expectedUID) {
		return nil
	}
	return &ForeignError{Port: target.Port(), Expected: expectedUID}
}

// VerifyListener checks against /proc/net/tcp{,6} that expectedUID is listening on target
// and no foreign UID is also bound to target.
func VerifyListener(target netip.AddrPort, expectedUID uint32) error {
	return VerifyListenerIn(readTables(), target, expectedUID)
}
