package peeruid

import (
	"os"
	"path/filepath"
	"testing"
)

func TestReadTablesFromFailsClosedOnMissingTable(t *testing.T) {
	dir := t.TempDir()
	valid := filepath.Join(dir, "tcp")
	valid2 := filepath.Join(dir, "tcp6")
	missing := filepath.Join(dir, "missing")
	if err := os.WriteFile(valid, []byte("header\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(valid2, []byte("header6\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if got := readTablesFrom([]string{valid, missing}); got != nil {
		t.Fatalf("expected nil when second table is missing, got %v", got)
	}
	if got := readTablesFrom([]string{missing, valid}); got != nil {
		t.Fatalf("expected nil when first table is missing, got %v", got)
	}
	got := readTablesFrom([]string{valid, valid2})
	if len(got) != 2 || got[0] != "header\n" || got[1] != "header6\n" {
		t.Fatalf("unexpected tables when both readable: %v", got)
	}
}
