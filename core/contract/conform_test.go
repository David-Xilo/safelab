package contract_test

// The conformance runner (conform.sh runs these tests): every document in a directory
// matches the schemas its name's prefix names in cases/schemas.json. It runs on fixtures/
// and, when SAFEHOUSE_CONFORM_DIR names a directory, on the read outputs a module printed
// there. The Rust suite runs the same checks with its own validator.

import (
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/BurntSushi/toml"
	"github.com/David-Xilo/safelab/core/contract"
	"github.com/santhosh-tekuri/jsonschema/v6"
)

// conform checks every file in fsys and returns how many it checked and one line per
// problem: the file, the path in it and the keyword that refused it. A line never holds a
// value from the document, so a report on a module's real output carries no captured data.
func conform(t *testing.T, fsys fs.FS) (int, []string) {
	t.Helper()
	cases := readCases(t)
	entries, err := fs.ReadDir(fsys, ".")
	if err != nil {
		t.Fatal(err)
	}
	checked := 0
	var problems []string
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || strings.HasSuffix(name, ".txt") {
			continue // invalid/ is named by the cases; Prometheus text has no JSON Schema
		}
		var schemas []string
		for _, p := range cases.Prefixes {
			if strings.HasPrefix(name, p.Prefix) {
				schemas = p.Schemas
				break
			}
		}
		if schemas == nil {
			problems = append(problems, name+": no schema for this file name")
			continue
		}
		data, err := fs.ReadFile(fsys, name)
		if err != nil {
			t.Fatal(err)
		}
		if strings.HasSuffix(name, ".toml") {
			var v map[string]any
			if _, err := toml.Decode(string(data), &v); err != nil {
				problems = append(problems, name+": not TOML")
				continue
			}
			if data, err = json.Marshal(v); err != nil {
				t.Fatal(err)
			}
		} else if !json.Valid(data) {
			problems = append(problems, name+": not JSON")
			continue
		}
		for _, schema := range schemas {
			err := schemaAt(t, schema).Validate(data)
			if err == nil {
				if err := coverageError(t, schema, data); err != nil {
					problems = append(problems, fmt.Sprintf("%s: coverage: %v", name, err))
				}
				continue
			}
			var v *jsonschema.ValidationError
			if !errors.As(err, &v) {
				problems = append(problems, fmt.Sprintf("%s against %s: unreadable", name, schema))
				continue
			}
			for _, leaf := range leaves(v) {
				problems = append(problems, fmt.Sprintf("%s against %s: %s", name, schema, leaf))
			}
		}
		checked++
	}
	return checked, problems
}

// leaves gives each innermost refusal as "at <path>: <keyword>", without the value.
func leaves(e *jsonschema.ValidationError) []string {
	if len(e.Causes) == 0 {
		return []string{fmt.Sprintf("at /%s: %s",
			strings.Join(e.InstanceLocation, "/"), strings.Join(e.ErrorKind.KeywordPath(), "/"))}
	}
	var out []string
	for _, c := range e.Causes {
		out = append(out, leaves(c)...)
	}
	return out
}

func TestEveryFixtureMatchesItsSchema(t *testing.T) {
	fixtures, err := fs.Sub(contract.Files, "fixtures")
	if err != nil {
		t.Fatal(err)
	}
	checked, problems := conform(t, fixtures)
	for _, p := range problems {
		t.Error(p)
	}
	if checked < 20 {
		t.Fatalf("checked %d fixtures, want at least 20", checked)
	}
}

// TestConformOutputs runs the checks on the read outputs in SAFEHOUSE_CONFORM_DIR, each
// named with its schema's prefix, such as status-<module>.json. Without it, it skips.
func TestConformOutputs(t *testing.T) {
	dir := os.Getenv("SAFEHOUSE_CONFORM_DIR")
	if dir == "" {
		t.Skip("SAFEHOUSE_CONFORM_DIR is not set")
	}
	checked, problems := conform(t, os.DirFS(dir))
	for _, p := range problems {
		t.Error(p)
	}
	if checked == 0 {
		t.Fatalf("%s: no output to check", dir)
	}
	t.Logf("checked %d outputs, %d problems", checked, len(problems))
}

// copyFixtures copies every fixture into a directory of its own, the tree's documents.
func copyFixtures(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	entries, err := fs.ReadDir(contract.Files, "fixtures")
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		data, err := contract.Files.ReadFile("fixtures/" + e.Name())
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, e.Name()), data, 0o600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// edit changes the JSON value at a pointer of one copied file: it sets value there, or
// deletes the key when value is nil.
func edit(t *testing.T, dir, file, pointer string, value any) {
	t.Helper()
	path := filepath.Join(dir, file)
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var doc any
	if err := json.Unmarshal(data, &doc); err != nil {
		t.Fatal(err)
	}
	keys := strings.Split(strings.TrimPrefix(pointer, "/"), "/")
	node := doc
	for i, key := range keys {
		last := i == len(keys)-1
		switch n := node.(type) {
		case map[string]any:
			if _, ok := n[key]; !ok {
				t.Fatalf("%s: no %s", file, pointer)
			}
			if last && value == nil {
				delete(n, key)
			} else if last {
				n[key] = value
			}
			node = n[key]
		case []any:
			var at int
			if _, err := fmt.Sscan(key, &at); err != nil || at >= len(n) {
				t.Fatalf("%s: no %s", file, pointer)
			}
			if last {
				n[at] = value
			}
			node = n[at]
		default:
			t.Fatalf("%s: no %s", file, pointer)
		}
	}
	if data, err = json.Marshal(doc); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, data, 0o600); err != nil {
		t.Fatal(err)
	}
}

// plantAndRestore checks the copied fixtures pass, plants one change, checks that the
// runner refuses only that file, with one problem holding want, then restores the file and
// checks they pass again.
func plantAndRestore(t *testing.T, dir, file, pointer string, value any, want string) {
	t.Helper()
	original, err := os.ReadFile(filepath.Join(dir, file))
	if err != nil {
		t.Fatal(err)
	}
	if _, problems := conform(t, os.DirFS(dir)); len(problems) != 0 {
		t.Fatalf("before the plant: %v", problems)
	}
	edit(t, dir, file, pointer, value)
	_, problems := conform(t, os.DirFS(dir))
	found := false
	for _, p := range problems {
		if !strings.HasPrefix(p, file+" ") {
			t.Errorf("%s %s: a problem in another file: %q", file, pointer, p)
		}
		found = found || strings.Contains(p, want)
	}
	if !found {
		t.Errorf("%s %s: got %q, want a refusal %q", file, pointer, problems, want)
	}
	if err := os.WriteFile(filepath.Join(dir, file), original, 0o600); err != nil {
		t.Fatal(err)
	}
	if _, problems := conform(t, os.DirFS(dir)); len(problems) != 0 {
		t.Fatalf("after the restore: %v", problems)
	}
}

// A time the pattern takes and the calendar does not: only `format` refuses it.
func TestConformFailsOnAPlantedBadTime(t *testing.T) {
	dir := copyFixtures(t)
	for _, p := range []struct{ file, pointer, value string }{
		{"attention-persist-watch.json", "/items/0/first_seen", "2099-02-30T09:00:00Z"},
		{"status-sniffer.json", "/since", "2099-13-01T00:00:00Z"},
		{"batch-status-pkg-guard.json", "/last_run/started", "2099-01-02T24:00:00Z"},
		{"runs-mop.json", "/runs/0/started", "2099-01-02T10:60:00Z"},
		{"process-sniffer.json", "/events/0/time_dt", "2099-02-30T10:00:00Z"},
	} {
		plantAndRestore(t, dir, p.file, p.pointer, p.value, "at "+p.pointer+": format")
	}
}

// The fields an incident reader walks to an anchor: without one, no launch matches.
func TestConformFailsOnAProcessWithoutItsAnchorFields(t *testing.T) {
	dir := copyFixtures(t)
	for _, p := range []struct {
		pointer string
		value   any
	}{
		{"/events/0/process/uid", nil},
		{"/events/0/process/pid", nil},
		{"/events/0/device/boot_uid", nil},
		{"/events/0/process", nil},
		{"/events/0/activity_id", float64(3)},
		{"/events/0/process/session/uid", "s-4100"},
		{"/events/0/process/parent_process/uid", float64(4200)},
	} {
		plantAndRestore(t, dir, "process-sniffer.json", p.pointer, p.value, "at /events")
	}
}
