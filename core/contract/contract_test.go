package contract_test

import (
	"bytes"
	"encoding/json"
	"io/fs"
	"reflect"
	"regexp"
	"strings"
	"testing"

	"github.com/BurntSushi/toml"
	"github.com/David-Xilo/safelab/core/contract"
	"github.com/David-Xilo/safelab/core/go/batch"
	"github.com/David-Xilo/safelab/core/go/schematest"
)

// schemaCases is contract/cases/schemas.json, which the Rust suite reads too: what every
// fixture must match, and per schema the documents it must accept and refuse.
type schemaCases struct {
	Prefixes []struct {
		Prefix  string   `json:"prefix"`
		Schemas []string `json:"schemas"`
	} `json:"prefixes"`
	Schemas map[string]struct {
		Accept []schemaCase `json:"accept"`
		Refuse []schemaCase `json:"refuse"`
	} `json:"schemas"`
}

// A schemaCase holds one document, inline or as a file under fixtures/. A refused case
// may name the path the schema refuses at, or the words of the coverage clause when the
// schema accepts it and only that clause refuses it.
type schemaCase struct {
	Reason   string          `json:"reason"`
	Doc      json.RawMessage `json:"doc"`
	Fixture  string          `json:"fixture"`
	At       string          `json:"at"`
	Coverage string          `json:"coverage"`
}

func readCases(t *testing.T) schemaCases {
	t.Helper()
	data, err := contract.Files.ReadFile("cases/schemas.json")
	if err != nil {
		t.Fatal(err)
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	var cases schemaCases
	if err := dec.Decode(&cases); err != nil {
		t.Fatal(err)
	}
	return cases
}

func (c schemaCase) document(t *testing.T) []byte {
	t.Helper()
	if (len(c.Doc) == 0) == (c.Fixture == "") {
		t.Fatalf("%q: a case holds a doc or names a fixture", c.Reason)
	}
	if c.Fixture == "" {
		return c.Doc
	}
	return readFixture(t, c.Fixture)
}

func readFixture(t *testing.T, name string) []byte {
	t.Helper()
	data, err := contract.Files.ReadFile("fixtures/" + name)
	if err != nil {
		t.Fatal(err)
	}
	if strings.HasSuffix(name, ".toml") {
		return tomlToJSON(t, name, data)
	}
	return data
}

// schemaAt compiles a schema named by its path under contract/.
func schemaAt(t *testing.T, path string) schematest.Schema {
	t.Helper()
	if name, ok := strings.CutPrefix(path, "ocsf/"); ok {
		return schematest.OCSF(t, name)
	}
	return schematest.Contract(t, strings.TrimPrefix(path, "schemas/"))
}

// Every document in contract/cases/schemas.json gets the verdict the file gives it.
func TestSchemaCases(t *testing.T) {
	for path, cases := range readCases(t).Schemas {
		if len(cases.Accept) == 0 || len(cases.Refuse) == 0 {
			t.Errorf("%s: a schema has cases to accept and to refuse", path)
		}
		schema := schemaAt(t, path)
		for _, c := range cases.Accept {
			data := c.document(t)
			if err := schema.Validate(data); err != nil {
				t.Errorf("%s refused %q: %v", path, c.Reason, err)
			}
			if err := coverageError(t, path, data); err != nil {
				t.Errorf("%s: coverage check refused %q: %v", path, c.Reason, err)
			}
		}
		for _, c := range cases.Refuse {
			data := c.document(t)
			err := schema.Validate(data)
			if c.Coverage != "" {
				if err != nil {
					t.Errorf("%s should leave %q to the coverage check: %v", path, c.Reason, err)
				}
				err := coverageError(t, path, data)
				if err == nil || !strings.Contains(err.Error(), c.Coverage) {
					t.Errorf("%s: coverage check gave %v for %q, want %q", path, err, c.Reason, c.Coverage)
				}
				continue
			}
			if err == nil {
				t.Errorf("%s accepted %q", path, c.Reason)
			} else if c.At != "" && !strings.Contains(err.Error(), "'"+c.At+"'") {
				t.Errorf("%s gave %v for %q, want a refusal at %s", path, err, c.Reason, c.At)
			}
		}
	}
}

// Go keeps what the schema accepts: every accepted batch status decodes into batch.Status
// and encodes back equal, so a key the type does not know is neither refused nor dropped.
// Rust and Lean hold the same over these cases, and over a daemon's status, for which Go
// has no type.
func TestBatchStatusKeepsEveryAcceptedDocument(t *testing.T) {
	for _, c := range readCases(t).Schemas["schemas/batch-status.schema.json"].Accept {
		data := c.document(t)
		var typed batch.Status
		if err := json.Unmarshal(data, &typed); err != nil {
			t.Errorf("batch.Status refused %q: %v", c.Reason, err)
			continue
		}
		back, err := json.Marshal(typed)
		if err != nil {
			t.Fatal(err)
		}
		var want, got any
		if err := json.Unmarshal(data, &want); err != nil {
			t.Fatal(err)
		}
		if err := json.Unmarshal(back, &got); err != nil {
			t.Fatal(err)
		}
		if !reflect.DeepEqual(want, got) {
			t.Errorf("batch.Status wrote %q back as %s", c.Reason, back)
		}
	}
}

// The file answers for the whole contract: every schema has its cases and names the
// contract version in its $id, every prefix names a schema that has cases, and every
// document in fixtures/invalid/ is a refused case.
func TestCasesCoverTheContract(t *testing.T) {
	cases := readCases(t)
	for _, dir := range []string{"schemas", "ocsf"} {
		entries, err := fs.ReadDir(contract.Files, dir)
		if err != nil {
			t.Fatal(err)
		}
		for _, e := range entries {
			if _, ok := cases.Schemas[dir+"/"+e.Name()]; !ok {
				t.Errorf("%s/%s has no cases", dir, e.Name())
			}
			if dir != "schemas" {
				continue
			}
			data, err := contract.Files.ReadFile("schemas/" + e.Name())
			if err != nil {
				t.Fatal(err)
			}
			var doc struct {
				ID string `json:"$id"`
			}
			if err := json.Unmarshal(data, &doc); err != nil {
				t.Fatalf("%s: %v", e.Name(), err)
			}
			want := "https://safehouse.local/contract/" + contract.Version + "/" + e.Name()
			if doc.ID != want {
				t.Errorf("%s: $id %q, want %q", e.Name(), doc.ID, want)
			}
		}
	}
	for _, p := range cases.Prefixes {
		for _, schema := range p.Schemas {
			if _, ok := cases.Schemas[schema]; !ok {
				t.Errorf("prefix %s names %s, which has no cases", p.Prefix, schema)
			}
		}
	}
	named := map[string]bool{}
	for _, c := range cases.Schemas {
		for _, k := range c.Refuse {
			named[k.Fixture] = true
		}
	}
	entries, err := fs.ReadDir(contract.Files, "fixtures/invalid")
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if !named["invalid/"+e.Name()] {
			t.Errorf("fixtures/invalid/%s is not a refused case", e.Name())
		}
	}
}

// An action in a fixture names a command its module's manifest fixture declares, with
// declared params whose values match their patterns. A schema cannot see the manifest.
func TestFixtureActionsNameDeclaredCommands(t *testing.T) {
	type command struct {
		Params map[string]struct {
			Pattern string `json:"pattern"`
		} `json:"params"`
	}
	manifests := map[string]map[string]command{}
	entries, err := fs.ReadDir(contract.Files, "fixtures")
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if !strings.HasPrefix(e.Name(), "manifest-") {
			continue
		}
		data, err := contract.Files.ReadFile("fixtures/" + e.Name())
		if err != nil {
			t.Fatal(err)
		}
		var m struct {
			Name     string             `json:"name"`
			Commands map[string]command `json:"commands"`
		}
		if err := json.Unmarshal(tomlToJSON(t, e.Name(), data), &m); err != nil {
			t.Fatalf("%s: %v", e.Name(), err)
		}
		manifests[m.Name] = m.Commands
	}
	checked := 0
	for _, e := range entries {
		if !strings.HasPrefix(e.Name(), "attention-") {
			continue
		}
		data, err := contract.Files.ReadFile("fixtures/" + e.Name())
		if err != nil {
			t.Fatal(err)
		}
		var page struct {
			Items []struct {
				Module string `json:"module"`
				Action *struct {
					Command string            `json:"command"`
					Params  map[string]string `json:"params"`
				} `json:"action"`
			} `json:"items"`
		}
		if err := json.Unmarshal(data, &page); err != nil {
			t.Fatalf("%s: %v", e.Name(), err)
		}
		for _, it := range page.Items {
			commands, known := manifests[it.Module]
			if it.Action == nil || !known {
				continue
			}
			c, declared := commands[it.Action.Command]
			if !declared {
				t.Errorf("%s: %s declares no command %q", e.Name(), it.Module, it.Action.Command)
			}
			for name, value := range it.Action.Params {
				p, declared := c.Params[name]
				if !declared {
					t.Errorf("%s: %s %s declares no param %q", e.Name(), it.Module, it.Action.Command, name)
				} else if ok, err := regexp.MatchString(p.Pattern, value); err != nil || !ok {
					t.Errorf("%s: %s %s: %q does not match %q (%v)", e.Name(), it.Module, name, value, p.Pattern, err)
				}
			}
			checked++
		}
	}
	if checked < 3 {
		t.Fatalf("checked %d actions, want at least 3", checked)
	}
}

// coverageError runs the coverage clause on a daemon or batch status; other documents
// have no coverage.
func coverageError(t *testing.T, schema string, data []byte) error {
	t.Helper()
	if schema != "schemas/status.schema.json" && schema != "schemas/batch-status.schema.json" {
		return nil
	}
	var doc struct {
		State    string         `json:"state"`
		Reason   *string        `json:"reason"`
		Coverage []batch.Signal `json:"coverage"`
	}
	if err := json.Unmarshal(data, &doc); err != nil {
		t.Fatal(err)
	}
	return batch.CoverageError(doc.State, doc.Reason, doc.Coverage)
}

func tomlToJSON(t *testing.T, name string, data []byte) []byte {
	t.Helper()
	var v map[string]any
	if _, err := toml.Decode(string(data), &v); err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	out, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	return out
}
