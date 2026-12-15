package batch_test

import (
	"encoding/json"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/David-Xilo/safelab/core/go/batch"
	"github.com/David-Xilo/safelab/core/go/schematest"
)

func TestStatusMatchesTheContract(t *testing.T) {
	finished := "2026-09-29T12:31:00.5Z"
	n := 3
	s := batch.Status{
		ContractVersion: batch.ContractVersion, Module: "example", Version: "0.1.0", State: "waiting",
		LastRun: &batch.LastRun{ID: "r1", Started: "2026-09-29T12:30:00Z", Finished: &finished, Outcome: "succeeded", Record: "/tmp/r1.json"},
		Waiting: []batch.Waiting{{What: "open findings", Why: "not yet removed", Count: &n}},
	}
	data, err := json.Marshal(s)
	if err != nil {
		t.Fatal(err)
	}
	if err := schematest.Contract(t, "batch-status.schema.json").Validate(data); err != nil {
		t.Errorf("%v\n%s", err, data)
	}
}

// A writer's bytes are what the field tags give, in field order; a key the package does
// not know comes back on the wire, and a key that differs from a known one only by case is
// such a key, not the known one.
func TestStatusKeepsKeysItDoesNotKnow(t *testing.T) {
	written, err := json.Marshal(batch.Status{ContractVersion: "0.1", Module: "m", Version: "1", State: "idle", Waiting: []batch.Waiting{{What: "w", Why: "y"}}})
	if err != nil {
		t.Fatal(err)
	}
	if want := `{"contract_version":"0.1","module":"m","version":"1","state":"idle","last_run":null,"waiting":[{"what":"w","why":"y"}]}`; string(written) != want {
		t.Errorf("a writer printed %s, want %s", written, want)
	}
	var s batch.Status
	read := `{"contract_version":"0.1","module":"m","Module":"other","version":"1","state":"idle","last_run":null,"waiting":[{"what":"w","why":"y","newer":[1]}],"newer":{"a":1}}`
	if err := json.Unmarshal([]byte(read), &s); err != nil {
		t.Fatal(err)
	}
	if s.Module != "m" || len(s.Extra) != 2 || len(s.Waiting[0].Extra) != 1 {
		t.Errorf("read module %q, %d extras and %d on the waiting entry", s.Module, len(s.Extra), len(s.Waiting[0].Extra))
	}
	back, err := json.Marshal(s)
	if err != nil {
		t.Fatal(err)
	}
	if want := `{"Module":"other","contract_version":"0.1","last_run":null,"module":"m","newer":{"a":1},"state":"idle","version":"1","waiting":[{"newer":[1],"what":"w","why":"y"}]}`; string(back) != want {
		t.Errorf("wrote back %s, want %s", back, want)
	}
	// Extra must not smuggle an omitted known field or duplicate a present known field.
	for _, key := range []string{"reason", "coverage", "module"} {
		bad := batch.Status{
			ContractVersion: "0.1", Module: "m", Version: "1", State: "idle",
			Waiting: []batch.Waiting{},
			Extra:   batch.Extra{key: json.RawMessage(`"smuggled"`)},
		}
		if _, err := json.Marshal(bad); err == nil {
			t.Errorf("Extra smuggled known key %q", key)
		}
	}
}

func TestRuleTallyPrintsTheContractRows(t *testing.T) {
	now := time.Date(2099, 1, 31, 23, 59, 0, 0, time.UTC)
	var tally batch.RuleTally
	tally.Add("ex.rule_b", now, 3, "")
	tally.Add("ex.rule_a", now.Add(-time.Hour), 3, "benign")
	tally.Add("ex.rule_a", now.Add(-2*time.Hour), 3, "benign")
	tally.Add("ex.rule_a", time.Date(2099, 1, 2, 0, 0, 0, 0, time.FixedZone("x", 3600)), 4, "test") // 01-01 in UTC, too old
	tally.Add("ex.rule_a", time.Date(2099, 1, 2, 0, 0, 0, 0, time.UTC), 4, "routine")               // the oldest day kept
	tally.Add("ex.rule_a", now.AddDate(0, 0, 1), 4, "real")                                         // not yet
	got := tally.Rows(now)
	want := []batch.RuleCount{
		{Rule: "ex.rule_a", Day: "2099-01-02", SeverityID: 4, Label: "routine", Count: 1},
		{Rule: "ex.rule_a", Day: "2099-01-31", SeverityID: 3, Label: "benign", Count: 2},
		{Rule: "ex.rule_b", Day: "2099-01-31", SeverityID: 3, Label: batch.LabelNone, Count: 1},
	}
	if !reflect.DeepEqual(got, want) {
		t.Errorf("rows\n got %+v\nwant %+v", got, want)
	}

	schema := schematest.Contract(t, "batch-status.schema.json")
	s := batch.Status{ContractVersion: batch.ContractVersion, Module: "example", Version: "0.1.0", State: "idle", Waiting: []batch.Waiting{}}
	for name, c := range map[string]struct {
		rows  []batch.RuleCount
		field bool
	}{
		"a tool without findings": {nil, false},
		"no findings yet":         {new(batch.RuleTally).Rows(now), true},
		"findings":                {got, true},
	} {
		s.RuleCounts = c.rows
		data, err := json.Marshal(s)
		if err != nil {
			t.Fatal(err)
		}
		if err := schema.Validate(data); err != nil {
			t.Errorf("%s: %v\n%s", name, err, data)
		}
		if has := strings.Contains(string(data), `"rule_counts":`); has != c.field {
			t.Errorf("%s: rule_counts printed %v, want %v\n%s", name, has, c.field, data)
		}
	}
}

// A tool whose index is too old prints degraded, with the signal's name as the reason,
// and the status passes the schema and the coverage clause.
func TestCoverageNamesTheSignalOverItsLimit(t *testing.T) {
	age, fresh := 691200.0, 0.5
	coverage := []batch.Signal{
		{Name: "index_age", Value: &age, Limit: 604800, Unit: "seconds"},
		{Name: "lockfiles_unread", Value: &fresh, Limit: 1, Unit: "ratio"},
		{Name: "advisories_unknown", Value: nil, Limit: 0, Unit: "count"},
	}
	reason := batch.CoverageReason(coverage)
	if reason != "index_age" {
		t.Fatalf("reason %q, want index_age", reason)
	}
	s := batch.Status{
		ContractVersion: batch.ContractVersion, Module: "example", Version: "0.1.0", State: "degraded",
		Reason: &reason, Waiting: []batch.Waiting{}, Coverage: coverage,
	}
	data, err := json.Marshal(s)
	if err != nil {
		t.Fatal(err)
	}
	if err := schematest.Contract(t, "batch-status.schema.json").Validate(data); err != nil {
		t.Errorf("%v\n%s", err, data)
	}
	if err := batch.CoverageError(s.State, s.Reason, s.Coverage); err != nil {
		t.Error(err)
	}
	if !strings.Contains(string(data), `"value":null`) {
		t.Errorf("an unknown value should print as null\n%s", data)
	}
	if err := batch.CoverageError("idle", nil, coverage); err == nil {
		t.Error("idle with index_age over its limit passed the coverage check")
	}
	if got := batch.CoverageReason(coverage[1:]); got != "" {
		t.Errorf("reason %q with no signal over its limit", got)
	}
}

func TestCoverageErrorLargeSignalList(t *testing.T) {
	const n = 500
	over := 2.0
	sigs := make([]batch.Signal, n)
	parts := make([]string, n)
	for i := range n {
		name := "sig_" + strings.Repeat("a", 3) + "_" + string(rune('a'+(i/26)%26)) + string(rune('a'+i%26))
		if i >= 676 {
			name += "x"
		}
		sigs[i] = batch.Signal{Name: name, Value: &over, Limit: 1, Unit: "count"}
		parts[i] = name
	}
	reason := strings.Join(parts, "; ")
	if err := batch.CoverageError("degraded", &reason, sigs); err != nil {
		t.Fatalf("expected valid large coverage list, got %v", err)
	}
	missingReason := strings.Join(parts[:n-1], "; ")
	if err := batch.CoverageError("degraded", &missingReason, sigs); err == nil {
		t.Fatal("expected error when last signal is missing from reason")
	}
	dup := append(append([]batch.Signal{}, sigs...), sigs[0])
	if err := batch.CoverageError("degraded", &reason, dup); err == nil {
		t.Fatal("expected error on duplicate signal name")
	}
}
