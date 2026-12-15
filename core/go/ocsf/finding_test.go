package ocsf

import (
	"encoding/json"
	"reflect"
	"testing"
	"time"

	"github.com/David-Xilo/safelab/core/contract"
	"github.com/David-Xilo/safelab/core/go/schematest"
)

func TestNewFindingValidatesAsOCSF2004(t *testing.T) {
	at := time.Date(2099, 1, 1, 12, 0, 0, 0, time.UTC)
	f := NewFinding(
		NewMetadata("example-guard", "0.1.0", []string{"datetime", "host"}, at.Add(time.Minute)),
		Device{TypeID: DeviceDesktop, Hostname: "workstation"},
		at, SeverityHigh,
		FindingInfo{UID: "ex-1", Title: "Example finding", Types: []string{"example"},
			Analytic: &Analytic{TypeID: AnalyticRule, UID: "ex.rule", Name: "Example rule"}},
	)
	f.IsAlert = true
	f.Actor = &Actor{Process: &Process{PID: 4242, Name: "sh", CmdLine: "sh -c true"}}
	f.Unmapped = map[string]any{"ex": map[string]any{"rule": "r1"}}
	ocsfSchema := schematest.OCSF(t, "detection_finding.schema.json")
	contractSchema := schematest.Contract(t, "finding.schema.json")
	if f.TypeUID != 200401 || f.TimeDT != "2099-01-01T12:00:00Z" {
		t.Errorf("type_uid %d, time_dt %s", f.TypeUID, f.TimeDT)
	}
	// Each label constant (and no label) meets both OCSF 2004 and the contract finding schema.
	for _, label := range []string{"", LabelBenign, LabelReal, LabelRoutine, LabelTest} {
		g := f
		if label != "" {
			g.Metadata.Labels = []string{label}
		}
		data, err := json.Marshal(g)
		if err != nil {
			t.Fatal(err)
		}
		if err := ocsfSchema.Validate(data); err != nil {
			t.Errorf("label %q, OCSF: %v\n%s", label, err, data)
		}
		if err := contractSchema.Validate(data); err != nil {
			t.Errorf("label %q, contract: %v\n%s", label, err, data)
		}
	}
}

// pkg-guard, the first writer, switches to these types without changing its output.
func TestPkgGuardFindingRoundTrips(t *testing.T) {
	data, err := contract.Files.ReadFile("fixtures/ocsf-detection-finding-pkg-guard.json")
	if err != nil {
		t.Fatal(err)
	}
	var f DetectionFinding
	if err := json.Unmarshal(data, &f); err != nil {
		t.Fatal(err)
	}
	out, err := json.Marshal(f)
	if err != nil {
		t.Fatal(err)
	}
	var want, got any
	_ = json.Unmarshal(data, &want)
	_ = json.Unmarshal(out, &got)
	if !reflect.DeepEqual(want, got) {
		t.Errorf("round trip changed the event:\n%s", out)
	}
}
