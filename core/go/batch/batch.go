// Package batch holds the batch-tool status of the safehouse module contract
// (contract/README.md, "Batch tools"): what `<tool> status --json` prints.
package batch

import (
	"cmp"
	"encoding/json"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"time"

	"github.com/David-Xilo/safelab/core/contract"
)

// ContractVersion is the contract version a batch status carries.
const ContractVersion = contract.Version

// Extra holds the keys of an object that this package does not know. A reader keeps
// them and writes them back, so a newer document passes through without losing a field;
// a writer leaves it nil.
type Extra map[string]json.RawMessage

type Status struct {
	ContractVersion string `json:"contract_version"`
	Module          string `json:"module"`
	Version         string `json:"version"`
	State           string `json:"state"`
	// Reason says why the state is degraded or failed; CoverageReason gives the part
	// that names the signals over their limits.
	Reason  *string   `json:"reason,omitempty"`
	LastRun *LastRun  `json:"last_run"`
	Waiting []Waiting `json:"waiting"`
	// RuleCounts is printed by a tool that writes findings, as an empty list when it
	// holds none; nil leaves it out. Rows come from RuleTally.Rows.
	RuleCounts []RuleCount `json:"rule_counts,omitzero"`
	// Coverage is what the tool can see of its input, such as its index's age; nil
	// leaves it out.
	Coverage []Signal `json:"coverage,omitzero"`
	Extra    Extra    `json:"-"`
}

type LastRun struct {
	ID       string   `json:"id"`
	Started  string   `json:"started"`
	Finished *string  `json:"finished"`
	Outcome  string   `json:"outcome"`
	CostUSD  *float64 `json:"cost_usd"`
	Record   string   `json:"record"`
	Extra    Extra    `json:"-"`
}

type Waiting struct {
	What  string `json:"what"`
	Why   string `json:"why"`
	Count *int   `json:"count,omitempty"`
	Extra Extra  `json:"-"`
}

// RuleCount is one row of rule_counts: the findings of one rule first raised on one UTC
// day, at one severity, that carry one label now.
type RuleCount struct {
	Rule       string `json:"rule"`        // finding_info.analytic.uid
	Day        string `json:"day"`         // YYYY-MM-DD, UTC
	SeverityID int    `json:"severity_id"` // when the finding was raised
	Label      string `json:"label"`       // a label from go/ocsf, or LabelNone
	Count      int    `json:"count"`
	Extra      Extra  `json:"-"`
}

// LabelNone is the label column of findings that have no label.
const LabelNone = "none"

// RuleCountDays is how many UTC days rule_counts covers, today included.
const RuleCountDays = 30

// RuleTally counts findings into rule_counts rows. The zero value is ready to use.
type RuleTally struct {
	counts map[tallyKey]int
}

type tallyKey struct {
	rule, day  string
	severityID int
	label      string
}

// Add counts one finding: its rule key, when it was first raised, its severity then and
// its label now ("" for none).
func (t *RuleTally) Add(rule string, firstSeen time.Time, severityID int, label string) {
	if label == "" {
		label = LabelNone
	}
	if t.counts == nil {
		t.counts = map[tallyKey]int{}
	}
	t.counts[tallyKey{rule, firstSeen.UTC().Format(time.DateOnly), severityID, label}]++
}

// Rows returns the counts of the RuleCountDays UTC days up to now's, sorted by day, rule,
// severity and label. It is never nil, so a tool that writes findings always prints the
// field.
func (t *RuleTally) Rows(now time.Time) []RuleCount {
	today := now.UTC().Truncate(24 * time.Hour)
	first := today.AddDate(0, 0, 1-RuleCountDays).Format(time.DateOnly)
	last := today.Format(time.DateOnly)
	rows := []RuleCount{}
	for key, n := range t.counts {
		if key.day < first || key.day > last {
			continue
		}
		rows = append(rows, RuleCount{Rule: key.rule, Day: key.day, SeverityID: key.severityID, Label: key.label, Count: n})
	}
	slices.SortFunc(rows, func(a, b RuleCount) int {
		return cmp.Or(cmp.Compare(a.Day, b.Day), cmp.Compare(a.Rule, b.Rule),
			cmp.Compare(a.SeverityID, b.SeverityID), cmp.Compare(a.Label, b.Label))
	})
	return rows
}

// Signal is one coverage signal. Limit is the highest healthy value: a signal where a low
// value is bad is reported as its complement (the share of launches without argv, not
// with it). Value is nil when it is not known, and is then never over the limit.
type Signal struct {
	Name  string   `json:"name"`  // fixed per signal, unique in the list
	Value *float64 `json:"value"` // nil when not known
	Limit float64  `json:"limit"`
	Unit  string   `json:"unit"` // count, per_minute, ratio (0 to 1) or seconds
	Extra Extra    `json:"-"`
}

// OverLimit reports whether the signal's value is known and over its limit.
func (s Signal) OverLimit() bool { return s.Value != nil && *s.Value > s.Limit }

// CoverageReason joins the names of the signals over their limits with "; ", the
// separator of a reason's parts; "" when none is.
func CoverageReason(coverage []Signal) string {
	var names []string
	for _, s := range coverage {
		if s.OverLimit() {
			names = append(names, s.Name)
		}
	}
	return strings.Join(names, "; ")
}

// CoverageError checks the coverage clause, which the schemas cannot: names are unique,
// and a signal over its limit needs the state degraded, down or failed and its name as
// one of reason's "; "-separated parts. It reads a daemon's status as well as a batch
// tool's, since both carry state, reason and coverage.
func CoverageError(state string, reason *string, coverage []Signal) error {
	var partSet map[string]struct{}
	if reason != nil {
		parts := strings.Split(*reason, "; ")
		partSet = make(map[string]struct{}, len(parts))
		for _, p := range parts {
			partSet[p] = struct{}{}
		}
	}
	seen := make(map[string]bool, len(coverage))
	for _, s := range coverage {
		if seen[s.Name] {
			return fmt.Errorf("coverage: %s is listed twice", s.Name)
		}
		seen[s.Name] = true
		if !s.OverLimit() {
			continue
		}
		if state != "degraded" && state != "down" && state != "failed" {
			return fmt.Errorf("coverage: %s is over its limit (%g > %g) but the state is %s", s.Name, *s.Value, s.Limit, state)
		}
		if _, ok := partSet[s.Name]; !ok {
			return fmt.Errorf("coverage: %s is over its limit but the reason does not name it", s.Name)
		}
	}
	return nil
}

// The five objects of a batch status keep the keys they do not know (contract README,
// "Versioning"). Each decodes and encodes through a method-less copy of itself, so the
// known keys keep the field tags above.

func (s Status) MarshalJSON() ([]byte, error) {
	type known Status
	return encode(known(s), s.Extra)
}

func (s *Status) UnmarshalJSON(data []byte) error {
	type known Status
	return decode(data, (*known)(s), &s.Extra)
}

func (r LastRun) MarshalJSON() ([]byte, error) {
	type known LastRun
	return encode(known(r), r.Extra)
}

func (r *LastRun) UnmarshalJSON(data []byte) error {
	type known LastRun
	return decode(data, (*known)(r), &r.Extra)
}

func (w Waiting) MarshalJSON() ([]byte, error) {
	type known Waiting
	return encode(known(w), w.Extra)
}

func (w *Waiting) UnmarshalJSON(data []byte) error {
	type known Waiting
	return decode(data, (*known)(w), &w.Extra)
}

func (r RuleCount) MarshalJSON() ([]byte, error) {
	type known RuleCount
	return encode(known(r), r.Extra)
}

func (r *RuleCount) UnmarshalJSON(data []byte) error {
	type known RuleCount
	return decode(data, (*known)(r), &r.Extra)
}

func (s Signal) MarshalJSON() ([]byte, error) {
	type known Signal
	return encode(known(s), s.Extra)
}

func (s *Signal) UnmarshalJSON(data []byte) error {
	type known Signal
	return decode(data, (*known)(s), &s.Extra)
}

// encode writes the known keys in field order; with extras, the keys come out sorted. An
// extra key that matches any known field name (present or omitted) is refused so extras
// can never smuggle known fields onto the wire.
func encode(known any, extra Extra) ([]byte, error) {
	if len(extra) > 0 {
		fields := reflect.TypeOf(known)
		for i := range fields.NumField() {
			name, _, _ := strings.Cut(fields.Field(i).Tag.Get("json"), ",")
			if name != "" && name != "-" {
				if _, ok := extra[name]; ok {
					return nil, fmt.Errorf("batch: extra must not contain known key %q", name)
				}
			}
		}
	}
	data, err := json.Marshal(known)
	if err != nil || len(extra) == 0 {
		return data, err
	}
	all := map[string]json.RawMessage{}
	if err := json.Unmarshal(data, &all); err != nil {
		return nil, err
	}
	for key, value := range extra {
		all[key] = value
	}
	return json.Marshal(all)
}

// decode reads the keys the struct names into known, a pointer to it, and the rest into
// extra. A key is known by its exact name: encoding/json would also match "Module" to
// module, and such a key is an unknown one here, as it is for the schema.
func decode(data []byte, known any, extra *Extra) error {
	all := map[string]json.RawMessage{}
	if err := json.Unmarshal(data, &all); err != nil {
		return err
	}
	ours := map[string]json.RawMessage{}
	fields := reflect.TypeOf(known).Elem()
	for i := range fields.NumField() {
		name, _, _ := strings.Cut(fields.Field(i).Tag.Get("json"), ",")
		if value, ok := all[name]; ok && name != "-" {
			ours[name] = value
			delete(all, name)
		}
	}
	data, err := json.Marshal(ours)
	if err != nil {
		return err
	}
	if err := json.Unmarshal(data, known); err != nil {
		return err
	}
	*extra = nil
	if len(all) > 0 {
		*extra = all
	}
	return nil
}
