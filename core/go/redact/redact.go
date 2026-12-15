// Package redact replaces secrets in command lines and other text with
// "[REDACTED:<rule-id>]", using the shared rule data in contract/rules.
//
// It reproduces gitleaks' matching semantics, as the Rust loader in rust/ does: keyword
// prefilter, secret group, entropy threshold and allowlists. contract/rules/README.md
// states the rules; contract/rules/cases.json is the test both loaders pass.
package redact

import (
	"cmp"
	"fmt"
	"math"
	"regexp"
	"slices"
	"strings"

	"github.com/BurntSushi/toml"
	"github.com/David-Xilo/safelab/core/contract"
)

// MaxInputBytes is the largest input Text scans; longer inputs fail closed with
// InputLimitMarker without scanning.
const MaxInputBytes = 1 << 20

// InputLimitMarker is returned when an input exceeds MaxInputBytes.
const InputLimitMarker = "[REDACTED:input-limit]"

// Redactor holds the compiled rules. It is safe for concurrent use.
type Redactor struct {
	rules []rule
}

type rule struct {
	id          string
	re          *regexp.Regexp
	keywords    []string // lower case
	entropy     float64  // 0: no threshold
	secretGroup int
	allowlists  []allowlist
	global      []allowlist // the global allowlist of the rule's own file
}

type target int

const (
	targetSecret target = iota
	targetMatch
	targetLine
)

type allowlist struct {
	id         int
	regexes    []*regexp.Regexp
	target     target
	stopwords  []string // lower case
	all        bool     // condition "AND"
	impossible bool     // AND allowlist requiring path or commit (never present on text)
}

type ruleFile struct {
	Allowlist *allowlistDef `toml:"allowlist"`
	Rules     []ruleDef     `toml:"rules"`
}

type ruleDef struct {
	ID          string         `toml:"id"`
	Regex       *string        `toml:"regex"`
	Keywords    []string       `toml:"keywords"`
	Entropy     float64        `toml:"entropy"`
	SecretGroup int            `toml:"secretGroup"`
	Path        *string        `toml:"path"`
	Allowlists  []allowlistDef `toml:"allowlists"`
}

type allowlistDef struct {
	Regexes     []string `toml:"regexes"`
	RegexTarget string   `toml:"regexTarget"`
	Stopwords   []string `toml:"stopwords"`
	Paths       []string `toml:"paths"`
	Commits     []string `toml:"commits"`
	Condition   string   `toml:"condition"`
}

// Load compiles the embedded rule sets. Our command-line rules come first, so their ids
// win when a gitleaks rule finds the same span. Rules on file paths are skipped. A file's
// global allowlist applies to that file's rules only: gitleaks' never exempts a secret
// that one of our rules finds.
func Load() (*Redactor, error) {
	r := &Redactor{}
	nextID := 0
	for _, name := range []string{"rules/sniff.toml", "rules/gitleaks.toml"} {
		f, err := parse(name)
		if err != nil {
			return nil, err
		}
		var global []allowlist
		if f.Allowlist != nil {
			al, err := newAllowlist(*f.Allowlist, name+" global", nextID)
			if err != nil {
				return nil, err
			}
			nextID++
			global = []allowlist{al}
		}
		for _, def := range f.Rules {
			if def.Regex == nil || def.Path != nil {
				continue
			}
			re, err := regexp.Compile(*def.Regex)
			if err != nil {
				return nil, fmt.Errorf("rule %s: %w", def.ID, err)
			}
			ru := rule{id: def.ID, re: re, entropy: def.Entropy, secretGroup: def.SecretGroup, global: global}
			for _, k := range def.Keywords {
				ru.keywords = append(ru.keywords, strings.ToLower(k))
			}
			for _, a := range def.Allowlists {
				al, err := newAllowlist(a, def.ID, nextID)
				if err != nil {
					return nil, err
				}
				nextID++
				ru.allowlists = append(ru.allowlists, al)
			}
			r.rules = append(r.rules, ru)
		}
	}
	return r, nil
}

// RuleCount is the number of rules loaded; tests pin it so a rules update shows.
func (r *Redactor) RuleCount() int { return len(r.rules) }

// IDs returns the rule ids of contract/rules/sniff.toml, the command-line rules.
func IDs() ([]string, error) {
	f, err := parse("rules/sniff.toml")
	if err != nil {
		return nil, err
	}
	ids := make([]string, 0, len(f.Rules))
	for _, d := range f.Rules {
		ids = append(ids, d.ID)
	}
	return ids, nil
}

type span struct{ start, end, rule int }

type lineCacheKey struct{ id, start, end int }

type lineIndex struct {
	text     string
	newlines []int
	built    bool
	cache    map[lineCacheKey]bool
}

func (li *lineIndex) bounds(ws, we int) (int, int) {
	if !li.built {
		for i := range len(li.text) {
			if li.text[i] == '\n' {
				li.newlines = append(li.newlines, i)
			}
		}
		li.built = true
	}
	si, _ := slices.BinarySearch(li.newlines, ws)
	ls := 0
	if si > 0 {
		ls = li.newlines[si-1] + 1
	}
	ei, _ := slices.BinarySearch(li.newlines, we)
	le := len(li.text)
	if ei < len(li.newlines) {
		le = li.newlines[ei]
	}
	return ls, le
}

// Text returns text with every detected secret replaced by "[REDACTED:<rule-id>]".
// Inputs larger than MaxInputBytes fail closed with InputLimitMarker.
func (r *Redactor) Text(text string) string {
	if len(text) > MaxInputBytes {
		return InputLimitMarker
	}
	lower := strings.ToLower(text)
	lines := lineIndex{text: text}
	var spans []span
	for i := range r.rules {
		ru := &r.rules[i]
		if !ru.active(lower) {
			continue
		}
		for _, m := range ru.re.FindAllStringSubmatchIndex(text, -1) {
			if s, e, ok := ru.secret(m, text, &lines); ok {
				spans = append(spans, span{s, e, i})
			}
		}
	}
	if len(spans) == 0 {
		return text
	}
	slices.SortFunc(spans, func(x, y span) int {
		return cmp.Or(cmp.Compare(x.start, y.start), cmp.Compare(y.end, x.end), cmp.Compare(x.rule, y.rule))
	})
	merged := spans[:1]
	for _, s := range spans[1:] {
		last := &merged[len(merged)-1]
		if s.start < last.end {
			last.end = max(last.end, s.end)
			continue
		}
		merged = append(merged, s)
	}
	var b strings.Builder
	cursor := 0
	for _, s := range merged {
		b.WriteString(text[cursor:s.start])
		b.WriteString("[REDACTED:")
		b.WriteString(r.rules[s.rule].id)
		b.WriteString("]")
		cursor = s.end
	}
	b.WriteString(text[cursor:])
	return b.String()
}

// active is gitleaks' prefilter: a rule runs only if one of its keywords occurs in the
// lower-cased text, or it has none.
func (ru *rule) active(lower string) bool {
	return len(ru.keywords) == 0 || slices.ContainsFunc(ru.keywords, func(k string) bool { return strings.Contains(lower, k) })
}

// secret applies gitleaks semantics to one match m (submatch index pairs): the
// configured secret group, else the first non-empty group, else the whole match.
func (ru *rule) secret(m []int, text string, lines *lineIndex) (int, int, bool) {
	ws, we := m[0], m[1]
	s, e := ws, we
	if ru.secretGroup > 0 {
		if 2*ru.secretGroup+1 >= len(m) || m[2*ru.secretGroup] < 0 {
			return 0, 0, false
		}
		s, e = m[2*ru.secretGroup], m[2*ru.secretGroup+1]
	} else {
		for g := 1; 2*g+1 < len(m); g++ {
			if m[2*g] >= 0 && m[2*g+1] > m[2*g] {
				s, e = m[2*g], m[2*g+1]
				break
			}
		}
	}
	if s == e {
		return 0, 0, false
	}
	secret := text[s:e]
	if ru.entropy > 0 && shannon(secret) <= ru.entropy {
		return 0, 0, false
	}
	whole := text[ws:we]
	for _, lists := range [][]allowlist{ru.allowlists, ru.global} {
		for _, a := range lists {
			if a.allows(secret, whole, ws, we, lines) {
				return 0, 0, false
			}
		}
	}
	return s, e, true
}

func newAllowlist(def allowlistDef, owner string, id int) (allowlist, error) {
	all := strings.EqualFold(def.Condition, "and")
	a := allowlist{
		id:         id,
		all:        all,
		impossible: all && (len(def.Paths) > 0 || len(def.Commits) > 0),
	}
	switch def.RegexTarget {
	case "match":
		a.target = targetMatch
	case "line":
		a.target = targetLine
	}
	for _, p := range def.Regexes {
		re, err := regexp.Compile(p)
		if err != nil {
			return allowlist{}, fmt.Errorf("%s allowlist: %w", owner, err)
		}
		a.regexes = append(a.regexes, re)
	}
	for _, w := range def.Stopwords {
		a.stopwords = append(a.stopwords, strings.ToLower(w))
	}
	return a, nil
}

func (a allowlist) allows(secret, whole string, ws, we int, lines *lineIndex) bool {
	if a.impossible || (len(a.regexes) == 0 && len(a.stopwords) == 0) {
		return false
	}
	if len(a.stopwords) > 0 {
		lower := strings.ToLower(secret)
		stopHit := slices.ContainsFunc(a.stopwords, func(w string) bool { return strings.Contains(lower, w) })
		if !a.all && stopHit {
			return true
		}
		if a.all && !stopHit {
			return false
		}
	}
	if len(a.regexes) == 0 {
		return a.all
	}
	switch a.target {
	case targetMatch:
		return slices.ContainsFunc(a.regexes, func(re *regexp.Regexp) bool { return re.MatchString(whole) })
	case targetLine:
		ls, le := lines.bounds(ws, we)
		key := lineCacheKey{a.id, ls, le}
		if hit, ok := lines.cache[key]; ok {
			return hit
		}
		line := lines.text[ls:le]
		hit := slices.ContainsFunc(a.regexes, func(re *regexp.Regexp) bool { return re.MatchString(line) })
		if lines.cache == nil {
			lines.cache = map[lineCacheKey]bool{}
		}
		lines.cache[key] = hit
		return hit
	default:
		return slices.ContainsFunc(a.regexes, func(re *regexp.Regexp) bool { return re.MatchString(secret) })
	}
}

func parse(name string) (ruleFile, error) {
	data, err := contract.Files.ReadFile(name)
	if err != nil {
		return ruleFile{}, err
	}
	var f ruleFile
	if _, err := toml.Decode(string(data), &f); err != nil {
		return ruleFile{}, fmt.Errorf("%s: %w", name, err)
	}
	return f, nil
}

// shannon is gitleaks' entropy: character frequencies over the byte length.
func shannon(s string) float64 {
	counts := map[rune]int{}
	for _, c := range s {
		counts[c]++
	}
	inv := 1 / float64(len(s))
	var h float64
	for _, n := range counts {
		p := float64(n) * inv
		h -= p * math.Log2(p)
	}
	return h
}
