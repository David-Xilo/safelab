package redact_test

import (
	"encoding/json"
	"math/rand/v2"
	"regexp"
	"strings"
	"testing"

	"github.com/David-Xilo/safelab/core/contract"
	"github.com/David-Xilo/safelab/core/go/redact"
)

type cases struct {
	RuleCount int `json:"rule_count"`
	Fill      map[string]struct {
		Prefix   string `json:"prefix"`
		Alphabet string `json:"alphabet"`
		Length   int    `json:"length"`
	} `json:"fill"`
	Redacted  [][2]string `json:"redacted"`
	Exact     [][2]string `json:"exact"`
	Unchanged []string    `json:"unchanged"`
}

const alnum = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"

// TestSharedCases runs contract/rules/cases.json, which the Rust loader runs too.
// Secrets are generated here, so none is committed.
func TestSharedCases(t *testing.T) {
	data, err := contract.Files.ReadFile("rules/cases.json")
	if err != nil {
		t.Fatal(err)
	}
	var c cases
	if err := json.Unmarshal(data, &c); err != nil {
		t.Fatal(err)
	}
	r, err := redact.Load()
	if err != nil {
		t.Fatal(err)
	}
	if r.RuleCount() != c.RuleCount {
		t.Fatalf("RuleCount %d, want %d", r.RuleCount(), c.RuleCount)
	}
	ids, err := redact.IDs()
	if err != nil {
		t.Fatal(err)
	}
	if len(ids) != 10 || ids[0] != "argv-secret-flag" {
		t.Fatalf("IDs() = %v", ids)
	}

	rng := rand.New(rand.NewPCG(0x5eed, 0x1234))
	var pairs []string
	for name, f := range c.Fill {
		alphabet := f.Alphabet
		if alphabet == "alnum" {
			alphabet = alnum
		}
		var b strings.Builder
		b.WriteString(f.Prefix)
		for range f.Length {
			b.WriteByte(alphabet[rng.IntN(len(alphabet))])
		}
		pairs = append(pairs, "{"+name+"}", b.String())
	}
	fill := strings.NewReplacer(pairs...)
	marker := regexp.MustCompile(`\[REDACTED:[^\]]+\]`)

	for _, tc := range c.Redacted {
		in := fill.Replace(tc[0])
		want := fill.Replace(tc[1])
		if got := marker.ReplaceAllString(r.Text(in), "[R]"); got != want {
			t.Errorf("%s:\n got %s\nwant %s", tc[0], got, want)
		}
	}
	for _, tc := range c.Exact {
		if got := r.Text(tc[0]); got != tc[1] {
			t.Errorf("%s:\n got %s\nwant %s", tc[0], got, tc[1])
		}
	}
	for _, raw := range c.Unchanged {
		in := fill.Replace(raw)
		if got := r.Text(in); got != in {
			t.Errorf("changed an ordinary command line: %s -> %s", in, got)
		}
	}
}

func TestInputLimitFailsClosed(t *testing.T) {
	r, err := redact.Load()
	if err != nil {
		t.Fatal(err)
	}
	flag := " --" + "password" + "="
	suffix := flag + "demo"
	atLimit := strings.Repeat("a", redact.MaxInputBytes-len(suffix)) + suffix
	if len(atLimit) != redact.MaxInputBytes {
		t.Fatalf("len %d, want %d", len(atLimit), redact.MaxInputBytes)
	}
	got := r.Text(atLimit)
	if !strings.HasSuffix(got, flag+"[REDACTED:argv-secret-flag]") {
		t.Fatalf("input at MaxInputBytes was not redacted as expected")
	}
	overLimit := strings.Repeat("a", redact.MaxInputBytes+1)
	if got := r.Text(overLimit); got != redact.InputLimitMarker {
		t.Fatalf("over-limit input returned %q, want %q", got, redact.InputLimitMarker)
	}
}

func TestLineAllowlistCacheAndBoundaries(t *testing.T) {
	r, err := redact.Load()
	if err != nil {
		t.Fatal(err)
	}
	rng := rand.New(rand.NewPCG(0x1337, 0x4242))
	var tok strings.Builder
	for range 28 {
		tok.WriteByte(alnum[rng.IntN(len(alnum))])
	}
	entry := ` auth: "` + tok.String() + `"`
	const reps = 200
	var line1, line2 strings.Builder
	line1.WriteString("--mount=type=secret,id=s")
	for range reps {
		line1.WriteString(entry)
		line2.WriteString(entry)
	}
	in := line1.String() + "\n" + line2.String()
	got := r.Text(in)
	parts := strings.Split(got, "\n")
	if len(parts) != 2 {
		t.Fatalf("expected 2 lines, got %d", len(parts))
	}
	if parts[0] != line1.String() {
		t.Errorf("allowlisted line was altered: %.120s", parts[0])
	}
	if strings.Contains(parts[1], tok.String()) {
		t.Errorf("non-allowlisted line leaked synthetic token")
	}
	if n := strings.Count(parts[1], "[REDACTED:generic-api-key]"); n != reps {
		t.Errorf("redacted %d tokens on line 2, want %d", n, reps)
	}
}

func TestLongQuotedAndUnquotedSecretsRedactCleanly(t *testing.T) {
	r, err := redact.Load()
	if err != nil {
		t.Fatal(err)
	}
	longVal := strings.Repeat("x", 2048)
	pwPrefix := "--" + "password" + "="
	quotedIn := "cmd " + pwPrefix + `"` + longVal + `" --ok`
	quotedWant := "cmd " + pwPrefix + `"[REDACTED:argv-secret-flag]" --ok`
	if got := r.Text(quotedIn); got != quotedWant {
		t.Fatalf("long quoted secret:\n got %s\nwant %s", got, quotedWant)
	}
	envPrefix := "export API_" + "TOKEN" + "="
	unquotedIn := envPrefix + longVal + " && echo ok"
	unquotedWant := envPrefix + "[REDACTED:env-secret-assignment] && echo ok"
	if got := r.Text(unquotedIn); got != unquotedWant {
		t.Fatalf("long unquoted secret:\n got %s\nwant %s", got, unquotedWant)
	}
	authHdr := "Authorization" + ": "
	longAuth := "curl -H '" + authHdr + "Bearer " + longVal + "' https://example.com"
	if got := r.Text(longAuth); got != "curl -H '"+authHdr+"[REDACTED:auth-header]' https://example.com" {
		t.Fatalf("long quoted Authorization:\n got %s", got)
	}
	qParam := "?access_" + "token="
	longQuery := "https://example.com/v1" + qParam + longVal + "&ok=1"
	if got := r.Text(longQuery); got != "https://example.com/v1"+qParam+"[REDACTED:url-query-secret]&ok=1" {
		t.Fatalf("long query secret:\n got %s", got)
	}
	myPrefix := "mysql" + " -u root " + "-p"
	longMysql := myPrefix + `"` + longVal + `" shop`
	if got := r.Text(longMysql); got != myPrefix+`"[REDACTED:mysql-password-arg]" shop` {
		t.Fatalf("long quoted mysql password:\n got %s", got)
	}
	manyAwsFlags := "aws" + strings.Repeat(" --flag", 40) + " --output text"
	if got := r.Text(manyAwsFlags); got != manyAwsFlags {
		t.Fatalf("many aws flags altered: %s", got)
	}
	manyAwsStages := "aws" + strings.Repeat(" --flag", 30) + " configure" +
		strings.Repeat(" --flag", 30) + " set" + strings.Repeat(" --flag", 30) + " region us-east-1"
	if got := r.Text(manyAwsStages); got != manyAwsStages {
		t.Fatalf("many aws configure set flags altered: %s", got)
	}
	noColonCurl := "curl " + "-u " + strings.Repeat("a", 4096) + " https://example.com"
	if got := r.Text(noColonCurl); got != noColonCurl {
		t.Fatalf("curl -u without colon altered: %s", got)
	}
	noColonAnsiCurl := "curl " + "-u " + strings.Repeat("$'a'", 1000) + " https://example.com"
	if got := r.Text(noColonAnsiCurl); got != noColonAnsiCurl {
		t.Fatalf("curl -u with repeated ansi quotes altered: %s", got)
	}
}

func TestExactRuleIDRegressions(t *testing.T) {
	r, err := redact.Load()
	if err != nil {
		t.Fatal(err)
	}
	rng := rand.New(rand.NewPCG(0x7777, 0x9999))
	gen := func(alpha string, n int) string {
		var b strings.Builder
		for range n {
			b.WriteByte(alpha[rng.IntN(len(alpha))])
		}
		return b.String()
	}
	letters := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
	vaultTok := "hvs" + "." + gen(letters, 24) + gen(alnum, 72)
	if got := r.Text("echo " + vaultTok); got != "echo [REDACTED:vault-service-token]" {
		t.Errorf("vault token got %s", got)
	}
	antKey := "sk-ant" + "-api03-" + gen(alnum, 93) + "AA"
	if got := r.Text("echo $(cmd " + antKey + ")"); got != "echo $(cmd [REDACTED:anthropic-api-key])" {
		t.Errorf("anthropic key got %s", got)
	}
	pw := "P4ss-" + gen(alnum, 10)
	spPrefix := "sshpass" + " " + "-p "
	if got := r.Text(spPrefix + pw + " ssh -p 2222 host"); got != spPrefix+"[REDACTED:sshpass-arg] ssh -p 2222 host" {
		t.Errorf("sshpass lazy optional got %s", got)
	}
	curlUser := "curl " + "-u "
	if got := r.Text(curlUser + "alice:x" + pw + " https://example.com"); got != curlUser+"[REDACTED:curl-auth-user] https://example.com" {
		t.Errorf("curl-auth-user allowlist got %s", got)
	}
	pw2 := "P4ss-" + gen(alnum, 10)
	multiCurl := "curl " + "-U " + "proxy" + ":" + pw + " " + "-u " + "alice" + ":" + pw2 + " https://example.com"
	wantMultiCurl := "curl " + "-U " + "[REDACTED:curl-auth-user] " + "-u " + "[REDACTED:curl-auth-user] https://example.com"
	if got := r.Text(multiCurl); got != wantMultiCurl {
		t.Errorf("multi-flag curl-auth-user got %s", got)
	}
	pgPrefix := "psql postgres://app" + ":"
	if got := r.Text(pgPrefix + "pa#" + pw + "@db/shop"); got != pgPrefix+"[REDACTED:url-userinfo-password]@db/shop" {
		t.Errorf("url-userinfo-password hash got %s", got)
	}
	authHdr := "Authorization" + ": "
	if got := r.Text(authHdr + "Bearer 7|" + pw); got != authHdr+"[REDACTED:auth-header]" {
		t.Errorf("pipe auth-header got %s", got)
	}
}
