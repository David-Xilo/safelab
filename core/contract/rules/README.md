# Redaction rules

Rule data for secret redaction, shared by every module that redacts command lines or
text before it is stored off-line or leaves the machine. Each language loads the
same files: Rust through the crate in `rust/` (`redact`), Lean through `Safehouse.Redact` in `lean/`.

| File | What |
|---|---|
| `sniff.toml` | Our rules for secrets in command lines, URLs and headers, in gitleaks rule format. Moved from traffic-sniffer's `sniff-core/rules/` |
| `gitleaks.toml` | The gitleaks v8.30.1 default rule set with local security patches ([MIT](LICENSE-gitleaks)): grouped global `(?i)^(?:true\|false\|null)$` allowlist, anchored/grouped `curl-auth-user` and `vault-service-token` allowlists, widened trailing delimiters and Anthropic key formats, and hardened `curl-auth-user` / `curl-auth-header` patterns |
| `cases.json` | Synthetic redaction cases every loader must pass |

Loading rules (the same in every language):
- `sniff.toml` loads first, then `gitleaks.toml`; on a tie the first-loaded rule names
  the span. Rules with a `path` are skipped: command lines have no file.
- A rule runs only when one of its keywords occurs in the text, or it has none. Keywords
  and text are compared in lower case, by Unicode's one-to-one mapping (Go's
  `strings.ToLower`), so U+212A KELVIN SIGN counts as `k` and U+0130 as `i`; `cases.json`
  checks it.
- The secret is the rule's `secretGroup`, else the first non-empty group, else the whole
  match; an `entropy` threshold and the rule's own allowlists apply as in gitleaks.
- A file's global `[allowlist]` applies to that file's rules only. gitleaks' applies to
  the gitleaks rules, never to `sniff.toml`'s: it was written for files (with local
  grouping `(?i)^(?:true|false|null)$` so secrets starting with `true`, holding `false`,
  or ending with `null` are never exempted). `sniff.toml` has no global allowlist, so a
  value such as `$NAME` after a secret flag is redacted too.
- Each secret becomes `[REDACTED:<rule-id>]`; overlapping spans merge.
- Patterns are Go (RE2) syntax: `\w`, `\d`, `\s`, `\b` and their negations are ASCII
  only, so a letter such as `é` next to a secret is not part of it (`.` and negated
  brackets still match any character). A loader whose engine reads them as Unicode
  translates them to the ASCII sets, as the Rust loader does; `cases.json` checks it.

`cases.json` holds templates, not secrets: `{name}` placeholders are filled at test time
from the generator named in `fill` (for both inputs and expected outputs, plus
`unchanged` lines), so no secret-looking string is committed. In `redacted`, `[R]` stands
for any `[REDACTED:<id>]` marker. `unchanged` lists command lines that must come back as
they were.

Updating gitleaks: replace `gitleaks.toml` with the release's `config/gitleaks.toml`,
re-apply the local security patches listed above, and fix the rule count in every loader's
tests so every change is seen.
