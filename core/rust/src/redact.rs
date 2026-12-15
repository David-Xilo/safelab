//! Secret redaction in text, over the shared rules in `contract/rules/`.
//!
//! Rules come from the gitleaks rule set (`gitleaks.toml`, MIT) plus our command-line
//! rules in the same format (`sniff.toml`). The loader reproduces gitleaks' matching
//! semantics: keyword prefilter, secret group, entropy threshold and allowlists, as
//! `contract/rules/README.md` states and `cases.json` checks in every language.

use std::borrow::Cow;
use std::collections::HashMap;
use std::ops::Range;
use std::sync::Arc;

use aho_corasick::AhoCorasick;
use regex::{Captures, Match, Regex, RegexBuilder};
use serde::Deserialize;

const GITLEAKS_RULES: &str = include_str!("../../contract/rules/gitleaks.toml");
const SNIFF_RULES: &str = include_str!("../../contract/rules/sniff.toml");

/// Compiled size limit per regex, above the crate's 10 MiB default: headroom so that a
/// large rule in a gitleaks update still loads (Go takes it). The memory test bounds the
/// whole load.
const REGEX_SIZE_LIMIT: usize = 64 << 20;

/// Maximum input byte length accepted by [`Redactor::text`]; longer inputs fail closed
/// with [`INPUT_LIMIT_MARKER`] without scanning.
pub const MAX_INPUT_BYTES: usize = 1 << 20;

/// Fail-closed replacement returned when an input exceeds [`MAX_INPUT_BYTES`].
pub const INPUT_LIMIT_MARKER: &str = "[REDACTED:input-limit]";

#[derive(Debug, thiserror::Error)]
pub enum RedactError {
    #[error("{file}: {source}")]
    Parse {
        file: &'static str,
        source: toml::de::Error,
    },
    #[error("rule {rule}: {source}")]
    Regex { rule: String, source: regex::Error },
    #[error("keyword prefilter: {0}")]
    Keywords(#[from] aho_corasick::BuildError),
}

pub struct Redactor {
    rules: Vec<Rule>,
    /// Keyword prefilter; pattern `i` belongs to rule `keyword_rule[i]`.
    keywords: AhoCorasick,
    keyword_rule: Vec<usize>,
}

impl Redactor {
    /// Loads the embedded rule sets. Our command-line rules come first, so their ids win
    /// when a gitleaks rule finds the same span. Rules on file paths are skipped: command
    /// lines and events have no file to match. A file's global allowlist applies to that
    /// file's rules only: gitleaks' never exempts a secret that one of our rules finds.
    pub fn load() -> Result<Self, RedactError> {
        let mut rules = Vec::new();
        let mut next_allowlist_id: usize = 0;
        for (file, text) in [
            ("rules/sniff.toml", SNIFF_RULES),
            ("rules/gitleaks.toml", GITLEAKS_RULES),
        ] {
            let parsed = parse(file, text)?;
            let global: Arc<[Allowlist]> = parsed
                .allowlist
                .map(|def| {
                    let id = next_allowlist_id;
                    next_allowlist_id += 1;
                    Allowlist::new(def, &format!("{file} global"), id)
                })
                .transpose()?
                .into_iter()
                .collect();
            for def in parsed.rules {
                let Some(pattern) = def.regex.as_deref().filter(|_| def.path.is_none()) else {
                    continue;
                };
                let regex = compile(pattern).map_err(|source| RedactError::Regex {
                    rule: def.id.clone(),
                    source,
                })?;
                rules.push(Rule::new(
                    def,
                    regex,
                    Arc::clone(&global),
                    &mut next_allowlist_id,
                )?);
            }
        }

        let mut patterns = Vec::new();
        let mut keyword_rule = Vec::new();
        for (index, rule) in rules.iter().enumerate() {
            for keyword in &rule.keywords {
                patterns.push(keyword.as_str());
                keyword_rule.push(index);
            }
        }
        let keywords = AhoCorasick::new(&patterns)?;

        Ok(Self {
            rules,
            keywords,
            keyword_rule,
        })
    }

    /// Rules loaded; pinned by tests so a rules update shows every change.
    pub fn rule_count(&self) -> usize {
        self.rules.len()
    }

    /// Replaces every detected secret with `[REDACTED:<rule-id>]`; borrowed when nothing
    /// was found. Inputs larger than [`MAX_INPUT_BYTES`] fail closed with
    /// [`INPUT_LIMIT_MARKER`].
    pub fn text<'a>(&self, text: &'a str) -> Cow<'a, str> {
        if text.len() > MAX_INPUT_BYTES {
            return Cow::Borrowed(INPUT_LIMIT_MARKER);
        }
        let active = self.active_rules(text);
        let mut lines = LineIndex::new(text);
        let mut line_cache: HashMap<(usize, usize, usize), bool> = HashMap::new();
        let mut spans: Vec<(Range<usize>, usize)> = Vec::new();
        for (index, rule) in self.rules.iter().enumerate() {
            if !active[index] {
                continue;
            }
            for caps in rule.regex.captures_iter(text) {
                if let Some(range) = self.secret_range(rule, &caps, &mut lines, &mut line_cache) {
                    spans.push((range, index));
                }
            }
        }
        if spans.is_empty() {
            return Cow::Borrowed(text);
        }

        spans.sort_by(|(a, ai), (b, bi)| {
            (a.start, std::cmp::Reverse(a.end), ai).cmp(&(b.start, std::cmp::Reverse(b.end), bi))
        });
        let mut merged: Vec<(Range<usize>, usize)> = Vec::new();
        for (range, index) in spans {
            match merged.last_mut() {
                Some((last, _)) if range.start < last.end => last.end = last.end.max(range.end),
                _ => merged.push((range, index)),
            }
        }

        let mut out = String::with_capacity(text.len());
        let mut cursor = 0;
        for (range, index) in merged {
            out.push_str(&text[cursor..range.start]);
            out.push_str("[REDACTED:");
            out.push_str(&self.rules[index].id);
            out.push(']');
            cursor = range.end;
        }
        out.push_str(&text[cursor..]);
        Cow::Owned(out)
    }

    /// gitleaks' prefilter: a rule runs only if one of its keywords occurs in the
    /// lower-cased text or it has no keywords.
    fn active_rules(&self, text: &str) -> Vec<bool> {
        let mut active: Vec<bool> = self.rules.iter().map(|r| r.keywords.is_empty()).collect();
        for m in self.keywords.find_overlapping_iter(&lower(text)) {
            active[self.keyword_rule[m.pattern().as_usize()]] = true;
        }
        active
    }

    /// gitleaks semantics: the configured secret group, else the first non-empty group,
    /// else the whole match. Empty secrets are ignored.
    fn secret_range(
        &self,
        rule: &Rule,
        caps: &Captures<'_>,
        lines: &mut LineIndex<'_>,
        line_cache: &mut HashMap<(usize, usize, usize), bool>,
    ) -> Option<Range<usize>> {
        let whole = caps.get(0)?;
        let secret = if rule.secret_group > 0 {
            caps.get(rule.secret_group)?
        } else {
            (1..caps.len())
                .filter_map(|g| caps.get(g))
                .find(|m| !m.as_str().is_empty())
                .unwrap_or(whole)
        };
        if secret.as_str().is_empty() {
            return None;
        }
        if let Some(threshold) = rule.entropy
            && shannon_entropy(secret.as_str()) <= threshold
        {
            return None;
        }
        let allowed = rule
            .allowlists
            .iter()
            .chain(rule.global.iter())
            .any(|a| a.allows(secret, whole, lines, line_cache));
        (!allowed).then(|| secret.range())
    }
}

struct LineIndex<'a> {
    text: &'a str,
    newlines: Option<Vec<usize>>,
}

impl<'a> LineIndex<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            text,
            newlines: None,
        }
    }

    fn bounds(&mut self, range: Range<usize>) -> (usize, usize) {
        let newlines = self.newlines.get_or_insert_with(|| {
            self.text
                .as_bytes()
                .iter()
                .enumerate()
                .filter_map(|(i, &b)| (b == b'\n').then_some(i))
                .collect()
        });
        let si = newlines.partition_point(|&p| p < range.start);
        let start = if si == 0 { 0 } else { newlines[si - 1] + 1 };
        let ei = newlines.partition_point(|&p| p < range.end);
        let end = if ei == newlines.len() {
            self.text.len()
        } else {
            newlines[ei]
        };
        (start, end)
    }
}

struct Rule {
    id: String,
    regex: Regex,
    keywords: Vec<String>,
    entropy: Option<f64>,
    secret_group: usize,
    allowlists: Vec<Allowlist>,
    /// The global allowlist of the rule's own file, shared by its rules.
    global: Arc<[Allowlist]>,
}

impl Rule {
    fn new(
        def: RuleDef,
        regex: Regex,
        global: Arc<[Allowlist]>,
        next_allowlist_id: &mut usize,
    ) -> Result<Self, RedactError> {
        let allowlists = def
            .allowlists
            .into_iter()
            .map(|a| {
                let id = *next_allowlist_id;
                *next_allowlist_id += 1;
                Allowlist::new(a, &def.id, id)
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            keywords: def.keywords.iter().map(|k| lower(k)).collect(),
            id: def.id,
            regex,
            entropy: def.entropy.filter(|e| *e > 0.0),
            secret_group: def.secret_group,
            allowlists,
            global,
        })
    }
}

#[derive(Clone, Copy)]
enum Target {
    Secret,
    Match,
    Line,
}

struct Allowlist {
    cache_id: usize,
    regexes: Vec<Regex>,
    target: Target,
    stopwords: Vec<String>,
    all_must_match: bool,
    /// An `AND` allowlist that also constrains `paths` or `commits` can never match raw text.
    impossible: bool,
}

impl Allowlist {
    fn new(def: AllowlistDef, owner: &str, cache_id: usize) -> Result<Self, RedactError> {
        let regexes = def
            .regexes
            .iter()
            .map(|p| {
                compile(p).map_err(|source| RedactError::Regex {
                    rule: format!("{owner} allowlist"),
                    source,
                })
            })
            .collect::<Result<_, _>>()?;
        let target = match def.regex_target.as_deref() {
            Some("match") => Target::Match,
            Some("line") => Target::Line,
            _ => Target::Secret,
        };
        let all_must_match = def.condition.is_some_and(|c| c.eq_ignore_ascii_case("and"));
        let impossible = all_must_match && (!def.paths.is_empty() || !def.commits.is_empty());
        Ok(Self {
            cache_id,
            regexes,
            target,
            stopwords: def.stopwords.iter().map(|w| lower(w)).collect(),
            all_must_match,
            impossible,
        })
    }

    fn allows(
        &self,
        secret: Match<'_>,
        whole: Match<'_>,
        lines: &mut LineIndex<'_>,
        line_cache: &mut HashMap<(usize, usize, usize), bool>,
    ) -> bool {
        if self.impossible || (self.regexes.is_empty() && self.stopwords.is_empty()) {
            return false;
        }
        if !self.stopwords.is_empty() {
            let secret_lower = lower(secret.as_str());
            let stopword_hit = self
                .stopwords
                .iter()
                .any(|w| secret_lower.contains(w.as_str()));
            if !self.all_must_match && stopword_hit {
                return true;
            }
            if self.all_must_match && !stopword_hit {
                return false;
            }
        }
        if self.regexes.is_empty() {
            return self.all_must_match;
        }
        match self.target {
            Target::Secret => self.regexes.iter().any(|r| r.is_match(secret.as_str())),
            Target::Match => self.regexes.iter().any(|r| r.is_match(whole.as_str())),
            Target::Line => {
                let (ls, le) = lines.bounds(whole.range());
                *line_cache
                    .entry((self.cache_id, ls, le))
                    .or_insert_with(|| {
                        let line = &lines.text[ls..le];
                        self.regexes.iter().any(|r| r.is_match(line))
                    })
            }
        }
    }
}

#[derive(Deserialize)]
struct RuleFile {
    #[serde(default)]
    allowlist: Option<AllowlistDef>,
    #[serde(default)]
    rules: Vec<RuleDef>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct RuleDef {
    id: String,
    regex: Option<String>,
    #[serde(default)]
    keywords: Vec<String>,
    entropy: Option<f64>,
    #[serde(default)]
    secret_group: usize,
    path: Option<String>,
    #[serde(default)]
    allowlists: Vec<AllowlistDef>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct AllowlistDef {
    #[serde(default)]
    regexes: Vec<String>,
    regex_target: Option<String>,
    #[serde(default)]
    stopwords: Vec<String>,
    #[serde(default)]
    paths: Vec<String>,
    #[serde(default)]
    commits: Vec<String>,
    condition: Option<String>,
}

/// The ids of our command-line rules (`sniff.toml`), in file order.
pub fn ids() -> Result<Vec<String>, RedactError> {
    let sniff = parse("rules/sniff.toml", SNIFF_RULES)?;
    Ok(sniff.rules.into_iter().map(|r| r.id).collect())
}

fn parse(file: &'static str, text: &str) -> Result<RuleFile, RedactError> {
    toml::from_str(text).map_err(|source| RedactError::Parse { file, source })
}

fn compile(pattern: &str) -> Result<Regex, regex::Error> {
    RegexBuilder::new(&from_re2(pattern))
        .size_limit(REGEX_SIZE_LIMIT)
        .build()
}

/// gitleaks patterns are Go (RE2) syntax. Two differences matter to the Rust `regex`
/// crate, so they are translated:
/// - a `{` that does not start a valid `{n}`, `{n,}` or `{n,m}` repetition is a literal
///   (e.g. `{{`, `${`); the crate rejects those, so they are escaped;
/// - `\w`, `\d`, `\s`, `\b` and their negations are ASCII-only in RE2 but Unicode in the
///   crate; they become the RE2 sets, which also keeps the compiled rules small
///   (about 16 MiB, against about 550 MiB with the Unicode sets).
///
/// Only one bracket level is tracked: inside a class, RE2 nests nothing but POSIX classes,
/// which are copied as they are.
///
/// Everything else is the same syntax.
fn from_re2(pattern: &str) -> Cow<'_, str> {
    let mut out = String::with_capacity(pattern.len() + 8);
    let mut changed = false;
    let mut in_class = false;
    let mut chars = pattern.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        match c {
            '\\' => {
                let Some((_, escaped)) = chars.next() else {
                    out.push(c);
                    continue;
                };
                match ascii_perl_class(escaped, in_class) {
                    Some(set) => {
                        out.push_str(set);
                        changed = true;
                    }
                    None => {
                        out.push(c);
                        out.push(escaped);
                    }
                }
                continue;
            }
            '[' if !in_class => {
                in_class = true;
                out.push(c);
                // A `]` right after `[` or `[^` is a literal, not the end of the class.
                if let Some(&(_, '^')) = chars.peek() {
                    out.push('^');
                    chars.next();
                }
                if let Some(&(_, ']')) = chars.peek() {
                    out.push(']');
                    chars.next();
                }
                continue;
            }
            // A POSIX class such as `[:alnum:]` is the only bracket RE2 nests in a class.
            '[' if in_class && pattern[i + 1..].starts_with(':') => {
                if let Some(len) = pattern[i..].find(":]") {
                    let posix = &pattern[i..i + len + 2];
                    out.push_str(posix);
                    for _ in posix.chars().skip(1) {
                        chars.next();
                    }
                    continue;
                }
            }
            ']' if in_class => in_class = false,
            '{' if !in_class && !is_repetition(&pattern.as_bytes()[i + 1..]) => {
                out.push_str("\\{");
                changed = true;
                continue;
            }
            _ => {}
        }
        out.push(c);
    }
    if changed {
        Cow::Owned(out)
    } else {
        Cow::Borrowed(pattern)
    }
}

/// RE2's ASCII meaning of a Perl class escape `\<c>`. The sets are bracket classes, which
/// the crate also takes nested inside a class; word boundaries exist only outside one.
fn ascii_perl_class(c: char, in_class: bool) -> Option<&'static str> {
    Some(match c {
        'w' => "[0-9A-Za-z_]",
        'W' => "[^0-9A-Za-z_]",
        'd' => "[0-9]",
        'D' => "[^0-9]",
        's' => r"[\t\n\x0C\r ]",
        'S' => r"[^\t\n\x0C\r ]",
        'b' if !in_class => r"(?-u:\b)",
        'B' if !in_class => r"(?-u:\B)",
        _ => return None,
    })
}

fn is_repetition(rest: &[u8]) -> bool {
    let digits = |s: &[u8]| s.iter().take_while(|b| b.is_ascii_digit()).count();
    let n = digits(rest);
    if n == 0 {
        return false;
    }
    match rest.get(n) {
        Some(b'}') => true,
        Some(b',') => {
            let m = digits(&rest[n + 1..]);
            rest.get(n + 1 + m) == Some(&b'}')
        }
        _ => false,
    }
}

/// Lower case by Unicode's one-to-one mapping, as Go's `strings.ToLower`: U+212A becomes
/// `k` and U+0130 `i`. `str::to_lowercase` differs: it turns U+0130 into two characters and
/// reads a final sigma by its context.
fn lower(text: &str) -> String {
    text.chars()
        .map(|c| c.to_lowercase().next().unwrap_or(c))
        .collect()
}

/// Shannon entropy as gitleaks computes it: character frequencies over the byte length.
fn shannon_entropy(data: &str) -> f64 {
    if data.is_empty() {
        return 0.0;
    }
    let mut counts = std::collections::HashMap::new();
    for c in data.chars() {
        *counts.entry(c).or_insert(0usize) += 1;
    }
    let inv_len = 1.0 / data.len() as f64;
    counts
        .values()
        .map(|&n| {
            let p = n as f64 * inv_len;
            -p * p.log2()
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::{from_re2, lower};

    #[test]
    fn lowers_one_character_for_one() {
        assert_eq!(lower("\u{212A}EY \u{130}D"), "key id");
        assert_eq!(lower("ΣΑΣ"), "σασ");
    }

    #[test]
    fn re2_syntax_becomes_the_crates() {
        let cases = [
            (r"\bkey\B", r"(?-u:\b)key(?-u:\B)"),
            (r"[\w.-]\d\S", r"[[0-9A-Za-z_].-][0-9][^\t\n\x0C\r ]"),
            (
                r"pat[[:alnum:]\w]{14}\b",
                r"pat[[:alnum:][0-9A-Za-z_]]{14}(?-u:\b)",
            ),
            (r"${x}{2}[{]", r"$\{x}{2}[{]"),
            (r"\\w", r"\\w"),
        ];
        for (re2, want) in cases {
            assert_eq!(from_re2(re2), want, "{re2}");
        }
    }
}
