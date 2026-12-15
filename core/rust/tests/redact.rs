//! The shared redaction cases (`contract/rules/cases.json`), which the Go loader runs
//! too. Secrets are generated here, so none is committed.

use std::collections::BTreeMap;

use safehouse_core::redact::{INPUT_LIMIT_MARKER, MAX_INPUT_BYTES, Redactor, ids};
use serde::Deserialize;

#[derive(Deserialize)]
struct Cases {
    rule_count: usize,
    fill: BTreeMap<String, Fill>,
    redacted: Vec<(String, String)>,
    exact: Vec<(String, String)>,
    unchanged: Vec<String>,
}

#[derive(Deserialize)]
struct Fill {
    #[serde(default)]
    prefix: String,
    alphabet: String,
    length: usize,
}

const ALNUM: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";

/// A fixed-seed xorshift: the same secrets on every run, without a rand dependency.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

fn mask(text: &str) -> String {
    let marker = regex::Regex::new(r"\[REDACTED:[^\]]*\]").unwrap();
    marker.replace_all(text, "[R]").into_owned()
}

#[test]
fn shared_cases() {
    let cases: Cases =
        serde_json::from_str(include_str!("../../contract/rules/cases.json")).unwrap();
    let redactor = Redactor::load().unwrap();
    assert_eq!(redactor.rule_count(), cases.rule_count);
    let cmd_ids = ids().unwrap();
    assert_eq!(cmd_ids.len(), 10);
    assert_eq!(cmd_ids[0], "argv-secret-flag");

    let mut rng = Rng(0x5eed_1234_abcd_0001);
    let fills: Vec<(String, String)> = cases
        .fill
        .iter()
        .map(|(name, f)| {
            let alphabet = if f.alphabet == "alnum" {
                ALNUM
            } else {
                &f.alphabet
            };
            let alphabet = alphabet.as_bytes();
            let mut value = f.prefix.clone();
            for _ in 0..f.length {
                value.push(alphabet[rng.below(alphabet.len())] as char);
            }
            (format!("{{{name}}}"), value)
        })
        .collect();

    // Every case runs, as in Go and Lean, so one run shows every failing case.
    let mut failed = Vec::new();
    for (template, want_tmpl) in &cases.redacted {
        let input = fills
            .iter()
            .fold(template.clone(), |s, (k, v)| s.replace(k, v));
        let want = fills
            .iter()
            .fold(want_tmpl.clone(), |s, (k, v)| s.replace(k, v));
        let got = mask(&redactor.text(&input));
        if got != want {
            failed.push(format!("{template}:\n got {got}\nwant {want}"));
        }
    }
    for (input, want) in &cases.exact {
        let got = redactor.text(input);
        if got != want.as_str() {
            failed.push(format!("{input}:\n got {got}\nwant {want}"));
        }
    }
    for raw in &cases.unchanged {
        let input = fills.iter().fold(raw.clone(), |s, (k, v)| s.replace(k, v));
        let got = redactor.text(&input);
        if got != input.as_str() {
            failed.push(format!("changed an ordinary line: {input} -> {got}"));
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn input_limit_fails_closed() {
    let redactor = Redactor::load().unwrap();
    let flag = concat!(" --", "password", "=");
    let suffix = format!("{flag}demo");
    let mut at_limit = "a".repeat(MAX_INPUT_BYTES - suffix.len());
    at_limit.push_str(&suffix);
    assert_eq!(at_limit.len(), MAX_INPUT_BYTES);
    let got = redactor.text(&at_limit);
    assert!(got.ends_with(&format!("{flag}[REDACTED:argv-secret-flag]")));

    let over_limit = "a".repeat(MAX_INPUT_BYTES + 1);
    assert_eq!(redactor.text(&over_limit), INPUT_LIMIT_MARKER);
}

#[test]
fn line_allowlist_cache_and_boundaries() {
    let redactor = Redactor::load().unwrap();
    let mut rng = Rng(0x1337_4242_abcd_0001);
    let alphabet = ALNUM.as_bytes();
    let mut tok = String::with_capacity(28);
    for _ in 0..28 {
        tok.push(alphabet[rng.below(alphabet.len())] as char);
    }
    let entry = format!(r#" auth: "{tok}""#);
    const REPS: usize = 200;
    let mut line1 = String::from("--mount=type=secret,id=s");
    let mut line2 = String::new();
    for _ in 0..REPS {
        line1.push_str(&entry);
        line2.push_str(&entry);
    }
    let input = format!("{line1}\n{line2}");
    let out = redactor.text(&input);
    let parts: Vec<&str> = out.split('\n').collect();
    assert_eq!(parts.len(), 2);
    assert_eq!(parts[0], line1);
    assert!(!parts[1].contains(&tok));
    assert_eq!(parts[1].matches("[REDACTED:generic-api-key]").count(), REPS);
}

#[test]
fn long_quoted_and_unquoted_secrets_redact_cleanly() {
    let redactor = Redactor::load().unwrap();
    let long_val = "x".repeat(2048);
    let pw_prefix = concat!("--", "password", "=");
    let quoted_in = format!("cmd {pw_prefix}\"{long_val}\" --ok");
    let quoted_want = format!("cmd {pw_prefix}\"[REDACTED:argv-secret-flag]\" --ok");
    assert_eq!(redactor.text(&quoted_in), quoted_want);

    let env_prefix = concat!("export API_", "TOKEN", "=");
    let unquoted_in = format!("{env_prefix}{long_val} && echo ok");
    let unquoted_want = format!("{env_prefix}[REDACTED:env-secret-assignment] && echo ok");
    assert_eq!(redactor.text(&unquoted_in), unquoted_want);

    let auth_hdr = concat!("Authorization", ": ");
    let long_auth = format!("curl -H '{auth_hdr}Bearer {long_val}' https://example.com");
    assert_eq!(
        redactor.text(&long_auth),
        format!("curl -H '{auth_hdr}[REDACTED:auth-header]' https://example.com")
    );
    let q_param = concat!("?access_", "token=");
    let long_query = format!("https://example.com/v1{q_param}{long_val}&ok=1");
    assert_eq!(
        redactor.text(&long_query),
        format!("https://example.com/v1{q_param}[REDACTED:url-query-secret]&ok=1")
    );
    let my_prefix = concat!("mysql", " -u root ", "-p");
    let long_mysql = format!("{my_prefix}\"{long_val}\" shop");
    assert_eq!(
        redactor.text(&long_mysql),
        format!("{my_prefix}\"[REDACTED:mysql-password-arg]\" shop")
    );
    let many_aws_flags = format!("aws{} --output text", " --flag".repeat(40));
    assert_eq!(redactor.text(&many_aws_flags), many_aws_flags);
    let many_aws_stages = format!(
        "aws{} configure{} set{} region us-east-1",
        " --flag".repeat(30),
        " --flag".repeat(30),
        " --flag".repeat(30)
    );
    assert_eq!(redactor.text(&many_aws_stages), many_aws_stages);
    let curl_u = concat!("curl ", "-u ");
    let no_colon_curl = format!("{curl_u}{} https://example.com", "a".repeat(4096));
    assert_eq!(redactor.text(&no_colon_curl), no_colon_curl);
    let no_colon_ansi_curl = format!("{curl_u}{} https://example.com", "$'a'".repeat(1000));
    assert_eq!(redactor.text(&no_colon_ansi_curl), no_colon_ansi_curl);
}

#[test]
fn exact_rule_id_regressions() {
    let redactor = Redactor::load().unwrap();
    let mut rng = Rng(0x7777_9999_abcd_0001);
    let mut make = |alpha: &[u8], n: usize| -> String {
        let mut s = String::with_capacity(n);
        for _ in 0..n {
            s.push(alpha[rng.below(alpha.len())] as char);
        }
        s
    };
    let letters = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
    let alnum = ALNUM.as_bytes();
    let vault_tok = format!(
        "{}{}{}",
        concat!("hvs", "."),
        make(letters, 24),
        make(alnum, 72)
    );
    assert_eq!(
        redactor.text(&format!("echo {vault_tok}")),
        "echo [REDACTED:vault-service-token]"
    );
    let ant_key = format!("{}{}AA", concat!("sk-ant", "-api03-"), make(alnum, 93));
    assert_eq!(
        redactor.text(&format!("echo $(cmd {ant_key})")),
        "echo $(cmd [REDACTED:anthropic-api-key])"
    );
    let pw = format!("P4ss-{}", make(alnum, 10));
    let sp_prefix = concat!("sshpass", " ", "-p ");
    assert_eq!(
        redactor.text(&format!("{sp_prefix}{pw} ssh -p 2222 host")),
        format!("{sp_prefix}[REDACTED:sshpass-arg] ssh -p 2222 host")
    );
    let curl_user = concat!("curl ", "-u ");
    assert_eq!(
        redactor.text(&format!("{curl_user}alice:x{pw} https://example.com")),
        format!("{curl_user}[REDACTED:curl-auth-user] https://example.com")
    );
    let pw2 = format!("P4ss-{}", make(alnum, 10));
    let curl_proxy = concat!("curl ", "-U ");
    let u_flag = concat!(" ", "-u ");
    let multi_curl = format!(
        "{curl_proxy}{}{pw}{u_flag}{}{pw2} https://example.com",
        concat!("proxy", ":"),
        concat!("alice", ":")
    );
    assert_eq!(
        redactor.text(&multi_curl),
        format!(
            "{curl_proxy}[REDACTED:curl-auth-user]{u_flag}[REDACTED:curl-auth-user] https://example.com"
        )
    );
    let pg_prefix = concat!("psql postgres://app", ":");
    assert_eq!(
        redactor.text(&format!("{pg_prefix}pa#{pw}@db/shop")),
        format!("{pg_prefix}[REDACTED:url-userinfo-password]@db/shop")
    );
    let auth_hdr = concat!("Authorization", ": ");
    assert_eq!(
        redactor.text(&format!("{auth_hdr}Bearer 7|{pw}")),
        format!("{auth_hdr}[REDACTED:auth-header]")
    );
}
