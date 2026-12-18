//! The Lean tests check the same fixtures and read the same `contract/cases/schemas.json`.

use std::collections::BTreeMap;
use std::path::Path;

use safehouse_core::attention::{
    AttentionItem, AttentionPage, AttentionRequest, CLOSED_ITEM_DAYS, EntityKind, PAGE_MAX_BYTES,
    StatusId, Tier, page_bound_error,
};
use safehouse_core::logcap;
use safehouse_core::ocsf::{Metadata, OCSF_VERSION, Product, Remediation, SeverityId, label};
use safehouse_core::schema::{self, Schema};
use safehouse_core::status::{
    BatchStatus, CONTRACT_VERSION, DaemonStatus, FixtureRecall, LABEL_NONE, RuleCount, Signal,
    SignalUnit, coverage_reason, fixture_recall_error, rule_findings_metric,
};
use safehouse_core::unix_peer::MAX_SOCKET_PATH_BYTES;
use serde::Deserialize;
use serde_json::Value;

/// `contract/cases/schemas.json`: what every fixture must match, and per schema the
/// documents it must accept and refuse.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SchemaCases {
    prefixes: Vec<Prefix>,
    schemas: BTreeMap<String, Cases>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prefix {
    prefix: String,
    schemas: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Cases {
    accept: Vec<Case>,
    refuse: Vec<Case>,
}

/// One document, inline or as a file under `fixtures/`. A refused case may name the path
/// the schema refuses at, or the words of the coverage / fixture_recall clause when the
/// schema accepts it and only that clause refuses it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    reason: String,
    doc: Option<Value>,
    fixture: Option<String>,
    at: Option<String>,
    coverage: Option<String>,
    fixture_recall: Option<String>,
}

impl Case {
    fn document(&self) -> Value {
        match (&self.doc, &self.fixture) {
            (Some(doc), None) => doc.clone(),
            (None, Some(name)) => read_fixture(name),
            _ => panic!("{:?}: a case holds a doc or names a fixture", self.reason),
        }
    }
}

fn schema_cases() -> SchemaCases {
    serde_json::from_str(include_str!("../../contract/cases/schemas.json")).unwrap()
}

/// The schema a path under `contract/` names.
fn schema_at(path: &str) -> Schema {
    match path {
        "schemas/status.schema.json" => Schema::Status,
        "schemas/batch-status.schema.json" => Schema::BatchStatus,
        "schemas/healthz.schema.json" => Schema::Healthz,
        "schemas/manifest.schema.json" => Schema::Manifest,
        "schemas/error.schema.json" => Schema::Error,
        "schemas/page.schema.json" => Schema::Page,
        "schemas/attention.schema.json" => Schema::Attention,
        "schemas/attention-request.schema.json" => Schema::AttentionRequest,
        "schemas/runs.schema.json" => Schema::Runs,
        "schemas/finding.schema.json" => Schema::Finding,
        "schemas/process.schema.json" => Schema::Process,
        "ocsf/detection_finding.schema.json" => Schema::OcsfDetectionFinding,
        _ => panic!("{path}: no schema of that name in the crate"),
    }
}

fn contract_dir() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../contract"))
}

fn read_fixture(name: &str) -> Value {
    let text = std::fs::read_to_string(contract_dir().join("fixtures").join(name)).unwrap();
    if name.ends_with(".toml") {
        let doc: toml::Value = toml::from_str(&text).unwrap();
        serde_json::to_value(doc).unwrap()
    } else {
        serde_json::from_str(&text).unwrap()
    }
}

/// The coverage clause on a daemon or batch status; other documents have no coverage.
fn coverage_error(schema: Schema, doc: &Value) -> Option<String> {
    match schema {
        Schema::Status => serde_json::from_value::<DaemonStatus>(doc.clone())
            .unwrap()
            .coverage_error(),
        Schema::BatchStatus => serde_json::from_value::<BatchStatus>(doc.clone())
            .unwrap()
            .coverage_error(),
        _ => None,
    }
}

/// Value-free fixture-recall check for the conformance runner: names only the row index
/// and the clause broken, never a rule string or count from the checked document.
fn fixture_recall_problem(rows: &[FixtureRecall]) -> Option<String> {
    let mut seen: std::collections::HashSet<&str> =
        std::collections::HashSet::with_capacity(rows.len());
    for (i, row) in rows.iter().enumerate() {
        if !seen.insert(row.rule.as_str()) {
            return Some(format!("at /fixture_recall/{i}: rule is listed twice"));
        }
        if row.fixtures == 0 {
            return Some(format!(
                "at /fixture_recall/{i}: fixtures must be at least 1"
            ));
        }
        if row.fired > row.fixtures {
            return Some(format!("at /fixture_recall/{i}: fired exceeds fixtures"));
        }
    }
    None
}

fn fixture_recall_problem_for_schema(schema: Schema, doc: &Value) -> Option<String> {
    let rows = match schema {
        Schema::Status => match serde_json::from_value::<DaemonStatus>(doc.clone()) {
            Ok(s) => s.fixture_recall,
            Err(_) => return Some("unreadable".into()),
        },
        Schema::BatchStatus => match serde_json::from_value::<BatchStatus>(doc.clone()) {
            Ok(s) => s.fixture_recall,
            Err(_) => return Some("unreadable".into()),
        },
        _ => return None,
    };
    rows.as_deref().and_then(fixture_recall_problem)
}

/// The fixture-recall clause on a daemon or batch status; other documents have none.
fn fixture_recall_check(schema: Schema, doc: &Value) -> Option<String> {
    match schema {
        Schema::Status => serde_json::from_value::<DaemonStatus>(doc.clone())
            .unwrap()
            .fixture_recall_error(),
        Schema::BatchStatus => serde_json::from_value::<BatchStatus>(doc.clone())
            .unwrap()
            .fixture_recall_error(),
        _ => None,
    }
}

/// The conformance runner (`contract/conform.sh` runs these tests): every file in `dir`
/// matches the schemas its name's prefix names in `cases/schemas.json`. Returns how many it
/// checked and one line per problem, the file, the path in it and the keyword that refused
/// it, never a value, so a report on a module's real output carries no captured data. The
/// Lean suite runs the same checks with its own validator.
fn conform(dir: &Path) -> (usize, Vec<String>) {
    let cases = schema_cases();
    let mut checked = 0;
    let mut problems = Vec::new();
    let mut names: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(Result::unwrap)
        .collect();
    names.sort_by_key(std::fs::DirEntry::file_name);
    for entry in names {
        let name = entry.file_name().into_string().unwrap();
        if entry.file_type().unwrap().is_dir() || name.ends_with(".txt") {
            continue; // invalid/ is named by the cases; Prometheus text has no JSON Schema
        }
        let Some(prefix) = cases.prefixes.iter().find(|p| name.starts_with(&p.prefix)) else {
            problems.push(format!("{name}: no schema for this file name"));
            continue;
        };
        let text = std::fs::read_to_string(entry.path()).unwrap_or_default();
        let doc = if name.ends_with(".toml") {
            toml::from_str::<toml::Value>(&text)
                .ok()
                .and_then(|v| serde_json::to_value(v).ok())
        } else {
            serde_json::from_str::<Value>(&text).ok()
        };
        let Some(doc) = doc else {
            problems.push(format!("{name}: not JSON or TOML"));
            continue;
        };
        for path in &prefix.schemas {
            let schema = schema_at(path);
            let shapes = schema::error_shapes(schema, &doc);
            if shapes.is_empty() {
                if let Some(e) = coverage_error(schema, &doc) {
                    problems.push(format!("{name}: coverage: {e}"));
                }
                if let Some(e) = fixture_recall_problem_for_schema(schema, &doc) {
                    problems.push(format!("{name}: fixture_recall: {e}"));
                }
            }
            problems.extend(
                shapes
                    .into_iter()
                    .map(|s| format!("{name} against {path}: {s}")),
            );
        }
        checked += 1;
    }
    (checked, problems)
}

#[test]
fn every_fixture_matches_its_schema() {
    let (checked, problems) = conform(&contract_dir().join("fixtures"));
    assert!(problems.is_empty(), "{problems:#?}");
    assert!(
        checked >= 20,
        "checked {checked} fixtures, want at least 20"
    );
}

/// The read outputs in `SAFEHOUSE_CONFORM_DIR`, each named with its schema's prefix, such
/// as `status-<module>.json`. Without it, nothing to check.
#[test]
fn conform_outputs() {
    let Some(dir) = std::env::var_os("SAFEHOUSE_CONFORM_DIR") else {
        eprintln!("SAFEHOUSE_CONFORM_DIR is not set");
        return;
    };
    let (checked, problems) = conform(Path::new(&dir));
    assert!(problems.is_empty(), "{problems:#?}");
    assert!(checked > 0, "no output to check");
    eprintln!("checked {checked} outputs, 0 problems");
}

/// Every fixture copied into a directory of its own, removed when dropped.
struct Copy(std::path::PathBuf);

impl Copy {
    fn of_fixtures(test: &str) -> Copy {
        let dir =
            std::env::temp_dir().join(format!("safehouse-conform-{}-{test}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for entry in std::fs::read_dir(contract_dir().join("fixtures")).unwrap() {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_file() {
                std::fs::copy(entry.path(), dir.join(entry.file_name())).unwrap();
            }
        }
        Copy(dir)
    }

    /// Checks the copies pass, plants one change in `file` (`Some` sets the value at
    /// `pointer`, `None` deletes it), checks the runner refuses only that file with one
    /// problem holding `want`, then restores the file and checks they pass again.
    fn plant_and_restore(&self, file: &str, pointer: &str, value: Option<Value>, want: &str) {
        let path = self.0.join(file);
        let original = std::fs::read_to_string(&path).unwrap();
        assert_eq!(conform(&self.0).1, Vec::<String>::new(), "before the plant");
        let mut doc: Value = serde_json::from_str(&original).unwrap();
        let (parent, key) = pointer.rsplit_once('/').unwrap();
        let at = doc
            .pointer_mut(parent)
            .unwrap_or_else(|| panic!("{file}: no {pointer}"));
        match (value, at) {
            (Some(v), Value::Array(a)) => a[key.parse::<usize>().unwrap()] = v,
            (Some(v), Value::Object(o)) => {
                assert!(
                    o.insert(key.to_string(), v).is_some(),
                    "{file}: no {pointer}"
                )
            }
            (None, Value::Object(o)) => assert!(o.remove(key).is_some(), "{file}: no {pointer}"),
            _ => panic!("{file}: no {pointer}"),
        }
        std::fs::write(&path, doc.to_string()).unwrap();
        let problems = conform(&self.0).1;
        assert!(
            problems.iter().all(|p| p.starts_with(&format!("{file} "))),
            "{file} {pointer}: {problems:#?}"
        );
        assert!(
            problems.iter().any(|p| p.contains(want)),
            "{file} {pointer}: {problems:#?}, want {want}"
        );
        std::fs::write(&path, original).unwrap();
        assert_eq!(
            conform(&self.0).1,
            Vec::<String>::new(),
            "after the restore"
        );
    }
}

impl Drop for Copy {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A time the pattern takes and the calendar does not: only `format` refuses it.
#[test]
fn conform_fails_on_a_planted_bad_time() {
    let copy = Copy::of_fixtures("time");
    for (file, pointer, value) in [
        (
            "attention-persist-watch.json",
            "/items/0/first_seen",
            "2099-02-30T09:00:00Z",
        ),
        ("status-sniffer.json", "/since", "2099-13-01T00:00:00Z"),
        (
            "batch-status-pkg-guard.json",
            "/last_run/started",
            "2099-01-02T24:00:00Z",
        ),
        ("runs-mop.json", "/runs/0/started", "2099-01-02T10:60:00Z"),
        (
            "process-sniffer.json",
            "/events/0/time_dt",
            "2099-02-30T10:00:00Z",
        ),
    ] {
        copy.plant_and_restore(
            file,
            pointer,
            Some(value.into()),
            &format!("at {pointer}: format"),
        );
    }
}

/// The fields an incident reader walks to an anchor: without one, no launch matches.
#[test]
fn conform_fails_on_a_process_without_its_anchor_fields() {
    let copy = Copy::of_fixtures("anchor");
    for (pointer, value) in [
        ("/events/0/process/uid", None),
        ("/events/0/process/pid", None),
        ("/events/0/device/boot_uid", None),
        ("/events/0/process", None),
        ("/events/0/activity_id", Some(Value::from(3))),
        ("/events/0/process/session/uid", Some(Value::from("s-4100"))),
        (
            "/events/0/process/parent_process/uid",
            Some(Value::from(4200)),
        ),
    ] {
        copy.plant_and_restore("process-sniffer.json", pointer, value, "at /events");
    }
}

/// Conformance reports for `fixture_recall` violations never quote the row's `rule` value
/// or counts, matching `contract/README.md` and `contract/conform.sh`.
#[test]
fn conform_fixture_recall_errors_never_leak_values() {
    use serde_json::json;

    let dir = std::env::temp_dir().join(format!(
        "safehouse-conform-{}-recall-noleak",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let _guard = Copy(dir.clone());

    let canary_over = "CANARY_RULE_OVER_918273645";
    let canary_dup = "CANARY_RULE_DUP_918273645";
    let canary_zero = "CANARY_RULE_ZERO_918273645";

    let mut status_doc = read_fixture("status-sniffer.json");
    status_doc["fixture_recall"] = json!([
        {"rule": canary_over, "fired": 99, "fixtures": 42}
    ]);
    std::fs::write(
        dir.join("status-recall-noleak.json"),
        status_doc.to_string(),
    )
    .unwrap();

    let mut batch_doc = read_fixture("batch-status-pkg-guard.json");
    batch_doc["fixture_recall"] = json!([
        {"rule": canary_dup, "fired": 11, "fixtures": 22},
        {"rule": canary_dup, "fired": 33, "fixtures": 44}
    ]);
    std::fs::write(
        dir.join("batch-status-recall-noleak.json"),
        batch_doc.to_string(),
    )
    .unwrap();

    let (checked, problems) = conform(&dir);
    assert_eq!(checked, 2);
    assert_eq!(problems.len(), 2, "{problems:#?}");
    assert!(
        problems
            .iter()
            .any(|p| p.contains("status-recall-noleak.json")
                && p.contains("at /fixture_recall/0: fired exceeds fixtures")),
        "{problems:#?}"
    );
    assert!(
        problems
            .iter()
            .any(|p| p.contains("batch-status-recall-noleak.json")
                && p.contains("at /fixture_recall/1: rule is listed twice")),
        "{problems:#?}"
    );
    for p in &problems {
        for forbidden in [canary_over, canary_dup, "99", "42", "11", "22", "33", "44"] {
            assert!(
                !p.contains(forbidden),
                "conform problem leaked {forbidden:?}: {p}"
            );
        }
    }

    let zero_row = FixtureRecall {
        rule: canary_zero.into(),
        fired: 0,
        fixtures: 0,
        checked_at: None,
        extra: Default::default(),
    };
    let zero_msg = fixture_recall_problem(std::slice::from_ref(&zero_row)).unwrap();
    assert!(
        zero_msg.contains("at /fixture_recall/0: fixtures must be at least 1"),
        "{zero_msg}"
    );
    assert!(
        !zero_msg.contains(canary_zero),
        "fixture_recall_problem leaked rule: {zero_msg}"
    );
}

/// Every document in `contract/cases/schemas.json` gets the verdict the file gives it.
#[test]
fn schema_cases_hold() {
    for (path, cases) in schema_cases().schemas {
        assert!(
            !cases.accept.is_empty() && !cases.refuse.is_empty(),
            "{path}: a schema has cases to accept and to refuse"
        );
        let schema = schema_at(&path);
        for case in &cases.accept {
            let doc = case.document();
            let reason = &case.reason;
            assert_eq!(schema::check(schema, &doc), None, "{path}: {reason:?}");
            assert_eq!(coverage_error(schema, &doc), None, "{path}: {reason:?}");
            assert_eq!(
                fixture_recall_check(schema, &doc),
                None,
                "{path}: {reason:?}"
            );
        }
        for case in &cases.refuse {
            let doc = case.document();
            let reason = &case.reason;
            let errors = schema::errors(schema, &doc);
            if let Some(want) = &case.coverage {
                assert!(
                    errors.is_empty(),
                    "{path} should leave {reason:?} to the coverage check: {errors:?}"
                );
                let error = coverage_error(schema, &doc);
                assert!(
                    error.as_deref().is_some_and(|e| e.contains(want)),
                    "{path}: coverage check gave {error:?} for {reason:?}, want {want:?}"
                );
                continue;
            }
            if let Some(want) = &case.fixture_recall {
                assert!(
                    errors.is_empty(),
                    "{path} should leave {reason:?} to the fixture_recall check: {errors:?}"
                );
                let error = fixture_recall_check(schema, &doc);
                assert!(
                    error.as_deref().is_some_and(|e| e.contains(want)),
                    "{path}: fixture_recall check gave {error:?} for {reason:?}, want {want:?}"
                );
                continue;
            }
            assert!(!errors.is_empty(), "{path} accepted {reason:?}");
            if let Some(at) = &case.at {
                let at = format!("{at}: ");
                assert!(
                    errors.iter().any(|e| e.starts_with(&at)),
                    "{path} gave {errors:?} for {reason:?}, want a refusal at {at}"
                );
            }
        }
    }
    assert_eq!(
        schema::check(Schema::Error, &serde_json::json!({"message": "x"})).as_deref(),
        Some("/: \"error\" is a required property"),
    );
}

/// The file answers for the whole contract: every schema has its cases and names
/// `CONTRACT_VERSION` in its `$id`, every prefix names a schema that has cases, and every
/// document in `fixtures/invalid/` is a refused case.
#[test]
fn cases_cover_the_contract() {
    let cases = schema_cases();
    let names = |dir: &str| -> Vec<String> {
        std::fs::read_dir(contract_dir().join(dir))
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect()
    };
    for dir in ["schemas", "ocsf"] {
        for name in names(dir) {
            let path = format!("{dir}/{name}");
            assert!(cases.schemas.contains_key(&path), "{path} has no cases");
            if dir == "schemas" {
                let doc: Value = serde_json::from_str(
                    &std::fs::read_to_string(contract_dir().join(&path)).unwrap(),
                )
                .unwrap();
                assert_eq!(
                    doc["$id"],
                    format!("https://safehouse.local/contract/{CONTRACT_VERSION}/{name}"),
                    "{name}"
                );
            }
        }
    }
    for prefix in &cases.prefixes {
        for path in &prefix.schemas {
            assert!(
                cases.schemas.contains_key(path),
                "prefix {} names {path}, which has no cases",
                prefix.prefix
            );
        }
    }
    for name in names("fixtures/invalid") {
        let fixture = format!("invalid/{name}");
        assert!(
            cases
                .schemas
                .values()
                .flat_map(|c| &c.refuse)
                .any(|c| c.fixture.as_ref() == Some(&fixture)),
            "fixtures/{fixture} is not a refused case"
        );
    }
}

fn attention_fixtures() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(contract_dir().join("fixtures"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.starts_with("attention-"))
        .collect();
    names.sort();
    names
}

/// Every attention fixture decodes and re-encodes equal, its unknown keys included, so a
/// reader on these types passes a newer document on without losing a field.
#[test]
fn attention_types_round_trip_the_fixtures() {
    let names = attention_fixtures();
    assert!(names.len() >= 6, "{names:?}");
    for name in names {
        let doc = read_fixture(&name);
        let typed: AttentionPage = serde_json::from_value(doc.clone()).unwrap();
        let back = serde_json::to_value(&typed).unwrap();
        assert!(same(&back, &doc), "{name}: {back}");
        assert_eq!(schema::check(Schema::Attention, &back), None, "{name}");
    }
    let page: AttentionPage =
        serde_json::from_value(read_fixture("attention-unknown-fields.json")).unwrap();
    assert_eq!(page.core_tag.as_deref(), Some("v0.13.0"));
    assert!(page.extra.contains_key("page_note"));
    let item = &page.items[0];
    assert_eq!(item.status_id, Some(StatusId::InProgress));
    assert!(item.extra.contains_key("future_field"));
    let action = item.action.as_ref().unwrap();
    assert!(action.extra.contains_key("hint"));
    let entity = &item.entities.as_ref().unwrap()[0];
    assert_eq!(entity.kind, EntityKind::Process);
    assert!(entity.extra.contains_key("weight"));
    let page: AttentionPage =
        serde_json::from_value(read_fixture("attention-sniffer.json")).unwrap();
    assert_eq!(
        page.items[0].action.as_ref().unwrap().tier,
        Some(Tier::Safe)
    );
    let page: AttentionPage = serde_json::from_value(read_fixture("attention-hub.json")).unwrap();
    let health = page
        .items
        .iter()
        .find(|i| i.uid.starts_with("health-"))
        .unwrap();
    assert!(health.action.is_none());
    let entity = &health.entities.as_ref().unwrap()[0];
    assert_eq!(
        (entity.kind, entity.id.as_str()),
        (EntityKind::Module, "example-guard")
    );

    for doc in [
        read_fixture("request-attention-first.json"),
        read_fixture("request-attention-next.json"),
        serde_json::json!({"cursor": "c2", "limit": 1, "newer": true}),
    ] {
        let typed: AttentionRequest = serde_json::from_value(doc.clone()).unwrap();
        let back = serde_json::to_value(&typed).unwrap();
        assert_eq!(back, doc);
        assert_eq!(schema::check(Schema::AttentionRequest, &back), None);
    }
    let empty = serde_json::to_value(AttentionRequest::default()).unwrap();
    assert_eq!(empty, serde_json::json!({}));
    assert_eq!(schema::check(Schema::AttentionRequest, &empty), None);
}

/// The crate's bound constants match the contract schemas, each bound carries its reason,
/// and `page_bound_error` enforces `PAGE_MAX_BYTES`.
#[test]
fn bounds_equal_the_schema() {
    let schema: Value = serde_json::from_str(
        &std::fs::read_to_string(contract_dir().join("schemas/attention.schema.json")).unwrap(),
    )
    .unwrap();
    let defs = &schema["$defs"];
    assert_eq!(defs["page_max_bytes"]["const"], PAGE_MAX_BYTES);
    assert_eq!(defs["closed_item_days"]["const"], CLOSED_ITEM_DAYS);
    assert_eq!(defs["log_cap_bytes"]["const"], logcap::CAP_BYTES);
    assert_eq!(defs["log_keep_files"]["const"], logcap::KEEP_FILES);
    for name in [
        "page_max_bytes",
        "closed_item_days",
        "log_cap_bytes",
        "log_keep_files",
    ] {
        assert!(
            defs[name]["description"].is_string(),
            "{name} has no reason"
        );
    }
    let manifest: Value = serde_json::from_str(
        &std::fs::read_to_string(contract_dir().join("schemas/manifest.schema.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(
        manifest["properties"]["unix_socket"]["maxLength"],
        MAX_SOCKET_PATH_BYTES
    );

    assert_eq!(page_bound_error(&vec![b' '; PAGE_MAX_BYTES]), None);
    let problem = page_bound_error(&vec![b' '; PAGE_MAX_BYTES + 1]).unwrap();
    assert!(problem.contains("over its bound"), "{problem}");
}

/// The two paged fixtures are one walk: every item once, and the first page's cursor is the
/// request that reads the second.
#[test]
fn paged_fixtures_are_one_walk() {
    let page = |name| -> AttentionPage { serde_json::from_value(read_fixture(name)).unwrap() };
    let first = page("attention-paged-first.json");
    let last = page("attention-paged-last.json");
    let next: AttentionRequest =
        serde_json::from_value(read_fixture("request-attention-next.json")).unwrap();
    assert!(first.next_cursor.is_some());
    assert_eq!(first.next_cursor, next.cursor);
    assert_eq!(last.next_cursor, None);
    let mut uids: Vec<&str> = first
        .items
        .iter()
        .chain(&last.items)
        .map(|i| i.uid.as_str())
        .collect();
    uids.sort_unstable();
    uids.dedup();
    assert_eq!(uids.len(), 3, "{uids:?}");
}

#[test]
fn a_closed_item_leaves_after_the_set_days() {
    let now = chrono::DateTime::parse_from_rfc3339("2099-02-01T00:00:00Z")
        .unwrap()
        .to_utc();
    let at = |days: i64| Some((now - chrono::TimeDelta::days(days)).to_rfc3339());
    let item = |status_id, closed_at, last_seen| AttentionItem {
        status_id,
        closed_at,
        last_seen,
        ..serde_json::from_value(serde_json::json!({"uid": "a", "title": "t", "module": "x"}))
            .unwrap()
    };
    use StatusId::{InProgress, New, Resolved, Suppressed};
    for (name, it, want) in [
        (
            "suppressed past",
            item(Some(Suppressed), at(31), None),
            true,
        ),
        ("resolved past", item(Some(Resolved), at(31), None), true),
        (
            "exactly the days",
            item(Some(Resolved), at(30), None),
            false,
        ),
        ("inside", item(Some(Suppressed), at(1), None), false),
        ("closed_at wins", item(Some(Resolved), at(1), at(90)), false),
        ("last_seen next", item(Some(Resolved), None, at(31)), true),
        ("new", item(Some(New), at(90), at(90)), false),
        ("in progress", item(Some(InProgress), at(90), at(90)), false),
        ("no status", item(None, at(90), at(90)), false),
        ("no time", item(Some(Resolved), None, None), false),
        (
            "a bad time",
            item(Some(Resolved), Some("yesterday".to_owned()), at(90)),
            false,
        ),
    ] {
        assert_eq!(it.expired(now), want, "{name}");
    }
}

/// An action in a fixture names a command its module's manifest fixture declares, with
/// declared params whose values match their patterns. A schema cannot see the manifest.
#[test]
fn fixture_actions_name_declared_commands() {
    let manifests: Vec<Value> = std::fs::read_dir(contract_dir().join("fixtures"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.starts_with("manifest-"))
        .map(|n| read_fixture(&n))
        .collect();
    let mut checked = 0;
    for name in attention_fixtures() {
        let page: AttentionPage = serde_json::from_value(read_fixture(&name)).unwrap();
        for item in page.items {
            let (Some(action), Some(manifest)) = (
                item.action,
                manifests.iter().find(|m| m["name"] == *item.module),
            ) else {
                continue;
            };
            let command = &manifest["commands"][&action.command];
            assert!(
                command.is_object(),
                "{name}: {} declares no command {}",
                item.module,
                action.command
            );
            for (param, value) in action.params.unwrap_or_default() {
                let pattern = &command["params"][&param]["pattern"];
                assert!(
                    pattern.is_string(),
                    "{name}: {} declares no param {param}",
                    action.command
                );
                assert!(
                    jsonschema::is_valid(&serde_json::json!({"pattern": pattern}), &value.into()),
                    "{name}: {param} does not match {pattern}"
                );
            }
            checked += 1;
        }
    }
    assert!(checked >= 3, "checked {checked} actions, want at least 3");
}

/// A daemon that loses most of its input builds `degraded` with the signal's name from
/// the core types, and the status passes the schema and the coverage clause.
#[test]
fn coverage_reason_names_the_signal_over_its_limit() {
    let coverage = vec![
        Signal {
            name: "argv_missing".into(),
            value: Some(0.97),
            limit: 0.01,
            unit: SignalUnit::Ratio,
            extra: Default::default(),
        },
        Signal {
            name: "ring_drops".into(),
            value: Some(0.0),
            limit: 100.0,
            unit: SignalUnit::PerMinute,
            extra: Default::default(),
        },
        Signal {
            name: "store_lag".into(),
            value: None,
            limit: 60.0,
            unit: SignalUnit::Seconds,
            extra: Default::default(),
        },
    ];
    assert_eq!(coverage_reason(&coverage).as_deref(), Some("argv_missing"));
    assert_eq!(coverage_reason(&coverage[1..]), None);
    let mut status: DaemonStatus =
        serde_json::from_value(read_fixture("status-sniffer.json")).unwrap();
    status.coverage = Some(coverage.clone());
    assert!(
        status.coverage_error().is_some(),
        "ok with argv_missing over"
    );
    status.state = safehouse_core::status::DaemonState::Degraded;
    status.reason = coverage_reason(&coverage).map(Some);
    assert_eq!(status.coverage_error(), None);
    let doc = serde_json::to_value(&status).unwrap();
    assert_eq!(schema::check(Schema::Status, &doc), None, "{doc}");
    assert_eq!(doc["coverage"][1]["unit"], "per_minute");
}

/// Rust keeps what the schemas accept: every status and batch status fixture and accepted
/// case decodes into its type and encodes back equal, keeping unknown keys intact.
#[test]
fn status_types_round_trip_fixtures_and_accepted_cases() {
    for name in [
        "status-sniffer.json",
        "status-degraded.json",
        "status-coverage.json",
        "status-recall.json",
    ] {
        let doc = read_fixture(name);
        let typed: DaemonStatus = serde_json::from_value(doc.clone()).unwrap();
        assert!(same(&serde_json::to_value(typed).unwrap(), &doc), "{name}");
    }
    for name in [
        "batch-status-example-batch.json",
        "batch-status-pkg-guard.json",
        "batch-status-stale-index.json",
        "batch-status-recall.json",
    ] {
        let doc = read_fixture(name);
        let typed: BatchStatus = serde_json::from_value(doc.clone()).unwrap();
        assert!(same(&serde_json::to_value(typed).unwrap(), &doc), "{name}");
    }
    let cases = schema_cases().schemas;
    for case in &cases["schemas/status.schema.json"].accept {
        let doc = case.document();
        let typed: DaemonStatus = serde_json::from_value(doc.clone()).unwrap();
        let back = serde_json::to_value(typed).unwrap();
        assert!(same(&back, &doc), "{:?} came back as {back}", case.reason);
    }
    for case in &cases["schemas/batch-status.schema.json"].accept {
        let doc = case.document();
        let typed: BatchStatus = serde_json::from_value(doc.clone()).unwrap();
        let back = serde_json::to_value(typed).unwrap();
        assert!(same(&back, &doc), "{:?} came back as {back}", case.reason);
    }
}

/// The JSON pointers of the objects in a schema that refuse a key they do not name.
fn closed_objects(node: &Value, at: &str, out: &mut Vec<String>) {
    match node {
        Value::Object(map) => {
            if map.get("additionalProperties") == Some(&Value::Bool(false)) {
                out.push(at.to_owned());
            }
            for (key, child) in map {
                closed_objects(child, &format!("{at}/{key}"), out);
            }
        }
        Value::Array(list) => {
            for (i, child) in list.iter().enumerate() {
                closed_objects(child, &format!("{at}/{i}"), out);
            }
        }
        _ => {}
    }
}

/// Unknown keys are kept everywhere but in what a reader runs or serves from a manifest: a
/// command, its param, route and preview, a read and an MCP operation, where a key the
/// reader ignores is a guard it does not apply. A new closed object fails here until it is
/// named with its reason in the contract README's Versioning section.
#[test]
fn only_what_a_reader_acts_on_is_closed() {
    let mut closed = Vec::new();
    for entry in std::fs::read_dir(contract_dir().join("schemas")).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_str().unwrap().to_owned();
        let schema: Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        closed_objects(&schema, &name, &mut closed);
    }
    closed.sort();
    assert_eq!(
        closed,
        [
            "manifest.schema.json/$defs/command",
            "manifest.schema.json/$defs/command/properties/preview/oneOf/0",
            "manifest.schema.json/$defs/command/properties/preview/oneOf/1",
            "manifest.schema.json/$defs/mcp_operation",
            "manifest.schema.json/$defs/param",
            "manifest.schema.json/$defs/read",
            "manifest.schema.json/$defs/route",
        ]
    );
}

/// Each label constant, `Remediation` round-trip, and `Metadata` meet the finding schema.
#[test]
fn ocsf_types_and_labels_meet_the_finding_schema() {
    let mut finding = read_fixture("ocsf-detection-finding-pkg-guard.json");
    for word in [label::BENIGN, label::REAL, label::ROUTINE, label::TEST] {
        let mut doc = finding.clone();
        doc["metadata"]["labels"] = serde_json::json!([word]);
        assert_eq!(schema::check(Schema::Finding, &doc), None, "{word}");
    }
    let typed: Remediation = serde_json::from_value(finding["remediation"].clone()).unwrap();
    finding["remediation"] = serde_json::to_value(typed).unwrap();
    assert_eq!(schema::check(Schema::Finding, &finding), None);

    let product = Product {
        name: "persist-watch".into(),
        vendor_name: "persist-watch".into(),
        version: "0.1.0".into(),
    };
    let uid = safehouse_core::id::new_event_uid();
    let metadata = Metadata::new(uid.clone(), product.clone(), &["datetime", "host"]);
    assert_eq!(metadata.version, OCSF_VERSION);
    assert_eq!(metadata.product, product);
    assert_eq!(metadata.profiles, ["datetime", "host"]);
    assert_eq!(uuid::Uuid::parse_str(&uid).unwrap().get_version_num(), 7);
}

#[test]
fn rule_counts_as_metrics() {
    let rows = [
        RuleCount {
            rule: "baseline:exe".into(),
            day: "2099-01-01".into(),
            severity_id: SeverityId::Low,
            label: label::ROUTINE.into(),
            count: 14,
            extra: Default::default(),
        },
        RuleCount {
            rule: "odd\\\"rule".into(),
            day: "2099-01-01".into(),
            severity_id: SeverityId::High,
            label: LABEL_NONE.into(),
            count: 1,
            extra: Default::default(),
        },
    ];
    let text = rule_findings_metric("sniff", &rows);
    let fixture =
        std::fs::read_to_string(contract_dir().join("fixtures/metrics-sniffer.txt")).unwrap();
    let mut lines = text.lines();
    let declared: Vec<&str> = lines.by_ref().take(3).collect();
    assert!(
        declared[..2].iter().all(|l| fixture.contains(l)),
        "the HELP and TYPE lines differ from the fixture:\n{text}"
    );
    assert_eq!(
        declared[2],
        r#"sniff_rule_findings{rule="baseline:exe",day="2099-01-01",severity_id="2",label="routine"} 14"#
    );
    assert_eq!(
        lines.next(),
        Some(
            r#"sniff_rule_findings{rule="odd\\\"rule",day="2099-01-01",severity_id="4",label="none"} 1"#
        )
    );
    assert_eq!(rule_findings_metric("per", &[]).lines().count(), 2);
}

/// Equal JSON, with numbers compared by value: budgets are `f64`, so `200` comes back
/// as `200.0`.
fn same(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Number(x), Value::Number(y)) => x.as_f64() == y.as_f64(),
        (Value::Array(x), Value::Array(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| same(x, y))
        }
        (Value::Object(x), Value::Object(y)) => {
            x.len() == y.len() && x.iter().all(|(k, v)| y.get(k).is_some_and(|w| same(v, w)))
        }
        _ => a == b,
    }
}

/// `Action` refuses `argv` and `route` on both deserialize and serialize, and no struct
/// lets `extra` smuggle omitted known fields or duplicate present known keys.
#[test]
fn extra_cannot_smuggle_known_or_reserved_keys() {
    use safehouse_core::attention::Action;
    use serde_json::{Map, json};

    for bad in [
        json!({"command": "accept", "argv": ["sh", "-c", "true"]}),
        json!({"command": "accept", "route": {"method": "POST", "path": "/x"}}),
    ] {
        assert!(
            serde_json::from_value::<Action>(bad.clone()).is_err(),
            "Action accepted reserved key: {bad}"
        );
    }

    for key in ["argv", "route", "tier", "command"] {
        let mut extra = Map::new();
        extra.insert(key.into(), json!("smuggled"));
        let action = Action {
            command: "accept".into(),
            tier: None,
            params: None,
            extra,
        };
        assert!(
            serde_json::to_value(&action).is_err(),
            "Action serialized forbidden/known extra key {key:?}"
        );
    }

    let mut status: DaemonStatus =
        serde_json::from_value(read_fixture("status-sniffer.json")).unwrap();
    status.coverage = None;
    status.extra.insert("coverage".into(), json!("smuggled"));
    assert!(
        serde_json::to_value(&status).is_err(),
        "DaemonStatus serialized known key in extra"
    );
    status.extra.clear();
    status.extra.insert("module".into(), json!("dup"));
    assert!(
        serde_json::to_value(&status).is_err(),
        "DaemonStatus serialized duplicate key in extra"
    );

    let mut batch: BatchStatus =
        serde_json::from_value(read_fixture("batch-status-pkg-guard.json")).unwrap();
    batch.rule_counts = None;
    batch.extra.insert("rule_counts".into(), json!("smuggled"));
    assert!(
        serde_json::to_value(&batch).is_err(),
        "BatchStatus serialized known key in extra"
    );
    batch.extra.clear();
    batch.fixture_recall = None;
    batch
        .extra
        .insert("fixture_recall".into(), json!("smuggled"));
    assert!(
        serde_json::to_value(&batch).is_err(),
        "BatchStatus serialized fixture_recall in extra"
    );
    let mut recall_extra = Map::new();
    recall_extra.insert("checked_at".into(), json!("smuggled"));
    let bad_recall = FixtureRecall {
        rule: "x.a".into(),
        fired: 1,
        fixtures: 1,
        checked_at: None,
        extra: recall_extra,
    };
    assert!(
        serde_json::to_value(&bad_recall).is_err(),
        "FixtureRecall serialized known key in extra"
    );
}

/// Non-nullable optional fields refuse explicit `null`, nullable optional fields keep
/// explicit `null` distinct from absent, and closed budget/outcome enums refuse unknown words.
#[test]
fn nullability_and_closed_enums_match_the_schemas() {
    use safehouse_core::attention::Action;
    use safehouse_core::status::{Budget, LastRun};
    use serde_json::json;

    // Non-nullable optional fields reject null.
    assert!(serde_json::from_value::<Action>(json!({"command": "ack", "tier": null})).is_err());
    assert!(serde_json::from_value::<AttentionRequest>(json!({"cursor": null})).is_err());
    assert!(serde_json::from_value::<AttentionRequest>(json!({"limit": null})).is_err());
    assert!(
        serde_json::from_value::<AttentionItem>(json!({
            "uid": "a", "title": "t", "module": "x", "status_id": null
        }))
        .is_err()
    );
    let mut status_doc = read_fixture("status-sniffer.json");
    status_doc["coverage"] = Value::Null;
    assert!(serde_json::from_value::<DaemonStatus>(status_doc).is_err());
    let mut status_null_recall = read_fixture("status-sniffer.json");
    status_null_recall["fixture_recall"] = Value::Null;
    assert!(serde_json::from_value::<DaemonStatus>(status_null_recall).is_err());
    assert!(
        serde_json::from_value::<FixtureRecall>(json!({
            "rule": "x.a", "fired": 1, "fixtures": 1, "checked_at": null
        }))
        .is_err()
    );

    // Nullable optional fields preserve explicit null vs absent on round-trip.
    let mut status_null_reason = read_fixture("status-sniffer.json");
    status_null_reason["reason"] = Value::Null;
    let typed: DaemonStatus = serde_json::from_value(status_null_reason.clone()).unwrap();
    assert_eq!(typed.reason, Some(None));
    let back = serde_json::to_value(&typed).unwrap();
    assert!(back.get("reason") == Some(&Value::Null), "{back}");

    let mut batch_null = read_fixture("batch-status-pkg-guard.json");
    batch_null["reason"] = Value::Null;
    batch_null["waiting"] = json!([{"what": "w", "why": "y", "count": null}]);
    let typed_batch: BatchStatus = serde_json::from_value(batch_null).unwrap();
    assert_eq!(typed_batch.reason, Some(None));
    assert_eq!(typed_batch.waiting[0].count, Some(None));
    let back_batch = serde_json::to_value(&typed_batch).unwrap();
    assert_eq!(back_batch.get("reason"), Some(&Value::Null));
    assert_eq!(back_batch["waiting"][0].get("count"), Some(&Value::Null));

    // Closed attention, Budget, and LastRun enums refuse unknown values.
    let item = |fields: Value| {
        let mut item = json!({"uid": "a", "title": "t", "module": "x"});
        for (k, v) in fields.as_object().unwrap() {
            item[k] = v.clone();
        }
        item
    };
    for fields in [
        json!({"status_id": 5}),
        json!({"severity_id": 7}),
        json!({"action": {"command": "ack", "tier": "maybe"}}),
        json!({"entities": [{"kind": "widget", "id": "a"}]}),
    ] {
        assert!(
            serde_json::from_value::<AttentionItem>(item(fields.clone())).is_err(),
            "the types accepted {fields}"
        );
    }
    assert!(
        serde_json::from_value::<Budget>(json!({
            "used": 1, "cap": 10, "unit": "bytes", "window": "day"
        }))
        .is_err()
    );
    assert!(
        serde_json::from_value::<Budget>(json!({
            "used": 1, "cap": 10, "unit": "calls", "window": "week"
        }))
        .is_err()
    );
    assert!(
        serde_json::from_value::<LastRun>(json!({
            "id": "r1", "started": "2099-01-01T00:00:00Z", "finished": null,
            "outcome": "unknown", "cost_usd": null, "record": "/tmp/r1"
        }))
        .is_err()
    );
}

#[test]
fn schema_errors_never_embed_rejected_instance_values() {
    use serde_json::json;

    let canary = "CANARY_SECRET_VALUE_918273645";
    let bad_docs: Vec<(Schema, Value)> = vec![
        (Schema::Error, json!({"error": 42})),
        (Schema::Healthz, json!({"status": canary})),
        (
            Schema::AttentionRequest,
            json!({"cursor": format!("bad {canary}")}),
        ),
        (
            Schema::Page,
            json!({"items": [], "next_cursor": format!("bad {canary}")}),
        ),
        (
            Schema::Attention,
            json!({"items": [{"uid": "a", "title": format!("{canary}\nline2"), "module": "x"}], "next_cursor": null}),
        ),
        (
            Schema::Status,
            json!({
                "contract_version": canary, "module": "x", "version": "1", "state": "ok",
                "since": canary, "last_event_time": null, "counts": {}, "drops": null,
                "queue_depth": null, "store": {"bytes": null, "events": null},
                "ai": {"mode": "off", "provider_state": "unused", "budget": null}
            }),
        ),
        (
            Schema::Manifest,
            json!({
                "contract_version": "0.1", "name": "x", "code": "XX", "version": "1",
                "kind": "batch", "language": "go", "status_command": ["x"],
                "commands": {"c": {"tier": "safe", "argv": ["x"], "unexpected": canary}}
            }),
        ),
    ];

    for (s, doc) in bad_docs {
        let first = schema::check(s, &doc).expect("expected validation error");
        assert!(!first.contains(canary), "{s:?} check leaked value: {first}");
        let all = schema::errors(s, &doc);
        assert!(!all.is_empty());
        for msg in all {
            assert!(!msg.contains(canary), "{s:?} errors leaked value: {msg}");
        }
    }
    let missing = schema::check(Schema::Error, &json!({})).unwrap();
    assert!(missing.contains("required property"), "{missing}");
}

#[test]
fn attention_request_enforces_limit_and_cursor_bounds() {
    use safehouse_core::attention::ATTENTION_MAX_LIMIT;
    use serde_json::json;

    assert_eq!(ATTENTION_MAX_LIMIT, 10_000);
    let ok: AttentionRequest =
        serde_json::from_value(json!({"limit": 10_000, "cursor": "c_1:2/3+=a"})).unwrap();
    assert_eq!(ok.limit, Some(10_000));
    assert_eq!(ok.cursor.as_deref(), Some("c_1:2/3+=a"));

    for bad in [
        json!({"limit": 0}),
        json!({"limit": 10_001}),
        json!({"limit": u64::MAX}),
        json!({"cursor": ""}),
        json!({"cursor": "a b"}),
        json!({"cursor": "a\"b"}),
        json!({"cursor": "a\\b"}),
        json!({"cursor": "a\nb"}),
        json!({"cursor": "a".repeat(201)}),
    ] {
        assert!(
            serde_json::from_value::<AttentionRequest>(bad.clone()).is_err(),
            "AttentionRequest accepted {bad}"
        );
    }
}

#[test]
fn ocsf_checked_type_uid_and_saturating_math() {
    use chrono::TimeZone;
    use safehouse_core::ocsf::{Device, check_header, checked_type_uid, type_uid};

    assert_eq!(checked_type_uid(2004, 1), Some(200_401));
    assert_eq!(checked_type_uid(2004, 99), Some(200_499));
    assert_eq!(checked_type_uid(2004, 100), None);
    assert_eq!(checked_type_uid(u32::MAX, 0), None);
    assert_eq!(checked_type_uid(42_949_673, 0), None);
    assert_eq!(type_uid(u32::MAX, 1), u32::MAX);

    let dt = chrono::Utc.with_ymd_and_hms(2099, 1, 1, 0, 0, 0).unwrap();
    let ms = dt.timestamp_millis();
    let dev = Device {
        type_id: 2,
        hostname: Some("workstation".into()),
        uid: None,
        boot_uid: None,
    };
    assert!(check_header(2004, 1, 200_401, ms, dt, &dev).is_ok());
    assert!(check_header(2004, 100, 200_500, ms, dt, &dev).is_err());
    assert!(check_header(u32::MAX, 0, u32::MAX, ms, dt, &dev).is_err());
}

#[test]
fn coverage_error_handles_large_signal_sets() {
    use safehouse_core::status::{DaemonState, Signal, SignalUnit};

    let n = 500;
    let signals: Vec<Signal> = (0..n)
        .map(|i| Signal {
            name: format!("sig_{i}"),
            value: Some(2.0),
            limit: 1.0,
            unit: SignalUnit::Count,
            extra: Default::default(),
        })
        .collect();
    let reason: String = signals
        .iter()
        .map(|s| s.name.as_str())
        .collect::<Vec<_>>()
        .join("; ");

    let mut status: DaemonStatus =
        serde_json::from_value(read_fixture("status-sniffer.json")).unwrap();
    status.state = DaemonState::Degraded;
    status.reason = Some(Some(reason.clone()));
    status.coverage = Some(signals.clone());
    assert_eq!(status.coverage_error(), None);

    status.reason = Some(Some(
        signals[..n - 1]
            .iter()
            .map(|s| s.name.as_str())
            .collect::<Vec<_>>()
            .join("; "),
    ));
    assert!(status.coverage_error().is_some());

    let mut dup = signals;
    dup.push(dup[0].clone());
    status.reason = Some(Some(reason));
    status.coverage = Some(dup);
    assert!(status.coverage_error().is_some());
}

#[test]
fn fixture_recall_ratios_and_validation() {
    let valid_rows = vec![
        FixtureRecall {
            rule: "x.full".into(),
            fired: 3,
            fixtures: 3,
            checked_at: Some("2099-01-02T06:00:00Z".into()),
            extra: Default::default(),
        },
        FixtureRecall {
            rule: "x.partial".into(),
            fired: 1,
            fixtures: 4,
            checked_at: None,
            extra: Default::default(),
        },
        FixtureRecall {
            rule: "x.zero".into(),
            fired: 0,
            fixtures: 2,
            checked_at: None,
            extra: Default::default(),
        },
    ];
    assert_eq!(valid_rows[0].recall(), Some(1.0));
    assert_eq!(valid_rows[1].recall(), Some(0.25));
    assert_eq!(valid_rows[2].recall(), Some(0.0));
    assert_eq!(fixture_recall_error(&valid_rows), None);

    let zero_total = FixtureRecall {
        rule: "x.bad_total".into(),
        fired: 0,
        fixtures: 0,
        checked_at: None,
        extra: Default::default(),
    };
    assert_eq!(zero_total.recall(), None);
    assert!(
        fixture_recall_error(std::slice::from_ref(&zero_total))
            .is_some_and(|e| e.contains("fixtures 0"))
    );

    let over_total = FixtureRecall {
        rule: "x.over".into(),
        fired: 5,
        fixtures: 4,
        checked_at: None,
        extra: Default::default(),
    };
    assert_eq!(over_total.recall(), None);
    assert!(
        fixture_recall_error(std::slice::from_ref(&over_total))
            .is_some_and(|e| e.contains("fired"))
    );

    let mut dup = valid_rows.clone();
    dup.push(valid_rows[0].clone());
    assert!(fixture_recall_error(&dup).is_some_and(|e| e.contains("listed twice")));

    let mut status: DaemonStatus =
        serde_json::from_value(read_fixture("status-sniffer.json")).unwrap();
    status.fixture_recall = Some(valid_rows);
    assert_eq!(status.fixture_recall_error(), None);
    let doc = serde_json::to_value(&status).unwrap();
    assert_eq!(schema::check(Schema::Status, &doc), None, "{doc}");
}

#[test]
fn schema_collection_and_string_size_bounds() {
    use serde_json::{Map, json};

    // Manifest commands > 64 refused; 64 accepted.
    let mut cmds = Map::new();
    for i in 0..64 {
        cmds.insert(format!("c{i}"), json!({"tier": "safe", "argv": ["x"]}));
    }
    let mut manifest = json!({
        "contract_version": "0.1", "name": "x", "code": "XX", "version": "1",
        "kind": "batch", "language": "go", "status_command": ["x"], "commands": cmds
    });
    assert_eq!(schema::check(Schema::Manifest, &manifest), None);
    manifest["commands"]
        .as_object_mut()
        .unwrap()
        .insert("c64".into(), json!({"tier": "safe", "argv": ["x"]}));
    assert!(schema::check(Schema::Manifest, &manifest).is_some());

    // Manifest argv > 64 items and element > 1024 chars refused.
    let argv65: Vec<Value> = (0..65).map(|i| json!(format!("a{i}"))).collect();
    let bad_argv = json!({
        "contract_version": "0.1", "name": "x", "code": "XX", "version": "1",
        "kind": "batch", "language": "go", "status_command": ["x"],
        "commands": {"c": {"tier": "safe", "argv": argv65}}
    });
    assert!(schema::check(Schema::Manifest, &bad_argv).is_some());
    let bad_arg_len = json!({
        "contract_version": "0.1", "name": "x", "code": "XX", "version": "1",
        "kind": "batch", "language": "go", "status_command": ["x"],
        "commands": {"c": {"tier": "safe", "argv": ["x".repeat(1025)]}}
    });
    assert!(schema::check(Schema::Manifest, &bad_arg_len).is_some());

    // Manifest param.pattern > 512 chars refused.
    let bad_pat = json!({
        "contract_version": "0.1", "name": "x", "code": "XX", "version": "1",
        "kind": "batch", "language": "go", "status_command": ["x"],
        "commands": {"c": {"tier": "safe", "argv": ["x", "{p}"], "params": {"p": {"pattern": "a".repeat(513)}}}}
    });
    assert!(schema::check(Schema::Manifest, &bad_pat).is_some());

    // Manifest mcp_operations > 128 refused.
    let ops129: Vec<Value> = (0..129).map(|i| json!(format!("op_{i}"))).collect();
    let bad_ops = json!({
        "contract_version": "0.1", "name": "x", "code": "XX", "version": "1",
        "kind": "daemon", "language": "rust", "service_unit": "x.service",
        "unix_socket": "/run/safehouse/x.sock", "mcp_operations": ops129
    });
    assert!(schema::check(Schema::Manifest, &bad_ops).is_some());

    // Process events > 1000 refused; 1000 accepted.
    let launch = json!({"class_uid": 1007, "activity_id": 1, "process": {"uid": "p", "pid": 7}, "device": {"boot_uid": "b"}});
    let mut events = vec![launch];
    for _ in 1..1000 {
        events.push(json!({"class_uid": 1007, "activity_id": 2}));
    }
    assert_eq!(
        schema::check(Schema::Process, &json!({"events": events})),
        None
    );
    events.push(json!({"class_uid": 1007, "activity_id": 2}));
    assert!(schema::check(Schema::Process, &json!({"events": events})).is_some());

    // Batch status & runs record > 512 chars refused.
    let long_rec = "a".repeat(513);
    let bad_runs = json!({
        "module": "x",
        "runs": [{"id": "1", "started": null, "finished": null, "outcome": "waiting", "record": long_rec}]
    });
    assert!(schema::check(Schema::Runs, &bad_runs).is_some());

    // Attention action.params > 32 entries or value > 1024 chars refused.
    let mut params33 = Map::new();
    for i in 0..33 {
        params33.insert(format!("p_{i}"), json!("v"));
    }
    let bad_params = json!({
        "items": [{"uid": "a", "title": "t", "module": "x", "action": {"command": "ack", "params": params33}}],
        "next_cursor": null
    });
    assert!(schema::check(Schema::Attention, &bad_params).is_some());
    let bad_param_val = json!({
        "items": [{"uid": "a", "title": "t", "module": "x", "action": {"command": "ack", "params": {"p": "v".repeat(1025)}}}],
        "next_cursor": null
    });
    assert!(schema::check(Schema::Attention, &bad_param_val).is_some());
}
