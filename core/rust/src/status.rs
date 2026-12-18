//! Contract status shapes: a daemon's `GET /status` and a batch tool's `status --json`
//! (`contract/schemas/status.schema.json`, `batch-status.schema.json`). Unknown values
//! are null, never 0. Times are RFC 3339 in UTC with a `Z` suffix. A key this crate does
//! not know lands in `extra` and is written back unchanged, as in [`crate::attention`]; a
//! writer leaves `extra` empty.

use std::collections::{BTreeMap, HashSet};

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

use crate::ocsf::SeverityId;
use crate::wire::{impl_checked_wire, non_null, present};

/// The contract version every status, batch status and manifest carries.
pub const CONTRACT_VERSION: &str = "0.1";

/// `GET /status` of a daemon. Unknown values are null, never 0.
#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct DaemonStatus {
    pub contract_version: String,
    pub module: String,
    pub version: String,
    pub state: DaemonState,
    /// `None` when absent, `Some(None)` when written as `null`, `Some(Some(_))` when a string.
    #[serde(default, deserialize_with = "present")]
    #[cfg_attr(feature = "openapi", schema(value_type = Option<String>))]
    pub reason: Option<Option<String>>,
    pub since: String,
    pub last_event_time: Option<String>,
    pub counts: BTreeMap<String, Option<u64>>,
    pub drops: Option<u64>,
    pub queue_depth: Option<u64>,
    pub store: StoreStatus,
    pub ai: Ai,
    /// What the daemon can see of its input; [`DaemonStatus::coverage_error`] checks it.
    #[serde(default, deserialize_with = "non_null")]
    pub coverage: Option<Vec<Signal>>,
    /// Per-rule synthetic fixture recall; [`DaemonStatus::fixture_recall_error`] checks it.
    #[serde(default, deserialize_with = "non_null")]
    pub fixture_recall: Option<Vec<FixtureRecall>>,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(DaemonStatus {
    contract_version,
    module,
    version,
    state,
    #[skip_if_none]
    reason,
    since,
    last_event_time,
    counts,
    drops,
    queue_depth,
    store,
    ai,
    #[skip_if_none]
    coverage,
    #[skip_if_none]
    fixture_recall,
});

impl DaemonStatus {
    /// The coverage clause, which the schema cannot check: names are unique, and a
    /// signal over its limit needs the state `degraded` or `down` and its name as one of
    /// `reason`'s `; `-separated parts. `None` when it holds.
    pub fn coverage_error(&self) -> Option<String> {
        let (healthy, state) = match self.state {
            DaemonState::Starting => (true, "starting"),
            DaemonState::Ok => (true, "ok"),
            DaemonState::Degraded => (false, "degraded"),
            DaemonState::Down => (false, "down"),
        };
        coverage_error(
            healthy,
            state,
            self.reason.as_ref().and_then(|r| r.as_deref()),
            self.coverage.as_deref(),
        )
    }

    /// The fixture-recall clause, which the schema cannot check: rule keys are unique,
    /// `fixtures >= 1`, and `fired <= fixtures`. `None` when it holds.
    pub fn fixture_recall_error(&self) -> Option<String> {
        self.fixture_recall
            .as_deref()
            .and_then(fixture_recall_error)
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "lowercase")]
pub enum DaemonState {
    Starting,
    Ok,
    Degraded,
    Down,
}

#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct StoreStatus {
    pub bytes: Option<u64>,
    pub events: Option<u64>,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(StoreStatus { bytes, events });

#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct Ai {
    pub mode: AiMode,
    pub provider_state: Option<ProviderState>,
    pub budget: Option<Budget>,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(Ai {
    mode,
    provider_state,
    budget,
});

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "lowercase")]
pub enum AiMode {
    Jev,
    Local,
    Off,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "lowercase")]
pub enum ProviderState {
    Ok,
    Degraded,
    Down,
    Unused,
}

/// A budget's unit: `calls`, `tokens` or `usd`.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "lowercase")]
pub enum BudgetUnit {
    Calls,
    Tokens,
    Usd,
}

/// A budget's window: `minute`, `day` or `run`.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "lowercase")]
pub enum BudgetWindow {
    Minute,
    Day,
    Run,
}

#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct Budget {
    pub used: Option<f64>,
    pub cap: Option<f64>,
    pub unit: BudgetUnit,
    pub window: BudgetWindow,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(Budget {
    used,
    cap,
    unit,
    window,
});

/// `status --json` of a batch tool.
#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct BatchStatus {
    pub contract_version: String,
    pub module: String,
    pub version: String,
    pub state: BatchState,
    /// Why the state is `degraded` or `failed`; [`coverage_reason`] gives the part that
    /// names the signals over their limits. `None` when absent, `Some(None)` when `null`.
    #[serde(default, deserialize_with = "present")]
    #[cfg_attr(feature = "openapi", schema(value_type = Option<String>))]
    pub reason: Option<Option<String>>,
    pub last_run: Option<LastRun>,
    pub waiting: Vec<Waiting>,
    /// Printed by a tool that writes findings, empty when it holds none.
    #[serde(default, deserialize_with = "non_null")]
    pub rule_counts: Option<Vec<RuleCount>>,
    /// What the tool can see of its input, such as its index's age;
    /// [`BatchStatus::coverage_error`] checks it.
    #[serde(default, deserialize_with = "non_null")]
    pub coverage: Option<Vec<Signal>>,
    /// Per-rule synthetic fixture recall; [`BatchStatus::fixture_recall_error`] checks it.
    #[serde(default, deserialize_with = "non_null")]
    pub fixture_recall: Option<Vec<FixtureRecall>>,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(BatchStatus {
    contract_version,
    module,
    version,
    state,
    #[skip_if_none]
    reason,
    last_run,
    waiting,
    #[skip_if_none]
    rule_counts,
    #[skip_if_none]
    coverage,
    #[skip_if_none]
    fixture_recall,
});

impl BatchStatus {
    /// The coverage clause, as [`DaemonStatus::coverage_error`], with `degraded` or
    /// `failed` as the states a signal over its limit needs.
    pub fn coverage_error(&self) -> Option<String> {
        let (healthy, state) = match self.state {
            BatchState::Idle => (true, "idle"),
            BatchState::Running => (true, "running"),
            BatchState::Waiting => (true, "waiting"),
            BatchState::Degraded => (false, "degraded"),
            BatchState::Failed => (false, "failed"),
        };
        coverage_error(
            healthy,
            state,
            self.reason.as_ref().and_then(|r| r.as_deref()),
            self.coverage.as_deref(),
        )
    }

    /// The fixture-recall clause, which the schema cannot check: rule keys are unique,
    /// `fixtures >= 1`, and `fired <= fixtures`. `None` when it holds.
    pub fn fixture_recall_error(&self) -> Option<String> {
        self.fixture_recall
            .as_deref()
            .and_then(fixture_recall_error)
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "lowercase")]
pub enum BatchState {
    Idle,
    Running,
    Waiting,
    /// The tool runs, but it sees less than it should; `reason` says why.
    Degraded,
    Failed,
}

/// How a run ended, or `running` while it runs: `last_run.outcome` and a run's `outcome`.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "lowercase")]
pub enum Outcome {
    Succeeded,
    Failed,
    Waiting,
    Cancelled,
    Running,
}

#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct LastRun {
    pub id: String,
    pub started: String,
    pub finished: Option<String>,
    pub outcome: Outcome,
    pub cost_usd: Option<f64>,
    /// Path of the last-run record on disk.
    pub record: String,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(LastRun {
    id,
    started,
    finished,
    outcome,
    cost_usd,
    record,
});

#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct Waiting {
    pub what: String,
    pub why: String,
    /// `None` when absent, `Some(None)` when written as `null`, `Some(Some(_))` when set.
    #[serde(default, deserialize_with = "present")]
    #[cfg_attr(feature = "openapi", schema(value_type = Option<u64>))]
    pub count: Option<Option<u64>>,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(Waiting {
    what,
    why,
    #[skip_if_none]
    count,
});

/// One coverage signal. `limit` is the highest healthy value: a signal where a low value
/// is bad is reported as its complement (the share of launches without argv, not with
/// it). `value` is `None` when it is not known, and is then never over the limit.
#[derive(Debug, Clone, PartialEq, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct Signal {
    /// Fixed per signal, unique in the list: `^[a-z][a-z0-9_]{0,63}$`.
    pub name: String,
    pub value: Option<f64>,
    pub limit: f64,
    pub unit: SignalUnit,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(Signal {
    name,
    value,
    limit,
    unit,
});

impl Signal {
    /// Whether the value is known and over the limit.
    pub fn over_limit(&self) -> bool {
        self.value.is_some_and(|v| v > self.limit)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "snake_case")]
pub enum SignalUnit {
    Count,
    PerMinute,
    /// A share from 0 to 1.
    Ratio,
    Seconds,
}

/// The names of the signals over their limits joined with `; `, the separator of a
/// reason's parts; `None` when none is.
pub fn coverage_reason(coverage: &[Signal]) -> Option<String> {
    let names: Vec<&str> = coverage
        .iter()
        .filter(|s| s.over_limit())
        .map(|s| s.name.as_str())
        .collect();
    (!names.is_empty()).then(|| names.join("; "))
}

fn coverage_error(
    healthy: bool,
    state: &str,
    reason: Option<&str>,
    coverage: Option<&[Signal]>,
) -> Option<String> {
    let coverage = coverage.unwrap_or_default();
    let parts: HashSet<&str> = reason.map(|r| r.split("; ").collect()).unwrap_or_default();
    let mut seen: HashSet<&str> = HashSet::with_capacity(coverage.len());
    for s in coverage {
        if !seen.insert(s.name.as_str()) {
            return Some(format!("coverage: {} is listed twice", s.name));
        }
        if !s.over_limit() {
            continue;
        }
        if healthy {
            let value = s.value.unwrap_or_default();
            return Some(format!(
                "coverage: {} is over its limit ({value} > {}) but the state is {state}",
                s.name, s.limit
            ));
        }
        if !parts.contains(s.name.as_str()) {
            return Some(format!(
                "coverage: {} is over its limit but the reason does not name it",
                s.name
            ));
        }
    }
    None
}

/// Synthetic fixture recall for one rule: how many of the rule's fixtures fired.
/// `fixtures` is at least 1, `fired` is at most `fixtures`, and each `rule` appears
/// at most once in a status's `fixture_recall` list ([`fixture_recall_error`] checks
/// these cross-field rules). Holds rule keys, counts and optional UTC times only, never
/// captured data.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct FixtureRecall {
    /// The rule key, `finding_info.analytic.uid`; unique in the list.
    pub rule: String,
    /// Synthetic fixtures for this rule that fired (`0..=fixtures`).
    pub fired: u64,
    /// Total synthetic fixtures run for this rule (`>= 1`).
    pub fixtures: u64,
    /// When these fixtures were checked (UTC RFC 3339 with `Z` suffix).
    #[serde(default, deserialize_with = "non_null")]
    pub checked_at: Option<String>,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(FixtureRecall {
    rule,
    fired,
    fixtures,
    #[skip_if_none]
    checked_at,
});

impl FixtureRecall {
    /// Recall ratio `fired / fixtures` in `[0.0, 1.0]`, or `None` when counts violate
    /// the contract (`fixtures == 0` or `fired > fixtures`).
    pub fn recall(&self) -> Option<f64> {
        (self.fixtures > 0 && self.fired <= self.fixtures)
            .then(|| self.fired as f64 / self.fixtures as f64)
    }
}

/// The fixture-recall clause the schema cannot check: rule keys are unique, `fixtures >= 1`,
/// and `fired <= fixtures`. Rule keys are schema-validated identifiers, never captured data.
pub fn fixture_recall_error(rows: &[FixtureRecall]) -> Option<String> {
    let mut seen: HashSet<&str> = HashSet::with_capacity(rows.len());
    for row in rows {
        if !seen.insert(row.rule.as_str()) {
            return Some(format!("fixture_recall: {} is listed twice", row.rule));
        }
        if row.fixtures == 0 {
            return Some(format!(
                "fixture_recall: {} has fixtures 0 (minimum 1)",
                row.rule
            ));
        }
        if row.fired > row.fixtures {
            return Some(format!(
                "fixture_recall: {} has fired ({}) > fixtures ({})",
                row.rule, row.fired, row.fixtures
            ));
        }
    }
    None
}

/// The label column of findings that have no label.
pub const LABEL_NONE: &str = "none";

/// One row of per-rule counts: the findings of one rule first raised on one UTC day, at
/// one severity, that carry one label now. A batch tool prints them as `rule_counts`; a
/// daemon serves them in `/metrics` with [`rule_findings_metric`].
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct RuleCount {
    /// The rule key, `finding_info.analytic.uid`.
    pub rule: String,
    /// `YYYY-MM-DD`, UTC.
    pub day: String,
    /// When the finding was raised.
    pub severity_id: SeverityId,
    /// One of [`crate::ocsf::label`], or [`LABEL_NONE`].
    pub label: String,
    pub count: u64,
    /// Keys this crate does not know, written back unchanged.
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(RuleCount {
    rule,
    day,
    severity_id,
    label,
    count,
});

/// The `<prefix>_rule_findings` gauge in Prometheus text, one sample per row. With no
/// rows it is declared with no sample.
pub fn rule_findings_metric(prefix: &str, rows: &[RuleCount]) -> String {
    let mut out = format!(
        "# HELP {prefix}_rule_findings Findings by rule key, UTC day first raised, severity at creation and current label.\n\
         # TYPE {prefix}_rule_findings gauge\n"
    );
    for r in rows {
        out.push_str(&format!(
            "{prefix}_rule_findings{{rule=\"{}\",day=\"{}\",severity_id=\"{}\",label=\"{}\"}} {}\n",
            escape(&r.rule),
            escape(&r.day),
            r.severity_id as u8,
            escape(&r.label),
            r.count,
        ));
    }
    out
}

/// A Prometheus label value: backslash, double quote and line feed escaped.
fn escape(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    for ch in value.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            _ => out.push(ch),
        }
    }
    out
}
