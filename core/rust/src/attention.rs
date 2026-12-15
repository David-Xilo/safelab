//! Attention items (`contract/schemas/attention.schema.json`): one page of things a module
//! asks the user to look at. A field a reader branches on is an enum, so a new case is a
//! compile error; a key this crate does not know lands in `extra` and is written back
//! unchanged, so a reader can pass a newer document on without losing a field.

use std::collections::BTreeMap;

use chrono::{DateTime, TimeDelta, Utc};
use serde::{Deserialize, Deserializer, Serialize, de};
use serde_json::{Map, Value};
use serde_repr::{Deserialize_repr, Serialize_repr};

use crate::ocsf::SeverityId;
use crate::wire::{impl_checked_wire, non_null, present};

/// The schema's `page_max_bytes`: the most bytes one encoded page may hold, far under the
/// gateway's 8 MiB read cap.
pub const PAGE_MAX_BYTES: usize = 1 << 20;
/// The most items an attention request may ask for in one page (`attention-request.schema.json`).
pub const ATTENTION_MAX_LIMIT: u64 = 10_000;
/// The schema's `closed_item_days`: how long an item stays on the page once it is closed,
/// the window of the per-rule counts.
pub const CLOSED_ITEM_DAYS: i64 = 30;

fn valid_cursor(cursor: &str) -> bool {
    let bytes = cursor.as_bytes();
    (1..=200).contains(&bytes.len())
        && bytes
            .iter()
            .all(|&b| (b'!'..=b'~').contains(&b) && b != b'"' && b != b'\\')
}

fn attention_cursor<'de, D: Deserializer<'de>>(d: D) -> Result<Option<String>, D::Error> {
    let cursor = String::deserialize(d)?;
    if !valid_cursor(&cursor) {
        return Err(de::Error::custom("cursor: not the contract's shape"));
    }
    Ok(Some(cursor))
}

fn attention_limit<'de, D: Deserializer<'de>>(d: D) -> Result<Option<u64>, D::Error> {
    let limit = u64::deserialize(d)?;
    if limit == 0 || limit > ATTENTION_MAX_LIMIT {
        return Err(de::Error::custom(format!(
            "limit: want 1 to {ATTENTION_MAX_LIMIT}"
        )));
    }
    Ok(Some(limit))
}

/// What a reader asks of an attention read (`attention-request.schema.json`). A daemon takes
/// it as query parameters; a read command from `SAFEHOUSE_READ_CURSOR` and
/// `SAFEHOUSE_READ_LIMIT`.
#[derive(Debug, Clone, Default, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct AttentionRequest {
    /// A `next_cursor` the module gave; without one the read starts at the first item.
    #[serde(default, deserialize_with = "attention_cursor")]
    pub cursor: Option<String>,
    /// The most items the reader wants (1 to [`ATTENTION_MAX_LIMIT`]); a page may hold
    /// fewer, and stops at [`PAGE_MAX_BYTES`] whatever this says.
    #[serde(default, deserialize_with = "attention_limit")]
    pub limit: Option<u64>,
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(AttentionRequest {
    #[skip_if_none]
    cursor,
    #[skip_if_none]
    limit,
});

/// Refuses an encoded page over [`PAGE_MAX_BYTES`], which no schema can measure. `None` when
/// it fits.
pub fn page_bound_error(page: &[u8]) -> Option<String> {
    (page.len() > PAGE_MAX_BYTES).then(|| {
        format!(
            "attention page: {} bytes, over its bound of {PAGE_MAX_BYTES}",
            page.len()
        )
    })
}

/// An `attention` read command's output, or `GET /attention`.
#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct AttentionPage {
    pub items: Vec<AttentionItem>,
    pub next_cursor: Option<String>,
    /// The oldest core tag whose schemas know every field this document uses.
    #[serde(default, deserialize_with = "non_null")]
    pub core_tag: Option<String>,
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(AttentionPage {
    items,
    next_cursor,
    #[skip_if_none]
    core_tag,
});

#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct AttentionItem {
    pub uid: String,
    pub title: String,
    pub module: String,
    /// The rule key, the finding's `finding_info.analytic.uid`.
    #[serde(default, deserialize_with = "non_null")]
    pub rule: Option<String>,
    /// The fact's family, a word the readers look up.
    #[serde(default, deserialize_with = "non_null")]
    pub kind: Option<String>,
    /// Names the fact apart from any event uid: a repeated fact keeps one item.
    #[serde(default, deserialize_with = "non_null")]
    pub fact_key: Option<String>,
    /// `None` when absent, `Some(None)` when written as `null`: both mean "review",
    /// unranked, and the document keeps whichever it had.
    #[serde(default, deserialize_with = "present")]
    #[cfg_attr(feature = "openapi", schema(value_type = Option<SeverityId>))]
    pub severity_id: Option<Option<SeverityId>>,
    #[serde(default, deserialize_with = "non_null")]
    pub status_id: Option<StatusId>,
    /// At most one word, the finding's `metadata.labels`.
    #[serde(default, deserialize_with = "non_null")]
    pub labels: Option<Vec<String>>,
    #[serde(default, deserialize_with = "non_null")]
    pub action: Option<Action>,
    #[serde(default, deserialize_with = "non_null")]
    pub first_seen: Option<String>,
    #[serde(default, deserialize_with = "non_null")]
    pub last_seen: Option<String>,
    /// When the item last reached 3 Suppressed or 4 Resolved; [`AttentionItem::expired`]
    /// counts from it.
    #[serde(default, deserialize_with = "non_null")]
    pub closed_at: Option<String>,
    #[serde(default, deserialize_with = "non_null")]
    pub count: Option<u64>,
    #[serde(default, deserialize_with = "non_null")]
    pub next_step: Option<String>,
    #[serde(default, deserialize_with = "non_null")]
    pub entities: Option<Vec<Entity>>,
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(AttentionItem {
    uid,
    title,
    module,
    #[skip_if_none]
    rule,
    #[skip_if_none]
    kind,
    #[skip_if_none]
    fact_key,
    #[skip_if_none]
    severity_id,
    #[skip_if_none]
    status_id,
    #[skip_if_none]
    labels,
    #[skip_if_none]
    action,
    #[skip_if_none]
    first_seen,
    #[skip_if_none]
    last_seen,
    #[skip_if_none]
    closed_at,
    #[skip_if_none]
    count,
    #[skip_if_none]
    next_step,
    #[skip_if_none]
    entities,
});

impl AttentionItem {
    /// Whether a closed item has left the page at `now`: its status is 3 or 4 and more than
    /// [`CLOSED_ITEM_DAYS`] have passed since `closed_at`, else since `last_seen`. An item
    /// with neither time, or with a time that does not parse, stays: an item is never
    /// dropped on a guess.
    pub fn expired(&self, now: DateTime<Utc>) -> bool {
        if !matches!(
            self.status_id,
            Some(StatusId::Suppressed | StatusId::Resolved)
        ) {
            return false;
        }
        self.closed_at
            .as_deref()
            .or(self.last_seen.as_deref())
            .and_then(|t| DateTime::parse_from_rfc3339(t).ok())
            .is_some_and(|since| {
                now.signed_duration_since(since) > TimeDelta::days(CLOSED_ITEM_DAYS)
            })
    }
}

/// An item's state. The numbers are OCSF Detection Finding's `status_id`; the contract
/// README maps each decision verb to one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize_repr, Deserialize_repr)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[repr(u8)]
pub enum StatusId {
    New = 1,
    InProgress = 2,
    Suppressed = 3,
    Resolved = 4,
}

/// The command that answers an item. It names a command of the module's manifest and
/// never carries what to run: `argv` and `route` are refused, and the manifest's target,
/// tier and patterns win.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct Action {
    pub command: String,
    pub tier: Option<Tier>,
    /// The values the module knows; the user supplies any other declared param.
    pub params: Option<BTreeMap<String, String>>,
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl<'de> Deserialize<'de> for Action {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        struct Raw {
            command: String,
            #[serde(default, deserialize_with = "non_null")]
            tier: Option<Tier>,
            #[serde(default, deserialize_with = "non_null")]
            params: Option<BTreeMap<String, String>>,
            #[serde(flatten)]
            extra: Map<String, Value>,
        }
        let raw = Raw::deserialize(deserializer)?;
        if raw.extra.contains_key("argv") || raw.extra.contains_key("route") {
            return Err(de::Error::custom("an action never carries what to run"));
        }
        Ok(Self {
            command: raw.command,
            tier: raw.tier,
            params: raw.params,
            extra: raw.extra,
        })
    }
}

impl_checked_wire!(Action {
    command,
    #[skip_if_none] tier,
    #[skip_if_none] params;
    forbid: ["argv", "route"]
});

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "lowercase")]
pub enum Tier {
    Safe,
    Confirm,
    Typed,
    Cli,
}

/// What an item concerns, for links in the console and for linking items.
#[derive(Debug, Clone, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
pub struct Entity {
    pub kind: EntityKind,
    pub id: String,
    #[serde(default, deserialize_with = "non_null")]
    pub label: Option<String>,
    #[serde(flatten)]
    #[cfg_attr(feature = "openapi", schema(additional_properties))]
    pub extra: Map<String, Value>,
}

impl_checked_wire!(Entity {
    kind,
    id,
    #[skip_if_none]
    label,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(feature = "openapi", derive(utoipa::ToSchema))]
#[serde(rename_all = "snake_case")]
pub enum EntityKind {
    /// A `process.uid`.
    Process,
    /// A `metadata.uid`.
    Event,
    /// An agent session, by the id its agent gives it.
    Session,
    /// A kernel session, its `process.session.uid`.
    KernelSession,
    /// Another module's item, as `<module>/<uid>`.
    Finding,
    File,
    Package,
    Host,
    /// A rule key.
    Rule,
    /// A module, by its repository name, the same word as an item's `module`.
    Module,
}
