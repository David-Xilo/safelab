module

public import Safehouse.Attention
public import Safehouse.Schema.Validate
public import Safehouse.Status

/-!
Schema derivation and reconciliation: derives the contract JSON Schema 2020-12 documents
directly from the Lean contract types, exhaustive closed enums, codecs, nullability and
bounds, and verifies every committed file in `contract/schemas/` against them so Lean types
and JSON Schemas cannot silently drift.
-/

public section

namespace Safehouse.Schema

open Lean (Json ToJson toJson)
open Safehouse.Ocsf (Severity)
open Safehouse.Status (SignalUnit DaemonOwn BatchOwn AiMode ProviderState BudgetUnit BudgetWindow
  Outcome Health labelNone)
open Safehouse.Attention (ItemStatus Tier EntityKind)

def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

def schemaId (file : String) : String :=
  s!"https://safehouse.local/contract/{Safehouse.contractVersion}/{file}"

private def obj (fields : List (String × Json)) : Json := Json.mkObj fields

private def arr (items : List Json) : Json := Json.arr items.toArray

private def strArr (xs : List String) : Json := arr (xs.map Json.str)

private def enumOf {α : Type} [ToJson α] (xs : List α) : Json :=
  arr (xs.map toJson)

private def utcPattern : String :=
  "^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(\\.[0-9]{1,9})?Z$"

private def keyPattern : String := "^[!#-\\[\\]-~]{1,200}$"

private def modulePattern : String := "^[a-z][a-z0-9-]*$"

private def noCtrlPattern : String := "^[^\\x00-\\x1f\\x7f-\\x9f]+$"

private def noParentTraversalPattern : String := "(?:^|[\\\\/])\\.\\.(?:[\\\\/]|$)"

private def noDotSegmentPattern : String := "(?:^|/)\\.\\.?(?:/|$)"

private def forbiddenPropertyNames : List String := ["__proto__", "constructor", "prototype"]

private def safePropertyNames : Json :=
  obj [
    ("not", obj [("enum", strArr forbiddenPropertyNames)]),
    ("pattern", Json.str noCtrlPattern)
  ]

private def patternPropertyNames (pat : String) : Json :=
  obj [
    ("pattern", Json.str pat),
    ("not", obj [("enum", strArr forbiddenPropertyNames)])
  ]

private def recordPathSchema (desc : String) : Json :=
  obj [
    ("type", Json.str "string"),
    ("minLength", toJson (1 : Nat)),
    ("maxLength", toJson (512 : Nat)),
    ("pattern", Json.str noCtrlPattern),
    ("not", obj [("pattern", Json.str noParentTraversalPattern)]),
    ("description", Json.str desc)
  ]

def unixSocketPattern : String :=
  "^(?:/(?:[\\x21-\\x2d\\x30-\\x7e][\\x21-\\x2e\\x30-\\x7e]*|\\.[\\x21-\\x2d\\x30-\\x7e][\\x21-\\x2e\\x30-\\x7e]*|\\.\\.[\\x21-\\x2e\\x30-\\x7e]+))+$"

def routePathPattern : String :=
  "^(?:/|(?:/[^\\s\\x00-\\x1f\\x7f-\\x9f/?#\\\\%]+)+)$"

def loopbackHttpUrlPattern : String :=
  "^https?://(?:127\\.0\\.0\\.1|\\[::1\\]|localhost):(?:[1-9][0-9]{0,3}|[1-5][0-9]{4}|6[0-4][0-9]{3}|65[0-4][0-9]{2}|655[0-2][0-9]|6553[0-5])(?:/[^\\s\\x00-\\x1f\\x7f-\\x9f/?#\\\\%]+)*$"

def loopbackWsUrlPattern : String :=
  "^wss?://(?:127\\.0\\.0\\.1|\\[::1\\]|localhost):(?:[1-9][0-9]{0,3}|[1-5][0-9]{4}|6[0-4][0-9]{3}|65[0-4][0-9]{2}|655[0-2][0-9]|6553[0-5])(?:/[^\\s\\x00-\\x1f\\x7f-\\x9f/?#\\\\%]+)*$"

private def timeSchema (nullable : Bool) (desc : Option String := none) : Json :=
  let base : List (String × Json) := [
    ("type", if nullable then strArr ["string", "null"] else Json.str "string"),
    ("format", Json.str "date-time"),
    ("pattern", Json.str utcPattern)
  ]
  obj (base ++ match desc with | some d => [("description", Json.str d)] | none => [])

private def countDef : Json :=
  obj [("type", strArr ["integer", "null"]), ("minimum", toJson (0 : Nat))]

private def signalDef : Json :=
  obj [
    ("type", Json.str "object"),
    ("description", Json.str "One coverage signal: how much of its input the module sees. The limit is the highest healthy value; a value over it puts the module out of its healthy states with the signal's name in reason. A value that is not known is null and is never over"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["name", "value", "limit", "unit"]),
    ("properties", obj [
      ("name", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str "^[a-z][a-z0-9_]{0,63}$"),
        ("description", Json.str "Fixed per signal, unique in the list; no captured data")
      ]),
      ("value", obj [("type", strArr ["number", "null"]), ("minimum", toJson (0 : Nat))]),
      ("limit", obj [("type", Json.str "number"), ("minimum", toJson (0 : Nat))]),
      ("unit", obj [
        ("enum", enumOf SignalUnit.all),
        ("description", Json.str "ratio is a share from 0 to 1")
      ])
    ]),
    ("if", obj [("properties", obj [("unit", obj [("const", toJson SignalUnit.ratio)])])]),
    ("then", obj [("properties", obj [
      ("value", obj [("maximum", toJson (1 : Nat))]),
      ("limit", obj [("maximum", toJson (1 : Nat))])
    ])])
  ]

private def fixtureRecallDef : Json :=
  obj [
    ("type", Json.str "object"),
    ("description", Json.str "Synthetic fixture recall for one rule: how many of the rule's fixtures fired. fired must be at most fixtures and each rule appears at most once (rules the schema cannot check; the core's recall check holds them); no captured data"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["rule", "fired", "fixtures"]),
    ("properties", obj [
      ("rule", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str keyPattern),
        ("description", Json.str "The rule key, finding_info.analytic.uid; unique in the list, no captured data")
      ]),
      ("fired", obj [
        ("type", Json.str "integer"),
        ("minimum", toJson (0 : Nat)),
        ("description", Json.str "Fixtures for this rule that fired (0 to fixtures)")
      ]),
      ("fixtures", obj [
        ("type", Json.str "integer"),
        ("minimum", toJson (1 : Nat)),
        ("description", Json.str "Total synthetic fixtures run for this rule (at least 1)")
      ]),
      ("checked_at", timeSchema false (some "When these fixtures were checked (UTC)"))
    ])
  ]

private def nextStepDef (desc : String) : Json :=
  obj [
    ("type", Json.str "string"),
    ("minLength", toJson (1 : Nat)),
    ("maxLength", toJson (300 : Nat)),
    ("pattern", Json.str noCtrlPattern),
    ("description", Json.str desc)
  ]

/-- Derived JSON Schema for `Safehouse.Status.Daemon` (`status.schema.json`). -/
def statusSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "status.schema.json")),
    ("title", Json.str "Daemon status (GET /status)"),
    ("description", Json.str "Small summary for launcher tiles and the gateway overview. A value that is not known is null, never 0."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("required", strArr [
      "contract_version", "module", "version", "state", "since", "last_event_time",
      "counts", "drops", "queue_depth", "store", "ai"
    ]),
    ("$defs", obj [
      ("count", countDef),
      ("time", timeSchema true),
      ("signal", signalDef),
      ("fixture_recall", fixtureRecallDef)
    ]),
    ("properties", obj [
      ("contract_version", obj [("const", Json.str Safehouse.contractVersion)]),
      ("module", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str modulePattern),
        ("description", Json.str "Repository name, equal to metadata.product.name in its events")
      ]),
      ("version", obj [("type", Json.str "string"), ("minLength", toJson (1 : Nat))]),
      ("state", obj [("enum", enumOf DaemonOwn.all)]),
      ("reason", obj [
        ("type", strArr ["string", "null"]),
        ("description", Json.str "Why the state is not ok; short, no payloads. Parts are separated by \"; \", and the name of each coverage signal over its limit is one of them")
      ]),
      ("since", timeSchema false (some "When the current state began (UTC)")),
      ("last_event_time", obj [("$ref", Json.str "#/$defs/time")]),
      ("counts", obj [
        ("type", Json.str "object"),
        ("description", Json.str "Module-specific counters, e.g. events, alerts, flows"),
        ("propertyNames", safePropertyNames),
        ("additionalProperties", obj [("$ref", Json.str "#/$defs/count")])
      ]),
      ("drops", obj [("$ref", Json.str "#/$defs/count")]),
      ("queue_depth", obj [("$ref", Json.str "#/$defs/count")]),
      ("store", obj [
        ("type", Json.str "object"),
        ("propertyNames", safePropertyNames),
        ("required", strArr ["bytes", "events"]),
        ("properties", obj [
          ("bytes", obj [("$ref", Json.str "#/$defs/count")]),
          ("events", obj [("$ref", Json.str "#/$defs/count")])
        ])
      ]),
      ("ai", obj [
        ("type", Json.str "object"),
        ("propertyNames", safePropertyNames),
        ("required", strArr ["mode", "provider_state", "budget"]),
        ("properties", obj [
          ("mode", obj [("enum", enumOf AiMode.all)]),
          ("provider_state", obj [("enum", arr (ProviderState.all.map toJson ++ [.null]))]),
          ("budget", obj [
            ("type", strArr ["object", "null"]),
            ("propertyNames", safePropertyNames),
            ("required", strArr ["used", "cap", "unit", "window"]),
            ("properties", obj [
              ("used", obj [("type", strArr ["number", "null"]), ("minimum", toJson (0 : Nat))]),
              ("cap", obj [("type", strArr ["number", "null"]), ("minimum", toJson (0 : Nat))]),
              ("unit", obj [("enum", enumOf BudgetUnit.all)]),
              ("window", obj [("enum", enumOf BudgetWindow.all)])
            ])
          ])
        ])
      ]),
      ("coverage", obj [
        ("type", Json.str "array"),
        ("description", Json.str "What the module can see of its input. Optional; a module without it reports no coverage. A signal over its limit needs a state that is not healthy and its name in reason (a rule the schema cannot check; the core's coverage check holds it)"),
        ("items", obj [("$ref", Json.str "#/$defs/signal")])
      ]),
      ("fixture_recall", obj [
        ("type", Json.str "array"),
        ("description", Json.str "Per-rule synthetic fixture recall. Optional; a module without it reports no fixture recall. fired must be at most fixtures and each rule appears at most once (rules the schema cannot check; the core's recall check holds them)"),
        ("items", obj [("$ref", Json.str "#/$defs/fixture_recall")])
      ])
    ])
  ]

/-- Derived JSON Schema for `Safehouse.Status.Batch` (`batch-status.schema.json`). -/
def batchStatusSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "batch-status.schema.json")),
    ("title", Json.str "Batch tool status (status --json)"),
    ("description", Json.str "Printed by a tool without a daemon. A value that is not known is null, never 0."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["contract_version", "module", "version", "state", "last_run", "waiting"]),
    ("$defs", obj [("signal", signalDef), ("fixture_recall", fixtureRecallDef)]),
    ("properties", obj [
      ("contract_version", obj [("const", Json.str Safehouse.contractVersion)]),
      ("module", obj [("type", Json.str "string"), ("pattern", Json.str modulePattern)]),
      ("version", obj [("type", Json.str "string"), ("minLength", toJson (1 : Nat))]),
      ("state", obj [
        ("enum", enumOf BatchOwn.all),
        ("description", Json.str "degraded: the tool runs, but it sees less than it should; reason says why")
      ]),
      ("reason", obj [
        ("type", strArr ["string", "null"]),
        ("description", Json.str "Why the state is degraded or failed; short, no payloads. Parts are separated by \"; \", and the name of each coverage signal over its limit is one of them")
      ]),
      ("last_run", obj [
        ("type", strArr ["object", "null"]),
        ("description", Json.str "null when the tool has never run"),
        ("propertyNames", safePropertyNames),
        ("required", strArr ["id", "started", "finished", "outcome", "cost_usd", "record"]),
        ("properties", obj [
          ("id", obj [("type", Json.str "string"), ("minLength", toJson (1 : Nat))]),
          ("started", timeSchema false),
          ("finished", timeSchema true),
          ("outcome", obj [("enum", enumOf Outcome.all)]),
          ("cost_usd", obj [("type", strArr ["number", "null"]), ("minimum", toJson (0 : Nat))]),
          ("record", recordPathSchema "Path of the last-run record on disk")
        ])
      ]),
      ("waiting", obj [
        ("type", Json.str "array"),
        ("description", Json.str "What waits for the user or for a later run, and why"),
        ("items", obj [
          ("type", Json.str "object"),
          ("propertyNames", safePropertyNames),
          ("required", strArr ["what", "why"]),
          ("properties", obj [
            ("what", obj [("type", Json.str "string"), ("minLength", toJson (1 : Nat))]),
            ("why", obj [("type", Json.str "string"), ("minLength", toJson (1 : Nat))]),
            ("count", obj [("type", strArr ["integer", "null"]), ("minimum", toJson (0 : Nat))])
          ])
        ])
      ]),
      ("rule_counts", obj [
        ("type", Json.str "array"),
        ("description", Json.str "Findings per rule key, UTC day of first sight, severity at creation and current label, over the last 30 UTC days, today included. Printed whenever the tool writes findings, empty when it holds none; one row per rule, day, severity_id and label"),
        ("items", obj [
          ("type", Json.str "object"),
          ("propertyNames", safePropertyNames),
          ("required", strArr ["rule", "day", "severity_id", "label", "count"]),
          ("properties", obj [
            ("rule", obj [
              ("type", Json.str "string"),
              ("pattern", Json.str keyPattern),
              ("description", Json.str "The rule key, finding_info.analytic.uid")
            ]),
            ("day", obj [
              ("type", Json.str "string"),
              ("format", Json.str "date"),
              ("pattern", Json.str "^[0-9]{4}-[0-9]{2}-[0-9]{2}$"),
              ("description", Json.str "The UTC day the finding was first raised")
            ]),
            ("severity_id", obj [
              ("enum", enumOf Severity.all),
              ("description", Json.str "OCSF severity_id when the finding was raised")
            ]),
            ("label", obj [
              ("enum", strArr (labelNone :: Safehouse.Ocsf.Label.all)),
              ("description", Json.str "The finding's label now; none when it has none")
            ]),
            ("count", obj [("type", Json.str "integer"), ("minimum", toJson (1 : Nat))])
          ])
        ])
      ]),
      ("coverage", obj [
        ("type", Json.str "array"),
        ("description", Json.str "What the module can see of its input. Optional; a module without it reports no coverage. A signal over its limit needs a state that is not healthy and its name in reason (a rule the schema cannot check; the core's coverage check holds it)"),
        ("items", obj [("$ref", Json.str "#/$defs/signal")])
      ]),
      ("fixture_recall", obj [
        ("type", Json.str "array"),
        ("description", Json.str "Per-rule synthetic fixture recall. Optional; a module without it reports no fixture recall. fired must be at most fixtures and each rule appears at most once (rules the schema cannot check; the core's recall check holds them)"),
        ("items", obj [("$ref", Json.str "#/$defs/fixture_recall")])
      ])
    ])
  ]

/-- Derived JSON Schema for `Safehouse.Status.Healthz` (`healthz.schema.json`). -/
def healthzSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "healthz.schema.json")),
    ("title", Json.str "Health (GET /healthz)"),
    ("description", Json.str "HTTP 200 with status ok when the module works; HTTP 503 with status down and a short reason otherwise. A reader ignores a key it does not know."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["status"]),
    ("properties", obj [
      ("status", obj [("enum", enumOf Health.all)]),
      ("reason", obj [("type", Json.str "string"), ("minLength", toJson (1 : Nat))])
    ]),
    ("if", obj [("properties", obj [("status", obj [("const", toJson Health.down)])])]),
    ("then", obj [("required", strArr ["status", "reason"])])
  ]

/-- Derived JSON Schema for `Safehouse.Attention.Page` (`attention.schema.json`). -/
def attentionSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "attention.schema.json")),
    ("title", Json.str "Attention items (an attention read command, or GET /attention)"),
    ("description", Json.str "One page of things a module asks the user to look at, for the console's Attention view. Severity comes only from the module: without severity_id an item is 'review', unranked. A reader ignores a key it does not know and passes it on, so this schema refuses a wrong value in a known key and forbidden property names (__proto__, constructor, prototype, or control characters), and keeps any other unknown key. Reads are bounded by four constants, in $defs with the reason for each: page_max_bytes (1 MiB, so a page stays far under the gateway's 8 MiB read cap and a live 4.3 MB read fits in five pages), closed_item_days (30 days, the window of the per-rule counts, so a decision stays visible and undoable for as long as it is counted), log_cap_bytes (64 MiB, the size persist-watch already rotates at) and log_keep_files (4 rotated files, as persist-watch keeps). JSON Schema cannot measure a document or read a clock, so the core's code checks the first two and the core's test helper the last two."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["items", "next_cursor"]),
    ("$defs", obj [
      ("page_max_bytes", obj [
        ("const", toJson Safehouse.pageMaxBytes),
        ("description", Json.str "The most bytes one attention page may hold, 1 MiB, as encoded. The gateway refuses a read over 8 MiB, and past that the hub stops ingesting the module: a bound eight times under the cap leaves room for a page of long items, and a live read of 4.3 MB takes five pages")
      ]),
      ("closed_item_days", obj [
        ("const", toJson Safehouse.closedItemDays),
        ("description", Json.str "Days an item stays on the page after it reaches 3 Suppressed or 4 Resolved, counted from closed_at, else last_seen. 30 is the window of the per-rule counts: a decision stays visible and undoable for as long as it is counted. The item leaves only this read: the module's log and findings keep it")
      ]),
      ("log_cap_bytes", obj [
        ("const", toJson Safehouse.logCapBytes),
        ("description", Json.str "The most bytes the log file a module appends to may hold, 64 MiB. persist-watch rotates at this size; a module may set a lower cap, never a higher one. Not a field of this document: the attention read is what the log feeds, and the core's test helper holds the same number")
      ]),
      ("log_keep_files", obj [
        ("const", toJson Safehouse.logKeepFiles),
        ("description", Json.str "Rotated files kept beside a log, so a log and its rotations hold about 320 MiB at most, plus the kept lines a compaction carries. persist-watch keeps 4; the facts a module must keep are carried forward, so an older file would add no fact, only history")
      ]),
      ("cursor", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str keyPattern),
        ("description", Json.str "Opaque, bound to the module's own order: where the rest of the walk starts. Printable ASCII without spaces, double quotes or backslashes, 1 to 200 characters, so a reader can pass it back in a query or the environment unchanged; no captured data. A cursor the module did not give is a 400 (a failed read for a batch tool)")
      ]),
      ("key", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str keyPattern),
        ("description", Json.str "Printable ASCII without spaces, double quotes or backslashes, 1 to 200 characters, as finding.schema.json's rule key; no captured data")
      ]),
      ("next_step", nextStepDef "The same words as finding.schema.json's next_step: fixed per rule key or kind, no captured data"),
      ("time", timeSchema false),
      ("action", obj [
        ("type", Json.str "object"),
        ("propertyNames", safePropertyNames),
        ("required", strArr ["command"]),
        ("description", Json.str "The command that answers this item. It names a command of the module's manifest and never carries what to run: the manifest holds the target, the tier and each param's pattern, and they win over anything here"),
        ("properties", obj [
          ("command", obj [
            ("type", Json.str "string"),
            ("pattern", Json.str modulePattern),
            ("description", Json.str "A name in the module's manifest commands")
          ]),
          ("tier", obj [
            ("enum", enumOf Tier.all),
            ("description", Json.str "The tier the manifest declares, for showing; a reader that runs the command takes it from the manifest")
          ]),
          ("params", obj [
            ("type", Json.str "object"),
            ("description", Json.str "The values the module knows, by the manifest's param names; the user supplies any other declared param. The gateway checks each value against the manifest's pattern"),
            ("maxProperties", toJson (32 : Nat)),
            ("propertyNames", patternPropertyNames "^[a-z][a-z0-9_]{0,63}$"),
            ("additionalProperties", obj [
              ("type", Json.str "string"),
              ("minLength", toJson (1 : Nat)),
              ("maxLength", toJson (1024 : Nat)),
              ("pattern", Json.str noCtrlPattern)
            ])
          ])
        ]),
        ("not", obj [("anyOf", arr (Attention.Action.codec.forbidden.map fun k => obj [("required", strArr [k])]))])
      ]),
      ("item", obj [
        ("type", Json.str "object"),
        ("propertyNames", safePropertyNames),
        ("required", strArr ["uid", "title", "module"]),
        ("properties", obj [
          ("uid", obj [
            ("type", Json.str "string"),
            ("minLength", toJson (1 : Nat)),
            ("maxLength", toJson (200 : Nat)),
            ("pattern", Json.str noCtrlPattern),
            ("description", Json.str "Stable within the module, e.g. the finding's finding_info.uid")
          ]),
          ("title", obj [
            ("type", Json.str "string"),
            ("minLength", toJson (1 : Nat)),
            ("maxLength", toJson (300 : Nat)),
            ("pattern", Json.str noCtrlPattern),
            ("description", Json.str "Short; no secrets or payloads")
          ]),
          ("module", obj [
            ("type", Json.str "string"),
            ("pattern", Json.str modulePattern),
            ("description", Json.str "The writing module's repository name")
          ]),
          ("rule", obj [
            ("$ref", Json.str "#/$defs/key"),
            ("description", Json.str "The rule key: finding_info.analytic.uid of the item's finding")
          ]),
          ("kind", obj [
            ("type", Json.str "string"),
            ("pattern", Json.str "^[a-z][a-z0-9._-]*$"),
            ("maxLength", toJson (100 : Nat)),
            ("description", Json.str "The fact's family, a word the readers look up, e.g. agent.download-run; open, like the rule key")
          ]),
          ("fact_key", obj [
            ("$ref", Json.str "#/$defs/key"),
            ("description", Json.str "Names the fact the item is about, apart from any event uid: a repeated fact keeps one item, and a change of severity keeps the key. A hash when the fact's identity holds a path or other captured data")
          ]),
          ("severity_id", obj [
            ("enum", arr (Severity.all.map toJson ++ [.null])),
            ("description", Json.str "OCSF severity_id")
          ]),
          ("status_id", obj [
            ("enum", enumOf ItemStatus.all),
            ("description", Json.str "OCSF Detection Finding status_id: 1 New, 2 In progress, 3 Suppressed, 4 Resolved. The contract README maps each decision verb to one")
          ]),
          ("labels", obj [
            ("type", Json.str "array"),
            ("maxItems", toJson (1 : Nat)),
            ("items", obj [("type", Json.str "string"), ("pattern", Json.str "^[a-z][a-z0-9_-]*$")]),
            ("description", Json.str "The item's label when it has one, the finding's metadata.labels: benign, real, routine, test or the module's own")
          ]),
          ("action", obj [("$ref", Json.str "#/$defs/action")]),
          ("first_seen", obj [("$ref", Json.str "#/$defs/time")]),
          ("last_seen", obj [("$ref", Json.str "#/$defs/time")]),
          ("closed_at", obj [
            ("$ref", Json.str "#/$defs/time"),
            ("description", Json.str "When the item last reached 3 Suppressed or 4 Resolved, which closed_item_days counts from. Without it the days count from last_seen, and an item with neither stays on the page")
          ]),
          ("count", obj [("type", Json.str "integer"), ("minimum", toJson (1 : Nat))]),
          ("next_step", obj [
            ("$ref", Json.str "#/$defs/next_step"),
            ("description", Json.str "What to do next, in the module's fixed words (an incident's: its lead kind's)")
          ]),
          ("entities", obj [
            ("type", Json.str "array"),
            ("description", Json.str "What the item concerns, when the module knows it, for links in the console and for linking items"),
            ("items", obj [
              ("type", Json.str "object"),
              ("propertyNames", safePropertyNames),
              ("required", strArr ["kind", "id"]),
              ("properties", obj [
                ("kind", obj [
                  ("enum", enumOf EntityKind.all),
                  ("description", Json.str "process (process.uid), event (metadata.uid), session (an agent session), kernel_session (process.session.uid), finding (<module>/<uid>), file, package, host, rule (a rule key), module (a module's repository name, as an item's module). Closed: a reader branches on it")
                ]),
                ("id", obj [
                  ("type", Json.str "string"),
                  ("minLength", toJson (1 : Nat)),
                  ("maxLength", toJson (1024 : Nat)),
                  ("pattern", Json.str noCtrlPattern)
                ]),
                ("label", obj [
                  ("type", Json.str "string"),
                  ("minLength", toJson (1 : Nat)),
                  ("maxLength", toJson (200 : Nat)),
                  ("pattern", Json.str noCtrlPattern)
                ])
              ]),
              ("allOf", arr [
                obj [
                  ("if", obj [("properties", obj [("kind", obj [("const", toJson EntityKind.finding)])])]),
                  ("then", obj [("properties", obj [("id", obj [("pattern", Json.str "^[a-z][a-z0-9-]*/.+$")])])])
                ],
                obj [
                  ("if", obj [("properties", obj [("kind", obj [("const", toJson EntityKind.module)])])]),
                  ("then", obj [("properties", obj [("id", obj [("pattern", Json.str modulePattern)])])])
                ]
              ])
            ])
          ])
        ])
      ])
    ]),
    ("properties", obj [
      ("items", obj [("type", Json.str "array"), ("items", obj [("$ref", Json.str "#/$defs/item")])]),
      ("next_cursor", obj [
        ("anyOf", arr [obj [("$ref", Json.str "#/$defs/cursor")], obj [("type", Json.str "null")]]),
        ("description", Json.str "Where the next page starts, null only on the last page. A reader counts an item as gone only after a walk that reached null, never from one page")
      ]),
      ("core_tag", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str "^v[0-9]+\\.[0-9]+\\.[0-9]+$"),
        ("description", Json.str "The oldest safehouse-core tag whose schemas know every field this document uses")
      ])
    ])
  ]

/-- Derived JSON Schema for `Safehouse.Attention.Request` (`attention-request.schema.json`). -/
def attentionRequestSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "attention-request.schema.json")),
    ("title", Json.str "The read of one attention page"),
    ("description", Json.str "What a reader asks of an attention read. GET /attention takes these as query parameters. An attention read command takes them from the environment, SAFEHOUSE_READ_CURSOR and SAFEHOUSE_READ_LIMIT, since a read command's argv takes no params; a tool older than paging ignores both and prints every item with next_cursor null, which is still a whole walk. Both keys are optional: without a cursor the read starts at the first item, and without a limit the module picks. Whatever the limit, a page stops at attention.schema.json's page_max_bytes. A reader ignores a key it does not know and passes it on."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("properties", obj [
      ("cursor", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str keyPattern),
        ("description", Json.str "A next_cursor the module gave, unchanged: attention.schema.json's cursor")
      ]),
      ("limit", obj [
        ("type", Json.str "integer"),
        ("minimum", toJson (1 : Nat)),
        ("maximum", toJson Safehouse.attentionMaxLimit),
        ("description", Json.str "The most items the reader wants on the page; the page may hold fewer")
      ])
    ])
  ]

/-- Derived JSON Schema for `Safehouse.Ocsf.Finding` contract clauses (`finding.schema.json`). -/
def findingSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "finding.schema.json")),
    ("title", Json.str "Finding (the contract's clauses on an OCSF finding)"),
    ("description", Json.str "What the contract adds to every finding a module writes: a rule key, at most one label and, when present, the next step in remediation.desc. A finding also validates against its class's OCSF export; this schema checks only the contract's clauses and lets every other field through."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["class_uid", "metadata", "finding_info"]),
    ("$defs", obj [
      ("rule", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str keyPattern),
        ("description", Json.str "The rule key: printable ASCII without spaces, double quotes or backslashes, 1 to 200 characters. It names the rule, never one finding, and holds no captured data")
      ]),
      ("next_step", nextStepDef "The module's next step for the finding: fixed words per rule key, at most 300 characters with no control characters, no captured data, leading with the decision verb or with Open, Check or Read")
    ]),
    ("properties", obj [
      ("class_uid", obj [
        ("type", Json.str "integer"),
        ("minimum", toJson (2000 : Nat)),
        ("maximum", toJson (2999 : Nat)),
        ("description", Json.str "An OCSF Findings class. Incident Finding (2005) has no finding_info and is not checked here")
      ]),
      ("metadata", obj [
        ("type", Json.str "object"),
        ("propertyNames", safePropertyNames),
        ("properties", obj [
          ("labels", obj [
            ("type", Json.str "array"),
            ("maxItems", toJson (1 : Nat)),
            ("items", obj [("enum", strArr Safehouse.Ocsf.Label.all)]),
            ("description", Json.str "The finding's label, when it has one: benign or real from the user's decision, routine or test from code at creation")
          ])
        ])
      ]),
      ("finding_info", obj [
        ("type", Json.str "object"),
        ("propertyNames", safePropertyNames),
        ("required", strArr ["analytic"]),
        ("properties", obj [
          ("analytic", obj [
            ("type", Json.str "object"),
            ("propertyNames", safePropertyNames),
            ("required", strArr ["type_id", "uid"]),
            ("properties", obj [("uid", obj [("$ref", Json.str "#/$defs/rule")])])
          ])
        ])
      ]),
      ("remediation", obj [
        ("type", Json.str "object"),
        ("propertyNames", safePropertyNames),
        ("properties", obj [("desc", obj [("$ref", Json.str "#/$defs/next_step")])])
      ])
    ])
  ]

/-- Derived JSON Schema for batch runs (`runs.schema.json`). -/
def runsSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "runs.schema.json")),
    ("title", Json.str "Runs (a batch tool's runs read command)"),
    ("description", Json.str "The shape every runs document shares, for the console's run history. Each module adds its own fields and documents them in its own schema."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["module", "runs"]),
    ("$defs", obj [("time", timeSchema true)]),
    ("properties", obj [
      ("module", obj [("type", Json.str "string"), ("pattern", Json.str modulePattern)]),
      ("runs", obj [
        ("type", Json.str "array"),
        ("items", obj [
          ("type", Json.str "object"),
          ("propertyNames", safePropertyNames),
          ("required", strArr ["id", "started", "finished", "outcome"]),
          ("properties", obj [
            ("id", obj [("type", Json.str "string"), ("minLength", toJson (1 : Nat))]),
            ("started", obj [
              ("$ref", Json.str "#/$defs/time"),
              ("description", Json.str "null only when a run is queued and has not started")
            ]),
            ("finished", obj [
              ("$ref", Json.str "#/$defs/time"),
              ("description", Json.str "null while running")
            ]),
            ("outcome", obj [("enum", enumOf Outcome.all)]),
            ("cost_usd", obj [
              ("type", strArr ["number", "null"]),
              ("minimum", toJson (0 : Nat)),
              ("description", Json.str "null when unknown, never 0 for unknown")
            ]),
            ("record", recordPathSchema "Path of the run's record on disk")
          ])
        ])
      ])
    ])
  ]

/-- Derived JSON Schema for HTTP error bodies (`error.schema.json`). -/
def errorSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "error.schema.json")),
    ("title", Json.str "Error body (any HTTP endpoint)"),
    ("description", Json.str "The body of every 4xx and 5xx answer: 400 bad parameter, time or cursor; 404 unknown id; 503 store or dependency unavailable; 500 internal. The message is short and never holds payloads. Other fields may follow."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["error"]),
    ("properties", obj [
      ("error", obj [("type", Json.str "string"), ("minLength", toJson (1 : Nat))])
    ])
  ]

/-- Derived JSON Schema for generic list pages (`page.schema.json`). -/
def pageSchema : Json :=
  obj [
    ("$schema", Json.str draft202012),
    ("$id", Json.str (schemaId "page.schema.json")),
    ("title", Json.str "List page (any list endpoint)"),
    ("description", Json.str "One page of a list. Pass next_cursor back as cursor until it is null. Items are the module's own shape, typed in its OpenAPI document. A reader ignores a key it does not know and passes it on."),
    ("type", Json.str "object"),
    ("propertyNames", safePropertyNames),
    ("required", strArr ["items", "next_cursor"]),
    ("properties", obj [
      ("items", obj [("type", Json.str "array")]),
      ("next_cursor", obj [("type", strArr ["string", "null"]), ("pattern", Json.str keyPattern)]),
      ("core_tag", obj [
        ("type", Json.str "string"),
        ("pattern", Json.str "^v[0-9]+\\.[0-9]+\\.[0-9]+$"),
        ("description", Json.str "The oldest safehouse-core tag whose schemas know every field this document uses")
      ])
    ])
  ]

/-- Every contract schema derived directly from Lean types. -/
def generated : List (String × Json) := [
  ("status.schema.json", statusSchema),
  ("batch-status.schema.json", batchStatusSchema),
  ("healthz.schema.json", healthzSchema),
  ("attention.schema.json", attentionSchema),
  ("attention-request.schema.json", attentionRequestSchema),
  ("finding.schema.json", findingSchema),
  ("runs.schema.json", runsSchema),
  ("error.schema.json", errorSchema),
  ("page.schema.json", pageSchema)
]

/-! ### Semantic comparison and reconciliation -/

private def setEqJson (a b : List Json) : Bool :=
  let sa := a.map (·.compress)
  let sb := b.map (·.compress)
  sa.eraseDups.length == sa.length &&
  sb.eraseDups.length == sb.length &&
  sa.length == sb.length &&
  sa.all sb.contains

/-- Compares two JSON Schema nodes recursively. Object keys are compared independent of order,
and set-valued schema keywords (`enum`, `required`) are compared as duplicate-free sets. -/
partial def diffJson (path : String) (expected actual : Json) : List String :=
  match expected, actual with
  | .obj ekv, .obj akv =>
    let el := ekv.toList
    let al := akv.toList
    let missing := el.filterMap fun (k, _) =>
      if (al.lookup k).isNone then some s!"{path}.{k}: missing key" else none
    let extra := al.filterMap fun (k, _) =>
      if (el.lookup k).isNone then some s!"{path}.{k}: unexpected key" else none
    let nested := el.flatMap fun (k, ev) =>
      match al.lookup k with
      | none => []
      | some av =>
        if k == "enum" || k == "required" then
          match ev, av with
          | .arr exs, .arr axs =>
            if setEqJson exs.toList axs.toList then []
            else [s!"{path}.{k}: set mismatch (expected {ev.compress}, got {av.compress})"]
          | _, _ => [s!"{path}.{k}: expected array"]
        else
          diffJson s!"{path}.{k}" ev av
    missing ++ extra ++ nested
  | .arr exs, .arr axs =>
    if exs.size != axs.size then
      [s!"{path}: array length mismatch (expected {exs.size}, got {axs.size})"]
    else
      (exs.toList.zip axs.toList).zipIdx.flatMap fun ((ev, av), i) =>
        diffJson s!"{path}[{i}]" ev av
  | e, a =>
    if e == a then []
    else [s!"{path}: value mismatch (expected {e.compress}, got {a.compress})"]

/-- Verifies a committed schema document against its Lean-derived definition. -/
def verifySchema (name : String) (expected actual : Json) : List String :=
  diffJson name expected actual

/-- Collects every JSON pointer path where `"additionalProperties": false` appears. -/
partial def closedPaths (path : String) : Json → List String
  | .obj kv =>
    let here := match kv.toList.lookup "additionalProperties" with
      | some (.bool false) => [path]
      | _ => []
    here ++ kv.toList.flatMap fun (k, v) =>
      closedPaths (if path.isEmpty then k else s!"{path}.{k}") v
  | .arr xs =>
    xs.toList.zipIdx.flatMap fun (v, i) => closedPaths s!"{path}[{i}]" v
  | _ => []

private def getPath (j : Json) (keys : List String) : Except String Json :=
  keys.foldlM (fun cur k => cur.getObjVal? k) j

/-- The seven closed execution-guard objects in `manifest.schema.json`. Every other object
in the contract stays open so readers keep unknown keys. -/
def manifestClosedPaths : List String := [
  "$defs.route",
  "$defs.command",
  "$defs.command.properties.preview.oneOf[0]",
  "$defs.command.properties.preview.oneOf[1]",
  "$defs.read",
  "$defs.mcp_operation",
  "$defs.param"
]

/-- Verifies `manifest.schema.json` against the shared Lean contract invariants: contract
version, closed `Tier` enum, optional `unix_socket` field bounds/pattern, daemon/batch
clauses, and the open/closed `additionalProperties` split. -/
def checkManifest (doc : Json) : List String := Id.run do
  let mut errs : List String := []
  if (getPath doc ["$schema"]).toOption != some (Json.str draft202012) then
    errs := errs ++ ["manifest.schema.json.$schema: mismatch"]
  if (getPath doc ["$id"]).toOption != some (Json.str (schemaId "manifest.schema.json")) then
    errs := errs ++ ["manifest.schema.json.$id: mismatch"]
  if (getPath doc ["properties", "contract_version", "const"]).toOption != some (Json.str Safehouse.contractVersion) then
    errs := errs ++ ["manifest.schema.json.properties.contract_version.const: mismatch"]
  match getPath doc ["$defs", "command", "properties", "tier", "enum"] with
  | .ok (.arr actual) =>
    if !setEqJson (Tier.all.map toJson) actual.toList then
      errs := errs ++ ["manifest.schema.json.$defs.command.properties.tier.enum: mismatch with Tier.all"]
  | _ => errs := errs ++ ["manifest.schema.json.$defs.command.properties.tier.enum: missing"]
  if (getPath doc ["properties", "unix_socket", "type"]).toOption != some (Json.str "string") then
    errs := errs ++ ["manifest.schema.json.properties.unix_socket.type: expected string"]
  if (getPath doc ["properties", "unix_socket", "minLength"]).toOption != some (toJson (2 : Nat)) then
    errs := errs ++ ["manifest.schema.json.properties.unix_socket.minLength: expected 2"]
  if (getPath doc ["properties", "unix_socket", "maxLength"]).toOption != some (toJson Safehouse.unixSocketMaxBytes) then
    errs := errs ++ ["manifest.schema.json.properties.unix_socket.maxLength: mismatch with unixSocketMaxBytes"]
  if (getPath doc ["properties", "unix_socket", "pattern"]).toOption != some (Json.str unixSocketPattern) then
    errs := errs ++ ["manifest.schema.json.properties.unix_socket.pattern: mismatch with unixSocketPattern"]
  match getPath doc ["propertyNames"] with
  | .ok actualPn => errs := errs ++ diffJson "manifest.schema.json.propertyNames" safePropertyNames actualPn
  | .error _ => errs := errs ++ ["manifest.schema.json.propertyNames: missing"]
  if (getPath doc ["$defs", "route", "properties", "path", "pattern"]).toOption != some (Json.str routePathPattern) then
    errs := errs ++ ["manifest.schema.json.$defs.route.properties.path.pattern: mismatch with routePathPattern"]
  if (getPath doc ["$defs", "route", "properties", "path", "not", "pattern"]).toOption != some (Json.str noDotSegmentPattern) then
    errs := errs ++ ["manifest.schema.json.$defs.route.properties.path.not.pattern: mismatch"]
  for urlField in ["base_url", "openapi_url", "mcp_url"] do
    if (getPath doc ["properties", urlField, "pattern"]).toOption != some (Json.str loopbackHttpUrlPattern) then
      errs := errs ++ [s!"manifest.schema.json.properties.{urlField}.pattern: mismatch with loopbackHttpUrlPattern"]
  if (getPath doc ["properties", "stream_url", "pattern"]).toOption != some (Json.str loopbackWsUrlPattern) then
    errs := errs ++ ["manifest.schema.json.properties.stream_url.pattern: mismatch with loopbackWsUrlPattern"]
  if (getPath doc ["properties", "commands", "maxProperties"]).toOption != some (toJson (64 : Nat)) then
    errs := errs ++ ["manifest.schema.json.properties.commands.maxProperties: expected 64"]
  match getPath doc ["properties", "commands", "propertyNames"] with
  | .ok actualPn =>
    errs := errs ++ diffJson "manifest.schema.json.properties.commands.propertyNames"
      (patternPropertyNames "^[a-z][a-z0-9-]{0,63}$") actualPn
  | .error _ => errs := errs ++ ["manifest.schema.json.properties.commands.propertyNames: missing"]
  let expectedDepReq : Json := obj [
    ("base_url", strArr ["openapi_url"]),
    ("openapi_url", strArr ["base_url"])
  ]
  match getPath doc ["dependentRequired"] with
  | .ok actualDepReq =>
    errs := errs ++ diffJson "manifest.schema.json.dependentRequired" expectedDepReq actualDepReq
  | .error _ => errs := errs ++ ["manifest.schema.json.dependentRequired: missing"]
  let expectedAllOf : Json := arr [
    obj [
      ("if", obj [("properties", obj [("kind", obj [("const", Json.str "daemon")])])]),
      ("then", obj [
        ("required", strArr ["service_unit"]),
        ("anyOf", arr [
          obj [("required", strArr ["base_url", "openapi_url"])],
          obj [("required", strArr ["unix_socket"])]
        ])
      ])
    ],
    obj [
      ("if", obj [("properties", obj [("kind", obj [("const", Json.str "batch")])])]),
      ("then", obj [
        ("required", strArr ["status_command"]),
        ("not", obj [
          ("anyOf", arr [
            obj [("required", strArr ["mcp_operations"])],
            obj [("required", strArr ["unix_socket"])]
          ])
        ])
      ])
    ]
  ]
  match getPath doc ["allOf"] with
  | .ok actualAllOf =>
    errs := errs ++ diffJson "manifest.schema.json.allOf" expectedAllOf actualAllOf
  | .error _ => errs := errs ++ ["manifest.schema.json.allOf: missing"]
  let actualClosed := closedPaths "" doc
  for p in manifestClosedPaths do
    if !actualClosed.contains p then
      errs := errs ++ [s!"manifest.schema.json.{p}: expected additionalProperties: false"]
  for p in actualClosed do
    if !manifestClosedPaths.contains p then
      errs := errs ++ [s!"manifest.schema.json.{p}: unexpected additionalProperties: false"]
  return errs

/-- Verifies `process.schema.json` against shared contract invariants: `$schema`, `$id`,
open objects (no `additionalProperties: false`), `class_uid = 1007` and launch `activity_id = 1`. -/
def checkProcess (doc : Json) : List String := Id.run do
  let mut errs : List String := []
  if (getPath doc ["$schema"]).toOption != some (Json.str draft202012) then
    errs := errs ++ ["process.schema.json.$schema: mismatch"]
  if (getPath doc ["$id"]).toOption != some (Json.str (schemaId "process.schema.json")) then
    errs := errs ++ ["process.schema.json.$id: mismatch"]
  if (getPath doc ["$defs", "event", "properties", "class_uid", "const"]).toOption != some (toJson (1007 : Nat)) then
    errs := errs ++ ["process.schema.json.$defs.event.properties.class_uid.const: expected 1007"]
  if (getPath doc ["$defs", "launch", "properties", "activity_id", "const"]).toOption != some (toJson (1 : Nat)) then
    errs := errs ++ ["process.schema.json.$defs.launch.properties.activity_id.const: expected 1"]
  if (getPath doc ["properties", "events", "maxItems"]).toOption != some (toJson (1000 : Nat)) then
    errs := errs ++ ["process.schema.json.properties.events.maxItems: expected 1000"]
  match getPath doc ["propertyNames"] with
  | .ok actualPn => errs := errs ++ diffJson "process.schema.json.propertyNames" safePropertyNames actualPn
  | .error _ => errs := errs ++ ["process.schema.json.propertyNames: missing"]
  for p in closedPaths "" doc do
    errs := errs ++ [s!"process.schema.json.{p}: unexpected additionalProperties: false"]
  return errs

/-- Verifies all 11 committed schemas in `schemasDir` against the Lean types and invariants.
Returns a list of mismatch descriptions; empty means full parity. -/
def verifyAll (schemasDir : System.FilePath) : IO (List String) := do
  let mut errs : List String := []
  for (file, expected) in generated do
    let path := schemasDir / file
    if !(← path.pathExists) then
      errs := errs ++ [s!"{file}: missing file"]
      continue
    let text ← IO.FS.readFile path
    match Json.parse text with
    | .error e => errs := errs ++ [s!"{file}: parse error: {e}"]
    | .ok actual => errs := errs ++ verifySchema file expected actual
  for (file, checker) in [("manifest.schema.json", checkManifest), ("process.schema.json", checkProcess)] do
    let path := schemasDir / file
    if !(← path.pathExists) then
      errs := errs ++ [s!"{file}: missing file"]
      continue
    let text ← IO.FS.readFile path
    match Json.parse text with
    | .error e => errs := errs ++ [s!"{file}: parse error: {e}"]
    | .ok actual => errs := errs ++ checker actual
  return errs

/-- Writes the Lean-generated contract schemas to `schemasDir`. -/
def writeAll (schemasDir : System.FilePath) : IO Unit := do
  for (file, doc) in generated do
    IO.FS.writeFile (schemasDir / file) (doc.pretty ++ "\n")

end Safehouse.Schema
