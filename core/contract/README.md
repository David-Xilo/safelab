# Module contract

Version 0.1. This file holds the exact shapes; what each core release changed is in
[CHANGELOG.md](../CHANGELOG.md). The machine-readable parts are in [`schemas/`](schemas)
and [`fixtures/`](fixtures): JSON Schemas (2020-12) and synthetic fixtures. The core's
Lean and Rust tests validate every fixture against its schema.

The contract is language-neutral. A module meets it through files, HTTP and
schemas. Shared code in safehouse-core is optional: each language may validate with its
own tools, and conformance is always proved against these schemas and fixtures.

## Versioning

- `contract_version` is `"0.1"` in every `status`, batch status and manifest.
- A breaking change raises the version and lists what each module must change.
- An additive clause keeps `"0.1"`; no module has to change for it.
- **Unknown keys are kept (except forbidden key names).** A reader ignores a key it does
  not know and passes the document on unchanged, so open schemas refuse a wrong value in a
  known key and never a valid unknown key: on an attention page, a list page, `healthz`, a
  `status`, a batch status and the top level of a manifest. For defense against prototype
  pollution and control-character injection, every schema refuses the property names
  `__proto__`, `constructor`, `prototype`, and any key containing C0, DEL or C1 control
  characters (`propertyNames`). Typed Rust and Lean codecs validate known fields and
  keep other keys in `extra`; JSON Schema validation enforces `propertyNames`.
  [`cases/schemas.json`](cases/schemas.json) holds accepted documents with benign unknown
  keys and refused documents with forbidden property names on each of these objects.
- **What a reader acts on stays closed.** In a manifest, a command, its param, its route,
  its preview, a read command and a described MCP operation refuse a key they do not
  name. The gateway runs or serves each of them, so a key it ignored would be a guard it
  did not apply: `param` written for `params` would drop the patterns that guard an
  `argv`. An attention item's `action` refuses `argv` and `route` for the same reason. A
  new key on one of these objects needs every reader on the release that adds it.
- **A document may say the core tag it needs.** An attention page or a list page may carry
  `core_tag`, such as `"v0.13.0"`: the oldest core tag whose schemas know every field the
  document uses. A reader that cannot read the document can name the tag to move to; no
  reader has to act on it.
- A validator older than the core release that added an optional field refuses that
  field. A module declares the field only once every reader of its documents (the
  gateway, the hub) uses that release or a later one:

  | Field | Core release |
  |---|---|
  | Manifest `commands`, `stream_url` | `v0.3.0` |
  | Command `title`, `body` | `v0.4.0` |
  | A read command as a table with `argv` and `description` | `v0.6.0` |
  | Manifest `mcp_operations` | `v0.7.0` |
  | Batch status `rule_counts` | `v0.9.0` |
  | Attention `next_step`, the words of a finding's `remediation.desc` | `v0.11.0` |
  | `status` and batch status `coverage`; batch status `reason` and state `degraded` | `v0.12.0` |
  | Page `core_tag`; unknown keys on an attention page, a list page, an entity and `healthz` | `v0.13.0` |
  | Attention `rule`, `kind`, `fact_key`, `labels`, `action` | `v0.13.0` |
  | Manifest `language = "lean"` | `v0.14.0` |
  | Attention `closed_at`; the attention request and its [bounds](#bounded-reads); the [log rule](#logs) | `v0.15.0` |
  | Attention entity kind `module` | `v0.18.0` |
  | A manifest `mcp_operations` entry as a table with `id` and `description` | `v0.19.0` |
  | Unknown keys on a `status`, a batch status and the top level of a manifest | `v0.20.0` |
  | Manifest `unix_socket` (optional beside `base_url`/`openapi_url`, or in place of them for an `AF_UNIX`-only daemon) | `v0.23.0` |

  From `v0.20.0` a validator takes a key it does not know on those three, so a later
  optional field there needs no row in this table. A field on a closed manifest object
  and a new closed value still do.

  An older validator lets `next_step` and `remediation.desc` through unchecked, since
  both objects allow other fields; from `v0.11.0` it checks their words. The same holds
  for an attention item's fields of `v0.13.0`, which any release lets through and only
  `v0.13.0` or later checks, and for `closed_at` of `v0.15.0`. From `v0.15.0` a cursor on an
  attention page has [the cursor's shape](#bounded-reads).

  **Defensive schema bounds under `0.1`.** Security hardening tightens bounds that every
  conforming module already stays within, so `contract_version` remains `"0.1"` and no
  existing module has to change:
  - Every schema refuses `__proto__`, `constructor`, `prototype` and control-character
    property names (`propertyNames`).
  - Manifest URLs (`base_url`, `openapi_url`, `mcp_url`, `stream_url`) must target a
    loopback host (`127.0.0.1`, `[::1]` or `localhost`) with an explicit port (`1..=65535`),
    at most 256 characters, and no userinfo, query, fragment, `%`, `\` or dot-segments.
    `route.path` and `console_route` are at most 256 characters with no trailing slash
    (except `"/"`), `//`, dot-segments, `?`, `#`, `\` or `%`. Manifest tables and arrays are
    capped (`commands`/`read_commands` <= 64, `params` <= 32, `argv` <= 64 items of <= 1,024
    characters, `param.pattern` <= 512 characters, `mcp_operations` <= 128).
  - List pages (`page.schema.json`) require `next_cursor` to match the printable-ASCII
    cursor shape (`^[!#-\[\]-~]{1,200}$`), matching `attention.schema.json`.
  - Attention requests cap `limit` at `10000` (enforced by schema, Rust and Lean).
  - Attention items cap `title` at 300 characters, `uid` at 200, `entities[].id` at 1,024,
    `entities[].label` at 200 (all without control characters), and `action.params` at 32
    entries of up to 1,024 characters.
  - Run `record` paths (`batch-status.schema.json`, `runs.schema.json`) are at most 512
    characters without control characters or `..` traversal segments.
  - Process reads (`process.schema.json`) bound `events` to 1..=1,000, `activity_id` to
    0..=99, `pid` to `u32`, `session.uid` to 1..=10 digits, and `uid`/`name`/`origin`
    lengths without control characters.

## Events

Every event is one OCSF 1.9.0 object, one per line in JSONL, and also in the module's
own store.

| Field | Rule |
|---|---|
| `metadata.version` | `"1.9.0"` |
| `metadata.profiles` | `datetime` and `host`; add `linux` when the event uses Linux fields |
| `metadata.uid` | UUIDv7, made by the writer |
| `metadata.product.name` | The module's repository name (e.g. `traffic-sniffer`); the same as `module` in `status` |
| `metadata.product.version` | The module's version |
| `time`, `time_dt` | When the fact happened or was captured, UTC. `time` is epoch ms (OCSF); `time_dt` keeps nanoseconds |
| `metadata.processed_time`, `processed_time_dt` | When the module processed it, UTC |
| `unmapped.<code>.*` | The only place for fields OCSF lacks, under the module code in lower case (the sniffer uses `unmapped.sniff`) |
| `device` | The host that observed the event: `hostname` or `uid` |

Further rules:
- **Facts and inferences stay apart.** An observed fact (a process started) and a
  judgment about it (it looks malicious) are separate events; findings reference the
  facts by `metadata.uid`.
- **Schema tests.** Each class a module writes has golden fixtures validated against
  the official schema export with the module's profiles:
  `https://schema.ocsf.io/schema/1.9.0/classes/<class>?profiles=datetime,host,linux`
  (send `Accept: application/schema+json`). Without the profile filter, `cloud` and
  `osint` fields become required.
- **Redaction** runs before any event leaves the host.
  Fixtures are synthetic or redacted and reviewed.

## Ownership

- Several modules may use one OCSF class. A module is the only writer of **its own
  events**, identified by `metadata.product.name`, and of its own store.
- No module writes another module's store, JSONL or alerts. A user's feedback goes
  through the owning module's API.
- **Fact owners.** When two modules could report the same fact, one owns it and the
  other links to it by `metadata.uid` or by a shared key (such as `process.uid`):

  | Fact | Owner | Others |
  |---|---|---|
  | Process exec and exit | SNIFF | AGT, PER and PKG link to it by `process.uid` |
  | Connections, DNS, TLS, HTTP seen on the host | SNIFF | IOT and NTR read them |
  | Egress decisions | OpenSnitch adapter | SNIFF links flows to them |
  | DNS filter decisions | DNS filter adapter | IOT reads them |
  | Device commands and state | CTL | GW records only that a command passed |
  | Incidents and cross-module alerts | HUB | — |

## OCSF classes per module

Each module confirms its classes with schema-tested fixtures, and adds a class only with
fixtures.

| Module | Classes |
|---|---|
| SNIFF | 1007 Process Activity, 4001 Network Activity, 4002 HTTP Activity, 4003 DNS Activity; 2004 Detection Finding |
| SEC | 2006 Data Security Finding (a secret found), 2003 Compliance Finding (key age and strength, file modes), 6007 Scan Activity (a scan run) |
| PER | 1001 File Activity, 1006 Scheduled Job Activity, 2004 Detection Finding |
| AGT | 2004 Detection Finding; 1009 Script Activity for the audited agent command |
| PKG | 2004 Detection Finding; 2002 Vulnerability Finding and 5020 Software Info later, when a consumer exists |
| ADP | OpenSnitch → 4001 Network Activity; USBGuard → 1010 Peripheral Activity; 2004 Detection Finding |
| HUB | 2005 Incident Finding, 2004 Detection Finding |
| GW | 6003 API Activity (a command passed through) |
| LIB, CLN | None: batch tools whose output no module consumes as events |

Modules not built yet take their classes when they start, with fixtures: home control
(CTL) 6003 for commands; vulnerability triage 2002 and 5020; server adapters 4003, 5001
or 2004.

## Findings

A finding is an event of an OCSF Findings class (2003, 2004, 2006, …) that has
`finding_info`; the hub's Incident Finding (2005) is not one. Every finding names its
rule and carries at most one label, so the hub can count and judge each rule the same
way in every module, and a finding may say what to do next. Schema: [`finding.schema.json`](schemas/finding.schema.json), which
checks these clauses only; the finding also validates against its class's OCSF export.

**Rule key.** `finding_info.analytic.uid`, with OCSF's required `analytic.type_id`
(`1`, Rule, for a written rule):
- printable ASCII without spaces, double quotes or backslashes, 1 to 200 characters;
- stable for the rule across versions and runs: it names the rule, never one finding;
- no captured data: no command line, path, host or payload. An indicator list is one rule
  or one rule per entry, by the entry's id, never by the indicator itself.

**Labels.** `metadata.labels` holds at most one of four words. A finding's label is the
one on its newest event; a finding with none is unlabelled.

| Label | Set by | Meaning |
|---|---|---|
| `benign` | the user's decision, through the module's own verb (a false-positive mark, an accept, an allow) | expected; nothing to do |
| `real` | the user's decision, through the module's own verb | it needed action |
| `routine` | code, when the finding is raised | closed at creation by a written rule for a known benign source |
| `test` | code, when the finding is raised | raised on purpose by an acceptance script |

- The event a decision writes (an update or close) carries `benign` or `real`. The user
  may relabel a `routine` finding.
- `test` is opt-in per finding: the acceptance script asks for it through a switch the
  module documents (a flag or an environment variable). It is never inferred from the
  finding, and a check that must prove the real path does not set it. Every later event of
  a test finding keeps `test`.
- "Resolved" and "acknowledged" are states, not labels: `status_id` keeps them.

**Next step.** `remediation.desc` is the module's next step for the finding, in words the
console shows beside the finding's own fields:
- fixed per rule key: every finding of one `finding_info.analytic.uid` carries the same
  words, and the module's tests render each rule's words;
- one or two sentences, 1 to 300 characters, no control characters (the schema checks
  this when the field is present);
- no captured data: no path, command, host, package, device, user, note text or id, so
  the words may go into attention items and MCP tool results;
- it leads with the step: the module's decision verb where the step is a decision
  ("Accept it if you installed this unit; otherwise mark it real"), or "Open", "Check"
  or "Read" where the user must look first.

A module that declares a decision command (`accept`, `allow`, `fp`, `real`, `confirm`,
`ack`) writes the words on every finding its reads list. The schema keeps the field
optional, since it cannot see the manifest; the module's own tests check it. A module may
fill the words at read time, from the rule key, for findings written before it had them.

**Per-rule counts.** A module that writes findings counts them per rule key, per UTC day
of first sight, per `severity_id` at creation and per label now (`none` when
unlabelled), over the last 30 UTC days, today included. A row has a count of at least 1;
rows of 0 are left out, and each (rule, day, severity, label) appears once. A batch tool
prints them as `rule_counts` in `status --json` ([Batch tools](#batch-tools)); a daemon
serves them as the `<prefix>_rule_findings` gauge in `/metrics`
([Metrics](#http-endpoints)). Counts hold rule keys and numbers only, so a reader never
needs captured data to count.

## HTTP endpoints

Daemons listen on `127.0.0.1` or on a local `AF_UNIX` stream socket (`unix_socket` in the
manifest, inside a directory no wider than `0750` with socket mode no wider than `0660`,
peers verified by kernel `SO_PEERCRED`). Remote access goes through the gateway.

| Endpoint | Shape |
|---|---|
| `GET /healthz` | `200 {"status":"ok"}` when the module works; `503 {"status":"down","reason":"…"}` otherwise. Schema: [`healthz.schema.json`](schemas/healthz.schema.json). Gatus checks `[STATUS] == 200` |
| `GET /status` | Summary for launcher tiles and the gateway's `/overview`. Schema: [`status.schema.json`](schemas/status.schema.json) |
| `GET /metrics` | Prometheus text, see below |
| `GET /openapi.json` | OpenAPI 3.1 generated from code |
| Any error | See [errors](#errors-and-lists) |

**`status` fields** (all required; unknown values are `null`, never `0`):

| Field | Meaning |
|---|---|
| `contract_version`, `module`, `version` | Contract version, repository name, module version |
| `state`, `since`, `reason` | `starting`, `ok`, `degraded` or `down`; when it began; a short reason when not `ok` (optional, no payloads), its parts separated by `; ` |
| `last_event_time` | UTC time of the newest event |
| `counts` | Module-specific counters (events, alerts, flows …) |
| `drops`, `queue_depth` | Events lost before the store; items waiting to be written |
| `store.bytes`, `store.events` | Store size |
| `ai.mode`, `ai.provider_state`, `ai.budget` | `jev`, `local` or `off`; provider `ok`, `degraded`, `down` or `unused`; budget `used`, `cap`, `unit` (`calls`, `tokens`, `usd`) and `window` (`minute`, `day`, `run`), or `null` without AI |
| `coverage` | What the module can see of its input: a list of [signals](#coverage). Optional; see [Versioning](#versioning) |
| `fixture_recall` | Synthetic fixture recall per rule: a list of [recall rows](#fixture-recall). Optional; see [Versioning](#versioning) |

All times are RFC 3339 in UTC with a `Z` suffix and up to nine fractional digits.

<a name="coverage"></a>

**Coverage.** A module that can go blind while it still runs says how much of its input
it sees, so a sensor that misses most of its input never reads `ok`. Each signal is one
object:

| Field | Rule |
|---|---|
| `name` | Fixed per signal, `^[a-z][a-z0-9_]{0,63}$`, unique in the list; no captured data |
| `value` | A number of at least 0, or `null` when it is not known |
| `limit` | The highest healthy value, a number of at least 0 |
| `unit` | `count`, `per_minute`, `ratio` (a share from 0 to 1, for `value` and `limit`) or `seconds` |

- A signal is **over its limit** when its value is known and greater than `limit`. A
  signal where a low value is bad is reported as its complement: the share of launches
  *without* a command line, not with one. A `null` value is never over.
- A signal over its limit puts the module in a state that is not healthy: `degraded` or
  `down` for a daemon, `degraded` or `failed` for a batch tool. Its name is one of
  `reason`'s parts, split on `; `. Other parts may say more (`store unreadable;
  argv_missing`).
- A batch tool reports its input's age the same way: a signal in `seconds` whose limit
  is the oldest input it trusts.

JSON Schema cannot compare two values in one document, so the schemas check each
signal's shape and not this rule. The core checks it: Rust
`DaemonStatus::coverage_error` and `BatchStatus::coverage_error`, and Lean
`Status.coverageProblem` and `Status.coverageError`. Rust `status::coverage_reason` and
Lean `Status.coverageReason` give the part of `reason` that names the signals over their
limits. Examples: [`status-coverage.json`](fixtures/status-coverage.json),
[`batch-status-stale-index.json`](fixtures/batch-status-stale-index.json).

<a name="fixture-recall"></a>

**Fixture recall.** A module that checks its rules against synthetic fixtures may report
per-rule recall in `status` or batch status under `fixture_recall`, so a reader can compute
`fired / fixtures` per rule without captured data. Each entry is one object:

| Field | Rule |
|---|---|
| `rule` | The rule key, `finding_info.analytic.uid`, matching `^[!#-\[\]-~]{1,200}$`, unique in the list; no captured data |
| `fired` | Non-negative integer (`0` to `fixtures`): synthetic fixtures for this rule that fired |
| `fixtures` | Positive integer (at least `1`): total synthetic fixtures run for this rule |
| `checked_at` | Optional UTC time (RFC 3339 with `Z` suffix) when these fixtures were checked |

JSON Schema cannot compare `fired` with `fixtures` or enforce unique `rule` keys across an
array, so the schemas check each row's shape and the core checks both clauses: Rust
`DaemonStatus::fixture_recall_error` and `BatchStatus::fixture_recall_error`, and Lean
`Status.fixtureRecallProblem` and `Status.fixtureRecallError`. Examples:
[`status-recall.json`](fixtures/status-recall.json),
[`batch-status-recall.json`](fixtures/batch-status-recall.json).

**Metrics.** The prefix is the module code in lower case (`sniff_`, `sec_`). Required:

| Metric | Type |
|---|---|
| `<prefix>_build_info{version,contract_version}` | gauge, always 1 |
| `<prefix>_events_total` | counter; may carry a `class_uid` label |
| `<prefix>_drops_total` | counter |
| `<prefix>_store_bytes` | gauge |

A daemon that writes findings also serves its [per-rule counts](#findings):

| Metric | Type |
|---|---|
| `<prefix>_rule_findings{rule,day,severity_id,label}` | gauge: findings of the rule key first raised on the UTC day (`YYYY-MM-DD`), at that `severity_id`, carrying that label now (`none` when unlabelled) |

A required metric whose value the module does not know is declared (`# HELP` and
`# TYPE`) with no sample. It is never a `0` sample, as in `status`, where unknown is
`null`. Example: the sniffer's `sniff_drops_total` has no sample until its store holds
capture drop samples (replays have none).

Labels never carry command lines, URLs, user names or payloads.

<a name="review-against-the-sniffer"></a>

### Errors and lists

**Errors.** Every 4xx and 5xx answer has a JSON body with a string `error`. Schema:
[`error.schema.json`](schemas/error.schema.json). Other fields may follow (the gateway's
`kind`).
- 400: a bad parameter, time or cursor. An unknown parameter should be a 400 too, so a
  typo never returns everything.
- 404: an unknown id or path.
- 503: the store or a dependency is unavailable. `healthz` keeps its own `down` body.
- 500: an internal failure, which is logged.

The message is short and never holds commands, URLs or payloads.

**Lists.** List endpoints take `limit` and an opaque `cursor`. They return
`{"items": […], "next_cursor": …}`, with `next_cursor` `null` on the last page, or
printable ASCII without spaces, double quotes or backslashes (`1` to `200` characters).
Schema: [`page.schema.json`](schemas/page.schema.json); the items are the module's own shape,
typed in its OpenAPI document.
- A client passes back only a `next_cursor` it was given.
- A walk never returns an item twice, even while the module writes.
- Each module documents its default order and what a walk can miss. For example, an
  oldest-first walk misses an event recorded late with an older time.

## Batch tools

A tool without a daemon (agent-flow runs, mop) prints `status --json`
matching [`batch-status.schema.json`](schemas/batch-status.schema.json):

| Field | Meaning |
|---|---|
| `contract_version`, `module`, `version` | As for daemons |
| `state` | `idle`, `running`, `waiting`, `degraded` (it runs, but sees less than it should) or `failed` |
| `reason` | Why the state is `degraded` or `failed`: short, no payloads, its parts separated by `; `. Optional |
| `last_run` | `id`, `started`, `finished`, `outcome` (`succeeded`, `failed`, `waiting`, `cancelled`, `running`), `cost_usd` (`null` when unknown), `record` (path of the last-run record on disk, at most 512 characters, no control characters or `..` segments); `null` before the first run |
| `waiting` | A list of `what`, `why` and an optional `count` |
| `rule_counts` | A tool that writes findings: its [per-rule counts](#findings), a list of `rule`, `day`, `severity_id`, `label` and `count`, empty when it holds none. Optional; see [Versioning](#versioning) |
| `coverage` | What the tool can see of its input, such as its index's age: a list of [signals](#coverage). Optional; see [Versioning](#versioning) |
| `fixture_recall` | Synthetic fixture recall per rule: a list of [recall rows](#fixture-recall). Optional; see [Versioning](#versioning) |

The command exits 0 when it could report, whatever the state. A batch tool gains
HTTP endpoints only when the console needs them.

**Read commands.** Until then, a batch tool can offer more read-only data through
`read_commands` in its manifest; a daemon can too, for data its CLI reads. The
gateway runs each one on request and serves its output at
`/m/{module}/read/{name}`:
- the command is an argv array, run without a shell, with a timeout and an output cap;
  it takes no params, and an `attention` read takes its [bounds](#bounded-reads) from the
  environment;
- it must only read, and print one JSON document;
- its shape is the module's own, documented with a JSON Schema in its repository
  (secret-hygiene: `docs/list.schema.json` for `findings`);
- it is declared as the argv array, or as a table with `argv` and a `description` of at
  most 1,000 characters; a described read is also an [MCP](#mcp) tool.

## Manifest

Each module ships `safehouse.module.toml` once the hub or the gateway reads it. Schema:
[`manifest.schema.json`](schemas/manifest.schema.json), applied after TOML
parsing.

| Field | Required | Meaning |
|---|---|---|
| `contract_version`, `name`, `code`, `version` | yes | `code`: the module's short upper-case code (e.g. `SNIFF`) |
| `kind` | yes | `daemon` or `batch` |
| `language` | yes | `rust`, `go`, `python`, `typescript`, `c`, `cpp` or `lean` |
| `service_unit` | daemons | systemd unit |
| `base_url`, `openapi_url` | daemons without `unix_socket` | Loopback HTTP(S) URLs (`127.0.0.1`, `[::1]` or `localhost`) with an explicit port (`1..=65535`), at most 256 characters, no userinfo/query/fragment/dot-segments (may also sit beside `unix_socket`) |
| `unix_socket` | daemons without `base_url`/`openapi_url` | Daemons: absolute path of the `AF_UNIX` stream socket (at most 107 printable ASCII bytes, no whitespace, control characters or `.` / `..` segments) |
| `status_command` | batch tools | The command that prints `status --json`: an argv array (preferred) or a string |
| `read_commands` | no | Named read-only commands, each an argv array, or a table with `argv` and `description`, that prints one JSON document. The gateway serves them at `/m/{module}/read/{name}` ([Batch tools](#batch-tools)) |
| `description`, `mcp_url`, `console_route`, `ocsf_classes` | no | For the launcher, gateway and console navigation |
| `mcp_operations` | no | Daemons: the `GET` operations the gateway serves as [MCP](#mcp) tools, each its `operationId` alone or a table with `id` (the `operationId`) and a `description` of at most 1,000 characters |
| `stream_url` | no | Daemons: the live stream's loopback WebSocket URL (`ws://` or `wss://` with explicit port, [Live streams](#live-streams)) |
| `commands` | no | The commands the module offers through the gateway ([Commands](#commands)) |

Examples: [`manifest-sniffer.toml`](fixtures/manifest-sniffer.toml),
[`manifest-example-batch.toml`](fixtures/manifest-example-batch.toml) (synthetic),
[`manifest-secret-hygiene.toml`](fixtures/manifest-secret-hygiene.toml),
[`manifest-mop.toml`](fixtures/manifest-mop.toml),
[`manifest-example-daemon.toml`](fixtures/manifest-example-daemon.toml) (synthetic),
[`manifest-example-unix-daemon.toml`](fixtures/manifest-example-unix-daemon.toml) (synthetic).

## Commands

A module offers commands only through its manifest's `commands` table, one entry per
name. The gateway passes each command through unchanged to the owning module
and records that it passed as an OCSF API Activity event. The owning module
records what it did. The console shows a command only as declared, and never assigns a
tier itself.

| Field | Required | Meaning |
|---|---|---|
| `tier` | yes | `safe`: runs at once. `confirm`: a dialog first, with the preview when there is one. `typed`: the user types the value of `confirm_param`. `cli`: the console shows the command to copy, and the gateway never runs it |
| `argv` or `route` | exactly one | `argv`: an array of 1 to 64 elements (up to 1,024 characters each), run without a shell, by batch tools and daemons alike. `route`: daemons only, `{method, path}`, `POST`, `PUT` or `DELETE`, relative to `base_url`, `path` up to 256 characters with no trailing slash (except `"/"`), `//`, dot-segments, `?`, `#`, `\` or `%` |
| `params` | when used | Each placeholder's `pattern` (a regular expression the whole value must match) and an optional `description` |
| `preview` | no | A read-only dry run, in the same form as the target: `{argv}` or `{route}` |
| `inverse` | no | The name of the command that undoes this one, offered as Undo |
| `confirm_param` | for `typed` | The param whose value the user types |
| `description` | no | One line for the console |
| `title` | no | The console's button label, at most 40 characters and no control characters; without it the console shows the command's name |
| `body` | no | `"json"`: the call carries a JSON object for the module (below). Only on a `POST` or `PUT` `route`, and never with `inverse` |

Rules the schema cannot check, which the gateway enforces when it loads a manifest (a
manifest that breaks one is refused):
- A placeholder `{name}` is a whole argv element or a whole path segment, never part of
  one. Every placeholder is declared in `params`, every declared param is used, and every
  param is required in a call.
- Patterns are anchored: the whole value must match. A value that could be read as an
  option (a leading `-`), or that holds control characters, needs a pattern that
  excludes it.
- `confirm_param` names a declared param. `inverse` names another command in the same
  catalogue, whose params are a subset of this command's. `preview` has the same form
  as the target (`argv` with `argv`, `route` with `route`) and uses only declared params.
- A `cli` command has `argv`, so the console has something to show. `purge`, and
  anything that needs `sudo`, is `cli`.
- A batch tool's command has `argv`. A daemon's command has a `route` when the daemon's
  own API does the work, and `argv` when a CLI does it outside the daemon, such as a
  decision written to the user's own file.
- Undo sends no body: an `inverse` names a command without `body`, and a command with
  `body` declares no `inverse` (the schema checks this side).

Undo calls the `inverse` with the params it declares, taken by name from the original
call; the others are dropped.

A command with `body = "json"` takes a JSON object besides its params, for text that a
path segment cannot carry, such as a note. The gateway checks only that the body
is a JSON object of at most 256 KiB, sends it to the route unchanged as
`application/json`, and records only its size in the audit log, never its content. The
module's OpenAPI types the body, and the module checks it. A `preview` of such a command
gets the same body, so its route takes it too.

Examples: `allow` and `unallow` in
[`manifest-secret-hygiene.toml`](fixtures/manifest-secret-hygiene.toml), the sniffer's
alert decisions in [`manifest-sniffer.toml`](fixtures/manifest-sniffer.toml), `cli` in
[`manifest-mop.toml`](fixtures/manifest-mop.toml), and a body and a title in the synthetic
[`manifest-example-daemon.toml`](fixtures/manifest-example-daemon.toml).

## Attention items and runs

Two read shapes for the console. A module offers either one only if it wants
to; its own `findings` and `runs` documents keep their shapes.

**Attention items.** An `attention` read command (batch tools) or `GET /attention`
(daemons) returns a [page](#errors-and-lists) of items. Schema:
[`attention.schema.json`](schemas/attention.schema.json).
- Required fields:
  - `uid`: stable within the module (at most 200 characters, no control characters);
  - `title`: short (at most 300 characters, no control characters), with no secrets or payloads;
  - `module`: the writing module's repository name.
- Optional fields:
  - `rule`: the rule key, the finding's [`finding_info.analytic.uid`](#findings), under
    the same rules.
  - `kind`: the fact's family, a lower-case word the readers look up (`agent.download-run`).
    Open, like the rule key. A reader matches on it, never on the title.
  - `fact_key`: names the fact the item is about, apart from any event uid. The module
    keeps one item per key: a repeated fact raises `count` and `last_seen`, and a change
    of severity keeps the key. It has the rule key's characters and holds no captured
    data, so a fact whose identity holds a path or a host is keyed by a hash.
  - `severity_id`: OCSF. Without it, the item is "review", unranked, because severity
    comes only from the module.
  - `status_id`: 1 New, 2 In progress, 3 Suppressed or 4 Resolved, OCSF's numbers and no
    others. New and In progress are open; [the table](#decision-verbs) says which decision
    leads to which. Without it, the module does not track the item's state.
  - `labels`: at most one word, the finding's [label](#findings); a module may add its
    own word.
  - `action`: the command that answers this item (below).
  - `first_seen`, `last_seen`: contract UTC times.
  - `closed_at`: the contract UTC time the item last reached 3 Suppressed or 4 Resolved,
    which [the days a closed item stays](#bounded-reads) count from.
  - `count`.
  - `next_step`: the item's next step, the same words as its finding's
    [`remediation.desc`](#findings) and under the same rules. The hub's incident item
    carries its lead member's words.
  - `entities`: what the item concerns, when the module knows it, as `{kind, id, label?}`.
    `kind` is closed, because a reader branches on it to make a link, so a new kind
    comes in a new core release, and a module writes it only once every reader of its
    pages uses that release (see [Versioning](#versioning)). It is one of:
    - `process`: a `process.uid`;
    - `event`: a `metadata.uid`;
    - `session`: an agent session, by the id its agent gives it (agent-guard's
      `session_id`); never a kernel session;
    - `kernel_session`: a kernel session, its `process.session.uid` as the sniffer
      writes it;
    - `finding`: another module's item, as `<module>/<uid>` (its repository name, then
      its `uid`), such as the hub's incident members; the schema checks this form;
    - `file`, `package`, `host`;
    - `rule`: a rule key, such as the hub's item for a rule over its daily budget;
    - `module`: a module, by its repository name, the same word as an item's `module`,
      such as the hub's item for a module it cannot read; the schema checks this form.
- Other fields may follow, on the page, an item, an action or an entity: see
  [Versioning](#versioning).
- Examples, one per module that writes items:
  [`attention-sniffer.json`](fixtures/attention-sniffer.json),
  [`attention-pkg-guard.json`](fixtures/attention-pkg-guard.json),
  [`attention-persist-watch.json`](fixtures/attention-persist-watch.json),
  [`attention-secret-hygiene.json`](fixtures/attention-secret-hygiene.json),
  [`attention-hub.json`](fixtures/attention-hub.json); with fields no core knows,
  [`attention-unknown-fields.json`](fixtures/attention-unknown-fields.json); one walk of
  two pages, [`attention-paged-first.json`](fixtures/attention-paged-first.json) and
  [`attention-paged-last.json`](fixtures/attention-paged-last.json).

**The action.** `action` is `{command, tier?, params?}`:
- `command` names a command of the module's [manifest](#commands). The item never says
  what to run: `argv` and `route` in an action are refused, since an item is data and
  only the manifest may declare a target. The manifest holds the target, the tier and the
  patterns, and they win over anything in the item.
- `tier` repeats the tier the manifest declares, so a reader can show it. A reader that
  runs the command takes the tier from the manifest.
- `params` holds the values the module knows, by the manifest's param names, as non-empty
  strings with no control character. The user supplies any other declared param, such as
  a `reason`. The gateway checks every value against the manifest's anchored pattern when
  the command is called, as for any call.

The schema cannot see the manifest, so a module's own tests check that each action names
a declared command with declared params.

### Bounded reads

An attention read returns one page, so what a reader holds and what the gateway passes on
stay bounded however long a module runs. Three numbers bound the read and the log behind it.
They are constants in the `$defs` of [`attention.schema.json`](schemas/attention.schema.json),
each with its reason, and the Rust and Lean constants are tested equal to them:

| Constant | Value | What it bounds |
|---|---|---|
| `page_max_bytes` | 1 MiB | One attention page, as encoded |
| `closed_item_days` | 30 days | How long a closed item stays on the read |
| `log_cap_bytes`, `log_keep_files` | 64 MiB, 4 files | A module's [log](#logs) and the rotated files beside it |

**The request.** Schema:
[`attention-request.schema.json`](schemas/attention-request.schema.json). Both keys are
optional, and other keys may follow.
- `cursor`: a `next_cursor` the module gave, unchanged. Without it the read starts at the
  first item.
- `limit`: the most items the reader wants, 1 to 10,000. Without it the module picks. A page
  stops at the limit or at `page_max_bytes`, whichever comes first, and may hold fewer.
- `GET /attention` takes them as query parameters. An `attention` read command takes them
  from the environment, `SAFEHOUSE_READ_CURSOR` and `SAFEHOUSE_READ_LIMIT`, since its argv
  takes no params. A tool older than paging ignores both and prints every item with
  `next_cursor` `null`, which is still a whole walk.

**The page.** It follows [the rules for lists](#errors-and-lists), and:
- `next_cursor` is `null` only on the last page. It is opaque and bound to the module's order:
  printable ASCII without spaces, double quotes or backslashes, 1 to 200 characters, with no
  captured data, so a reader can pass it back in a query or the environment unchanged.
- A reader counts an item as gone only after a walk that reached `null`, never from one page.
- An item that alone does not fit on a page cannot be served, since a walk could not pass
  it. The writer leaves it out and counts it in a [coverage](#coverage) signal.

**The days a closed item stays.** An item in 3 Suppressed or 4 Resolved leaves the read more
than `closed_item_days` after `closed_at`, else `last_seen`, because a decision stays visible
and undoable for as long as the [per-rule counts](#findings) count it. At exactly 30 days it
stays. An open item stays, and so does an item with no status or no time it can read. Leaving
the read is not deletion: the module's log and `findings` keep the item.

JSON Schema cannot measure a document or read a clock, so the core checks both: Rust
`attention::page_bound_error` and `AttentionItem::expired`, Lean `Attention.boundProblem` and
`Attention.Item.expired`. Lean also has the pager, `Attention.cut` and `Attention.cutItems`,
with theorems that a page never exceeds its bound, that a walk never repeats an item and that
the cursor is `null` only at the end. Rust leaves the pager to each module's own order.

### Logs

A module's append-only log keeps one rule, so it cannot grow without end:
- **The cap.** The file it appends to holds at most `log_cap_bytes`, 64 MiB; a file at the cap
  passes. A module may set a lower cap, never a higher one.
- **Rotation.** At the cap the file moves to `<log>.1`, the older ones move up, and
  `log_keep_files`, 4 rotated files, are kept: `<log>.5` never exists.
- **Compaction.** Every file ends on a whole line, and each line the module must not lose is
  still in the live file or a rotated one, byte for byte. That set is the lines of its open
  and suppressed findings; a log with no such set, such as an audit log, keeps none.

A module's tests call the core's helper on the log its own rotation left: Rust `logcap::check`
and `logcap::check_compaction`, Lean `LogCap.check` and `LogCap.checkCompaction`. A test may pass a small cap to rotate quickly. Each
fails a log over its cap or a file too many, and the second also a file cut inside a line or a
kept line that is gone. Their messages hold counts and file suffixes, never a path or a line,
since a log holds captured data.

### Decision verbs

A decision verb is a command name in a module's manifest. Each one moves an item the same
way, whichever module declares it, so a reader needs no per-module table. A transition the
table does not list is refused, not ignored.

| Verb or event | From | To | Label | Who |
|---|---|---|---|---|
| first event of a fact | none | 1 | | every module; the hub for incidents |
| `ack` | 1 | 2 | | the hub, the sniffer |
| `accept` | 1, 2 | 3 | `benign` | pkg-guard, persist-watch |
| `allow` | 1, 2 | 3 | | secret-hygiene |
| `fp` | 1, 2 | 3 | `benign` | the sniffer, with its cascade |
| `real` | 1, 2, 3, 4 | 1 or 4 | `real` | 1 where the module keeps the finding for work (persist-watch, which un-accepts a 3); 4 where it records it as done (the sniffer, on a closed alert) |
| `reopen` | 3, 4 | 1 | none | the hub, persist-watch; secret-hygiene spells it `unallow` and writes an event |
| `resolve` | 1, 2 | 4 | | the hub, the sniffer |
| gone fact | 1, 2 | 4 | | the hub (a departed member fact, or 24 h quiet); every module's fold |
| fact seen again | 4 | 1 | | the hub; the sniffer opens a new alert in the same group |

`suppress` and `confirm`, which no module declares yet, are other words for `accept` and
`real`. A module's other commands (`entry-add`, `apply`, `restore`, `purge`) are not
decisions and change no item.

The table is code: Lean `Attention.Verb.ofName?` reads a command name, and
`Attention.Input.moves` holds for each row's transitions and no others (`Input.targets` lists
them). Theorems there prove that every target is one of the four `status_id` values, that
`accept`, `allow`, `fp` and `resolve` move only an open item and only to a closed status, that
from a closed status only `real`, `reopen` and a fact seen again give an open one, that `real`
never gives 3, and that `ack` moves only a New item. The Lean tests check this table row by
row against the code; a change to one changes the other.

**Runs.** A batch tool's `runs` read command prints `{module, runs}`. Schema:
[`runs.schema.json`](schemas/runs.schema.json).
- Each run has:
  - `id`;
  - `started` (UTC, or `null` before it starts);
  - `finished` (UTC, or `null` while it runs);
  - `outcome`: as in `last_run`, `running`, `succeeded`, `failed`, `waiting` or
    `cancelled`;
  - optionally `cost_usd` (`null` when unknown) and `record`.
- Every other field is the module's own, documented in its own schema.
- Examples: `runs-*.json` in [`fixtures/`](fixtures), one per module that has runs today.

## Live streams

A daemon with a live stream serves it as a WebSocket at `<base_url>/stream` and
declares it with `stream_url`.
- The client may pass `after`, a cursor the stream sent earlier. Without it, the stream
  starts at the newest data. A cursor the stream did not send is a 400.
- Each text message is one JSON object with a non-empty string `cursor`, which clients
  treat as opaque and pass back unchanged. Every other field is the module's own,
  documented in its OpenAPI document.
- The module paces its frames. An empty frame may serve as a heartbeat.
- The gateway serves each stream as server-sent events at `/m/{module}/stream`, one event
  per frame with the `cursor` as the event id. Until it reads `stream_url`,
  it assumes `<base_url>/stream` for every daemon.

## MCP

The gateway serves every module's described reads as read-only MCP tools, so a module
needs no MCP code of its own.

**Tools from reads.** The gateway builds a tool from each read a module describes:
- **A read command** with a `description` ([Batch tools](#batch-tools)) is the tool
  `<code>.<name>`, with `-` in the name written `_` (`sec.findings`). It takes no
  arguments: its input schema is an empty object.
- **A daemon's `GET` operation** in its OpenAPI document (`openapi_url`) is the tool
  `<code>.<operationId>` when the manifest lists its `operationId` in `mcp_operations`.
  An operation not listed is never a tool, whatever its document says: a generator
  writes an `operationId` and a summary for every route. A listed id matches
  `^[a-z][a-z0-9_]*$`; a generator's default id changes when its route or function is
  renamed, so a daemon sets the id explicitly on each operation it lists. Its arguments are
  the operation's path and query parameters, each with its schema and description; path
  parameters are required, and query parameters as the operation says. The contract's
  own endpoints (`/healthz`, `/status`, `/metrics`, `/openapi.json`) and the live stream
  are never tools. A listed `operationId` that the document lacks, or that names an
  operation other than `GET`, one of those endpoints or the stream, is left out and
  logged.
- **A tool's description comes from the manifest**, never from the document: an
  operation's `description` and `summary` are generated from the daemon's code and would
  reach the client's model unread. An `mcp_operations` entry is the `operationId` alone (a
  string) or a table `{ id = "...", description = "..." }` (an object); a reader tells the
  two apart by that type. A table's `description`, 1 to 1,000 characters, says what the
  operation returns and when to use it, as a read command's does, and is the tool's
  description. An id alone is still a tool, described in words the gateway writes from
  the manifest alone, such as the module's name and the id. A module lists an id once,
  in either form; a later duplicate is dropped as any duplicate tool is.
- `<code>` is the manifest's `code` in lower case. A tool's name is unique: the gateway
  keeps read commands first, then `GET` operations, then the module's own server, and
  logs and drops a later duplicate. The gateway's own tools are `gw.*`.
- **A call** runs the read as `/m/{module}/read/{name}` or `/m/{module}/api/{path}` do.
  The result is the read's JSON document. A failed read, or a module's 4xx or 5xx, is a
  tool error carrying the contract's `error` text. A page read takes `cursor` and `limit`
  as declared, and the client walks the pages.

**Opt-in.** A read command without a description is not a tool, and neither is a `GET`
operation that the manifest does not list. A tool's result goes to the MCP
client and, through it, to whatever model the client runs, which may be off the host. A
module describes a read command, or lists a `GET` operation, only when its output may go
there: secrets redacted in code and no captured payloads, as for any off-host call.
For a `GET` operation the list is that gate, not its document's description, which a
generator writes anyway. The description, in the manifest, says what the read returns and
when to use it.

**A module's own server.** A module writes its own MCP server, with the official SDK for
its language, only for tools its reads cannot express (the sniffer's query tools),
and declares it with `mcp_url` (Streamable HTTP). Its tools are named `<code>.<verb>`
(`sniff.query_events`) and only read. The gateway lists and calls them under the same
names.

**Nothing changes anything.** Every tool only reads: commands never become tools. Tools
that change anything exist only in CTL (safe commands under its policy).

## Conformance

A module conforms to 0.1 when:
1. its event fixtures validate against the OCSF schema exports it uses;
2. its `status` (or `status --json`), `healthz` and manifest fixtures validate against
   the schemas in `schemas/`, and a live response does too; a status with `coverage`
   also meets the [coverage](#coverage) rule, and one with `fixture_recall` meets the
   [fixture recall](#fixture-recall) rule;
3. `/metrics` exposes the required metrics;
4. a daemon's error and list bodies validate against `error.schema.json` and
   `page.schema.json`;
5. its finding fixtures validate against `finding.schema.json` as well as their OCSF
   export, so a finding without a rule key fails, and a module that writes findings
   serves its per-rule counts; a module that declares a decision command writes the
   [next step](#findings) on every finding its reads list;
6. from `v0.15.0`, a module that pages its attention read keeps to
   [bounded reads](#bounded-reads), and a module that appends a log passes the
   [log helper](#logs) in its tests;
7. from `v0.16.0`, a process sensor that serves `GET /processes/{uid}` matches
   `process.schema.json`: the read lists the process's own OCSF Process Activity events,
   and its launch carries `process.uid`, `process.pid` and `device.boot_uid`, with the
   parent's `uid`, the session's `uid` (its leader's pid, in digits), `process.name` and
   `unmapped.sniff.origin` when it has them. An incident reader walks these fields to the
   process an incident is anchored on, so a missing one loses the anchor without an error.

Each module records its own conformance in its tests and evidence. The fixtures in
`fixtures/` show valid documents; `contract/conform.sh` validates each one against its
schema in Lean and in Rust.

**The runner.** `contract/conform.sh [DIR]` checks every fixture, and every read output in
`DIR` when given, against the schemas `cases/schemas.json` gives its file name's prefix,
in Lean and in Rust, and runs the shared cases. It names the tag of the checkout it runs in;
to check outputs against the tag a module pins, run it in a checkout of that tag (from
`v0.16.0`). Both validators assert `format`, so a `date-time` must be a real time: a
pattern alone takes `2099-13-01T00:00:00Z`. Name each output with its prefix, such as
`status-<module>.json`, `attention-<module>.json`, `manifest-<module>.toml` or
`process-<module>.json`. A problem reads `<file> against <schema>: at <path>: <keyword>`
and never quotes a value, so a report on a real read holds no captured data; the outputs
themselves stay where they were written. The tests that plant a bad time in a fixture and
strip a process read's anchor fields, then restore them, show the runner fails on each. Each document in `fixtures/invalid/` breaks one rule, which the file name names
after the schema's prefix: a status matches its schema and breaks the coverage clause; an
attention page fails its schema at that one key.
[`cases/schemas.json`](cases/schemas.json) names each one with its rule, and the core's
tests check that each one fails it.

## Shared data

Data more than one module reads, kept here so no module copies it. Using it is
optional, like the code.
- [`cases/schemas.json`](cases/schemas.json): what every implementation's contract suite
  checks. `prefixes` gives each fixture name prefix the schemas its fixtures must match.
  `schemas` gives each schema, by its path under `contract/`, the documents it must
  `accept` and `refuse`. A case holds a `reason` and a `doc`, or a `fixture` under
  `fixtures/`. A refused case may name `at`, the path the schema refuses it at, or
  `coverage` / `fixture_recall`, words of the semantic clause's refusal, when the schema
  accepts it and only that clause refuses it. A new refusal is one line in this file. Readers: Rust
  `rust/tests/contract.rs` and Lean `lean/SafehouseTest.lean`.
- [`rules/`](rules/README.md): redaction rules for secrets in command lines and text
  (ours and gitleaks', MIT), with `cases.json`, the cases every loader must pass
  Loaders: Rust `redact` in `rust/`, Lean `Safehouse.Redact` in `lean/`.
- [`ids/process-uid.json`](ids/process-uid.json): `process.uid`, the identity of one
  process instance, is the UUIDv5 of `<boot_id>:<pid>:<start_ticks>` (the kernel's
  `boot_id`, the pid, and the start time in clock ticks since boot, `/proc/<pid>/stat`
  field 22) in the namespace the file names, with the cases every implementation passes
  Code: Rust `id::process_uid` in `rust/`, Lean `Id.processUid` in `lean/`.
- [`ocsf/`](ocsf): OCSF 1.9.0 class exports for classes that two writers share, with
  profiles `datetime` and `host`. Today `detection_finding.schema.json` (2004), used by
  the Rust and Lean finding types and validated against
  `fixtures/ocsf-detection-finding-*.json`. A class with one writer keeps its export in
  that module.

These files are not part of `contract_version`: a rules update changes what is
redacted, not a shape. Each core release notes rule changes in
[CHANGELOG.md](../CHANGELOG.md).
