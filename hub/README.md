# safehouse-hub

Incidents, daily alert evaluations, and weekly digests across safehouse modules. The hub
polls each module through a local `AF_UNIX` HTTP/1.1 gateway, links related findings into
OCSF 2005 incidents, serves open items for an Attention view, and writes only its own store.
It makes no outbound network calls off the host and calls no language model.

## What it does

- **Ingest.** Every 30 s the hub reads `/overview` from the gateway and fetches each
  module's findings (using paginated `attention` reads where declared, or `findings` /
  sniffer `/alerts` and `/attention`). Each finding becomes one member holding IDs,
  timestamps, severity, rule key, label, and a fixed kind code from
  [`hub/Hub/Kinds.lean`](hub/Hub/Kinds.lean) — never titles, file paths, command lines, or
  evidence payloads.
- **Incidents.** After each pass, `Link.link` ([`link/Link/Model.lean`](link/Link/Model.lean),
  proved in [`link/Link/Proofs.lean`](link/Link/Proofs.lean)) links members by anchor
  process, agent session, shared event, or time (within 15 minutes of the opening member
  during an incident's first hour) and records each change as an OCSF 2005 event in SQLite
  and `events.jsonl` (rotated at 64 MiB). A module absent from two consecutive valid
  `/overview` passes has its open findings closed as Resolved (`Link.close_after_two_passes`).
- **Attention.** Each open incident, each alert rule over its daily budget, and each
  detected hub or module health issue is served on `GET /attention` in the contract's
  attention item shape. A Medium finding opens an incident alone only when its rule meets
  the precision and label-count threshold; High and above always open. Each incident and
  member carries fixed plain-language descriptions and next-step guidance from
  [`hub/Hub/Kinds.lean`](hub/Hub/Kinds.lean).
- **Alert evaluation.** Each UTC day, per rule, the hub computes volume, inbox counts,
  opened incidents, and labelled precision against daily budgets (defaults: at most 1 High,
  3 Medium, and 0 Low open per rule per day; precision ≥ 0.5 over ≥ 10 labels in 30 days).
  `safehouse-hub-lean check` prints each day's summary and exits 1 if any rule is over
  budget.
- **Weekly digest.** On Monday after 08:00 local time (`TZ`), or on the first start after,
  the hub computes the previous week's digest: incidents opened/resolved/open, per-module
  new and closed finding counts by severity, failed runs, downtime, rules over budget, and
  refused writes — counts and IDs only.
- **`AF_UNIX` authentication and `SO_PEERCRED` checks.** The hub serves `/run/safehouse/hub.sock`
  (`0660` inside `0750` `/run/safehouse`) and reads `/run/safehouse/gateway.sock` over
  `AF_UNIX` stream sockets verified with `Safehouse.UnixPeer` (`safehouse-core`). Incoming
  connections verify kernel `SO_PEERCRED` before parsing HTTP: own UID may reach all routes
  (still checking `Origin`, loopback `Host`, and `Authorization: Bearer <token>` against the
  mode-0600 write-token file on every route except `GET /healthz`), UID 0 may probe
  `GET`/`HEAD /healthz` only, and all other UIDs are refused. Outbound gateway calls pin the
  socket directory (`<= 0750`, non-symlink) and socket inode (`<= 0660`, non-symlink) and
  verify `SO_PEERCRED` via `connectVerified` before sending any request or token.
- **Local desktop notification.** In system-unit mode, `run --notify-socket /run/safehouse-notify/notify.sock`
  connects non-blockingly with a bounded timeout over a pinned directory/socket inode and verifies
  `SO_PEERCRED` to the desktop-session `safehouse-notify` user unit
  (`safehouse-hub-lean notify-daemon`), sending only a closed 64-byte wire line
  (`v1 <incidents> <none|high|critical|fatal> <health>\n`, or `v1 ping\n` for quiet-pass
  recovery). `safehouse-notify` verifies `SO_PEERCRED` (allowing only `User=safehouse`), formats
  fixed words and normal urgency itself, and invokes `/usr/bin/busctl --user` (or
  `/usr/bin/notify-send` when configured via `--backend`) in a cleared environment
  (`DBUS_SESSION_BUS_ADDRESS` and `XDG_RUNTIME_DIR` only, 5 s timeout, process-group kill).
  `run --notifier <absolute-path>` remains pluggable for tests and standalone runs.

## What the hub needs from a gateway

The hub reads modules exclusively through a local `AF_UNIX` HTTP/1.1 gateway (default
`/run/safehouse/gateway.sock`). A gateway is not included in the first public set; any local
gateway or test harness serving the hub must run under the hub's UID/GID with a mode-`0660`
socket inside a mode-`0750` non-symlink directory and provide:

1. **Authentication.** Accept `Authorization: Bearer <token>` (using the shared
   `write.token` file) on requests from the hub, and send that same bearer token when
   proxying requests to the hub's routes (all routes except `GET /healthz`).
2. **Module registry (`GET /overview`).** Return JSON `{ "modules": [...] }` where each
   entry carries:
   - `name` (valid manifest name `^[a-z][a-z0-9-]*$`), `code`, `kind` (`"daemon"` or
     `"batch"`), `read_commands` (array of declared read names such as `"attention"`,
     `"findings"`, `"runs"`), `status` (contract status object or `null`), and `error`
     (`null` or `{ "kind": "...", "message": "..." }`; `kind: "manifest"` marks an invalid
     manifest so departure closing fails closed).
3. **Module reads.** Proxy read commands under `/m/{module}/read/{read}`:
   - `GET /m/{module}/read/attention` (optional `?cursor=` pagination returning
     `{ "items": [...], "next_cursor": ... }` per `safehouse-core`'s attention schema).
   - `GET /m/{module}/read/findings` (when declared alongside or instead of `attention`,
     for rule keys, labels, and module-specific findings).
   - `GET /m/{module}/read/runs` (when declared, for weekly digest failed-run counts).
4. **Optional process sensor pass-through.** If a `traffic-sniffer` module is listed in
   `/overview`, proxy:
   - `GET /m/traffic-sniffer/api/alerts?status=all&limit=500[&cursor=...]`
   - `GET /m/traffic-sniffer/api/attention?limit=500[&cursor=...]`
   - `GET /m/traffic-sniffer/api/processes/{uid}` (conforming to `safehouse-core`'s
     `process.schema.json`, used for process-tree anchor resolution)
   - `GET /m/traffic-sniffer/api/events/{uid}` (fallback event-to-process lookup)

The hub exposes its own module manifest in [`safehouse.module.toml`](safehouse.module.toml)
and OpenAPI 3.1 document in [`docs/openapi.json`](docs/openapi.json).

## Build and run

The hub is pure Lean 4 plus small C shims: the daemon in [`hub/`](hub/), the proved
linking and departure core in [`link/`](link/), the frozen push policy model in
[`formal/`](formal/), the SQLite, systemd-notify and `AF_UNIX` shims in
[`c/sqlite.c`](c/sqlite.c), [`c/notify.c`](c/notify.c) and [`c/unix.c`](c/unix.c), and
[`c/build.c`](c/build.c), the version `/status` reports, the manifest's and the commit:
`0.1.0+<commit>` (`+unknown` outside git). Building requires Lean and Lake matching
[`lean-toolchain`](lean-toolchain) (via elan), `libsqlite3-dev` 3.46 or later (tested with
3.46.1; `lake build` stops on an older one), and `libpcre2-dev` (for `safehouse-core`). The
built binary needs no Lean installation at runtime.

```sh
lake build
mkdir -m 700 /tmp/hub-scratch
.lake/build/bin/safehouse-hub-lean run \
  --listen /tmp/hub-scratch/hub.sock \
  --gateway /tmp/hub-scratch/gateway.sock \
  --state-dir /tmp/hub-scratch
.lake/build/bin/safehouse-hub-lean ingest --gateway /tmp/hub-scratch/gateway.sock --state-dir /tmp/hub-scratch
.lake/build/bin/safehouse-hub-lean check --state-dir /tmp/hub-scratch
.lake/build/bin/safehouse-hub-lean notify-daemon --socket /tmp/hub-scratch/notify.sock --allow-user "$(id -u)"
.lake/build/bin/safehouse-hub-lean openapi
.lake/build/bin/safehouse-hub-lean routes
```

- `--state-dir` is required on `run`, `ingest`, and `check` so a manual invocation never
  opens a live store by accident.
- `--listen` defaults to `/run/safehouse/hub.sock`, `--gateway` to `/run/safehouse/gateway.sock`,
  and `--write-token` to `/etc/safehouse/write.token`.
- `--notifier` and `--notify-socket` are optional and mutually exclusive; `--notifier` takes
  an absolute binary path, `--notify-socket` takes an absolute `AF_UNIX` socket path with
  optional `--notify-user` and `--notify-group`.
- `check` accepts `--day`, `--from`/`--to`, `--json`, `--reread-days`, and budget flags
  (`--high-a-day`, `--medium-a-day`, `--low-open`, `--alone-precision`, `--alone-labels`).

To verify the proofs and build:

```sh
./check.sh
```

`./check.sh` runs the C FFI static gate, [`link/check.sh`](link/check.sh) (verifying all
linking and departure theorems with zero `sorry` and standard Lean axioms only),
`lake build` (refusing any Lean compiler import), [`formal/check.sh`](formal/check.sh), and
the C and Python suites when present.

## Service setup

Systemd unit templates live under [`deploy/systemd/`](deploy/systemd/) and
[`deploy/tmpfiles/safehouse-hub.conf`](deploy/tmpfiles/safehouse-hub.conf):

- **`safehouse-hub.service`** (system unit, `User=safehouse`, `Group=safehouse`,
  `SupplementaryGroups=safehouse-notify`): runs `/usr/local/bin/safehouse-hub-lean` serving
  `/run/safehouse/hub.sock` (`RuntimeDirectory=safehouse`, `0750`, `RuntimeDirectoryPreserve=yes`),
  state in `/var/lib/safehouse-hub` (`StateDirectory=safehouse-hub`, `0700`), reading
  `/run/safehouse/gateway.sock` with `/etc/safehouse/write.token` (`0600`), optional
  `/etc/safehouse/hub.env`, `RestrictAddressFamilies=AF_UNIX`, `IPAddressDeny=any`,
  `ProtectSystem=strict`, `ProtectHome=yes`, `ProtectProc=invisible`, `PrivateTmp=yes`,
  `PrivateDevices=yes`, `MemoryDenyWriteExecute=yes`, `NoNewPrivileges=yes`, `UMask=0077`,
  `SystemCallFilter=@system-service`, `SystemCallErrorNumber=EPERM`, `MemoryMax=1G`,
  `LimitCORE=0`, `CoredumpFilter=0`, `WatchdogSec=10min`.
- **`safehouse-notify.socket` + `safehouse-notify.service`** (desktop-session user units, bound
  to `graphical-session.target`): binds `/run/safehouse-notify/notify.sock` (`0660`, group
  `safehouse-notify`, inside `0750` `/run/safehouse-notify`), accepts only
  `SO_PEERCRED`-verified peers running as `User=safehouse` (`Group=safehouse`), parses only fixed
  severity/count enums (plus exact `v1 ping\n` for D-Bus readiness recovery), and calls
  `/usr/bin/busctl --user` (`org.freedesktop.Notifications`, with `--backend /usr/bin/notify-send`
  also supported) with fixed words and normal urgency.
- **Network:** `AF_UNIX` only (`RestrictAddressFamilies=AF_UNIX`); nothing leaves the host.

To read an authenticated endpoint manually without placing the token on a command line:

```sh
sudo runuser -u safehouse -- bash -c '
  curl -s --unix-socket /run/safehouse/hub.sock \
    -H @<(printf "%s\n" "Authorization: Bearer $(< /etc/safehouse/write.token)") \
    http://localhost/status
'
```

## Routes

Served on `/run/safehouse/hub.sock` (and behind a gateway at `/m/safehouse-hub/api/...`). The full
specification is in [`docs/openapi.json`](docs/openapi.json), with sample payloads in
[`docs/fixtures/`](docs/fixtures/).

| Route | What |
|---|---|
| `GET /healthz`, `/status`, `/metrics`, `/openapi.json` | Contract health, status, Prometheus metrics, and OpenAPI document |
| `GET /incidents`, `/incidents/{uid}` | Incident pages and one incident with its members' link reasons and timeline |
| `GET /attention` | Open incidents, alert rules over budget, and hub/module health issues as attention items |
| `GET /digests`, `/digests/latest`, `/digests/{id}` | Weekly digests |
| `GET /evaluations`, `/evaluations/latest`, `/evaluations/{day}` | Daily alert evaluations, per rule against budgets |
| `POST /incidents/{uid}/ack`, `/resolve/{reason}`, `/reopen` | Incident decisions (declared in `safehouse.module.toml`; 401 without the write token) |

The manifest exposes `incidents`, `incident`, and `digest_latest` as read-only MCP
operations (counts, IDs, and fixed kind words only).

## Undo

`scripts/install.sh` installs the built binary and units (keeping `/etc/safehouse` `0750 root:safehouse`
and `/etc/safehouse/write.token` `0600 safehouse:safehouse`), stores root-only `0700` backups and
rollback manifests under `/var/lib/safehouse-hub-backups/before-<commit>`, preserves the pre-migration
user store intact, requires explicit opt-in for `--migrate-from-user`, `--migrate-state` (rebuilt clean
without SQLite triggers/views and without `notified.json`), and `--migrate-env` (`SAFEHOUSE_HUB_*`
allowlist only), and supports `--dry-run` (with optional `--staging <dir>`), `--check`, and
`--undo <commit>`. An undo across a store schema migration reverts the store first (from schema 11 to 10):

```sh
sudo systemctl stop safehouse-hub.service
sudo -u safehouse sqlite3 /var/lib/safehouse-hub/hub.db "DROP INDEX members_status ; PRAGMA user_version = 10 ;"
sudo scripts/install.sh --undo <commit>
```

To disable and remove a system-unit installation:

```sh
sudo systemctl disable --now safehouse-hub.service
systemctl --user disable --now safehouse-notify.socket safehouse-notify.service
sudo rm -f /etc/systemd/system/safehouse-hub.service /etc/tmpfiles.d/safehouse-hub.conf /usr/local/bin/safehouse-hub-lean
rm -f ~/.config/systemd/user/safehouse-notify.socket ~/.config/systemd/user/safehouse-notify.service
sudo systemctl daemon-reload
systemctl --user daemon-reload
```

Remove `safehouse-hub` from the gateway's module list. State stays under
`/var/lib/safehouse-hub/` until deleted manually.

## Licence

Licensed under the [Apache License, Version 2.0](LICENSE).
