# pkg-guard

Checks package installs against known-malicious npm, PyPI and crates.io packages before
they run, and audits project lockfiles and installed host packages against known-malicious
packages, published advisories and CISA's Known Exploited Vulnerabilities (KEV) catalogue.
Nothing about your installs or projects leaves the machine.

## What it does

- **`pkg-guard update`** builds and refreshes a local sorted index of OSV `MAL-` records
  (about 234,000), a local advisory index (`advisories.tsv` for npm, PyPI, crates.io, Go
  and the host's Ubuntu release), and CISA's KEV list (`kev.txt`) from public exports.
  Daily delta lists (`modified_id.csv`) keep the index current without full re-downloads.
- **`pkg-guard lookup ECOSYSTEM NAME [VERSION]`** queries the local index by binary search
  in a few milliseconds.
- **Install shims** for `npm`, `pip`, `pip3`, `uv` and `cargo` intercept install commands
  before the real package manager runs, adding a few milliseconds per install.
- **`pkg-guard audit`** checks versions pinned in lockfiles under configured project roots
  and packages installed on the host against the local indexes, completely offline.
- **Structured reads and review commands** (`list`, `attention`, `status`, `advisories`,
  `accept`, `reopen`, `observe`) expose findings in OCSF 2004 / safehouse contract shapes,
  declared in [`safehouse.module.toml`](safehouse.module.toml).
- **Split-UID shim-bypass watcher (`pkg-guard watch` / `pkg-guard observe`)** polls
  `traffic-sniffer`'s `AF_UNIX` API (`SO_PEERCRED`-verified) every 15 minutes as
  `User=safehouse` (`ProtectHome=yes`, `RestrictAddressFamilies=AF_UNIX`), identifies
  unshimmed package installs, and submits validated package observations (never command
  lines or URLs) through the gateway's batch bridge (`[commands.observe]`) to raise `High`
  `pkg.installed` findings on OSV hits and `Medium` on unpinned hits or agent-origin
  unshimmed installs.

One binary, written in Lean 4 with small C shims (`libcurl`, `libzip`, file locking/atomic
writes, `execv`/`execve` and deadline-bounded Unix socket I/O). The five install shims are
symlinks to the same binary, dispatched on `argv[0]`.

## Build and install standalone

Building requires Lean 4 and Lake matching [`lean/lean-toolchain`](lean/lean-toolchain)
(via [elan](https://github.com/leanprover/elan)), Clang, and system development packages
`libcurl4-openssl-dev`, `libzip-dev` and `libpcre2-dev` (for `safehouse-core`). Running
`lake test` or `./check.sh` also requires `python3`. The built binary needs no Lean or
Python installation at runtime.

```sh
cd lean && lake build
install -D -m 0755 .lake/build/bin/pkg-guard ~/.local/bin/pkg-guard
```

Verify the build, C FFI checks, Lean proofs and test suite:

```sh
./check.sh
```

`./check.sh` runs [`scripts/check-ffi.py`](scripts/check-ffi.py) (static C FFI ABI and
safety gate), `lake build` (binary, proofs, vectors and axiom check) and `lake test`
(local fake-server update, lockfile and host audit, shim end-to-end checks, reads,
commands and shipped systemd unit checks).

### Quick start

```sh
pkg-guard update                        # first run downloads public OSV exports and KEV
pkg-guard lookup npm left-pad           # exit 0: no known-malicious record
pkg-guard shims install                 # create shim symlinks in ~/.local/lib/pkg-guard/bin
pkg-guard audit --root ~/projects       # audit lockfiles and host packages offline
pkg-guard advisories                    # list latest audit findings (--json for audit.json)
pkg-guard list                          # list blocked installs (--json matches docs/list.schema.json)
pkg-guard attention --json              # open findings and health issues as contract attention items
pkg-guard status --json                 # contract batch status, rule counts and coverage signals
pkg-guard accept --reason TEXT pkg-...  # mark an install or audit finding as accepted
pkg-guard reopen pkg-...                # reopen an accepted finding
```

## Shims

`pkg-guard shims install` creates symlinks for `npm`, `pip`, `pip3`, `uv` and `cargo` in
`~/.local/lib/pkg-guard/bin` and prints one line to add to your shell rc file. Place that
line after nvm, pyenv, uv and cargo PATH setup so the shims come first on `PATH`.

- **Checked commands:** `npm install` (and aliases `i`, `add`, `in`, `ins`, `inst`,
  `install-clean`, `ci`, `exec`, `create`), `pip install`, `pip3 install`,
  `uv pip install`, `uv pip sync`, `uv add`, `uv tool install`, `uv tool run`,
  `uv run --with`, `cargo install` and `cargo add`. Every other invocation passes straight
  through via `execve` to the next real binary on `PATH`.
- **What a check reads:** the registry packages named on the command line; the
  requirement files named by `-r`/`--requirement` (`pip`, `uv pip install`, `uv add`),
  `uv pip sync` and `--with-requirements`, with nested `-r` (from the folder of the file
  as named, as pip and uv read it) and a `pyproject.toml`'s `[project].dependencies`,
  each line read both as pip and as uv read it; and on a bare `npm install` or an
  `npm ci`, the project's `npm-shrinkwrap.json` or `package-lock.json` pins plus each
  `package.json` dependency the lockfile's top-level entry does not settle: no entry, a
  linked folder, another package behind an alias, a URL, git or archive spec, or another
  exact version (`--prefix` names the project). A URL, git or archive source
  that names its package (`name@https://…`, `name @ https://…`) is checked by that name
  as unpinned. The shim never fetches a file or a URL.
- **Version build metadata:** `pkg-guard --version` and `status --json` give the release
  and the commit built, `0.4.0+<short-sha>`, with `-dirty` for a tree with changes.
- **On a malicious match:** the shim prints the `MAL-` record IDs, writes a High OCSF 2004
  Detection Finding to `events.jsonl` and exits 1 without running the real tool. When only
  some versions are known-malicious and no version is pinned, the shim blocks with a
  Medium finding, listing the bad versions and the real tool's path.
- **Fail-open on missing index:** if the data directory or index is missing or unreadable,
  the shim warns on stderr and runs the real tool unchecked. An index older than 7 days
  warns and is still checked. A requirement file, `package.json` or lockfile that cannot
  be read, and a URL, git or archive source that names no package or a requirement line
  the shim cannot parse, are a warning naming the file or the count, and the tool runs.
- **Release-age cooldown:** on default-index install and resolve commands for `npm`
  (`install`, `ci`, `exec`, `create`, `update` and aliases), `pip`/`pip3` (`install`,
  `download`, `wheel`) and `uv` (`pip install`/`sync`/`compile`,
  `tool install`/`run`/`upgrade`), the shim injects the tool's native cutoff environment
  variable (`npm_config_before`, `PIP_UPLOADED_PRIOR_TO`, `UV_EXCLUDE_NEWER`) set to
  `now - 72h` in UTC RFC 3339 (`YYYY-MM-DDTHH:MM:SSZ`) at `execve` without altering `argv`
  or making network calls. Project-lockfile `uv` commands (`add`, `run`, `sync`, `lock`)
  are excluded so `uv.lock`'s `[options].exclude-newer` never churns or breaks `--locked`.
  Commands or environment variables naming `--no-index`, `--find-links`/`-f`, or a custom
  index/registry URL skip injection so local wheel folders and private mirrors without
  upload-time metadata keep working. Configure the floor in `~/.config/pkg-guard/cooldown`
  (`$XDG_CONFIG_HOME/pkg-guard/cooldown` if set; one value: `N`, `Nh`, `Nd`, `0` or `off`,
  up to `8760h`; `#` comments allowed). Disable for one command with
  `PKG_GUARD_NO_COOLDOWN=1`, or set the tool's own cutoff via flag (`--before`/`--no-before`,
  `--uploaded-prior-to`, `--exclude-newer`), env var (`npm_config_before`,
  `NPM_CONFIG_BEFORE`, `PIP_UPLOADED_PRIOR_TO`, `UV_EXCLUDE_NEWER`), or config file
  (`.npmrc` `before`, `pip.conf` `uploaded-prior-to`, `uv.toml`/`pyproject.toml`
  `exclude-newer`). Known gaps: stable `cargo` (`-Z min-publish-age` is nightly-only)
  receives no cutoff env var, and `pip < 26.0` silently ignores `PIP_UPLOADED_PRIOR_TO`
  (`pip >= 26.0` enforces it).
- **Test harness marker:** a block whose `MAL-` IDs are all listed in the data directory's
  `test-records` file (one ID per line) is labelled `test`, and later attempts keep that
  label. Environment variables cannot set the `test` label.
- **Not checked by shims:** a URL, git or archive source that names no package, local
  paths, a `package.json` range the locked version no longer meets (npm resolves a new
  version), and transitive dependencies outside a lockfile (those are checked by
  `pkg-guard audit` once pinned in one).

## Lockfile and host audit

`pkg-guard audit` scans lockfiles under configured roots up to 8 levels deep, skipping
hidden directories, `node_modules`, `target`, `vendor`, `venv` and `__pycache__`, without
following symlinks.

- **Supported lockfiles:** `package-lock.json` (versions 2 and 3), `Cargo.lock`,
  `uv.lock`, `go.mod` and `requirements*.txt` (`==` pins only). Registry packages only;
  path, git and workspace entries are skipped.
- **Roots:** pass `--root DIR` (repeatable), or list one path per line in
  `~/.config/pkg-guard/audit-roots` (`$XDG_CONFIG_HOME/pkg-guard/audit-roots` if set;
  absolute or `~/` paths, `#` comments). Without roots, `audit` records a `waiting`
  status.
- **Host sources (offline):**
  - Running kernel (`linux-image-$(uname -r)` in `/var/lib/dpkg/status`) and installed
    dpkg packages, checked by source package against Ubuntu advisories for the host's
    release from `/etc/os-release`.
  - Go binaries in `~/go/bin` and `~/.local/bin`, parsed directly in Lean from each ELF
    binary's `.go.buildinfo` section (no `go` subprocess required).
  - Global npm packages under nvm (`$NVM_DIR/versions/node/*/lib/node_modules`, else
    `~/.nvm/versions/node/*/lib/node_modules`), parsed directly in Lean from each package's
    `package.json` without needing `npm` on systemd's `PATH` (merged with `npm ls -g --json`
    when present; no host paths appear in findings or attention items).
  - `uv tool list` (PyPI, offline).
  - Any absent or failing host source is skipped, counted in the log line, and its
    previously open findings stay open rather than closing prematurely.
- **Severity:** High for a known-malicious version or a CVE on CISA's KEV list, Medium for
  an advisory rated high or critical, and Low for the rest. Only High audit findings
  appear in `attention --json`; all severities appear in `pkg-guard advisories`.
- **Finding lifecycle:** a new finding appends a Create event to `audit-events.jsonl`;
  upgrading the package or removing the lockfile appends a Close event. An unreadable
  lockfile keeps its project's findings open and counts toward `unreadable_lockfiles`.
  Unsupported lockfile formats (`pnpm-lock.yaml`, `yarn.lock`, `bun.lock`, `poetry.lock`,
  `Pipfile.lock`, `pdm.lock`, `npm-shrinkwrap.json`, `Gemfile.lock`, `composer.lock`) and
  requirements files without `==` pins are counted as unsupported.

## Reads and review commands

- **`list --json`** returns one record per install finding uid, conforming to
  [`docs/list.schema.json`](docs/list.schema.json), including optional `rule` and `label`
  fields and `skipped_lines` if any corrupt lines were ignored.
- **`attention --json`** returns open install findings, unaccepted High audit findings,
  and coverage health items (`pkg.index_stale` when the index is older than 7 days,
  `pkg.unread_lockfiles` with counts only and never paths when lockfiles could not be
  read). Supports cursor pagination via `SAFEHOUSE_READ_CURSOR` and `SAFEHOUSE_READ_LIMIT`.
- **`status --json`** emits the safehouse contract batch status: `last_run`, `waiting`,
  `rule_counts` over 30 days, `coverage` signals (`index_age` limit 7 days,
  `unreadable_lockfiles` limit 0), and `fixture_recall` rows (`{rule, fired, fixtures,
  checked_at}`) evaluated offline against synthetic `MAL-2099-*` / `*-2099-*` fixtures for
  `pkg.malicious_package`, `pkg.vulnerable_package` and `pkg.installed`. A run still marked
  `running` after 2 hours reads `failed`.
- **`accept` and `reopen`** append an Update event (Suppressed with label `benign`, or
  New without label; `test` findings keep `test`) to `events.jsonl` for an install uid or
  to `audit-events.jsonl` for an audit uid. A new blocked install attempt reopens an
  accepted install finding. Neither changes what the shims block.

## Systemd user timer

Unit templates live in
[`deploy/systemd/pkg-guard-update.service`](deploy/systemd/pkg-guard-update.service) and
[`deploy/systemd/pkg-guard-update.timer`](deploy/systemd/pkg-guard-update.timer). The
daily timer runs `pkg-guard update` (prefixed with `-` so the audit still runs on the
existing index if downloads fail, while `status --json` reports the failed update)
followed by `pkg-guard audit`.

The service sets `UMask=0077`, `RestrictAddressFamilies=AF_UNIX AF_INET AF_INET6`,
`NoNewPrivileges=yes`, `TimeoutStartSec=2h` and `MemoryMax=2G`. `pkg-guard update` fetches
over `https` only (plain `http` only on loopback for tests) and refuses an index or KEV
rebuild that shrinks by more than 10%; pass `pkg-guard update --accept-shrink` to accept a
genuine drop.

```sh
install -D -m 0644 -t ~/.config/systemd/user \
  deploy/systemd/pkg-guard-update.service \
  deploy/systemd/pkg-guard-update.timer
systemctl --user daemon-reload
systemctl --user enable --now pkg-guard-update.timer
```

Run `pkg-guard update` once manually before relying on the shims, and create
`~/.config/pkg-guard/audit-roots` with the project directories you want audited.

### Optional split-UID shim-bypass timer (`User=safehouse`)

When running alongside `traffic-sniffer` and `safehouse-gateway` (`safehouse-batch.socket`),
[`deploy/systemd/pkg-guard-watch.service`](deploy/systemd/pkg-guard-watch.service) and
[`deploy/systemd/pkg-guard-watch.timer`](deploy/systemd/pkg-guard-watch.timer) run
`/usr/local/libexec/pkg-guard watch` every 15 minutes as `User=safehouse` with
`ProtectHome=yes`, `ProtectSystem=strict`, `StateDirectory=pkg-guard-watch` (`0700`), and
`RestrictAddressFamilies=AF_UNIX`. The service reads `/etc/safehouse/write.token`, verifies
`/run/safehouse/sniff-api.sock` and `/run/safehouse/gateway.sock` via pinned `SO_PEERCRED`
checks, and submits unshimmed installs through `[commands.observe]` without storing command
lines, URLs or host paths.

```sh
sudo install -D -m 0755 lean/.lake/build/bin/pkg-guard /usr/local/libexec/pkg-guard
sudo install -D -m 0644 -t /etc/systemd/system \
  deploy/systemd/pkg-guard-watch.service \
  deploy/systemd/pkg-guard-watch.timer
sudo systemctl daemon-reload
sudo systemctl enable --now pkg-guard-watch.timer
```

Undo:

```sh
sudo systemctl disable --now pkg-guard-watch.timer
sudo rm -f /etc/systemd/system/pkg-guard-watch.service \
           /etc/systemd/system/pkg-guard-watch.timer \
           /usr/local/libexec/pkg-guard
sudo systemctl daemon-reload
```

## What it reads, writes and downloads

- **Writes (data directory):** `$XDG_DATA_HOME/pkg-guard`, else
  `~/.local/share/pkg-guard` (override with `--data DIR`; shims always use the default).
  Files are written mode 0600 with atomic rename and `fsync`: `index.tsv`,
  `advisories.tsv`, `kev.txt`, `index.meta.json`, `events.jsonl`, `audit.json`,
  `audit-events.jsonl`, `runs/` (newest 100 records per kind), `writer`, and optional
  `test-records`. `events.jsonl` and `audit-events.jsonl` rotate at 64 MiB keeping up to
  4 archives (`.1` to `.4`), retaining open and accepted findings in the live log. A
  relative `HOME` or `XDG_DATA_HOME` is refused.
- **Reads:** `~/.config/pkg-guard/audit-roots`, `~/.config/pkg-guard/cooldown`,
  package-manager cutoff configs (`.npmrc`, `pip.conf`, `uv.toml`, `pyproject.toml`),
  lockfiles under those roots,
  `/etc/os-release`, `/proc/sys/kernel/osrelease`, `/var/lib/dpkg/status`, ELF headers of
  regular files in `~/go/bin` and `~/.local/bin`, nvm global `package.json` files under
  `$NVM_DIR/versions/node` (or `~/.nvm/versions/node`), and offline output of `uv tool list`
  and `npm ls -g --json` when present. `pkg-guard watch` (when installed as a `User=safehouse`
  system timer) reads `/etc/safehouse/write.token`, its `0700` cursor file under
  `/var/lib/pkg-guard-watch/`, and `/run/safehouse/{sniff-api,gateway}.sock` over `AF_UNIX`.
- **Downloads (public data only):** whole OSV ecosystem exports (`all.zip`,
  `modified_id.csv`, changed record JSONs) and CISA's KEV JSON catalogue. It never calls
  the OSV query API and never sends any package name, lockfile or path off the host.
  `PKG_GUARD_OSV_URL` and `PKG_GUARD_KEV_URL` override the upstream base URLs for local
  mirrors or tests.
  - Malicious package records come from
    [ossf/malicious-packages](https://github.com/ossf/malicious-packages) (Apache-2.0).
  - Ubuntu advisories come from
    [canonical/ubuntu-security-notices](https://github.com/canonical/ubuntu-security-notices)
    (filtered locally to the host's Ubuntu release).
  - The KEV catalogue is published by CISA (public domain).

## Remove

To disable and remove a standalone installation:

```sh
systemctl --user disable --now pkg-guard-update.timer
rm -f ~/.config/systemd/user/pkg-guard-update.service \
      ~/.config/systemd/user/pkg-guard-update.timer
systemctl --user daemon-reload
rm -rf ~/.local/lib/pkg-guard
rm -f ~/.local/bin/pkg-guard
```

Remove the `PATH` line added for `~/.local/lib/pkg-guard/bin` from your shell rc file and
open a new shell. Configuration (`~/.config/pkg-guard/`) and local state/indexes
(`~/.local/share/pkg-guard/`) remain until deleted manually.

## Licence

Licensed under the [Apache License, Version 2.0](LICENSE).
