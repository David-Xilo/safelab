# safehouse-core

The shared core of safehouse, a set of small programs that watch one Linux machine: sensors
record what happens (processes, network, files, packages, secrets), a hub turns their
findings into incidents, and a gateway serves every module to one local console. In the
public repository this directory sits at `core/` and holds what every module shares, for
every language:

- the **module contract**: the event envelope, `status`, `healthz`, batch status, the
  manifest with its commands, attention items, runs, live streams and MCP tools, the
  coverage signals that show a module gone blind, and the rule key and labels every
  finding carries, with JSON Schemas and synthetic golden fixtures, in
  [`contract/`](contract/README.md);
- small **Go**, **Rust** and **Lean** packages for the code that modules would otherwise
  copy.

Using the packages is optional. A module in any language meets the contract through
files, HTTP and schemas, and proves it against the fixtures here.

Current version: `v0.24.0` (tag `core/v0.24.0` in the public repository). Contract version: `0.1`.

## What is here

| Path | What |
|---|---|
| `contract/` | Contract README, `schemas/`, `fixtures/`; `cases/` (the documents each schema must accept and refuse); `conform.sh` (the conformance runner, over the fixtures and a module's read outputs); `rules/` (redaction rules, ours and gitleaks', with `cases.json`); `ocsf/` (OCSF 1.9.0 exports); `ids/` (`process-uid.json` cases) |
| `contract` (Go) | `Version` and the embedded schemas and fixtures |
| `go/ocsf` | OCSF envelope (`Product`, `Metadata`, `Device`, `NewUID`), Detection Finding 2004 with its rule key (`Analytic`), and the label words |
| `go/batch`, `go/utc` | Batch status types, per-rule counts (`RuleTally`) and the coverage check (`CoverageError`); RFC 3339 UTC time |
| `go/redact` | Redaction over `contract/rules/` (`Load`, `Text`, `IDs`) |
| `go/peeruid` | Loopback peer and listener UID verification via `/proc/net/tcp{,6}` |
| `go/schematest` | Schema checks for tests |
| `rust/` | Crate `safehouse-core`: `attention`, `id`, `logcap`, `ocsf`, `jsonl`, `peer_uid`, `status`, `unix_peer`; features below |
| `lean/` | Lake package `safehouse-core`, library `Safehouse`: `Status` (`status --json`, `healthz`, batch status with `rule_counts` and coverage), `Ocsf` (the envelope, Detection Finding 2004, labels, `remediation`), `Id` (`processUid`), `Redact` (`Redactor.load`, `text`, `ids`, `Redacted` outbound fields on `Attention`, `Ocsf` and `Status`), `Token` (`WriteToken.load`, `checkBearer`, the session cookie), `Attention` (the item, page and request, the bounds, the pager with its theorems), `LogCap` (the test helper for a module's log), `PeerUid` (loopback peer and listener UID verification via `/proc/net/tcp{,6}`), `UnixPeer` (`AF_UNIX` `SO_PEERCRED` peer UID/GID verification and `0750`/`0660` socket-path checks), `Schema` (JSON Schema derivation and verification from the Lean types) |

Rust features: `openapi` (utoipa `ToSchema` on the envelope and status types), `redact`
(`redact::Redactor` over `contract/rules/`), `schema` (`schema::check` against
`contract/schemas/`, asserting `format`; `schema::error_shapes` for a report without values),
`write-token` (`token::WriteToken`: loads the local write token from a file only its
owner can read, checks a write's `Authorization: Bearer` header in constant time, and
signs and checks the console's HttpOnly, SameSite=Strict session cookie with it).

## Using it from Go

Go 1.27 or later. Inside the public repository, a module folder beside `core/` points at it
with a `replace` in `go.mod`:

```go
replace github.com/David-Xilo/safelab/core => ../core
```

From a module in its own repository, fetch the core module at tag `core/v0.24.0` (`@v0.24.0`
in `go.mod`, or `@latest` for the newest tag):

```sh
go get github.com/David-Xilo/safelab/core@latest
```

```go
import (
	"github.com/David-Xilo/safelab/core/go/ocsf"
	"github.com/David-Xilo/safelab/core/go/redact"
)
```

A private fork needs Go to skip the public proxy and checksum server, and git to reach
GitHub with a credential:

```sh
go env -w 'GOPRIVATE=github.com/<owner>/*'   # quoted: zsh expands a bare *
gh auth setup-git
```

## Using it from Rust

Rust 1.98 or later. The crate is named `safehouse-core` and lives in `core/rust/`: it reads
`contract/` from the same checkout, which a crates.io package would not hold. Inside the
public repository, a module folder beside `core/` depends on it by path:

```toml
[dependencies]
safehouse-core = { path = "../core/rust", features = ["redact"] }
```

From a module in its own repository, pin the public repository's URL and `core/vX.Y.Z` tag
(Cargo locates the `safehouse-core` crate under `core/rust/`):

```toml
[dependencies]
safehouse-core = { git = "https://github.com/<owner>/<repo>", tag = "core/v0.24.0", features = ["redact"] }
```

```rust
let redactor = safehouse_core::redact::Redactor::load()?;
let clean = redactor.text("curl -H 'Authorization: Bearer x' https://example.org/");
```

A private fork over SSH needs cargo to fetch with the git CLI: commit
`.cargo/config.toml` with `[net] git-fetch-with-cli = true` in the user crate.

## Using it from Lean

Lean 4.35.0. The Lake package `safehouse-core` lives in `core/lean/` and reads `contract/`
from the same checkout at compile time. Inside the public repository, a module folder beside
`core/` requires it by path:

```lean
require «safehouse-core» from "../core/lean"
```

From a module in its own repository, pin the public repository's URL, `core/vX.Y.Z` tag and
`core/lean` subdirectory:

```lean
require «safehouse-core» from git
  "https://github.com/<owner>/<repo>" @ "core/v0.24.0" / "core/lean"
```

```lean
import Safehouse

def clean (line : String) : Except String String := do
  let redactor ← Safehouse.Redact.Redactor.load
  return redactor.text line
```

The build needs PCRE2's static archive and headers from the system, at the Debian and
Ubuntu x86-64 paths: `apt install libpcre2-dev`. A consumer links all five C shims through the
package and passes no link argument. A binary that uses the package starts in about 20 ms,
weighs about 125 MB and holds about 68 MiB, nearly all of it Lean's own runtime, which
`Lean.Data.Json` pulls in whole.

Closed fields are `inductive` types and open fields string maps. Each decoded object keeps
keys it does not know in `extra` and writes them back unchanged.

## Releases

One release (`core/vX.Y.Z` in the public repository, or `vX.Y.Z` in a standalone checkout)
releases the Go module, the Rust crate, the Lean package and the contract together. A change
is tagged as the next minor once merged, or the next patch when the API is unchanged.
`contract_version` changes only when the contract does: a breaking change raises it and
lists what each module must change. [CHANGELOG.md](CHANGELOG.md) has one line per tag.

## What it does at run time

Nothing of its own: this is a library that installs nothing and runs nothing. What a caller
does with it leaves the host only through that caller. The packages never read or log a key,
except the write token, which `token::WriteToken` and Lean's `WriteToken.load` read from the
file the caller names and never print.

## Checks

```sh
gofmt -l .        # prints nothing
go vet ./...
go test -race ./...
(cd rust && cargo fmt --check && cargo clippy --all-targets --all-features -- -D warnings && cargo test --all-features)
(cd lean && lake build && lake test && lake exe safehouseSchema --check)
```

`contract/conform.sh [DIR]` runs the conformance checks alone, in Go and Rust: every
fixture, and each read output in `DIR` named with its schema's prefix (contract README,
"Conformance").

The tests need no network and no key.

## Licence

Copyright 2026 The safehouse authors. Licensed under the Apache License, Version 2.0:
see [LICENSE](LICENSE). `contract/rules/gitleaks.toml` is the gitleaks default rule set
under the MIT licence: see [contract/rules/LICENSE-gitleaks](contract/rules/LICENSE-gitleaks).
The Lean package links PCRE2 (BSD-3-Clause) from the system and OpenSSL's libcrypto
(Apache-2.0) from the Lean toolchain.
