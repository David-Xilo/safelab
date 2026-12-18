# safehouse

safehouse is a set of small programs that watch one Linux machine for the person who
uses it. Sensors record what happens on the machine and flag what looks wrong; a hub
links their findings into incidents and keeps the few that need a person's attention.
Everything runs on the machine it watches; no module uploads what it records.

This repository holds the shared core and the modules published so far, each in its own
folder. Each module builds, tests and installs alone, from its own folder and `core/`.

## The modules

| Folder | What it watches |
|---|---|
| [core/](core/) | Nothing itself: it holds the contract every module meets and the Rust and Lean packages the modules share |
| [pkg-guard/](pkg-guard/) | Package installs. It stops an `npm`, `pip`, `uv` or `cargo` install of a known-malicious package before the real tool runs, and audits the lockfiles under your project folders and the machine's own packages against known-malicious packages, published advisories and the catalogue of exploited vulnerabilities |
| [hub/](hub/) | The other modules. It reads their findings, links findings that share a process, a session, an event or a time window into incidents, rates each alert rule against a daily budget and writes a weekly digest of counts |

Each folder's README says what the module reads, writes and downloads, how to run it and
how to remove it.

## How a module plugs in

A module is its own program. It shares no process, library or database with the others.
What it shares is one contract, written down in [core/contract/](core/contract/README.md)
as a README, JSON Schemas and example documents:

- **A manifest.** Each module ships `safehouse.module.toml`: its name, a short upper-case
  code, its kind (`daemon` or `batch`), its language and how to reach it. A daemon names
  its local `AF_UNIX` socket (or local URL) and its systemd unit; a batch tool names the
  command that prints its status. The manifest also lists the read-only commands and reads
  the module offers, and the commands a person may run through it.
- **A status.** A daemon serves `GET /healthz`, `GET /status`, `GET /metrics` and its
  OpenAPI document over an `AF_UNIX` socket verified with `SO_PEERCRED` (or on `127.0.0.1`);
  a batch tool prints `status --json`. Both say whether the module works and what it can
  still see of its input, so a module that went blind shows up as such.
- **Events.** Every fact and every finding is one OCSF 1.9.0 event, one per line in
  JSONL. A finding carries a rule key, a severity and a label, and the module counts its
  findings per rule.
- **Attention items.** What a person should look at, the module serves as attention
  items: a bounded, paged read that the hub collects.

The hub reads each module through a local `AF_UNIX` HTTP/1.1 gateway that serves every
module's reads, as the contract describes. The gateway is not part of this repository:
give the hub its socket path with `--gateway`.

The core's packages implement these shapes, but using them is optional: a module in any
language conforms when what it prints and serves validates against the schemas.
`core/contract/conform.sh DIR` checks every example in the contract and each output saved
in `DIR` under its schema's prefix (such as `status-<module>.json` or
`manifest-<module>.toml`), in Lean and in Rust.

A module here names the core by a relative path into `core/`, never by a URL: a Cargo
dependency `{ path = "../core/rust" }` or a Lake `require` from the `core/lean` folder. A
new module does the same, and needs nothing else from this repository.

## Build and install one module

Take the module's folder and `core/`, side by side as they are here: a clone of this
repository, or a copy of those two folders alone. Install the toolchains the folder pins:

- Rust: the channel in its `rust-toolchain.toml`.
- Lean: the version in its `lean-toolchain`, through [elan](https://github.com/leanprover/elan),
  and Clang. The Lean builds link libraries from the system, at the Debian and Ubuntu
  x86-64 paths: PCRE2 for the core, curl and libzip for pkg-guard, SQLite for the hub.
  `apt install clang libpcre2-dev libcurl4-openssl-dev libzip-dev libsqlite3-dev python3`
  installs them all (`python3` is used only by test suites, not by the built binaries).

Then build and test from the module's folder, for example the hub:

```sh
cd hub
link/check.sh
lake build
formal/check.sh
```

A Rust crate runs `cargo test --locked`, and a Lean package runs `lake build` and then
`lake test` where its lakefile names a test driver. Every module here builds and passes
its tests this way in a container that holds only its folder and `core/`, so nothing else
is needed.

Installing a module, its binaries and the systemd unit or timer it runs under, and
removing it again are in its folder's README.

## Licence

Licensed under the Apache License, Version 2.0: see [LICENSE](LICENSE). A file under
another licence is named, with that licence, in its folder's README.
