#!/bin/sh
# The conformance runner: checks every fixture, and the read outputs in DIR when given,
# against the schemas cases/schemas.json gives each file name's prefix, in Go and in Rust
# at this checkout's tag. A report names the file, the path and the keyword, never a value.
#
#   contract/conform.sh [DIR]
#
# Name each output in DIR with its schema's prefix, such as status-<module>.json,
# attention-<module>.json, manifest-<module>.toml or process-<module>.json.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
if [ $# -gt 1 ]; then
	echo "usage: contract/conform.sh [DIR]" >&2
	exit 2
fi
if [ $# -eq 1 ]; then
	if [ ! -d "$1" ]; then
		echo "conform: $1 is not a directory" >&2
		exit 2
	fi
	SAFEHOUSE_CONFORM_DIR=$(cd "$1" && pwd)
	export SAFEHOUSE_CONFORM_DIR
else
	unset SAFEHOUSE_CONFORM_DIR
fi
cd "$root"
echo "conform: at $(git describe --tags --always --dirty 2>/dev/null || echo 'an untagged copy')"
failed=""
go test -count=1 -v ./contract/ -run 'TestEveryFixtureMatchesItsSchema|TestSchemaCases|TestConform' ||
	failed="$failed Go"
(cd rust && cargo test --quiet --features schema --test contract -- --nocapture \
	every_fixture_matches_its_schema schema_cases_hold conform_) || failed="$failed Rust"
if [ -n "$failed" ]; then
	echo "conform: failed in$failed"
	exit 1
fi
echo "conform: passed in Go and Rust"
