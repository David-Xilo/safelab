#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' \
  PushPolicy.lean PushPolicy/*.lean Traces.lean; then
  echo "check: an unproved step (above)" >&2
  exit 1
fi

log=$(mktemp)
trap 'rm -f "$log"' EXIT
if ! lake build 2>&1 | tee "$log"; then
  echo "check: the build failed" >&2
  exit 1
fi
if grep -q "declaration uses 'sorry'" "$log"; then
  echo "check: a proof uses sorry" >&2
  exit 1
fi

lake exe traces > "$log"
if ! cmp -s "$log" traces.json; then
  echo "check: traces.json is not the model's: run 'lake exe traces > traces.json'" >&2
  exit 1
fi
echo "check: every proof checked; traces.json is the model's"
