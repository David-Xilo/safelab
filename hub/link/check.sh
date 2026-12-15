#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' \
  Link.lean Link/*.lean; then
  echo "check: an unproved step (above)" >&2
  exit 1
fi

log=$(mktemp)
probe=$(mktemp --suffix=.lean)
trap 'rm -f "$log" "$probe"' EXIT
if ! lake build 2>&1 | tee "$log"; then
  echo "check: the build failed" >&2
  exit 1
fi
if grep -q "declaration uses 'sorry'" "$log"; then
  echo "check: a proof uses sorry" >&2
  exit 1
fi

# Every theorem of Link/Proofs.lean rests on Lean's own three axioms at most.
{
  echo 'import Link'
  grep -oE '^theorem [A-Za-z_.]+' Link/Proofs.lean | sed 's/^theorem /#print axioms Link./'
} > "$probe"
lake env lean "$probe" > "$log" 2>&1
theorems=$(grep -c '^theorem ' Link/Proofs.lean)
extra=$(grep -oE "\[[^]]*\]" "$log" | tr -d '[] ' | tr ',' '\n' |
  grep -vxE 'propext|Classical.choice|Quot.sound|' || true)
if grep -q 'error' "$log" || [ -n "$extra" ]; then
  cat "$log" >&2
  echo "check: a theorem rests on more than propext, Classical.choice and Quot.sound" >&2
  exit 1
fi
echo "check: $theorems theorems checked, none with sorry or an axiom of its own"
