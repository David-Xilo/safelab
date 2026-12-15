#!/bin/sh
# safehouse-hub's check command: C FFI static checks, linking proofs, Lean build, frozen push
# proofs, and the Python check suites when present.
set -eu
cd "$(dirname "$0")"

# Lean v4.35 C FFI static checks:
# 1. Refuse stale erased-world `lean_obj_arg w` (or `b_`/`u_` variants) in C shims.
# 2. Refuse pure `@[extern]` declarations (`opaque`, `def`, `constant`, `abbrev`, single- or
#    multi-line) in Lean sources whose final return type is not `IO`, `BaseIO`, or `EIO`.
if grep -nE '\b(b_|u_)?lean_obj_arg[[:space:]]+w\b' c/*.c; then
    echo "check.sh: stale lean_obj_arg w parameter found in c/*.c" >&2
    exit 1
fi
python3 - <<'PY'
import re, sys
from pathlib import Path

def strip_comments(src: str) -> str:
    """Replace Lean comments with spaces while preserving newlines for line numbers."""
    out = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        ch = src[i]
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif src[i:i+2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
        elif src[i:i+2] == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        else:
            if ch == '"':
                in_str = True
            out.append(ch)
            i += 1
    return "".join(out)

def return_type(sig: str) -> str:
    """Return the final codomain after the top-level `:` (and any top-level arrows)."""
    depth = 0
    colon = None
    i, n = 0, len(sig)
    while i < n:
        ch = sig[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if sig[i:i+2] == ":=":
                sig = sig[:i]
                break
            if ch == ":" and colon is None:
                colon = i
        i += 1
    if colon is None:
        return ""
    ty = sig[colon + 1:]
    # Find last top-level arrow `->` or `→` in ty.
    depth = 0
    last_arrow = None
    i, n = 0, len(ty)
    while i < n:
        ch = ty[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ty[i:i+2] == "->":
                last_arrow = i + 2
                i += 2
                continue
            if ch == "→":
                last_arrow = i + 1
        i += 1
    if last_arrow is not None:
        ty = ty[last_arrow:]
    return ty.strip()

ATTR_RX = re.compile(r"@\[[^\]]*\bextern\b[^\]]*\]")
DECL_STOP = re.compile(
    r"\n(?=(?:@\[|(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:opaque|def|abbrev|constant|theorem|lemma|structure|inductive|class|instance|namespace|end|section|#)))"
)

bad = []
for root in ("hub", "link", "formal"):
    base = Path(root)
    if not base.is_dir():
        continue
    for path in sorted(base.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_comments(raw)
        for m in ATTR_RX.finditer(cleaned):
            start = m.end()
            while start < len(cleaned) and cleaned[start] in " \t\r\n":
                start += 1
            stop_m = DECL_STOP.search(cleaned, start)
            end = stop_m.start() if stop_m else len(cleaned)
            # Also stop at a blank line after the declaration starts.
            blank = re.search(r"\n[ \t]*\n", cleaned[start:end])
            if blank:
                end = start + blank.start()
            header = cleaned[start:end]
            ret = return_type(header)
            if not re.match(r"^(?:Base|E)?IO\b", ret):
                line = raw.count("\n", 0, m.start()) + 1
                preview = " ".join(raw[m.start():end].split())[:120]
                bad.append(f"{path}:{line}: {preview}")

if bad:
    for item in bad:
        print(f"check.sh: pure @[extern] must return IO, BaseIO, or EIO: {item}", file=sys.stderr)
    sys.exit(1)
PY

link/check.sh
lake build
# The daemon starts the runtime alone. A `Lean.*` or `Lake.*` module among its imports, its own or
# core's (`Safehouse.Json` is `Lean.Data.Json`, and `Safehouse.Redact.Rules` reads its files with
# a `meta import` of the elaborator, which counts as well), makes Lean's emitted C start the whole
# compiler in every process: 130 MB of binary and 77 MB resident, against 16 MB and 20 MB.
if [ ! -f .lake/build/ir/Main.c ] || grep -q '^lean_initialize();' .lake/build/ir/Main.c; then
    echo "check.sh: .lake/build/ir/Main.c is missing or calls lean_initialize: the daemon imports a module of the Lean compiler" >&2
    exit 1
fi
formal/check.sh
if [ -d scripts ]; then
    scripts/check-c.sh
    scripts/check-routes.py
    scripts/check-failures.py
    scripts/check-blackbox.py
    scripts/check-notify.py
    scripts/check-replay.py
    scripts/check-install.py
fi
