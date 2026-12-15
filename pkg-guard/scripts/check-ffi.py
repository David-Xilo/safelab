#!/usr/bin/env python3
"""Static C FFI safety check for pkg-guard.

Enforces:
1. No stale erased IO.RealWorld parameters (`lean_obj_arg w`, `b_lean_obj_arg w`,
   `lean_object *w`) in `lean/c/*.c`.
2. No `lean_io_result_mk_ok` / `lean_io_result_mk_error` inside scalar-returning
   `LEAN_EXPORT` functions (prevents `BaseIO UInt8` ABI mismatches).
3. No pure `@[extern]` declarations taking mutable/external handle types
   (`NonemptyType`-backed types or opaque `Type` handles) in `lean/**/*.lean`:
   every `@[extern]` operating on a handle must return `IO` or `BaseIO`.
4. Every `@[extern]` symbol declared in `lean/` has a matching `LEAN_EXPORT`
   in `lean/c/*.c` with a compatible C return type.
"""
from __future__ import annotations

import argparse
import pathlib
import re
import sys


SCALAR_C_RETURNS = {
    "uint8_t",
    "uint16_t",
    "uint32_t",
    "uint64_t",
    "int8_t",
    "int16_t",
    "int32_t",
    "int64_t",
    "size_t",
    "ssize_t",
    "bool",
    "int",
    "void",
}


def strip_c_comments_and_strings(src: str) -> str:
    """Replace C comments and string/char literals with spaces, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c == "/" and i + 1 < n and src[i + 1] == "/":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
        elif c == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
            i += 2
        elif c in ('"', "'"):
            quote = c
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("\n" if src[i + 1] == "\n" else " ")
                    i += 2
                elif src[i] == quote:
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def strip_lean_comments(src: str) -> str:
    """Replace Lean line and nested block comments with spaces, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
            continue
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i : i + 2])
                i += 2
            elif src[i] == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append(src[i])
                i += 1
            continue
        if src[i] == '"':
            in_str = True
            out.append('"')
            i += 1
        elif src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif src[i : i + 2] == "/-":
            depth = 1
            out.append("  ")
            i += 2
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def line_of(src: str, pos: int) -> int:
    return src.count("\n", 0, pos) + 1


def check_c_files(c_dir: pathlib.Path, errors: list[str]) -> dict[str, tuple[str, pathlib.Path, int]]:
    exports: dict[str, tuple[str, pathlib.Path, int]] = {}
    if not c_dir.is_dir():
        return exports

    stale_w_re = re.compile(
        r"\b(?:b_lean_obj_arg|lean_obj_arg|lean_object\s*\*)\s*w\b"
    )
    export_re = re.compile(
        r"\bLEAN_EXPORT\s+([A-Za-z_][A-Za-z0-9_\s\*]*?)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\{"
    )

    for path in sorted(c_dir.glob("*.c")):
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_c_comments_and_strings(raw)

        for m in stale_w_re.finditer(cleaned):
            ln = line_of(cleaned, m.start())
            errors.append(
                f"{path}:{ln}: stale erased IO.RealWorld parameter `{m.group(0).strip()}`"
            )

        for m in export_re.finditer(cleaned):
            ret_type = " ".join(m.group(1).split())
            sym = m.group(2)
            ln = line_of(cleaned, m.start())
            exports[sym] = (ret_type, path, ln)

            # Find matching closing brace for the function body.
            body_start = m.end() - 1
            brace = 0
            body_end = len(cleaned)
            for idx in range(body_start, len(cleaned)):
                if cleaned[idx] == "{":
                    brace += 1
                elif cleaned[idx] == "}":
                    brace -= 1
                    if brace == 0:
                        body_end = idx + 1
                        break
            body = cleaned[body_start:body_end]
            if ret_type in SCALAR_C_RETURNS and (
                "lean_io_result_mk_ok" in body or "lean_io_result_mk_error" in body
            ):
                errors.append(
                    f"{path}:{ln}: scalar LEAN_EXPORT `{ret_type} {sym}` constructs a boxed lean_io_result"
                )

    return exports


def split_top_level_colon(sig: str) -> tuple[str, str]:
    """Split a Lean declaration header at the top-level `:` separating params from return type."""
    depth = 0
    for i, ch in enumerate(sig):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            # Avoid matching `:=`
            if i + 1 < len(sig) and sig[i + 1] == "=":
                continue
            return sig[:i], sig[i + 1 :]
    return sig, ""


def final_return_type(ret_expr: str) -> str:
    """Extract the final codomain after top-level arrows `→` or `->`."""
    ret_expr = ret_expr.strip()
    if ":=" in ret_expr:
        ret_expr = ret_expr.split(":=", 1)[0].strip()
    depth = 0
    last_arrow = -1
    i = 0
    n = len(ret_expr)
    while i < n:
        ch = ret_expr[i]
        if ch in "([{":
            depth += 1
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
        elif depth == 0 and ch == "→":
            last_arrow = i + 1
            i += 1
        elif depth == 0 and ret_expr[i : i + 2] == "->":
            last_arrow = i + 2
            i += 2
        else:
            i += 1
    return ret_expr[last_arrow:].strip() if last_arrow >= 0 else ret_expr


def collect_handles(lean_files: list[pathlib.Path]) -> set[str]:
    """Collect opaque handle type names (`NonemptyType`-backed aliases and opaque `Type`s)."""
    handles: set[str] = set()
    pointed_re = re.compile(
        r"\b(?:private\s+)?opaque\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*NonemptyType\b"
    )
    alias_re = re.compile(
        r"\b(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?::\s*Type(?:\s+\d+)?\s*)?:=\s*([A-Za-z_][A-Za-z0-9_]*)\.type\b"
    )
    opaque_type_re = re.compile(
        r"\b(?:private\s+)?opaque\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*Type\b"
    )

    for path in lean_files:
        cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
        pointed = {m.group(1) for m in pointed_re.finditer(cleaned)}
        for m in alias_re.finditer(cleaned):
            if m.group(2) in pointed:
                handles.add(m.group(1))
        for m in opaque_type_re.finditer(cleaned):
            handles.add(m.group(1))
    return handles


def check_lean_files(
    lean_dir: pathlib.Path,
    exports: dict[str, tuple[str, pathlib.Path, int]],
    errors: list[str],
) -> int:
    lean_files = sorted(
        p
        for p in lean_dir.rglob("*.lean")
        if ".lake" not in p.relative_to(lean_dir).parts
    )
    handles = collect_handles(lean_files)

    extern_re = re.compile(
        r"@\[extern\s+\"([^\"]+)\"\]\s*"
        r"((?:(?:private|protected|unsafe|partial|noncomputable)\s+)*"
        r"(?:opaque|def)\s+[A-Za-z_][A-Za-z0-9_'.]*[^\n]*(?:\n[ \t]+[^\n]+)*)"
    )

    extern_count = 0
    for path in lean_files:
        cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
        for m in extern_re.finditer(cleaned):
            extern_count += 1
            sym = m.group(1)
            decl = m.group(2)
            ln = line_of(cleaned, m.start())

            params_part, ret_part = split_top_level_colon(decl)
            codomain = final_return_type(ret_part)
            is_io = bool(re.match(r"^(?:IO|BaseIO|EIO)\b", codomain))

            # Check if any mutable/external handle type appears in the parameter types.
            param_text = params_part + " " + (ret_part[: ret_part.rfind(codomain)] if codomain else ret_part)
            used_handles = [
                h for h in sorted(handles) if re.search(rf"\b{re.escape(h)}\b", param_text)
            ]
            if used_handles and not is_io:
                errors.append(
                    f"{path}:{ln}: pure @[extern \"{sym}\"] over mutable handle(s) "
                    f"{', '.join(used_handles)} (return type `{codomain}` must be IO/BaseIO)"
                )

            # Check C export existence and return-type ABI compatibility.
            if sym in exports:
                c_ret, c_path, c_ln = exports[sym]
                if re.match(r"^IO\b", codomain) and c_ret != "lean_obj_res":
                    errors.append(
                        f"{path}:{ln}: @[extern \"{sym}\"] returns `{codomain}` but "
                        f"{c_path}:{c_ln} returns `{c_ret}` (expected `lean_obj_res`)"
                    )
                elif re.match(r"^BaseIO\s+(?:UInt8|Bool)\b", codomain) and c_ret != "uint8_t":
                    errors.append(
                        f"{path}:{ln}: @[extern \"{sym}\"] returns `{codomain}` but "
                        f"{c_path}:{c_ln} returns `{c_ret}` (expected `uint8_t`)"
                    )
                elif re.match(r"^BaseIO\s+UInt32\b", codomain) and c_ret != "uint32_t":
                    errors.append(
                        f"{path}:{ln}: @[extern \"{sym}\"] returns `{codomain}` but "
                        f"{c_path}:{c_ln} returns `{c_ret}` (expected `uint32_t`)"
                    )
                elif re.match(r"^BaseIO\s+UInt64\b", codomain) and c_ret != "uint64_t":
                    errors.append(
                        f"{path}:{ln}: @[extern \"{sym}\"] returns `{codomain}` but "
                        f"{c_path}:{c_ln} returns `{c_ret}` (expected `uint64_t`)"
                    )
                elif re.match(r"^BaseIO\s+USize\b", codomain) and c_ret != "size_t":
                    errors.append(
                        f"{path}:{ln}: @[extern \"{sym}\"] returns `{codomain}` but "
                        f"{c_path}:{c_ln} returns `{c_ret}` (expected `size_t`)"
                    )
            else:
                errors.append(
                    f"{path}:{ln}: @[extern \"{sym}\"] has no matching LEAN_EXPORT in lean/c/*.c"
                )

    return extern_count


def main() -> int:
    parser = argparse.ArgumentParser(description="Static C FFI check for Lean/C shims")
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent.parent,
        help="Repository root containing lean/",
    )
    args = parser.parse_args()
    lean_dir = args.root / "lean"
    c_dir = lean_dir / "c"

    errors: list[str] = []
    exports = check_c_files(c_dir, errors)
    extern_count = check_lean_files(lean_dir, exports, errors)

    if errors:
        for err in errors:
            print(f"ffi check FAIL: {err}", file=sys.stderr)
        return 1

    print(f"ffi check ok: {extern_count} externs, {len(exports)} C exports")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
