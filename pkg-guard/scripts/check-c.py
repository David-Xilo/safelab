#!/usr/bin/env python3
from __future__ import annotations

import http.server
import os
import pathlib
import re
import shutil
import subprocess
import sys
import threading

WARNINGS = [
    "-Werror", "-Wall", "-Wextra", "-Wincompatible-pointer-types", "-Wstrict-prototypes",
]
THREADED = {"exec", "file", "unix", "zip"}
LIBS = ["-lcurl", "-lzip", "-lpthread"]
EXPORT_RE = re.compile(r"\bLEAN_EXPORT\b[^;{}()]*?\b([A-Za-z_]\w*)\s*\(")
PROTO_RE = re.compile(
    r"^[ \t]*(?!return\b)(?:LEAN_EXPORT[ \t]+)?[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\(([^()]*)\);[ \t]*$",
    re.MULTILINE,
)
COMMENT_RE = re.compile(r"/\*.*?\*/|//[^\n]*", re.DOTALL)
ETAG = '"e2099"'
LAST_MODIFIED = "Thu, 01 Jan 2099 00:00:00 GMT"


def exports(c_dir: pathlib.Path) -> dict[str, pathlib.Path]:
    found: dict[str, pathlib.Path] = {}
    for path in sorted(c_dir.glob("*.c")):
        text = COMMENT_RE.sub(" ", path.read_text(encoding="utf-8"))
        for m in EXPORT_RE.finditer(text):
            found[m.group(1)] = path
    return found


def ir_prototypes(ir_dir: pathlib.Path, names: set[str]) -> tuple[dict[str, str], list[str]]:
    seen: dict[str, set[str]] = {}
    for path in sorted(ir_dir.rglob("*.c")):
        for m in PROTO_RE.finditer(path.read_text(encoding="utf-8", errors="replace")):
            if m.group(1) in names:
                seen.setdefault(m.group(1), set()).add(" ".join(m.group(0).split()))
    errors: list[str] = []
    protos: dict[str, str] = {}
    for name in sorted(names):
        decls = seen.get(name, set())
        if not decls:
            errors.append(f"{name}: exported by a shim, declared by no IR file")
        elif len(decls) > 1:
            errors.append(f"{name}: the IR files declare it {len(decls)} ways: {sorted(decls)}")
        else:
            protos[name] = next(iter(decls))
    return protos, errors


def header(protos: dict[str, str]) -> str:
    lines = ["#include <lean/lean.h>", ""]
    lines += [protos[name] for name in sorted(protos)]
    return "\n".join(lines) + "\n"


def clang_args(include: pathlib.Path) -> list[str]:
    """The toolchain's `lean.h` is a system header: its own `()` declarations are not the shims'."""
    return ["clang", "-std=gnu11", *WARNINGS, "-isystem", str(include)]


def abi_check(shim: pathlib.Path, protos: dict[str, str], include: pathlib.Path,
              out: pathlib.Path) -> str | None:
    unit = out / f"abi-{shim.stem}.c"
    unit.write_text(f'#include "{shim.resolve()}"\n\n' + "\n".join(protos.values()) + "\n",
                    encoding="utf-8")
    done = subprocess.run([*clang_args(include), "-fsyntax-only", str(unit)],
                          capture_output=True, text=True, check=False)
    return None if done.returncode == 0 else done.stderr


def run(cmd: list[str], env: dict[str, str] | None = None) -> str | None:
    done = subprocess.run(cmd, capture_output=True, text=True, check=False, env=env, timeout=300)
    return None if done.returncode == 0 else f"exit {done.returncode}\n{done.stdout}{done.stderr}"


def sanitized(name: str, flags: list[str], shims: list[pathlib.Path], harness: pathlib.Path,
              include: pathlib.Path, out: pathlib.Path, mode: list[str],
              env: dict[str, str]) -> str | None:
    binary = out / f"{harness.stem}-{name}"
    stub = harness.parent / "lean_stub.c"
    built = run([*clang_args(include), "-I", str(out), "-g", "-O1", "-fno-omit-frame-pointer",
                 *flags, *map(str, shims), str(stub), str(harness), "-o", str(binary), *LIBS])
    if built is not None:
        return f"{harness.name} under {name} does not build: {built}"
    folder = out / f"run-{harness.stem}-{name}"
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir()
    ran = run([str(binary), str(folder), *mode], env={**os.environ, **env})
    shutil.rmtree(folder, ignore_errors=True)
    if ran is not None:
        return f"{harness.name} under {name}: {ran}"
    return None


class Fake(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def do_GET(self) -> None:
        host = self.headers.get("Host") or f"127.0.0.1:{self.server.server_port}"
        port = self.server.server_port
        body = b"hello\n"
        if self.path == "/body":
            if self.headers.get("If-None-Match") == ETAG:
                self.send_response(304)
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self.send_response(200)
            self.send_header("ETag", ETAG)
            self.send_header("Last-Modified", LAST_MODIFIED)
        elif self.path == "/big":
            body = b"a" * 1024
            self.send_response(200)
        elif self.path == "/chunked-big":
            self.send_response(200)
            self.send_header("Transfer-Encoding", "chunked")
            self.end_headers()
            chunk = b"b" * 256
            try:
                for _ in range(4):
                    self.wfile.write(f"{len(chunk):x}\r\n".encode("ascii") + chunk + b"\r\n")
                self.wfile.write(b"0\r\n\r\n")
            except (BrokenPipeError, ConnectionResetError):
                pass
            return
        elif self.path == "/redirect":
            self.send_response(302)
            self.send_header("Location", f"http://{host}/body")
        elif self.path == "/redirect-loopback":
            self.send_response(302)
            self.send_header("Location", f"https://{host}/body")
        elif self.path == "/redirect-ipv6-loopback":
            self.send_response(302)
            self.send_header("Location", f"https://[::1]:{port}/body")
        elif self.path == "/redirect-private":
            self.send_response(302)
            self.send_header("Location", "https://10.0.0.1/body")
        elif self.path == "/redirect-linklocal":
            self.send_response(302)
            self.send_header("Location", "https://169.254.169.254/body")
        elif self.path == "/redirect-v4mapped":
            self.send_response(302)
            self.send_header("Location", "https://[::ffff:127.0.0.1]/body")
        elif self.path == "/redirect-ula":
            self.send_response(302)
            self.send_header("Location", "https://[fd00::1]/body")
        elif self.path == "/bad-etag":
            self.send_response(200)
            self.send_header("ETag", '"\xff"')
        else:
            self.send_response(404)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def handle(self) -> None:
        try:
            super().handle()
        except (BrokenPipeError, ConnectionResetError):
            pass

    def log_message(self, format: str, *args: object) -> None:
        pass


def lean_include(lean_dir: pathlib.Path) -> pathlib.Path:
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=lean_dir, capture_output=True,
                            text=True, check=True).stdout.strip()
    return pathlib.Path(prefix) / "include"


def check(lean_dir: pathlib.Path) -> tuple[list[str], int]:
    c_dir = lean_dir / "c"
    ir_dir = lean_dir / ".lake" / "build" / "ir"
    if not ir_dir.is_dir():
        return [f"{ir_dir}: no IR; run `lake build` first"], 0
    shims = sorted(c_dir.glob("*.c"))
    names = exports(c_dir)
    protos, errors = ir_prototypes(ir_dir, set(names))
    if errors:
        return errors, len(names)
    include = lean_include(lean_dir)
    out = lean_dir / ".lake" / "build" / "c-check"
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    (out / "ir-protos.h").write_text(header(protos), encoding="utf-8")
    for shim in shims:
        own = {n: p for n, p in protos.items() if names[n] == shim}
        problem = abi_check(shim, own, include, out)
        if problem is not None:
            errors.append(f"{shim.name} against the IR's prototypes:\n{problem}")
    if errors:
        return errors, len(names)
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Fake)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    url = {"CHECK_C_URL": f"http://127.0.0.1:{server.server_port}"}
    suppressions = c_dir / "test" / "tsan.supp"
    try:
        for shim in shims:
            harness = c_dir / "test" / f"{shim.stem}_test.c"
            if not harness.is_file():
                errors.append(f"{shim.name}: no harness at c/test/{harness.name}")
                continue
            for name, flags, mode, env in [
                ("asan", ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"], [],
                 {"ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
                  "UBSAN_OPTIONS": "halt_on_error=1:print_stacktrace=1"}),
                ("tsan", ["-fsanitize=thread"], ["threads"] if shim.stem in THREADED else [],
                 {"TSAN_OPTIONS": f"halt_on_error=1:exitcode=66:suppressions={suppressions}"}),
            ]:
                problem = sanitized(name, flags, shims, harness, include, out, mode,
                                    {**env, **url})
                if problem is not None:
                    errors.append(problem)
    finally:
        server.shutdown()
        server.server_close()
    return errors, len(names)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 1:
        print("usage: check-c.py LEAN_DIR", file=sys.stderr)
        return 2
    lean_dir = pathlib.Path(args[0]).resolve()
    if shutil.which("clang") is None:
        print("check-c: clang not found on PATH", file=sys.stderr)
        return 1
    errors, n = check(lean_dir)
    if errors:
        for e in errors:
            print(f"check-c: {e}", file=sys.stderr)
        return 1
    print(f"check-c: ok ({n} exports match the IR; ASan, UBSan and TSan harnesses pass)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
