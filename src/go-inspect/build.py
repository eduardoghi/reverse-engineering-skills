#!/usr/bin/env python3
"""Build go-inspect into bin/native/<goos>-<goarch>/ with the toolchain pinned in go.mod.

  python3 src/go-inspect/build.py [--target GOOS/GOARCH ...] [--all] [--out DIR] [--go GO]

Without --target it builds for the machine it runs on. The build is reproducible, because CGO is
off, paths and VCS data are left out, the build ID is empty and the instruction set levels are
fixed, so the same toolchain gives the same bytes on any machine. Settings from outside are kept
out. The go environment file of the user (go env -w) is ignored with GOENV=off, a go.work with
GOWORK=off, and every GO variable of the environment is dropped except those that only say where
the toolchain and its caches are. The values that decide the output are then read back with go env
and checked. The program uses only the standard library, so nothing is fetched besides the
toolchain.

The go command runs with GOTOOLCHAIN set to the pinned release. When the installed go is another
release, the go command downloads the pinned one once, checks it against the Go checksum database
and caches it. This script says so before it happens. Run it with GOTOOLCHAIN=local set to forbid
the download, and the build then fails unless the installed go is exactly the pinned release.
"""
import argparse
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TARGETS = ["linux/amd64", "linux/arm64", "windows/amd64", "windows/arm64", "darwin/amd64", "darwin/arm64"]


def pinned_toolchain():
    m = re.search(r"^toolchain (go\S+)$", (HERE / "go.mod").read_text(), re.M)
    if not m:
        raise SystemExit("go.mod has no toolchain line")
    return m.group(1)


def go_env(go, env, *names):
    out = subprocess.run([go, "env"] + list(names), env=env, cwd=HERE, check=True, capture_output=True, text=True).stdout
    return out.splitlines()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--target", action="append", default=[], help="GOOS/GOARCH, repeatable")
    ap.add_argument("--all", action="store_true", help="build " + ", ".join(TARGETS))
    ap.add_argument("--out", type=Path, default=ROOT / "bin" / "native", help="output directory")
    ap.add_argument("--go", default=os.environ.get("GO", "go"), help="go command, by default $GO or go")
    args = ap.parse_args()
    args.out = args.out.resolve()  # relative to where the script was run, not to the module

    pinned = pinned_toolchain()
    env = {k: v for k, v in os.environ.items() if not k.startswith("GO") and k not in ("CGO_ENABLED", "CC")}
    # Where the toolchain, its download and the caches are. None of these changes the output.
    for keep in ("GOPATH", "GOCACHE", "GOMODCACHE", "GOPROXY", "GOSUMDB", "GOTOOLCHAIN"):
        if keep in os.environ:
            env[keep] = os.environ[keep]
    if env.get("GOTOOLCHAIN") != "local":
        env["GOTOOLCHAIN"] = pinned
        print(f"go-inspect build: using {pinned}; the go command downloads it once if it is not installed", file=sys.stderr)
    fixed = dict(CGO_ENABLED="0", GOFLAGS="-mod=readonly", GOEXPERIMENT="", GOAMD64="v1", GOARM64="v8.0",
                 GO386="sse2", GOFIPS140="off", GOWORK="off")
    env.update(fixed, GOENV="off")
    try:
        names = ["GOVERSION", "GOHOSTOS", "GOHOSTARCH"] + list(fixed)
        values = dict(zip(names, go_env(args.go, env, *names)))
    except (OSError, subprocess.CalledProcessError) as e:
        raise SystemExit(f"go-inspect build: cannot run {args.go} ({e}). Install Go from https://go.dev/dl/")
    version, hostos, hostarch = values["GOVERSION"], values["GOHOSTOS"], values["GOHOSTARCH"]
    if version != pinned:
        raise SystemExit(f"go-inspect build: {args.go} is {version}, and the reproducible build needs exactly {pinned}")
    for k, v in fixed.items():
        if values[k] != v:
            raise SystemExit(f"go-inspect build: go env reports {k}={values[k]!r}, not {v!r}, so the build would not be reproducible")

    targets = TARGETS if args.all else (args.target or [f"{hostos}/{hostarch}"])
    for target in targets:
        goos, goarch = target.split("/")
        exe = "go-inspect.exe" if goos == "windows" else "go-inspect"
        out = args.out / f"{goos}-{goarch}" / exe
        out.parent.mkdir(parents=True, exist_ok=True)
        cmd = [args.go, "build", "-trimpath", "-buildvcs=false", "-ldflags=-s -w -buildid=", "-o", str(out), "."]
        subprocess.run(cmd, env=dict(env, GOOS=goos, GOARCH=goarch), cwd=HERE, check=True)
        print(f"{sha256(out)}  {out}")
    # SHA256SUMS lists every executable in the output directory, including earlier builds.
    sums = [f"{sha256(p)}  {p.parent.name}/{p.name}" for p in sorted(args.out.glob("*/go-inspect*"))]
    with open(args.out / "SHA256SUMS", "w", newline="\n") as f:
        f.write("\n".join(sums) + "\n")


if __name__ == "__main__":
    main()
