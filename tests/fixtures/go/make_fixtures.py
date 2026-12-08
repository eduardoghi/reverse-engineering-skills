#!/usr/bin/env python3
"""Build the go-inspect fixtures with the official Go toolchains and record the reference data.

  python3 make_fixtures.py --cache DIR [--work DIR] [--output DIR]

Toolchains are the linux-amd64 archives listed in manifest.json, verified by SHA-256. They are taken
from --cache when present and downloaded from go.dev otherwise. Every fixture is built twice, once
with its symbol table to read the reference with `go tool nm` and `go version -m` of Go 1.27.4, and
once as stored. The cgo fixture goes through the external linker, which lays out a -s build
differently, so it is stored as the symbol build stripped by binutils `strip --strip-all`.

Go 1.13 and later build with -trimpath, and Go 1.18 and later with -buildvcs=false, so that a
version control checkout around --work can't stamp the build. Go 1.12 and older have no -trimpath,
so the compiler's own -trimpath option removes the work directory from the source paths and
GOROOT_FINAL replaces the toolchain directory with /usr/local/go.

Eight fixtures come out byte for byte the same from any --work. The Go 1.12 fixture does not. In
module mode that release compiles a generated _gomod_.go from the temporary directory of the go
command, whose random path lands in the file table (so .gopclntab changes) and in the build ID,
which go build of that release sets itself, overriding any -buildid in -ldflags. Names, addresses
and lines are the same in every build. The symbols_sha256 of the Go 1.8 and 1.12 references also
changes, because their DWARF records the build directory. The tests read the fixtures as stored and
check them against their recorded hashes, so a regeneration only needs to compare the reference
data for those two.
"""
import argparse
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"

TOOLCHAINS = {
    "go1.8.7": "de32e8db3dc030e1448a6ca52d87a1e04ad31c6b212007616cfcc87beb0e4d60",
    "go1.12.17": "a53dd476129d496047487bfd53d021dd17e0c96895865a0e7d0469ce3db8c8d2",
    "go1.16.15": "77c782a633186d78c384f972fb113a43c24be0234c42fef22c2d8c4c4c8e7475",
    "go1.18.10": "5e05400e4c79ef5394424c0eff5b9141cb782da25f64f79d54c98af0a37f8d49",
    "go1.20.14": "ff445e48af27f93f66bd949ae060d97991c83e11289009d311f25426258f9c44",
    "go1.26.11": "9849f4e04ee35303714e34fbc3ac8ab44ea3e448a95aa182f91e3b9b79c710ec",
    "go1.27.4": "7226736c2339719cda28fbf3a54d71aa63bcefe376e98cef00034268dab24840",
}

# name, toolchain, GOOS, GOARCH, kind. kind is strip (-ldflags=-s -w), sym (symbol table kept, -w),
# pie (-buildmode=pie with -s -w) or cgo (external linker, then strip --strip-all).
FIXTURES = [
    ("go1.8.7-windows-386-strip.exe", "go1.8.7", "windows", "386", "strip"),
    ("go1.12.17-linux-arm64-sym", "go1.12.17", "linux", "arm64", "sym"),
    ("go1.16.15-darwin-amd64-strip", "go1.16.15", "darwin", "amd64", "strip"),
    ("go1.18.10-windows-arm64-strip.exe", "go1.18.10", "windows", "arm64", "strip"),
    ("go1.20.14-linux-386-strip", "go1.20.14", "linux", "386", "strip"),
    ("go1.26.11-linux-amd64-cgo-strip", "go1.26.11", "linux", "amd64", "cgo"),
    ("go1.27.4-windows-amd64-strip.exe", "go1.27.4", "windows", "amd64", "strip"),
    ("go1.27.4-darwin-arm64-strip", "go1.27.4", "darwin", "arm64", "strip"),
    ("go1.27.4-linux-amd64-pie-strip", "go1.27.4", "linux", "amd64", "pie"),
]

NM_TOOLCHAIN = "go1.27.4"


def minor(version):
    return int(version.split(".")[1])


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def toolchain(version, cache, work):
    name = f"{version}.linux-amd64.tar.gz"
    archive = cache / name
    if not archive.exists():
        cache.mkdir(parents=True, exist_ok=True)
        print("downloading", name)
        urllib.request.urlretrieve(f"https://go.dev/dl/{name}", archive)
    if sha256(archive) != TOOLCHAINS[version]:
        raise SystemExit(f"{name}: SHA-256 differs from the pinned value")
    root = work / "toolchains" / version
    if not (root / "go" / "bin" / "go").exists():
        root.mkdir(parents=True, exist_ok=True)
        with tarfile.open(archive) as tar:
            tar.extractall(root, filter="data")
    return root / "go"


def env_for(goroot, work, version, goos, goarch, cgo):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GO") and k not in ("CGO_ENABLED", "CC")}
    env.update(GOROOT=str(goroot), GOPATH=str(work / "gopath" / version), GOCACHE=str(work / "cache" / version),
               GOOS=goos, GOARCH=goarch, CGO_ENABLED="1" if cgo else "0", GOFLAGS="", GOPROXY="off",
               GOTOOLCHAIN="local", GOENV="off", PATH=str(goroot / "bin") + os.pathsep + os.environ["PATH"])
    if cgo and goarch == "386":
        env["CC"] = "gcc -m32"
    return env


def tree(version, work):
    """Copy the source where the toolchain builds it and return the directory and module flags."""
    if minor(version) < 11:
        root = work / "gopath" / version / "src" / "example.com" / "fixture"
        shutil.rmtree(root, ignore_errors=True)
        shutil.copytree(SRC, root, ignore=shutil.ignore_patterns("dep"))
        return root, {"GO111MODULE": "off"}
    root = work / "module" / version
    shutil.rmtree(root, ignore_errors=True)
    shutil.copytree(SRC, root)
    (root / "go.mod").write_text(
        "module example.com/fixture\n\ngo 1.%d\n\nrequire example.com/fixturedep v0.0.0\n\n"
        "replace example.com/fixturedep => ./dep\n" % min(minor(version), 99))
    return root, {"GO111MODULE": "on"}


def build(goroot, version, goos, goarch, kind, symbols, out, work):
    root, extra = tree(version, work)
    env = env_for(goroot, work, version, goos, goarch, kind == "cgo")
    env.update(extra)  # GO111MODULE
    flags = []
    if minor(version) >= 18:
        flags.append("-buildvcs=false")
        env["GOWORK"] = "off"
    if minor(version) >= 13:
        flags.append("-trimpath")
    else:
        env["GOROOT_FINAL"] = "/usr/local/go"
        prefix = "all=" if minor(version) >= 10 else ""
        trim = root.parent.parent if minor(version) < 11 else root
        flags += [f"-gcflags={prefix}-trimpath={trim}", f"-asmflags={prefix}-trimpath={trim}"]
    if kind == "pie":
        flags.append("-buildmode=pie")
    if kind == "cgo":
        flags.append("-tags=fixturecgo")
    if not symbols and kind != "cgo":
        flags.append("-ldflags=-s -w")
    elif kind == "sym":
        flags.append("-ldflags=-w")  # DWARF records the build directory, the symbol table does not
    cmd = ["go", "build"] + flags + ["-o", str(out), "."]
    subprocess.run(cmd, cwd=root, env=env, check=True)
    shown = [c.replace(str(out), "OUTPUT").replace(str(work), "WORK") for c in cmd]
    setting = " ".join(f"{k}={env[k]}" for k in ("GOOS", "GOARCH", "CGO_ENABLED", "GO111MODULE", "GOROOT_FINAL") if k in env)
    return setting + " " + " ".join(f"'{c}'" if " " in c else c for c in shown)


def nm(goroot, path):
    env = {**os.environ, "GOROOT": str(goroot), "GOTOOLCHAIN": "local"}
    out = subprocess.run([str(goroot / "bin" / "go"), "tool", "nm", "-n", str(path)], env=env, check=True,
                         capture_output=True, text=True).stdout
    funcs = []
    for line in out.splitlines():
        parts = line.split(None, 2)
        if len(parts) == 3 and parts[1] in "Tt":
            funcs.append((int(parts[0], 16), parts[2]))
    return funcs


def go_version_m(goroot, path):
    env = {**os.environ, "GOROOT": str(goroot), "GOTOOLCHAIN": "local"}
    p = subprocess.run([str(goroot / "bin" / "go"), "version", "-m", str(path)], env=env, capture_output=True, text=True)
    if p.returncode != 0:
        return None
    deps = re.findall(r"^\tdep\t(\S+)\t(\S+)", p.stdout, re.M)
    main = re.search(r"^\tmod\t(\S+)", p.stdout, re.M)
    version = re.search(r": (go\S+)", p.stdout)
    return {"go_version": version.group(1) if version else None, "main": main.group(1) if main else None,
            "deps": [list(d) for d in deps]}


def source_lines():
    """Line of each func keyword, by file name and then by the symbol name the compiler gives it."""
    lines = {}
    for path in sorted(SRC.rglob("*.go")):
        pkg = {"shapes": "example.com/fixture/shapes", "dep": "example.com/fixturedep"}.get(path.parent.name, "main")
        for number, text in enumerate(path.read_text().splitlines(), 1):
            m = re.match(r"func (?:\((\w+) (\*?)(\w+)\) )?(\w+)", text)
            if not m:
                continue
            recv, star, typ, name = m.groups()
            if recv:
                full = f"{pkg}.(*{typ}).{name}" if star else f"{pkg}.{typ}.{name}"
            elif name == "init":
                full = f"{pkg}.init.0"  # the package initializer that calls it is pkg.init
            else:
                full = f"{pkg}.{name}"
            lines.setdefault(path.name, {})[full] = number
    return lines


def is_user(name):
    return name.startswith("main.") or name.startswith("example.com/")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cache", type=Path, required=True, help="directory for the toolchain archives")
    ap.add_argument("--work", type=Path, default=Path(tempfile.gettempdir()) / "go-inspect-fixtures")
    ap.add_argument("--output", type=Path, default=HERE)
    args = ap.parse_args()
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    roots = {v: toolchain(v, args.cache, work) for v in TOOLCHAINS}
    nm_root = roots[NM_TOOLCHAIN]
    manifest = {
        "toolchains": {v: {"url": f"https://go.dev/dl/{v}.linux-amd64.tar.gz", "sha256": h} for v, h in TOOLCHAINS.items()},
        "reference_tools": f"go tool nm and go version -m of {NM_TOOLCHAIN}",
        "source_lines": source_lines(),
        "fixtures": {},
    }
    for name, version, goos, goarch, kind in FIXTURES:
        goroot = roots[version]
        twin = work / "out" / (name + ".symbols")
        final = work / "out" / name
        twin.parent.mkdir(parents=True, exist_ok=True)
        cmd_twin = build(goroot, version, goos, goarch, kind, True, twin, work)
        if kind == "sym":
            shutil.copyfile(twin, final)
            recipe = cmd_twin
        elif kind == "cgo":
            shutil.copyfile(twin, final)
            subprocess.run(["strip", "--strip-all", str(final)], check=True)
            recipe = cmd_twin + " && strip --strip-all OUTPUT"
        else:
            recipe = build(goroot, version, goos, goarch, kind, False, final, work)
        funcs = nm(nm_root, twin)
        text = [a for a, n in funcs if n == "runtime.text"]
        entry = {
            "toolchain": version, "goos": goos, "goarch": goarch, "kind": kind, "recipe": recipe,
            "sha256": sha256(final), "size": final.stat().st_size,
            "reference": {
                "symbols_sha256": sha256(twin),
                "build_info": go_version_m(nm_root, final),
                "runtime_text": hex(text[0]) if text else None,
                "text_symbols": len(funcs),
                "functions": [[hex(a), n] for a, n in funcs if is_user(n) or n in ("runtime.main", "runtime.text")],
            },
        }
        gz = args.output / (name + ".gz")
        with open(final, "rb") as src, open(gz, "wb") as raw:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=9, mtime=0) as dst:
                shutil.copyfileobj(src, dst)
        entry["gz_sha256"] = sha256(gz)
        manifest["fixtures"][name] = entry
        print(name, entry["size"], entry["sha256"])
    with open(args.output / "manifest.json", "w", newline="\n") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
