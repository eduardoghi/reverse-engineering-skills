"""Install or update the published plugin with Claude Code and Codex on Windows, and run its tools by name.

published.py install|update|tools reverse-engineering-skills|reverse-engineering-skills-dist
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

NAME, VERSION, EARLIER = "reverse-engineering-skills", "0.4.0", "0.3.0"
# The commits that each address had when 0.3.0 was the release.
BEFORE = {NAME: "4dd97ad26c355e0e7f0447abbbaba8642aca0636", NAME + "-dist": "229e692acf1eff413a7976ec080621795f8e5c32"}
TOOLS = ("bpl-xref", "go-inspect", "hsp-unpack", "inno-unpack", "java-decompile", "kismet-trace", "nsis-script", "pe-emu",
         "ue-locres", "ue-save")
RUST = ("hsp-unpack", "inno-unpack", "nsis-script", "pe-stacks", "ue-locres", "ue-save")


def run(*command, check=True, **options):
    program = shutil.which(command[0]) or command[0]
    print("+", *command, flush=True)
    done = subprocess.run([program, *command[1:]], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600,
                          **options)
    print(done.stdout[-1500:], done.stderr[-1500:], flush=True)
    if check and done.returncode:
        sys.exit(f"{command[0]} ended with {done.returncode}")
    return done


def copies():
    home = Path.home()
    found = {"claude": list((home / ".claude/plugins/cache").glob(f"{NAME}/{NAME}/*/bin/native/release.json")),
             "codex": list((home / ".codex/plugins/cache").glob(f"{NAME}/{NAME}/*/bin/native/release.json"))}
    return {program: [path.parents[2] for path in paths] for program, paths in found.items()}


def version(root):
    return json.loads((root / "bin/native/release.json").read_text("utf-8"))["version"]


def expect(wanted):
    """The copy of each program with this version, whose files are the ones that it lists."""
    current = {}
    for program, roots in copies().items():
        chosen = [root for root in roots if version(root) == wanted]
        if len(chosen) != 1:
            sys.exit(f"{program} has {[version(root) for root in roots]}, and not {wanted}")
        [root] = chosen
        lines = (root / "SHA256SUMS").read_text("utf-8").splitlines()
        for line in lines:
            digest, name = line.split("  ", 1)
            if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
                sys.exit(f"{program} has another {name}")
        print(f"OK {program} has {wanted}, {len(lines)} files as listed", flush=True)
        current[program] = root
    return current


def install(address):
    run("claude", "plugin", "marketplace", "add", f"eduardoghi/{address}")
    run("claude", "plugin", "install", f"{NAME}@{NAME}")
    run("codex", "plugin", "marketplace", "add", f"eduardoghi/{address}")
    run("codex", "plugin", "add", f"{NAME}@{NAME}")


def update(address):
    """Git gives an earlier copy of the address at first, and the published one afterwards."""
    url = f"https://github.com/eduardoghi/{address}.git"
    earlier = Path(tempfile.mkdtemp(), "earlier.git")
    run("git", "clone", "-q", "--bare", url, str(earlier))
    run("git", "-C", str(earlier), "update-ref", "refs/heads/main", BEFORE[address])
    key = f"url.{earlier.as_uri()}.insteadOf"
    run("git", "config", "--global", key, url)
    install(address)
    run("git", "config", "--global", "--unset", key)
    expect(EARLIER)
    run("claude", "plugin", "marketplace", "update", NAME)
    run("claude", "plugin", "update", f"{NAME}@{NAME}")
    run("codex", "plugin", "marketplace", "upgrade")


def tools():
    failed = []
    for program, root in expect(VERSION).items():
        bin = root / "bin"
        stray = [path.name for path in bin.iterdir() if path.suffix.lower() in (".cmd", ".bat")]
        missing = [tool for tool in TOOLS if not (bin / f"{tool}.exe").is_file()]
        python = [tool for tool in RUST if (bin / tool).read_text("utf-8").startswith("#!/usr/bin/env python3")]
        print(f"{program}: .cmd {stray}, missing {missing}, in Python {python}", flush=True)
        if stray or missing or len(python) != len(RUST):
            failed.append(program)
        path = os.pathsep.join([str(bin), r"C:\Program Files\Git\bin", os.environ["PATH"]])
        for shell in ("powershell", "pwsh", "cmd"):
            for tool in TOOLS:
                line = f"{tool} --help"
                command = ["cmd", "/d", "/c", line] if shell == "cmd" else [shell, "-NoProfile", "-Command", f"{line}; exit $LASTEXITCODE"]
                done = subprocess.run(command, env=os.environ | {"PATH": path}, stdin=subprocess.DEVNULL, capture_output=True,
                                      text=True, encoding="utf-8", errors="replace", timeout=120)
                text = (done.stdout + done.stderr).strip()
                # No release has the executable of pe-emu, which is built on the machine.
                good = text and (done.returncode == 0 or tool == "pe-emu" and "build" in text)
                print("OK " if good else "BAD", program, shell, tool, done.returncode, "" if good else text[:400], flush=True)
                if not good:
                    failed.append(f"{program} {shell} {tool}")
    if failed:
        sys.exit(f"failed: {failed}")


if __name__ == "__main__":
    part, address = sys.argv[1:]
    if part == "tools":
        tools()
    else:
        {"install": install, "update": update}[part](address)
        expect(VERSION)
