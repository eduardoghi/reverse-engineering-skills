"""Rehearse a release with local Git repositories in the place of the two official addresses. Nothing is published.

validate.py clis  --dev REPO --dist DIST --source COMMIT --work DIR
validate.py check --dev REPO --dist DIST --source COMMIT --work DIR pin|tree|suite|rollback

DIST is a bare repository whose main branch has the installed release and whose candidate branch has the new one.
REPO has COMMIT, whose marketplace file names the installed release. Git rewrites the official addresses to the
local repositories, and GIT_ALLOW_PROTOCOL=file refuses every other transport.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

NAME = "reverse-engineering-skills"
OWNER = "eduardoghi"
ADDRESSES = (NAME, NAME + "-dist")
MARKETPLACE = ".claude-plugin/marketplace.json"
WINDOWS = os.name == "nt"
TOOLS = ("bpl-xref", "go-inspect", "hsp-unpack", "inno-unpack", "java-decompile", "kismet-trace", "nsis-script", "pe-emu",
         "pe-stacks", "ue-locres", "ue-save")
FAILURES = []


def note(good, text):
    print("OK " if good else "BAD", text, flush=True)
    if not good:
        FAILURES.append(text)
    return good


def run(command, env, cwd=None, check=True, quiet=False, timeout=900):
    program = shutil.which(command[0], path=env["PATH"]) or command[0]
    done = subprocess.run([program, *command[1:]], env=env, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                          encoding="utf-8", errors="replace", timeout=timeout)
    if not quiet:
        print("+", *command, "->", done.returncode, flush=True)
        print((done.stdout + done.stderr).strip()[-1200:], flush=True)
    if check and done.returncode:
        sys.exit(f"{command} ended with {done.returncode}\n{done.stdout[-2000:]}{done.stderr[-2000:]}")
    return done


class Sim:
    """The two repositories in each state, and the Git settings that put them at the official addresses."""

    def __init__(self, args):
        self.work = args.work.resolve()
        self.work.mkdir(parents=True, exist_ok=True)
        self.dev, self.dist, self.source = self.work / "dev.git", self.work / "dist.git", None
        committer = {"GIT_AUTHOR_NAME": "rehearsal", "GIT_AUTHOR_EMAIL": "rehearsal@example.invalid",
                     "GIT_COMMITTER_NAME": "rehearsal", "GIT_COMMITTER_EMAIL": "rehearsal@example.invalid"}
        # The settings and hooks of whoever runs this must not reach the simulated repositories.
        self.env = {**os.environ, **committer, "GIT_ALLOW_PROTOCOL": "file", "GIT_CONFIG_GLOBAL": os.devnull}
        for bare, origin in ((self.dev, args.dev), (self.dist, args.dist)):
            if not bare.exists():
                self.git("clone", "-q", "--bare", "--no-local", str(Path(origin).resolve()), str(bare))
            for key in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):
                self.git("-C", str(bare), "config", key, "true")
        self.source = self.git("-C", str(self.dev), "rev-parse", args.source + "^{commit}")
        self.installed = json.loads(self.git("-C", str(self.dev), "show", f"{self.source}:{MARKETPLACE}"))["plugins"][0]["source"]["sha"]
        self.gitconfig = self.work / "gitconfig"
        lines = ["[protocol \"file\"]", "\tallow = always"]
        for name, bare in zip(ADDRESSES, (self.dev, self.dist)):
            lines.append(f'[url "{bare.as_uri()}"]')
            for form in (f"https://github.com/{OWNER}/{name}", f"git@github.com:{OWNER}/{name}", f"ssh://git@github.com/{OWNER}/{name}"):
                lines += [f"\tinsteadOf = {form}.git", f"\tinsteadOf = {form}"]
        self.gitconfig.write_text("\n".join(lines) + "\n", "utf-8")
        self.prepare()

    def git(self, *args):
        return run(["git", *args], self.env, quiet=True).stdout.strip()

    def dist_git(self, *args):
        return self.git("-C", str(self.dist), *args)

    def prepare(self):
        """Write the commits of each state once: the activation and the way back, as src/release/README.md says."""
        marks = self.work / "states.json"
        if marks.exists():
            self.states = json.loads(marks.read_text("utf-8"))
            return
        new = self.dist_git("rev-parse", "candidate")
        old = self.installed
        version = lambda sha: json.loads(self.dist_git("show", f"{sha}:plugin/bin/native/release.json"))["version"]
        clone = self.work / "activation"
        self.git("clone", "-q", str(self.dev), str(clone))
        self.git("-C", str(clone), "checkout", "-q", "--detach", self.source)
        commits = []
        for before, after, message in ((old, new, f"release: {version(new)}"),
                                       (new, old, f"release: back to {version(old)}\n\nRollback-to: {version(old)}")):
            path = clone / MARKETPLACE
            path.write_bytes(path.read_bytes().replace(before.encode(), after.encode()))
            self.git("-C", str(clone), "commit", "-q", "-am", message)
            commits.append(self.git("-C", str(clone), "rev-parse", "HEAD"))
        self.git("-C", str(clone), "push", "-q", str(self.dev), f"{commits[0]}:refs/heads/activation", f"{commits[1]}:refs/heads/rollback")
        back = self.dist_git("commit-tree", "-p", new, "-m", f"release: back to {version(old)}", old + "^{tree}")
        self.dist_git("update-ref", "refs/heads/back", back)
        self.states = {"old": [self.source, old], "new": [commits[0], new], "back": [commits[1], back],
                       "versions": [version(old), version(new)], "sha": {"old": old, "new": new}}
        marks.write_text(json.dumps(self.states), "utf-8")

    def publish(self, state):
        dev, dist = self.states[state]
        self.git("-C", str(self.dev), "update-ref", "refs/heads/main", dev)
        self.git("-C", str(self.dev), "symbolic-ref", "HEAD", "refs/heads/main")
        self.dist_git("update-ref", "refs/heads/main", dist)
        print(f"## both addresses are now in the state '{state}'", flush=True)


class House:
    """A throwaway home with both programs, without any login."""

    def __init__(self, sim, label):
        self.root = sim.work / "houses" / label
        shutil.rmtree(self.root, ignore_errors=True)
        dirs = {name: self.root / name for name in ("claude", "codex", "tmp", "fake")}
        for path in dirs.values():
            path.mkdir(parents=True)
        shutil.copy(sim.gitconfig, self.root / ".gitconfig")
        if WINDOWS:
            env = {key: value for key, value in os.environ.items() if not any(w in key.upper() for w in ("TOKEN", "SECRET", "PASSW"))}
            env["PATH"] = os.environ["PATH"]
        else:
            # ssh reads the keys of the real user whatever HOME says, so no ssh can be started.
            fake = dirs["fake"] / "ssh"
            fake.write_text("#!/bin/sh\nexit 255\n", "utf-8")
            fake.chmod(0o755)
            env = {"PATH": os.pathsep.join([str(dirs["fake"]), os.environ["PATH"]]), "LANG": "C.UTF-8"}
        env.update(HOME=str(self.root), USERPROFILE=str(self.root), TMPDIR=str(dirs["tmp"]), TEMP=str(dirs["tmp"]), TMP=str(dirs["tmp"]),
                   CLAUDE_CONFIG_DIR=str(dirs["claude"]), CODEX_HOME=str(dirs["codex"]), GIT_CONFIG_GLOBAL=str(self.root / ".gitconfig"),
                   GIT_ALLOW_PROTOCOL="file", DISABLE_TELEMETRY="1", DISABLE_ERROR_REPORTING="1",
                   CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC="1", PYTHONUTF8="1")
        if not WINDOWS:
            env["GIT_CONFIG_NOSYSTEM"] = "1"
        self.env = env

    def cli(self, *command, check=True):
        return run(list(command), self.env, cwd=self.root, check=check)

    def install(self, address):
        self.cli("claude", "plugin", "marketplace", "add", f"{OWNER}/{address}")
        self.cli("claude", "plugin", "install", f"{NAME}@{NAME}")
        self.cli("codex", "plugin", "marketplace", "add", f"{OWNER}/{address}")
        self.cli("codex", "plugin", "add", f"{NAME}@{NAME}")

    def update(self):
        self.cli("claude", "plugin", "marketplace", "update", NAME)
        self.cli("claude", "plugin", "update", f"{NAME}@{NAME}")
        self.cli("codex", "plugin", "marketplace", "upgrade")

    def roots(self):
        """The copy that each program uses."""
        record = json.loads((self.root / "claude/plugins/installed_plugins.json").read_text("utf-8"))
        [claude] = record["plugins"][f"{NAME}@{NAME}"]
        [codex] = (self.root / "codex/plugins/cache" / NAME / NAME).iterdir()
        return {"claude": Path(claude["installPath"]), "codex": codex}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def check_copy(sim, house, program, root, which):
    version, sha = sim.states["versions"][which == "new"], sim.states["sha"][which]
    release = json.loads((root / "bin/native/release.json").read_text("utf-8"))
    where = f"{program} {which}"
    note(release["version"] == version, f"{where} has version {release['version']}, wanted {version}, in {root.name}")
    wanted = json.loads(sim.dist_git("show", f"{sha}:plugin/bin/native/release.json"))
    note(release["commit"] == wanted["commit"], f"{where} was built from {release['commit']}")
    sums = (root / "SHA256SUMS").read_bytes()
    published = run(["git", "-C", str(sim.dist), "show", f"{sha}:plugin/SHA256SUMS"], sim.env, quiet=True).stdout
    note(sums.decode() == published, f"{where} SHA256SUMS is the one of the release, {sha256(sums)}")
    listed = dict(line.split("  ", 1)[::-1] for line in sums.decode().splitlines())
    wrong = [name for name, digest in listed.items() if not (root / name).is_file() or sha256((root / name).read_bytes()) != digest]
    note(not wrong, f"{where} {len(listed)} files as listed, wrong {wrong[:5]}")
    extra = sorted(path.relative_to(root).as_posix() for path in root.rglob("*")
                   if path.is_file() and path.relative_to(root).as_posix() not in listed and path.name != "SHA256SUMS")
    note(not [name for name in extra if name.startswith("bin/")], f"{where} files beside the listed ones: {extra[:8]}")
    shortcuts = [path.name for path in (root / "bin").rglob("*") if path.suffix.lower() in (".cmd", ".bat")]
    note(not shortcuts, f"{where} .cmd or .bat in bin: {shortcuts}")
    for group, prefix in (("executables", "bin/native/"), ("launchers", "")):
        bad = [name for name, item in release[group].items() if sha256((root / (prefix + name)).read_bytes()) != item["sha256"]]
        note(not bad, f"{where} {len(release[group])} {group} with the hashes of release.json, wrong {bad}")
    print(where, "launcher hashes", sorted({item["sha256"] for item in release["launchers"].values()}))
    for name, item in sorted(release["executables"].items()):
        print(where, name, item["sha256"])
    python = {tool: (root / "bin" / tool).read_bytes().split(b"\n", 1)[0].decode() for tool in TOOLS}
    rust = [tool for tool, first in python.items() if first == "#!/bin/sh"]
    note(rust == (["pe-stacks"] if which == "new" else []), f"{where} tools that start Rust: {rust}")
    note(python["bpl-xref"] == "#!/usr/bin/env python3", f"{where} bpl-xref is in Python")
    old = run(["git", "-C", str(sim.dist), "show", f"{sim.states['sha']['old']}:plugin/bin/bpl-xref"], sim.env, quiet=True).stdout
    note((root / "bin/bpl-xref").read_text("utf-8") == old, f"{where} bin/bpl-xref is the one of {sim.states['versions'][0]}")
    if not WINDOWS:
        done = run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], house.env, cwd=root, check=False, quiet=True)
        note(done.returncode == 0, f"{where} sha256sum -c")


def pe_stacks(house, root, where, extra=None):
    env = {**house.env, **(extra or {})}
    env["PATH"] = os.pathsep.join([str(root / "bin"), env["PATH"]])
    done = run(["pe-stacks", "--version"], env, cwd=house.root, check=False, quiet=True)
    text = (done.stdout + done.stderr).strip()
    print(f"    {where}: pe-stacks --version {extra or ''} -> {done.returncode} {text!r}", flush=True)
    return done.returncode, text


def check_pe_stacks(house, program, root, which):
    if WINDOWS:
        return
    where = f"{program} {which}"
    status, text = pe_stacks(house, root, where)
    backend = "(Rust)" if which == "new" else "(Python)"
    note(status == 0 and backend in text, f"{where} pe-stacks runs in {backend}")
    if which != "new":
        return
    status, text = pe_stacks(house, root, where, {"PE_STACKS_BACKEND": "python"})
    note(status == 0 and "(Python)" in text, f"{where} PE_STACKS_BACKEND=python runs Python")
    status, text = pe_stacks(house, root, where, {"PE_STACKS_BACKEND": "other"})
    note(status == 127, f"{where} an unknown backend is refused with 127")


def check_damage(house, program, root):
    """A damaged executable is an error, Python runs only on request, and installing again repairs the copy."""
    if WINDOWS:
        return
    executable = root / "bin/native/linux-amd64/pe-stacks"
    for label, damage in (("missing", executable.unlink), ("not a program", lambda: executable.write_bytes(b"\n"))):
        damage()
        status, text = pe_stacks(house, root, f"{program} {label}")
        note(status == 127 and "missing or damaged" in text and "PE_STACKS_BACKEND=python" in text and "Python)" not in text,
             f"{program} executable {label}: status 127 and the message")
        status, text = pe_stacks(house, root, f"{program} {label}", {"PE_STACKS_BACKEND": "python"})
        note(status == 0 and "(Python)" in text, f"{program} executable {label}: Python on request")
    done = run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], house.env, cwd=root, check=False, quiet=True)
    note(done.returncode != 0, f"{program} sha256sum -c tells the damage")
    remove, add = (("uninstall", "install") if program == "claude" else ("remove", "add"))
    house.cli(program, "plugin", remove, f"{NAME}@{NAME}", check=False)
    house.cli(program, "plugin", add, f"{NAME}@{NAME}", check=False)
    status, text = pe_stacks(house, house.roots()[program], f"{program} installed again")
    note(status == 0 and "(Rust)" in text, f"{program} installing again repairs the copy")


def check_tools(house, program, root, which):
    """Call every tool by its name. Needs the Python packages of the tools."""
    env = {**house.env, "PATH": os.pathsep.join([str(root / "bin"), *([r"C:\Program Files\Git\bin"] if WINDOWS else []), house.env["PATH"]])}
    shells = ("powershell", "pwsh", "cmd", "gitbash") if WINDOWS else ("sh",)
    for shell in shells:
        for tool in TOOLS:
            line = f"{tool} --help"
            if shell == "cmd":
                command = ["cmd", "/d", "/c", line]
            elif shell == "sh":
                command = ["sh", "-c", line]
            elif shell == "gitbash":
                command = [r"C:\Program Files\Git\bin\bash.exe", "-c", line]
            else:
                command = [shell, "-NoProfile", "-Command", f"{line}; exit $LASTEXITCODE"]
            done = run(command, env, cwd=house.root, check=False, quiet=True, timeout=180)
            text = (done.stdout + done.stderr).strip()
            if tool == "pe-stacks" and shell in ("powershell", "pwsh", "cmd"):
                # It is a tool of Linux without an .exe, so these shells have nothing to run.
                good = not (root / "bin/pe-stacks.exe").exists()
            elif tool == "pe-emu":
                good = done.returncode == 0 or "build" in text
            else:
                good = done.returncode == 0 and bool(text)
            note(good, f"{program} {which} {shell} {tool} --help -> {done.returncode}" + ("" if good else f" {text[:300]!r}"))
    done = run(["bpl-xref", "--version"] if not WINDOWS else ["cmd", "/d", "/c", "bpl-xref --version"], env, cwd=house.root, check=False, quiet=True)
    print(f"    {program} {which}: bpl-xref --version -> {done.returncode} {(done.stdout + done.stderr).strip()!r}")


def check_installed(sim, house, which, tools=True):
    for program, root in house.roots().items():
        print(f"# {program}, {which}, {root}", flush=True)
        check_copy(sim, house, program, root, which)
        check_pe_stacks(house, program, root, which)
        if tools:
            check_tools(house, program, root, which)


def clis(sim):
    run(["claude", "--version"], dict(os.environ))
    run(["codex", "--version"], dict(os.environ))
    for address in ADDRESSES:
        print(f"\n===== new installation from {OWNER}/{address}", flush=True)
        sim.publish("new")
        house = House(sim, "n-" + address.rsplit("-", 1)[1])
        house.install(address)
        check_installed(sim, house, "new")
        for program, root in house.roots().items():
            check_damage(house, program, root)

        print(f"\n===== update and way back from {OWNER}/{address}", flush=True)
        sim.publish("old")
        house = House(sim, "u-" + address.rsplit("-", 1)[1])
        house.install(address)
        check_installed(sim, house, "old", tools=False)
        sim.publish("new")
        house.update()
        check_installed(sim, house, "new")
        sim.publish("back")
        house.update()
        check_installed(sim, house, "old")
    new, old = sim.states["sha"]["new"], sim.states["sha"]["old"]
    print("\n===== delphi-bpl skill of the new release, against the installed one")
    print(sim.dist_git("diff", "--stat", old, new, "--", "plugin/skills/delphi-bpl", "plugin/bin/bpl-xref", "plugin/src/bpl-xref") or "no change")
    text = sim.dist_git("show", f"{new}:plugin/skills/delphi-bpl/SKILL.md")
    print("lines that mention Rust:", [line for line in text.splitlines() if re.search(r"\brust\b", line, re.I)] or "none")


def check(sim, what):
    """Run src/release/check.py on the activation, or on the way back, with the addresses rewritten."""
    state, base = ("back", "new") if what == "rollback" else ("new", "old")
    sim.publish(base if what == "rollback" else "old")
    if what == "rollback":
        sim.publish("new")
    else:
        # The pull request is checked while the new release waits in candidate.
        sim.dist_git("update-ref", "refs/heads/candidate", sim.states["new"][1])
    checkout = sim.work / f"check-{what}"
    shutil.rmtree(checkout, ignore_errors=True)
    sim.git("clone", "-q", "--no-local", str(sim.dev), str(checkout))
    env = {**sim.env, "GIT_CONFIG_GLOBAL": str(sim.gitconfig)}
    sim.git("-C", str(checkout), "fetch", "-q", "origin", "activation", "rollback")
    sim.git("-C", str(checkout), "checkout", "-q", "--detach", sim.states[state][0])
    command = [sys.executable, "src/release/check.py", "pin" if what == "rollback" else what]
    done = subprocess.run(command, cwd=checkout, env=env, stdin=subprocess.DEVNULL)
    note(done.returncode == 0, f"check.py {command[-1]} on the {'way back' if what == 'rollback' else 'activation'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("part", choices=("clis", "check"))
    parser.add_argument("what", nargs="?", choices=("pin", "tree", "suite", "rollback"))
    parser.add_argument("--dev", required=True)
    parser.add_argument("--dist", required=True)
    parser.add_argument("--source", required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    sim = Sim(args)
    print("states", json.dumps(sim.states), flush=True)
    clis(sim) if args.part == "clis" else check(sim, args.what)
    print(f"\n{len(FAILURES)} failures", *FAILURES, sep="\n")
    sys.exit(1 if FAILURES else 0)


if __name__ == "__main__":
    main()
