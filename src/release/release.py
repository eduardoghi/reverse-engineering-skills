#!/usr/bin/env python3
"""Write a release of the plugin as one commit of the distribution repository.

  git clone --bare URL DIST
  python3 src/release/release.py --version X.Y.Z --dist DIST [--native DIR]

The release is the plugin of the commit checked out here, built and read from a clean clone of it, plus
the executables of every target. It becomes one commit on the main branch of DIST, a bare clone of the
distribution repository, and nothing is pushed. go-inspect is built with Go, and the tools in Rust that
the plugin runs, if any, with container.py and Docker. --native takes what both wrote to DIR in place of
building it.

The Git tree of that commit depends only on the source commit, the version and the executables, so
whoever repeats the command gets the same tree hash. check.py relies on that, and on the options above.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import container
from container import TARGETS

ROOT = Path(__file__).resolve().parent.parent.parent
GO_NOTICES = ["src/go-inspect/THIRD-PARTY-NOTICES"]
# What only serves to develop the plugin, and the marketplace file, which names the previous release.
LEFT_OUT = re.compile(r"tests/|src/[^/]+/tests/|src/release/|\.github/|\.gitignore$|\.gitattributes$|requirements-test\.txt$"
                      r"|\.claude-plugin/marketplace\.json$")
VERSION = re.compile(r"(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)")
README = """\
# {name}

The installable copy of the plugin, with its executables, written by `src/release/release.py` of
<{repository}>. Each commit is a release, and `plugin/bin/native/release.json` names the source commit
it was built from. Issues and pull requests belong in that repository.
"""


def git(*args, cwd, **options):
    # The settings and hooks of the user must not change what a clone checks out.
    fixed = ("-c", "core.autocrlf=false", "-c", "core.eol=lf", "-c", "core.attributesFile=", "-c", "core.hooksPath=/dev/null")
    return subprocess.run(["git", *fixed, *args], cwd=cwd, check=True, stdout=subprocess.PIPE, **options).stdout


def line(*args, cwd):
    return git(*args, cwd=cwd).decode().strip()


def contents(source):
    """Every executable of a release by its path in bin/native, with the files of the plugin that have the licenses of
    the code linked into it."""
    found = {f"{target}/{container.file_name('go-inspect', target)}": GO_NOTICES for target in TARGETS}
    for tool in container.switched(source).values():
        for target in container.targets(tool):
            notices = [f"src/{tool.name}/THIRD-PARTY-NOTICES", *container.NOTICES[target]]
            found |= {f"{target}/{container.file_name(name, target)}": notices for name in tool.bins}
    return found


def build(source, native):
    """Build every executable for every target into native, with the scripts of the source."""
    targets = [option for target in TARGETS for option in ("--target", target.replace("-", "/"))]
    subprocess.run([sys.executable, str(source / "src" / "go-inspect" / "build.py"), *targets, "--out", str(native)],
                   check=True, stdout=sys.stderr)
    if container.switched(source):
        script = source / "src" / "release" / "container.py"
        building = subprocess.Popen([sys.executable, str(script), "--out", str(native)], stdout=sys.stderr)
        try:
            status = building.wait()
        except KeyboardInterrupt:
            # It got the interruption too, and needs longer to clean up than subprocess.run waits before it kills.
            building.wait()
            raise
        if status:
            sys.exit("release: the tools in Rust weren't built")


def built_files(native, wanted):
    """Return the bytes of each file in native, and refuse a missing or unknown one."""
    found = {path.relative_to(native).as_posix(): path for path in native.glob("*/*")}
    if wanted != found.keys():
        sys.exit(f"release: missing files {sorted(wanted - found.keys())}, unknown files {sorted(found.keys() - wanted)} in {native}")
    return {name: found[name].read_bytes() for name in sorted(wanted)}


def source_files(source):
    """Return {path: (mode, bytes)} of the plugin, as a checkout of its commit has it."""
    files = {}
    for entry in git("ls-files", "-s", "-z", cwd=source).decode().split("\0")[:-1]:
        mode, path = entry.split(" ", 1)[0], entry.split("\t", 1)[1]
        if LEFT_OUT.match(path):
            continue
        if mode not in ("100644", "100755") or re.search(r'["\\\n]', path):
            sys.exit(f"release: {path!r} is a link or has a name that not every system can store")
        files[path] = (mode, (source / path).read_bytes())
    return files


def release_files(files, native, commit, version, notices):
    """Add the executables, the version, the origin and the checksums to the files of the plugin."""
    generated = {path.removeprefix("bin/native/") for paths in notices.values() for path in paths if path.startswith("bin/native/")}
    for name, data in built_files(native, notices.keys() | generated).items():
        files["bin/native/" + name] = ("100755" if name in notices else "100644", data)
    for name, paths in sorted(notices.items()):
        for path in paths:
            if path not in files:
                sys.exit(f"release: {path} has to be in the plugin with {name}")
    record = {name: {"sha256": hashlib.sha256(files["bin/native/" + name][1]).hexdigest(), "notices": paths}
              for name, paths in sorted(notices.items())}
    manifest = json.loads(files[".claude-plugin/plugin.json"][1])
    # Codex prefers its own manifest, and without a version it installs every release in the same directory. That keeps
    # the PATH that its users set by hand, because it deletes the directory of the version that it replaces.
    codex = {key: value for key, value in manifest.items() if key != "version"}
    manifest["version"] = version
    release = {"version": version, "commit": commit, "executables": record}
    if container.RUST_NOTICES in generated:
        release["image"] = container.IMAGE
    for path, value in ((".claude-plugin/plugin.json", manifest), (".codex-plugin/plugin.json", codex),
                        ("bin/native/release.json", release)):
        files[path] = ("100644", (json.dumps(value, indent=4, ensure_ascii=False) + "\n").encode())
    # Every installation gets the bytes that SHA256SUMS lists, whatever line endings its Git prefers.
    files[".gitattributes"] = ("100644", b"* -text\n")
    sums = "".join(f"{hashlib.sha256(data).hexdigest()}  {path}\n" for path, (_, data) in sorted(files.items()))
    files["SHA256SUMS"] = ("100644", sums.encode())
    readme = README.format(name=manifest["name"], repository=manifest["repository"]).encode()
    return {"README.md": ("100644", readme), **{"plugin/" + path: file for path, file in files.items()}}


def newer(version, than):
    """Compare versions as numbers. Both CLIs keep the copy they have when a release repeats its version."""
    return [int(part) for part in version.split(".")] > [int(part) for part in than.split(".")]


def commit_files(dist, files, message, parent):
    """Make files the whole content of a new commit on the main branch of dist."""
    message = message.encode()
    stream = [b"commit refs/heads/main\ncommitter %s\n" % git("var", "GIT_COMMITTER_IDENT", cwd=dist).strip(),
              b"data %d\n%s\n" % (len(message), message), b"from refs/heads/main^0\n" if parent else b"", b"deleteall\n"]
    for path, (mode, data) in sorted(files.items()):
        stream.append(b"M %s inline %s\ndata %d\n%s\n" % (mode.encode(), path.encode(), len(data), data))
    git("fast-import", "--quiet", "--done", cwd=dist, input=b"".join(stream) + b"done\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--version", required=True)
    parser.add_argument("--dist", type=Path, required=True)
    parser.add_argument("--native", type=Path)
    args = parser.parse_args()
    if not VERSION.fullmatch(args.version):
        sys.exit(f"release: {args.version} is not a version such as 0.2.0")
    if line("rev-parse", "--is-bare-repository", cwd=args.dist) != "true":
        sys.exit(f"release: {args.dist} has to be a bare clone")
    parent = line("for-each-ref", "refs/heads/main", cwd=args.dist)
    if parent:
        last = json.loads(git("show", "main:plugin/bin/native/release.json", cwd=args.dist))["version"]
        if not newer(args.version, last):
            sys.exit(f"release: {args.version} has to be higher than {last}, the last release of {args.dist}")
    commit = line("rev-parse", "HEAD", cwd=ROOT)
    if line("status", "--porcelain", cwd=ROOT):
        print(f"release: changes that aren't in {commit} are left out", file=sys.stderr)
    with tempfile.TemporaryDirectory() as directory:
        source, native = Path(directory, "source"), Path(directory, "native")
        git("clone", "-q", "--shared", "--no-checkout", "--template=", str(ROOT), str(source), cwd=directory)
        git("checkout", "-q", "--detach", commit, cwd=source)
        files = source_files(source)
        if args.native is None:
            build(source, native)
        files = release_files(files, args.native or native, commit, args.version, contents(source))
    commit_files(args.dist, files, f"release: {args.version}\n\nSource commit {commit}\n", parent)
    print(f"version {args.version}\nsource  {commit}\ntree    {line('rev-parse', 'main^{tree}', cwd=args.dist)}\n"
          f"sums    {hashlib.sha256(files['plugin/SHA256SUMS'][1]).hexdigest()}\nsha     {line('rev-parse', 'main', cwd=args.dist)}")


if __name__ == "__main__":
    main()
