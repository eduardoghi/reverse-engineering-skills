#!/usr/bin/env python3
"""Write a release of the plugin as one commit of the distribution repository.

  git clone --bare URL DIST
  python3 src/release/release.py --version X.Y.Z --dist DIST [--native DIR]

The release is the plugin of the commit checked out here, built and read from a clean clone of it, plus
the executables of every target. It becomes one commit on the main branch of DIST, a bare clone of the
distribution repository, and nothing is pushed. --native takes executables that were already built, in
DIR/<os>-<arch>/, in place of building them.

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

ROOT = Path(__file__).resolve().parent.parent.parent
TARGETS = ("linux-amd64", "windows-amd64")
# Every executable of a release, with the files of the plugin that have the licenses of the code linked into it.
NOTICES = {"go-inspect": ["src/go-inspect/THIRD-PARTY-NOTICES"]}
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


def build(source, native):
    """Build every executable of NOTICES for every target into native."""
    targets = [option for target in TARGETS for option in ("--target", target.replace("-", "/"))]
    subprocess.run([sys.executable, str(source / "src" / "go-inspect" / "build.py"), *targets, "--out", str(native)],
                   check=True, stdout=sys.stderr)


def executables(native):
    """Return the bytes of each executable by its path in native, and refuse a missing or unknown one."""
    wanted = {f"{target}/{tool}{'.exe' if target.startswith('windows') else ''}": tool for tool in NOTICES for target in TARGETS}
    found = {path.relative_to(native).as_posix(): path for path in native.glob("*/*")}
    if wanted.keys() != found.keys():
        sys.exit(f"release: missing executables {sorted(wanted.keys() - found.keys())}, "
                 f"without an entry in NOTICES {sorted(found.keys() - wanted.keys())}")
    return {name: (tool, found[name].read_bytes()) for name, tool in sorted(wanted.items())}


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


def release_files(files, native, commit, version):
    """Add the executables, the version, the origin and the checksums to the files of the plugin."""
    record = {}
    for name, (tool, data) in executables(native).items():
        for path in NOTICES[tool]:
            if path not in files:
                sys.exit(f"release: {path} has to be in the plugin with {name}")
        files["bin/native/" + name] = ("100755", data)
        record[name] = {"sha256": hashlib.sha256(data).hexdigest(), "notices": NOTICES[tool]}
    manifest = json.loads(files[".claude-plugin/plugin.json"][1])
    # Codex prefers its own manifest, and without a version it installs every release in the same directory. That keeps
    # the PATH that its users set by hand, because it deletes the directory of the version that it replaces.
    codex = {key: value for key, value in manifest.items() if key != "version"}
    manifest["version"] = version
    release = {"version": version, "commit": commit, "executables": record}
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
        files = release_files(files, args.native or native, commit, args.version)
    commit_files(args.dist, files, f"release: {args.version}\n\nSource commit {commit}\n", parent)
    print(f"version {args.version}\nsource  {commit}\ntree    {line('rev-parse', 'main^{tree}', cwd=args.dist)}\n"
          f"sums    {hashlib.sha256(files['plugin/SHA256SUMS'][1]).hexdigest()}\nsha     {line('rev-parse', 'main', cwd=args.dist)}")


if __name__ == "__main__":
    main()
