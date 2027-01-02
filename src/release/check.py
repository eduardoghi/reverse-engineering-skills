#!/usr/bin/env python3
"""Check a pull request that moves the release that .claude-plugin/marketplace.json installs.

  python3 src/release/check.py pin|tree|suite [--base REV]

pin    the pull request changes nothing but the release, which comes from main and doesn't go back, and the
       main branch of the release repository has nothing that was never installed from here
tree   building the release again from its source commit gives the published tree
suite  the published files match their checksums, and pass the test suite of their source commit, which also
       runs the tests of each tool in Rust through its launcher

A pull request that changes anything else in the marketplace file fails too. One that stops installing releases
passes only when it changes nothing but that file, gives it back the content that it had before the first release,
and has the line "Stop-releases: SHA", with the sha of the release that it stops, in the message of one of its
commits. Nothing is read from the release repository for it, which can be gone. The next release after that is
checked as any other one.

They compare HEAD with --base, by default HEAD^1, the target branch in the merge commit that GitHub
checks out for a pull request. Each one passes, and says why, when there is no new release to check. On
GitHub, pin also sets the output `release` to true or false.

A pull request that goes back to an earlier release has to say so, with the line "Rollback-to: X.Y.Z" in
the message of one of its commits.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import container
from release import ROOT, VERSION, git, line, newer

MARKETPLACE = ".claude-plugin/marketplace.json"
# Names of the root that would make a CLI read another marketplace file. They count as links and in any case too,
# because Windows and macOS find .Agents as .agents, and write two names that differ in case to one file. A name
# that isn't ASCII is refused too, because macOS also equates some of those with ASCII letters, and so is one with
# a tilde, because CLAUDE~1 is another name of .claude-plugin on Windows.
OTHER_MARKETPLACES = (".agents", ".cursor-plugin")
SHA = re.compile(r"[0-9a-f]{40}")
URL = re.compile(r"https://github\.com/[A-Za-z0-9-]+/[A-Za-z0-9._-]+\.git")
# The version that plugin.json had before there were releases, which Claude Code still has as installed.
BEFORE_RELEASES = "0.1.0"
# The root of a release without a marketplace file, such as 0.2.0, which nobody can install by the address of the
# release repository. Any other name there can be one that some CLI reads as a marketplace file.
UNLISTED = [("100644", "README.md"), ("040000", "plugin")]


def fail(message):
    sys.exit(f"check: {message}")


def without_duplicates(pairs):
    # Readers of JSON disagree on which of two equal keys counts.
    if len(dict(pairs)) != len(pairs):
        fail(f"{MARKETPLACE} repeats a key")
    return dict(pairs)


def marketplace(rev):
    """Return the text of the marketplace file, its content and the source of its only plugin."""
    text = git("show", f"{rev}:{MARKETPLACE}", cwd=ROOT).decode()
    data = json.loads(text, object_pairs_hook=without_duplicates)
    if len(data["plugins"]) != 1:
        fail(f"{MARKETPLACE} has to have one plugin")
    return text, data, data["plugins"][0]["source"]


def check_checkout(text):
    """Refuse a marketplace file that a checkout leaves with other content than the one Git shows for it."""
    # The text of a link is its target, which can be a file with that same text as its name.
    if not line("ls-tree", "HEAD", MARKETPLACE, cwd=ROOT).startswith("100644 "):
        fail(f"{MARKETPLACE} has to be a file, and not a link")
    # .gitattributes can ask for another encoding.
    written = git("--attr-source=HEAD", "cat-file", "--filters", f"HEAD:{MARKETPLACE}", cwd=ROOT)
    if written.replace(b"\r\n", b"\n") != text.encode():
        fail(f"a checkout of {MARKETPLACE} has other content")


def history(base):
    """Return each commit of the target branch that changed the marketplace file, from the oldest one, with the source
    of the plugin there."""
    revs = line("log", "--first-parent", "--reverse", "--format=%H", base, "--", MARKETPLACE, cwd=ROOT).split()
    return [(rev, json.loads(git("show", f"{rev}:{MARKETPLACE}", cwd=ROOT))["plugins"][0]["source"]) for rev in revs]


def releases(base):
    """Return the source of every release that the target branch installed, from the oldest one."""
    return [source for _, source in history(base) if isinstance(source, dict)]


def says(base, wanted):
    return wanted in git("log", "--format=%B", f"{base}..HEAD", cwd=ROOT).decode().splitlines()


def changes_only_marketplace(base, what):
    changed = git("diff", "--name-only", base, "HEAD", cwd=ROOT).decode().splitlines()
    if changed != [MARKETPLACE]:
        fail(f"a pull request that {what} changes only {MARKETPLACE}, and this one changes {changed}")


def check_stop(base, old):
    """Refuse to stop installing releases, unless the pull request says which one it stops and only gives the
    marketplace file back the content that it had before the first release. It works without the release repository,
    because that one can be why the releases stop."""
    changes_only_marketplace(base, "stops the releases")
    before = None
    for rev, source in history(base):
        if isinstance(source, dict):
            break
        before = rev
    if not before or line("rev-parse", f"{before}:{MARKETPLACE}", cwd=ROOT) != line("rev-parse", f"HEAD:{MARKETPLACE}", cwd=ROOT):
        fail(f"a pull request that stops the releases gives {MARKETPLACE} the content that it has in {before}")
    if not says(base, f"Stop-releases: {old['sha']}"):
        fail("this stops installing the published releases. If that is intended, say it in a commit message with "
             f'"Stop-releases: {old["sha"]}"')


def new_release(base):
    """Return the source that the pull request sets and the commit it replaces, or None when no release changes."""
    old_text, old_data, old = marketplace(base)
    text, data, new = marketplace("HEAD")
    check_checkout(text)
    names = git("ls-tree", "-z", "--name-only", "HEAD", ".", ".claude-plugin/", cwd=ROOT).decode().split("\0")
    others = [name for name in names if not name.isascii() or "~" in name or name.lower() in OTHER_MARKETPLACES
              or name.lower() in (".claude-plugin", MARKETPLACE) and name not in (".claude-plugin", MARKETPLACE)]
    if others:
        fail(f"{others} could name another source for the plugin")
    if new == "./":
        if old != "./":
            check_stop(base, old)
            print("check: the pull request stops the releases, so there is no release to check")
        else:
            print("check: the plugin is installed from this repository, so there is no release to check")
        return None
    expected = {"source": "git-subdir", "url": None, "path": "plugin", "ref": "main", "sha": None}
    if not isinstance(new, dict) or {**new, "url": None, "sha": None} != expected:
        fail(f"the source of the plugin has to be {json.dumps(expected)}, with an url and a sha")
    if not URL.fullmatch(str(new["url"])) or not SHA.fullmatch(str(new["sha"])):
        fail("the source of the plugin has a malformed url or sha")
    if old == "./":
        data["plugins"][0]["source"] = "./"
        if data != old_data:
            fail(f"{MARKETPLACE} changes more than the source of the plugin")
        earlier = releases(base)
        if not earlier:
            print(f"check: the plugin starts to come from {new['url']}. No earlier release says that this is the right repository")
            return new, None
        # After the releases were stopped, the next one replaces the last one, as any release does.
        old = earlier[-1]
        if new["url"] != old["url"]:
            fail(f"the releases come from {old['url']}, and this one from {new['url']}")
    else:
        if text != old_text.replace(old["sha"], new["sha"]):
            fail(f"{MARKETPLACE} changes more than the sha of the release")
        if new["sha"] == old["sha"]:
            print("check: the release stays the same")
            return None
    changes_only_marketplace(base, "moves the release")
    return new, old["sha"]


def ancestor(old, new, cwd):
    return subprocess.run(["git", "merge-base", "--is-ancestor", old, new], cwd=cwd).returncode == 0


def release_of(dist, sha):
    release = json.loads(git("show", f"{sha}:plugin/bin/native/release.json", cwd=dist))
    if not SHA.fullmatch(release["commit"]) or not VERSION.fullmatch(release["version"]):
        fail(f"{sha} has a malformed release.json")
    return release


def check_listing(dist, sha):
    """Refuse a release whose marketplace file doesn't install it under the names that this repository uses."""
    if not line("ls-tree", sha, MARKETPLACE, cwd=dist).startswith("100644 "):
        fail(f"{sha} has no file {MARKETPLACE}")
    data = marketplace("HEAD")[1]
    published = json.loads(git("show", f"{sha}:{MARKETPLACE}", cwd=dist), object_pairs_hook=without_duplicates)
    found = published.get("name"), [(plugin.get("name"), plugin.get("source")) for plugin in published.get("plugins", [])]
    expected = data["name"], [(data["plugins"][0]["name"], "./plugin")]
    if found != expected:
        fail(f"{MARKETPLACE} of {sha} names {found}, and it has to name {expected}")


def check_delivered(dist, base):
    """Refuse a main branch of the release repository with something that the target branch never installed, because
    whoever installs by the address of that repository receives it."""
    installed = releases(base)
    tree = line("for-each-ref", "--format=%(tree)", "refs/heads/main", cwd=dist)
    if tree:
        entries = git("ls-tree", "-z", tree, cwd=dist).decode().split("\0")[:-1]
        if [(entry.split()[0], entry.split("\t", 1)[1]) for entry in entries] == UNLISTED:
            return
    elif not installed:
        # Nothing to install before the first release. A main that is gone after one is refused.
        return
    # Trees and not commits, because going back puts the tree of an earlier release in a new commit. A sha that is
    # in neither branch has no tree here.
    wanted = "".join(f"{source['sha']}^{{tree}}\n" for source in installed)
    trees = git("cat-file", "--batch-check=%(objectname)", cwd=dist, input=wanted.encode()).decode().split()
    if tree not in trees:
        fail("the main branch of the release repository doesn't have a release that was installed from here")


def check_pin(dist, new, old, base):
    # GitHub also serves commits of forks and pull requests, which are in no branch.
    branches = line("for-each-ref", "--format=%(refname)", "refs/heads/main", "refs/heads/candidate", cwd=dist).split()
    if not any(ancestor(new["sha"], branch, dist) for branch in branches):
        fail(f"{new['sha']} isn't in the main or candidate branch of {new['url']}")
    check_listing(dist, new["sha"])
    release = release_of(dist, new["sha"])
    version, commit = release["version"], release["commit"]
    # Only what the branch pointed to was reviewed. A merged pull request can have undone one of its own commits.
    if commit not in line("rev-list", "--first-parent", base, cwd=ROOT).split():
        fail(f"the source commit {commit} was never the last one of the target branch")
    back = old and ancestor(new["sha"], old, dist)
    if back:
        if not says(base, f"Rollback-to: {version}"):
            fail(f'this goes back to {version}. If that is intended, say it in a commit message with "Rollback-to: {version}"')
        said = f"goes back to {version}"
    else:
        if old and not ancestor(old, new["sha"], dist):
            fail(f"{new['sha']} doesn't come after {old}, the release it replaces")
        # All of them, because going back leaves a lower version right before the next release.
        earlier = [release_of(dist, sha) for sha in line("rev-list", new["sha"], cwd=dist).split() if sha != new["sha"]]
        for other in earlier:
            if not ancestor(other["commit"], commit, ROOT):
                fail(f"the source commit {commit} doesn't come after {other['commit']}, of {other['version']}")
        for other in (BEFORE_RELEASES, *(other["version"] for other in earlier)):
            if not newer(version, other):
                fail(f"the version {version} isn't higher than {other}")
        said = f"release {version}"
    check_delivered(dist, base)
    # After the merge main moves to the sha without force. Going back puts a new commit there instead. Before the first
    # release, nobody has that main to keep.
    if old and not back and not ancestor("main", new["sha"], dist):
        fail(f"{new['sha']} doesn't come after main of the release repository, so write the release again")
    print(f"check: {said}, built from {commit}")


def source_clone(commit, directory):
    git("clone", "-q", "--shared", "--no-checkout", str(ROOT), str(directory), cwd=ROOT)
    git("checkout", "-q", "--detach", commit, cwd=directory)
    return directory


def check_tree(dist, new, work):
    """Repeat the release with the release.py of its own source commit, so that an old release can be repeated too."""
    release = release_of(dist, new["sha"])
    source, again = source_clone(release["commit"], work / "source"), work / "again.git"
    git("init", "-q", "--bare", "--object-format=sha1", str(again), cwd=work)
    env = {**os.environ, "GIT_COMMITTER_NAME": "check", "GIT_COMMITTER_EMAIL": "check@example.invalid"}
    subprocess.run([sys.executable, str(source / "src" / "release" / "release.py"), "--version", release["version"],
                    "--dist", str(again)], check=True, env=env)
    # An older release.py writes the main branch, and a newer one the candidate branch.
    written = line("for-each-ref", "--format=%(refname)", "refs/heads", cwd=again)
    git("fetch", "-q", str(again), written, cwd=dist)
    differences = git("diff", "--stat", "FETCH_HEAD", new["sha"], cwd=dist).decode()
    if line("rev-parse", "FETCH_HEAD^{tree}", cwd=dist) != line("rev-parse", new["sha"] + "^{tree}", cwd=dist):
        fail(f"the published tree isn't what its source commit gives\n{differences}")
    print("check: the published tree is what its source commit gives")


def check_suite(dist, new, work):
    """Run the tests with a checkout made as an installation makes it, with the Git settings of this machine."""
    subprocess.run(["git", f"--git-dir={dist}", f"--work-tree={work}", "checkout", "-q", new["sha"], "--", "plugin"], cwd=work, check=True)
    plugin = work / "plugin"
    sums = {path: digest for digest, path in (entry.split("  ", 1) for entry in (plugin / "SHA256SUMS").read_text("utf-8").splitlines())}
    files = {path.relative_to(plugin).as_posix(): path for path in plugin.rglob("*") if path.is_file()}
    del files["SHA256SUMS"]
    if {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in files.items()} != sums:
        fail("the published files don't match SHA256SUMS")
    print(f"check: {len(sums)} files match SHA256SUMS", flush=True)
    shutil.copytree(source_clone(release_of(dist, new["sha"])["commit"], work / "source") / "tests", plugin / "tests")
    subprocess.run([sys.executable, "tests/run_ci.py"], cwd=plugin, check=True)
    system = "windows" if os.name == "nt" else "linux"
    for name, tool in container.switched(plugin).items():
        if system in tool.systems:
            launcher = plugin / "bin" / (name + ".exe" if os.name == "nt" else name)
            # Without this a launcher that finds no executable could run the Python code.
            env = {**os.environ, name.upper().replace("-", "_") + "_BACKEND": "rust"}
            subprocess.run([sys.executable, "src/native/suite.py", name, "--exe", str(launcher)], cwd=plugin, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("what", choices=("pin", "tree", "suite"))
    parser.add_argument("--base", default="HEAD^1")
    args = parser.parse_args()
    base = line("rev-parse", "--verify", args.base + "^{commit}", cwd=ROOT)
    found = new_release(base)
    if found:
        new, old = found
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
            work = Path(directory)
            dist = work / "dist.git"
            subprocess.run(["git", "clone", "-q", "--bare", new["url"], str(dist)], check=True)
            if args.what == "pin":
                check_pin(dist, new, old, base)
            elif args.what == "tree":
                check_tree(dist, new, work)
            else:
                check_suite(dist, new, work)
    if args.what == "pin" and "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            output.write(f"release={'true' if found else 'false'}\n")


if __name__ == "__main__":
    main()
