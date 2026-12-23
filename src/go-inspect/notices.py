#!/usr/bin/env python3
"""Write THIRD-PARTY-NOTICES, the licenses of the code linked into the go-inspect executables.

  python3 src/go-inspect/notices.py [--check]

The executables contain the parts of the Go standard library that go-inspect uses, statically linked.
Most of it is under the license of Go, and some files keep the notice of the code they were taken
from. This collects both from the toolchain pinned in go.mod, for every target of build.py. --check
writes nothing and fails when the file isn't what it would write.
"""
import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

from build import TARGETS, pinned_toolchain

HERE = Path(__file__).resolve().parent
NOTICES = HERE / "THIRD-PARTY-NOTICES"
COMMENT = re.compile(r"/\*.*?\*/|(?:^[ \t]*//[^\n]*\n)+", re.S | re.M)
RULE = "=" * 80
INTRO = """\
The go-inspect executables contain code of the Go standard library, linked by {toolchain}.
It is under the license below. The notices after it are those that some of the linked
files keep from the code they were taken from.
"""


def go(env, *args):
    return subprocess.run([os.environ.get("GO", "go"), *args], env=env, cwd=HERE, check=True, capture_output=True,
                          encoding="utf-8").stdout


def linked_files(env):
    """Return the standard library files compiled for any target, by their path in the Go source tree."""
    files = {}
    for target in TARGETS:
        goos, goarch = target.split("/")
        out = go({**env, "GOOS": goos, "GOARCH": goarch}, "list", "-deps", "-json=Dir,ImportPath,Standard,GoFiles,SFiles,HFiles", ".")
        for package in json.loads("[" + re.sub(r"^}\n{", "},{", out, flags=re.M) + "]"):
            if package.get("Standard"):
                for name in sum((package.get(kind, []) for kind in ("GoFiles", "SFiles", "HFiles")), []):
                    files[f"{package['ImportPath']}/{name}"] = Path(package["Dir"], name)
    return files


def own_notices(source):
    """Return the notices of a file other than the one of Go, without the description of the code around them."""
    for comment in COMMENT.findall(source):
        text = re.sub(r"^[ \t]*(?://|/\*|\*/|\*)?[ \t]?|\*/$", "", comment, flags=re.M)
        start = re.search(r"^.*copyright(?! [\d, -]+ The Go Authors)", text, re.I | re.M)
        if start:
            # Sun's notice is between two rules, and the others go from the copyright to the end of the comment.
            notice = re.split(r"^ *={20,}$", text[start.start():], maxsplit=1, flags=re.M)[0]
            yield "\n".join(line.rstrip() for line in notice.strip("\n").splitlines())


def notices():
    toolchain = pinned_toolchain()
    env = {k: v for k, v in os.environ.items() if not k.startswith("GO") or k in ("GOPATH", "GOCACHE", "GOMODCACHE", "GOPROXY", "GOSUMDB")}
    env.update(GOTOOLCHAIN=toolchain, GOENV="off", GOWORK="off", GOFLAGS="-mod=readonly", CGO_ENABLED="0")
    license_text = (Path(go(env, "env", "GOROOT").strip()) / "LICENSE").read_text(encoding="utf-8")
    users = {}
    for name, path in sorted(linked_files(env).items()):
        for text in own_notices(path.read_text(encoding="utf-8")):
            users.setdefault(text, []).append(name)
    parts = [INTRO.format(toolchain=toolchain), license_text]
    parts += [", ".join(names) + "\n\n" + text + "\n" for text, names in users.items()]
    return f"\n{RULE}\n\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = notices()
    if not args.check:
        NOTICES.write_text(text, encoding="utf-8", newline="\n")
    elif not NOTICES.is_file() or NOTICES.read_text(encoding="utf-8") != text:
        sys.exit(f"notices: {NOTICES} is out of date, write it with python3 src/go-inspect/notices.py")


if __name__ == "__main__":
    main()
