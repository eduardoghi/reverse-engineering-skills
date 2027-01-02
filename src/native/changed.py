#!/usr/bin/env python3
"""Print, for native-tools.yml, the jobs of the tools in Rust that a change can affect, as jobs=<JSON list>.

  python3 src/native/changed.py [--since REVISION]

Without REVISION it prints the jobs of every tool. The example of tests/fixtures/native, which stands for all of
them, is there whenever what they share changed, and also for src/entry, which starts its launcher on Windows.
"""
import argparse
import json
import subprocess
import sys

import build

EXAMPLE = "example-tool"
SHARED = ("src/native/", "tests/native_example.py", "tests/fixtures/", "requirements-test.txt",
          ".github/workflows/native-tools.yml")
RUNNERS = {"linux": "ubuntu-latest", "windows": "windows-latest"}


def paths(tool):
    """Starts of the paths that belong to one tool. bin/ue-save also stands for the other files of that name."""
    modules = {name.split(".")[0] for name in tool.settings["tests"] + tool.settings.get("windows-tests", [])}
    return (f"src/{tool.name}/", f"bin/{tool.name}", *tool.inputs, *(f"tests/{module}.py" for module in modules))


def jobs(tools, changed):
    """The jobs for the changed paths, or for everything when `changed` is None."""
    everything = changed is None or any(path.startswith(SHARED) for path in changed)
    systems = {EXAMPLE: list(RUNNERS)} if everything or any(path.startswith("src/entry/") for path in changed) else {}
    for tool in tools:
        if everything or any(path.startswith(paths(tool)) for path in changed):
            systems[tool.name] = tool.systems
    return [{"tool": name, "os": RUNNERS[system], "target": build.rust_target(f"{system}-amd64")}
            for name, names in systems.items() for system in RUNNERS if system in names]


def changed_since(revision, root=build.ROOT):
    # Without --no-renames a file that left a tool would only appear under its new name.
    command = ["git", "diff", "--name-only", "--no-renames", "-z", revision, "HEAD"]
    return subprocess.run(command, cwd=root, check=True, stdout=subprocess.PIPE, encoding="utf-8").stdout.split("\0")[:-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--since", metavar="REVISION")
    args = parser.parse_args()
    print("jobs=" + json.dumps(jobs(build.chosen([]), changed_since(args.since) if args.since else None)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
