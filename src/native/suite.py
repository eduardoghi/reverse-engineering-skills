#!/usr/bin/env python3
"""Run the Python tests of a tool against its executable in Rust, changing neither.

  python3 src/native/suite.py TOOL [TEST ...] [--exe FILE]

Without TEST it runs the ones that the crate names in [package.metadata.native], and without --exe the executable
that build.py wrote for this machine, which has to be of the source that is there now. The tests run in a
temporary copy of bin/ and tests/, where bin/TOOL passes its command line on to the executable. A test that
imports the tool as a module still gets the Python code.

It fails if a test fails or is skipped, or if none of them runs the executable. A test that differs on purpose is
in the `differs` table of the crate with the reason, and it fails here when it runs the executable and passes.
"""
import argparse
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

import build

STAND_IN = """\
import os, subprocess, sys
if __name__ == "__main__":
    with open({calls!r}, "ab") as calls:
        calls.write(b".")
    command = [{executable!r}, *sys.argv[1:]]
    # os.execv doesn't wait on Windows, and it would end the tests if one of them runs the tool in this process.
    if os.name == "nt" or os.getpid() == {tests}:
        sys.exit(subprocess.run(command).returncode)
    os.execv(command[0], command)
__file__ = {python!r}  # what it reads is beside it
exec(compile(open(__file__, encoding="utf-8").read(), __file__, "exec"))
"""


def prepare(tool, executable, place):
    """Copy the tests and the tools to `place`. Returns the file that grows by a byte with each call."""
    ignored = shutil.ignore_patterns("__pycache__", "native")
    shutil.copytree(tool.root / "bin", place / "bin", ignore=ignored)
    shutil.copytree(tool.root / "tests", place / "tests", ignore=ignored)
    # Once bin/ has the launcher, the Python code is in the crate.
    moved = tool.crate / "reference" / tool.name
    python = moved if moved.is_file() else tool.root / "bin" / tool.name
    # The tests run the Python code of the other tools, and once bin/ has their launchers it is in their crates.
    for reference in tool.root.glob("src/*/reference"):
        if reference.parent != tool.crate:
            shutil.copytree(reference, place / reference.relative_to(tool.root), ignore=ignored)
    calls = place / "calls"
    calls.touch()
    stand_in = STAND_IN.format(calls=str(calls), executable=str(executable), python=str(python),
                               tests=os.getpid())
    (place / "bin" / tool.name).write_text(stand_in, encoding="utf-8")
    return calls


def run(names, tests, calls):
    """Run the named tests from a directory. Returns the result and how often each test ran the executable."""
    made = {}

    class Result(unittest.TextTestResult):
        def startTest(self, test):
            super().startTest(test)
            self.before = calls.stat().st_size

        def stopTest(self, test):
            super().stopTest(test)
            made[test.id()] = calls.stat().st_size - self.before

    sys.dont_write_bytecode = True
    sys.path.insert(0, str(tests))
    suite = unittest.defaultTestLoader.loadTestsFromNames(names)
    return unittest.TextTestRunner(resultclass=Result, verbosity=2).run(suite), made


def verdict(result, made, differs):
    """What is wrong with a run, one line each."""
    failed = {getattr(test, "test_case", test).id() for test, _ in result.failures + result.errors}
    failed |= {test.id() for test in result.unexpectedSuccesses + [test for test, _ in result.expectedFailures]}
    found = [f"{name} fails" for name in sorted(failed - differs.keys())]
    found += [f"{test.id()} was skipped, {reason}" for test, reason in result.skipped]
    for name, reason in differs.items():
        if name not in made:
            found.append(f"{name} is listed as different and isn't one of the tests")
        elif name not in failed or not made[name]:
            found.append(f"{name} is listed as different ({reason}) and "
                         + ("passes" if name not in failed else "fails without running the executable"))
    if not any(made.values()):
        found.append("no test ran the executable")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("tool")
    parser.add_argument("test", nargs="*", help="a module, class or test, such as test_ue_data.LocresTests")
    parser.add_argument("--exe", type=Path)
    args = parser.parse_args()
    tool = build.chosen([args.tool])[0]
    executable = args.exe or build.executable(tool.name, build.host(), build.ROOT / "bin" / "native")
    if not executable.is_file():
        build.fail(f"there is no {executable}")
    if not args.exe and (why := build.check(tool, executable)):
        build.fail(why)
    differs = tool.settings.get("differs", {})
    if args.test:
        differs = {name: reason for name, reason in differs.items()
                   if any(f"{name}.".startswith(f"{chosen}.") for chosen in args.test)}
    named = tool.settings["tests"] + (tool.settings.get("windows-tests", []) if os.name == "nt" else [])
    with tempfile.TemporaryDirectory(prefix="native-suite-") as directory:
        place = Path(directory).resolve()
        calls = prepare(tool, executable.resolve(), place)
        result, made = run(args.test or named, place / "tests", calls)
    found = verdict(result, made, differs)
    print(f"{tool.name}: {len(made)} tests, {sum(map(bool, made.values()))} of them ran the executable and "
          f"{len(differs)} listed as different", file=sys.stderr)
    for line in found:
        print(f"{tool.name}: {line}", file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
