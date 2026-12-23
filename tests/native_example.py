#!/usr/bin/env python3
"""Tests of src/native that compile, with the example tool of tests/fixtures/native.

  python3 tests/native_example.py             run them in a temporary copy of the repository
  python3 tests/native_example.py --into DIR  only add the example to the source tree at DIR

They need Cargo with the toolchain of the example and, on Windows, its x86_64-pc-windows-gnu target. The
workflow native-tools.yml has both. `unittest discover` doesn't find this file.
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOL = "example-tool"
SKIPPED = shutil.ignore_patterns("target", "__pycache__")


def add_example(root):
    shutil.copytree(ROOT / "tests" / "fixtures" / "native" / "example", root, dirs_exist_ok=True, ignore=SKIPPED)


class ExampleTests(unittest.TestCase):
    """One copy of the repository for the whole class, with the tool built once."""

    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory(prefix="native-example-")
        cls.addClassCleanup(directory.cleanup)
        # A space, a percent sign and a letter outside of ASCII, which a path may have on every system.
        cls.root = Path(directory.name).resolve() / "a 100% cl\u00f4ne!"
        shutil.copytree(ROOT / "src" / "native", cls.root / "src" / "native", ignore=SKIPPED)
        add_example(cls.root)
        # As when mktemp makes it. Cargo treats one that it didn't make in another way.
        (cls.root.parent / "target").mkdir()
        cls.built = cls.script("build.py", TOOL, "--verify")
        if cls.built.returncode:
            raise AssertionError(cls.built.stderr)
        cls.executable = cls.root / "bin" / "native" / cls.built.stdout.split()[1]

    @classmethod
    def script(cls, name, *arguments, **env):
        # The linker of Rust can't write below a directory with a percent sign.
        env = {**os.environ, "CARGO_TARGET_DIR": str(cls.root.parent / "target"), **env}
        return subprocess.run([sys.executable, cls.root / "src" / "native" / name, *arguments], capture_output=True,
                              env=env, encoding="utf-8", errors="replace")


class BuildTests(ExampleTests):
    def test_the_executable_is_of_the_source_until_a_file_changes(self):
        self.assertEqual(self.script("build.py", "--check", TOOL).returncode, 0)
        for name in ("src/native/common/text.rs", "src/native/build.py", f"src/{TOOL}/src/main.rs", f"src/{TOOL}/Cargo.lock"):
            with self.subTest(name):
                path = self.root / name
                before = path.read_bytes()
                self.addCleanup(path.write_bytes, before)
                path.write_bytes(before + b"\n")
                result = self.script("build.py", "--check", TOOL)
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"{TOOL}: the executable was built from another version of the source", result.stderr)
                path.write_bytes(before)
                self.assertEqual(self.script("build.py", "--check", TOOL).returncode, 0)

    def test_a_flag_of_the_machine_does_not_reach_rustc(self):
        config = self.root / "src" / TOOL / ".cargo" / "config.toml"
        config.parent.mkdir()
        self.addCleanup(shutil.rmtree, config.parent)
        config.write_text('[build]\nrustflags = ["-Cdebug-assertions=yes"]\n[profile.release]\nopt-level = 0\n',
                          encoding="utf-8")
        result = self.script("build.py", TOOL, "--out", self.root / "other", "--offline",
                             CARGO_ENCODED_RUSTFLAGS="-Cdebug-assertions=yes", RUSTFLAGS="-Cdebug-assertions=yes",
                             CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS="false")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, self.built.stdout)

    def test_a_file_that_comes_back_with_its_old_date_is_compiled(self):
        path = self.root / "src" / TOOL / "src" / "main.rs"
        before, dates = path.read_bytes(), path.stat()
        self.addCleanup(path.write_bytes, before)
        path.write_bytes(before.replace(b"usage: ", b"Usage: "))
        edited = self.script("build.py", TOOL, "--out", self.root / "other", "--offline")
        self.assertNotEqual(edited.stdout, self.built.stdout)
        path.write_bytes(before)
        os.utime(path, ns=(dates.st_atime_ns, dates.st_mtime_ns))
        again = self.script("build.py", TOOL, "--out", self.root / "other", "--offline")
        self.assertEqual(again.stdout, self.built.stdout, again.stderr)

    def test_the_notices_are_the_ones_of_the_pinned_crates(self):
        result = self.script("notices.py", TOOL, "--check", "--offline")
        self.assertEqual(result.returncode, 0, result.stderr)
        notices = self.root / "src" / TOOL / "THIRD-PARTY-NOTICES"
        before = notices.read_bytes()
        self.addCleanup(notices.write_bytes, before)
        notices.write_bytes(before.replace(b"lexopt 0.3.2", b"lexopt 0.3.1"))
        result = self.script("notices.py", TOOL, "--check", "--offline")
        self.assertEqual(result.returncode, 1)
        self.assertIn("is out of date", result.stderr)

    def test_offline_downloads_nothing(self):
        with tempfile.TemporaryDirectory() as home:
            for name in ("build.py", "notices.py"):
                with self.subTest(name):
                    self.assertEqual(self.script(name, TOOL, "--offline", CARGO_HOME=home).returncode, 1)
            self.assertEqual(list(Path(home).rglob("*.crate")), [])


class SuiteTests(ExampleTests):
    def test_the_python_tests_run_against_the_executable(self):
        result = self.script("suite.py", TOOL)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("6 tests, 5 of them ran the executable and 1 listed as different", result.stderr)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--into"]:
        add_example(Path(sys.argv[2]))
    else:
        unittest.main()
