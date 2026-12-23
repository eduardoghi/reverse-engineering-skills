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

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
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


class LauncherTests(ExampleTests):
    """The launcher of the example, a shell script or, on Windows, a .cmd file."""

    def setUp(self):
        self.launcher = self.root / "bin" / (f"{TOOL}.cmd" if os.name == "nt" else TOOL)

    def launch(self, *arguments, command=None, cwd=None, **env):
        result = subprocess.run([*(command or [self.launcher]), *arguments], capture_output=True, encoding="utf-8",
                                errors="replace", cwd=cwd, env={**os.environ, **env}, timeout=60)
        return result.returncode, result.stdout, result.stderr

    def clone(self):
        """Make the copy a clone, whose executables are compared with the source."""
        (self.root / ".git").mkdir()
        self.addCleanup((self.root / ".git").rmdir)

    def change(self, path, content):
        self.addCleanup(path.write_bytes, path.read_bytes())
        path.write_bytes(content)

    def hide(self, path):
        aside = path.with_name(path.name + ".aside")
        path.rename(aside)
        self.addCleanup(aside.rename, path)

    def test_the_arguments_and_the_status_pass_through(self):
        given = ["", "two words", "Ol\u00e1", "100%", "%PATH%x", "a!b", "x & y", ""]
        if os.name == "nt":
            given.remove("%PATH%x")  # cmd replaces it before the launcher starts
        self.assertEqual(self.launch("--status", "7", "--", *given), (7, "".join(f"{text}\n" for text in given), ""))

    def test_nothing_comes_from_the_environment(self):
        names = ("tool", "default", "backend", "bin", "native", "source", "python", "suffix", "machine", "target", "exe",
                 "native_tool", "native_default", "native_backend", "native_bin", "native_exe", "native_python",
                 "native_program", "native_script", "refusal")
        env = {name: "wrong" for name in names} | {"CDPATH": str(self.root)}
        self.assertEqual(self.launch("one", **env), (0, "one\n", ""))
        status, _, text = self.launch(EXAMPLE_TOOL_BACKEND="wrong")
        self.assertEqual(status, 127)
        self.assertIn("has to be rust or python", text)

    def test_python_runs_when_asked_for(self):
        # Only the Python version takes an abbreviated option.
        self.assertEqual(self.launch("--stat", "7")[0], 2)
        self.assertEqual(self.launch("--stat", "7", "", "a b", EXAMPLE_TOOL_BACKEND="python"), (7, "\na b\n", ""))

    def test_a_missing_executable_is_said_and_never_replaced_in_silence(self):
        self.hide(self.executable)
        status, out, text = self.launch("one")
        self.assertEqual((status, out), (127, ""))
        self.assertIn(f"{TOOL}: there is no executable for ", text)
        self.assertIn("build.py", text)
        self.change(self.launcher, self.launcher.read_bytes().replace(b"tool rust ", b"tool rust-or-python ")
                    .replace(b"default=rust", b"default=rust-or-python"))
        status, out, text = self.launch("one")
        self.assertEqual((status, out), (0, "one\n"))
        self.assertIn(f"{TOOL}: using the Python version", text)
        self.assertEqual(self.launch("one", EXAMPLE_TOOL_BACKEND="rust")[0], 127)

    def test_an_executable_of_another_source_is_refused_in_a_clone(self):
        self.change(self.root / "src" / "native" / "common" / "text.rs", b"changed")
        self.assertEqual(self.launch("one"), (0, "one\n", ""))
        self.clone()
        status, out, text = self.launch("one")
        self.assertEqual((status, out), (127, ""))
        self.assertIn(f"{TOOL}: the executable was built from another version of the source", text)

    def test_only_a_clone_needs_python(self):
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(os.environ["SystemRoot"], "System32") if os.name == "nt" else directory
            if os.name != "nt":
                os.symlink(shutil.which("uname"), Path(directory, "uname"))
            self.assertEqual(self.launch("one", PATH=path), (0, "one\n", ""))
            self.clone()
            self.assertEqual(self.launch("one", PATH=path)[:2], (127, ""))
        self.assertEqual(self.launch("one"), (0, "one\n", ""))

    def test_a_copy_without_the_shared_launcher_is_refused(self):
        self.hide(self.root / "src" / "native" / ("launch.cmd" if os.name == "nt" else "launch.sh"))
        status, out, text = self.launch("one")
        self.assertEqual((status, out), (127, ""))
        self.assertIn("is not in this copy", text)

    if os.name == "posix":
        def test_every_shell_takes_it(self):
            self.clone()
            for shell in ("sh", "bash", "dash", "zsh", "ksh"):
                if shutil.which(shell):
                    with self.subTest(shell):
                        self.assertEqual(self.launch("a b", command=[shell, self.launcher]), (0, "a b\n", ""))

        def test_it_is_found_through_links_and_path(self):
            with tempfile.TemporaryDirectory() as directory:
                place = Path(directory)
                (place / "deep").mkdir()
                os.symlink(self.launcher, place / "absolute")
                os.symlink("../absolute", place / "deep" / TOOL)
                for command, cwd, path in (([place / "absolute"], None, ""), ([place / "deep" / TOOL], None, ""),
                                           ([f"deep/{TOOL}"], place, ""), (["sh", TOOL], place / "deep", ""),
                                           (["sh", "-c", f'{TOOL} "$@"', "sh"], None, f"{place / 'deep'}:"),
                                           (["sh", "-c", f'{TOOL} "$@"', "sh"], place, "deep:")):
                    with self.subTest(command=command):
                        found = self.launch("one", command=command, cwd=cwd, PATH=path + os.environ["PATH"])
                        self.assertEqual(found, (0, "one\n", ""))

        def test_an_empty_executable_is_not_a_success(self):
            self.change(self.executable, b"")
            self.assertEqual(self.launch("one")[:2], (127, ""))

        def test_the_executable_takes_the_place_of_the_shell(self):
            self.change(self.executable, b'#!/bin/sh\necho "$$"\n')
            with subprocess.Popen([self.launcher], stdout=subprocess.PIPE, encoding="utf-8") as process:
                self.assertEqual(process.communicate(timeout=60)[0], f"{process.pid}\n")

    if os.name == "nt":
        def test_git_bash_takes_the_shell_script(self):
            bash = Path(os.environ["ProgramFiles"], "Git", "bin", "bash.exe")
            command = [bash, (self.root / "bin" / TOOL).as_posix()]
            self.clone()
            self.assertEqual(self.launch("", "a b", command=command), (0, "\na b\n", ""))

        def test_powershell_passes_the_arguments_and_the_status(self):
            command = ["powershell", "-NoProfile", "-Command", "& $env:LAUNCHER --status 7 'a b' 100% x; exit $LASTEXITCODE"]
            self.assertEqual(self.launch(command=command, LAUNCHER=str(self.launcher)), (7, "a b\n100%\nx\n", ""))

        def test_the_operators_of_cmd_see_the_status(self):
            for arguments, backend, expected in (("one", "", "one worked"), ("--status 1 one", "", "one failed"),
                                                 ("--status 2 one", "python", "one failed"), ("one", "wrong", "failed")):
                with self.subTest(arguments, backend=backend):
                    result = subprocess.run(f'cmd /d /s /c ""{self.launcher}" {arguments} && echo worked || echo failed"',
                                            capture_output=True, encoding="utf-8", timeout=60,
                                            env={**os.environ, "EXAMPLE_TOOL_BACKEND": backend})
                    self.assertEqual(result.stdout.split(), expected.split(), result.stderr)

        def test_the_current_directory_is_not_searched(self):
            """Its files can come with what is being analyzed."""
            self.clone()
            with tempfile.TemporaryDirectory() as directory:
                place = Path(directory)
                for name in ("work/python.bat", "work/python.cmd", "src/native/launch.cmd"):
                    (place / name).parent.mkdir(parents=True, exist_ok=True)
                    (place / name).write_bytes(b"@echo planted\r\n@exit /b 0\r\n")
                (place / "work" / "python.exe").write_bytes(b"planted")
                path = f"{self.launcher.parent}{os.pathsep}{os.environ['PATH']}"
                for name in (TOOL, f'"{TOOL}"', f'"{self.launcher}"'):
                    with self.subTest(name):
                        result = subprocess.run(f'cmd /d /s /c "{name} one"', capture_output=True, encoding="utf-8",
                                                cwd=place / "work", env={**os.environ, "PATH": path}, timeout=60)
                        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, "one\n", ""))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--into"]:
        add_example(Path(sys.argv[2]))
    else:
        unittest.main()
