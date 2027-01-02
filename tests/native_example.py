#!/usr/bin/env python3
"""Tests of src/native that compile, with the example tool of tests/fixtures/native. On Windows its launcher is
started by the program of src/entry, which the tests build too.

  python3 tests/native_example.py             run them in a temporary copy of the repository
  python3 tests/native_example.py --into DIR  only add the example to the source tree at DIR

They need Cargo with the toolchain of the example, which src/entry also has, and, on Windows, its
x86_64-pc-windows-gnu target. The workflow native-tools.yml has both. `unittest discover` doesn't find this file.
"""
import ctypes
import itertools
import os
import re
import shutil
import subprocess
import signal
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
        if os.name == "nt":
            # As a release does for each tool that it starts.
            shutil.copytree(ROOT / "src" / "entry", cls.root / "src" / "entry", ignore=SKIPPED)
            entry = cls.script("build.py", "entry")
            if entry.returncode:
                raise AssertionError(entry.stderr)
            shutil.copyfile(cls.root / "bin" / "native" / entry.stdout.split()[1], cls.root / "bin" / f"{TOOL}.exe")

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

    def test_they_also_run_through_the_launcher(self):
        """As the check of a release runs them."""
        launcher = self.root / "bin" / (f"{TOOL}.exe" if os.name == "nt" else TOOL)
        result = self.script("suite.py", TOOL, "--exe", launcher, EXAMPLE_TOOL_BACKEND="rust")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("6 tests, 5 of them ran the executable and 1 listed as different", result.stderr)


class LauncherTests(ExampleTests):
    """The launcher of the example, a shell script that the program of src/entry starts on Windows."""

    # What the shell launcher keeps after reading an executable, for the tests of the ones that it must not find.
    STARTS = {"start": "\x7fELF"}

    def setUp(self):
        self.shell_launcher = self.root / "bin" / TOOL
        self.launcher = self.root / "bin" / (f"{TOOL}.exe" if os.name == "nt" else TOOL)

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
        given = ["", "two words", "Ol\u00e1", "100%", "%PATH%x", "a!b", "x & y", "@x", "$HOME", "`a`", "a^b",
                 'a "b" c', "a'b", "\\\\x\\", ""]
        self.assertEqual(self.launch("--status", "7", "--", *given), (7, "".join(f"{text}\n" for text in given), ""))

    def test_the_statuses_of_the_tool_pass_through(self):
        for backend in ("", "rust", "python"):
            for status in (0, 1, 2, 141):
                with self.subTest(backend=backend, status=status):
                    done = self.launch("--status", str(status), "x", EXAMPLE_TOOL_BACKEND=backend)
                    self.assertEqual(done, (status, "x\n", ""))

    def bytes_of(self, command, **env):
        env = {**os.environ, **env}
        result = subprocess.run(command, capture_output=True, env=env, timeout=60)
        return result.returncode, result.stdout, result.stderr

    def test_the_streams_are_the_ones_of_the_tool(self):
        python = [sys.executable, self.root / "src" / TOOL / "reference" / TOOL]
        for arguments in (["a\tb \u00e9"], ["--nope"]):
            with self.subTest(arguments):
                for backend, direct in (("rust", [self.executable]), ("python", python)):
                    self.assertEqual(self.bytes_of([self.launcher, *arguments], EXAMPLE_TOOL_BACKEND=backend),
                                     self.bytes_of([*direct, *arguments]), backend)

    def test_nothing_comes_from_the_environment(self):
        names = ("tool", "default", "backend", "bin", "native", "source", "python", "suffix", "machine", "target", "exe",
                 "refusal", "released", "reference", "build", "missing", "said", "once", "user", "only", "manifest",
                 "line", "system", *self.STARTS)
        env = {name: "wrong" for name in names} | {"CDPATH": str(self.root)}
        self.assertEqual(self.launch("one", **env), (0, "one\n", ""))
        status, _, text = self.launch(EXAMPLE_TOOL_BACKEND="wrong")
        self.assertEqual(status, 127)
        self.assertIn("has to be rust or python", text)

    def test_only_the_launcher_says_rust_or_python(self):
        self.fall_back()
        for command in self.shells():
            with self.subTest(command=command):
                status, out, text = self.launch("one", command=command, EXAMPLE_TOOL_BACKEND="rust-or-python")
                self.assertEqual((status, out), (127, ""))
                self.assertIn("has to be rust or python", text)

    def test_python_runs_when_asked_for(self):
        # Only the Python version takes an abbreviated option.
        self.assertEqual(self.launch("--stat", "7")[0], 2)
        self.assertEqual(self.launch("--stat", "7", EXAMPLE_TOOL_BACKEND="rust")[0], 2)
        self.assertEqual(self.launch("--stat", "7", "", "a b", EXAMPLE_TOOL_BACKEND="python"), (7, "\na b\n", ""))

    def fall_back(self):
        """Make the launcher one of rust-or-python. Returns a temporary directory for it, with a space in the path."""
        self.change(self.shell_launcher, self.shell_launcher.read_bytes().replace(b"tool rust ", b"tool rust-or-python "))
        directory = tempfile.TemporaryDirectory(prefix="a temporary ")
        self.addCleanup(directory.cleanup)
        return Path(directory.name)

    def in_python(self, place, *arguments, said, **options):
        """Check that Python ran, and what was said about it. Returns that."""
        status, out, text = self.launch("one", *arguments, TMPDIR=str(place), TEMP=str(place), **options)
        self.assertEqual((status, out), (0, "one\n"), text)
        self.assertEqual(text.count("the Python version runs"), said, text)
        self.assertEqual(len(text.splitlines()), said, text)
        return text

    def test_a_missing_executable_is_an_error_when_nothing_replaces_it(self):
        self.hide(self.executable)
        missing = self.launch("one", **self.STARTS)
        self.assertEqual(missing[:2], (127, ""))
        self.assertRegex(missing[2], f"^{TOOL}: there is no working executable for [^\n]+build.py[^\n]+[.]"
                                     " To run the Python version, set EXAMPLE_TOOL_BACKEND=python\n$")
        self.fall_back()
        self.assertEqual(self.launch("one", EXAMPLE_TOOL_BACKEND="rust"), missing)

    def test_a_tool_without_a_python_version_does_not_offer_it(self):
        self.hide(self.executable)
        self.hide(self.root / "src" / TOOL / "reference" / TOOL)
        status, out, text = self.launch("one")
        self.assertEqual((status, out), (127, ""))
        self.assertIn("build.py", text)
        self.assertNotIn("_BACKEND", text)

    def test_a_damaged_installation_is_an_error_until_python_is_asked_for(self):
        place = self.fall_back()
        release = self.root / "bin" / "native" / "release.json"
        release.write_bytes(b"{}\n")
        self.addCleanup(release.unlink)
        self.assertEqual(self.launch("one"), (0, "one\n", ""))
        expected = (rf"\A{TOOL}: the executable for [^\n]+ is missing or damaged\. Install the plugin again\. "
                    r"To run the Python version, set EXAMPLE_TOOL_BACKEND=python\n\Z")

        def check():
            for command in self.shells():
                for backend in ("", "rust"):
                    with self.subTest(command=command, backend=backend):
                        status, out, text = self.launch("one", command=command, TMPDIR=str(place), TEMP=str(place),
                                                        EXAMPLE_TOOL_BACKEND=backend)
                        self.assertEqual((status, out), (127, ""))
                        self.assertRegex(text, expected)
                self.in_python(place, said=0, command=command, EXAMPLE_TOOL_BACKEND="python")

        self.change(self.executable, b"\n")
        check()
        self.hide(self.executable)
        check()
        self.assertEqual(list(place.iterdir()), [])

    def shells(self):
        """The launcher, as each shell of this system runs it."""
        if os.name == "nt":
            bash = Path(os.environ["ProgramFiles"], "Git", "bin", "bash.exe")
            return [[self.launcher], [bash, self.shell_launcher.as_posix()]]
        return [[*shell, self.launcher] for shell in self.SHELLS]

    def test_a_file_that_is_not_an_executable_is_not_a_success(self):
        """A shell takes it for a script, and one of blank lines or zeros can end with 0."""
        whole = self.executable.read_bytes()
        for content in (b"", b"\n", b" \n\n", b"# nothing\n", bytes(4096), bytes(64) + b"\n", b"\n" + whole[1:],
                        bytes(4096) + whole[4096:], b'"&echo planted\r\n'):
            self.change(self.executable, content)
            for command in self.shells():
                with self.subTest(content[:20], command=command):
                    status, out, text = self.launch("one", command=command, **self.STARTS)
                    self.assertEqual((status, out), (127, ""), text)
                    self.assertIn(f"{TOOL}: there is no working executable for ", text)

    def test_an_executable_without_permission_to_read_still_runs(self):
        if os.name == "nt":
            icacls, everyone = ["icacls", self.executable], "*S-1-1-0"
            subprocess.run([*icacls, "/deny", f"{everyone}:(RD)"], check=True, capture_output=True)
            self.addCleanup(subprocess.run, [*icacls, "/remove:d", everyone], check=True, capture_output=True)
        else:
            self.addCleanup(self.executable.chmod, self.executable.stat().st_mode)
            self.executable.chmod(0o111)
        for command in self.shells():
            with self.subTest(command=command):
                self.assertEqual(self.launch("one", command=command), (0, "one\n", ""))
                self.assertIn("usage: ", self.launch("--stat", "7", command=command)[2])

    def test_a_directory_is_not_an_executable(self):
        self.hide(self.executable)
        self.executable.mkdir()
        self.addCleanup(self.executable.rmdir)
        for command in self.shells():
            with self.subTest(command=command):
                status, out, text = self.launch("one", command=command)
                self.assertEqual((status, out), (127, ""))
                self.assertIn(f"{TOOL}: there is no working executable for ", text)

    def test_an_executable_that_the_system_cannot_start_is_an_error(self):
        self.fall_back()
        # A longer piece could have Windows wait on a message box.
        self.change(self.executable, self.executable.read_bytes()[:64])
        for command in self.shells():
            with self.subTest(command=command):
                status, out, text = self.launch("one", command=command)
                self.assertNotEqual(status, 0, text)
                self.assertEqual(out, "")
                self.assertNotIn("Python version", text)

    def test_a_copy_that_is_not_a_release_says_it_once(self):
        # As a plugin that was installed from the repository, which has no .git.
        self.says_it_once()

    def test_a_clone_without_an_executable_says_it_once(self):
        self.clone()
        self.says_it_once()

    def says_it_once(self):
        place = self.fall_back()
        self.hide(self.executable)
        self.in_python(place, said=0, EXAMPLE_TOOL_BACKEND="python")
        self.assertEqual(list(place.iterdir()), [])
        text = self.in_python(place, said=1)
        self.assertIn(". This is said once. To build it, which needs Rust, run: ", text)
        self.assertIn("build.py", text)
        self.in_python(place, said=0)
        self.assertEqual(len(list(place.iterdir())), 1)
        # Nothing can remember it here, and nothing is written somewhere else.
        for _ in range(2):
            self.assertNotIn("said once", self.in_python(place / "absent", said=1))
        self.assertFalse((place / "absent").exists())

    def test_a_tool_for_other_systems_does_not_call_its_executable_damaged(self):
        """As pe-stacks, which is for Linux only, in Git Bash on a release."""
        manifest, header = self.root / "src" / TOOL / "Cargo.toml", b"[package.metadata.native]"
        self.change(manifest, manifest.read_bytes().replace(header, header + b'\nsystems = ["linux"]', 1))
        release = self.root / "bin" / "native" / "release.json"
        release.write_bytes(b"{}\n")
        self.addCleanup(release.unlink)
        if os.name == "nt":
            self.hide(self.executable)
        cases = [(command, "Windows") for command in self.shells()] if os.name == "nt" else [
            ([*self.SHELLS[0], self.launcher], name) for name in ("MINGW64_NT-10.0", "Darwin arm64")]
        for command, name in cases:
            with self.subTest(name, command=command):
                place = self.fall_back()
                options = {"command": command} if os.name == "nt" else {"command": command, "PATH": self.system(name)}
                # Git Bash names the machine as uname does, unless the launcher tells it without uname.
                machine = r"(Windows|MINGW64_NT\S+ x86_64)" if os.name == "nt" else re.escape(name)
                expected = rf"\A{TOOL}: this tool is only for Linux and has no executable for {machine}"
                text = self.in_python(place, said=1, **options)
                self.assertRegex(text, expected + r", so the Python version runs\. This is said once\n\Z")
                self.in_python(place, said=0, **options)
                status, out, text = self.launch("one", EXAMPLE_TOOL_BACKEND="rust", **options)
                self.assertEqual((status, out), (127, ""))
                self.assertRegex(text, expected + r"\. To run the Python version, set EXAMPLE_TOOL_BACKEND=python\n\Z")

    @unittest.skipIf(os.name == "nt", "Git Bash runs on no Linux")
    def test_a_linux_on_another_machine_is_not_taken_for_another_system(self):
        manifest, header = self.root / "src" / TOOL / "Cargo.toml", b"[package.metadata.native]"
        self.change(manifest, manifest.read_bytes().replace(header, header + b'\nsystems = ["linux"]', 1))
        place = self.fall_back()
        options = {"command": [*self.SHELLS[0], self.launcher], "PATH": self.system("Linux armv7l")}
        expected = rf"\A{TOOL}: there is no working executable for Linux armv7l"
        text = self.in_python(place, said=1, **options)
        self.assertRegex(text, expected + r", so the Python version runs\. This is said once\n\Z")
        status, out, text = self.launch("one", EXAMPLE_TOOL_BACKEND="rust", **options)
        self.assertEqual((status, out), (127, ""))
        self.assertRegex(text, expected + r"\. To run the Python version, set EXAMPLE_TOOL_BACKEND=python\n\Z")

    def test_a_fallback_without_python_says_both_reasons(self):
        self.fall_back()
        self.hide(self.executable)
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(os.environ["SystemRoot"], "System32") if os.name == "nt" else directory
            if os.name != "nt":
                os.symlink(shutil.which("uname"), Path(directory, "uname"))
            status, out, text = self.launch("one", PATH=path)
        self.assertEqual((status, out), (127, ""))
        self.assertRegex(text, "there is no working executable for .* is not on PATH")

    def test_an_executable_of_another_source_is_refused_in_a_clone(self):
        self.change(self.root / "src" / "native" / "common" / "text.rs", b"changed")
        self.assertEqual(self.launch("one"), (0, "one\n", ""))
        self.clone()
        status, out, text = self.launch("one")
        self.assertEqual((status, out), (127, ""))
        self.assertIn(f"{TOOL}: the executable was built from another version of the source", text)

    def test_a_clone_refuses_whatever_status_the_check_fails_with(self):
        self.change(self.root / "src" / "native" / "build.py",
                    b"import os, sys\nsys.exit(int(os.environ['STUB_CHECK']))\n")
        git = self.root / ".git"
        # A worktree has a file in place of the directory.
        for kind, create, remove in (("directory", git.mkdir, git.rmdir),
                                     ("file", lambda: git.write_bytes(b"gitdir: elsewhere\n"), git.unlink)):
            create()
            for command in self.shells():
                with self.subTest(kind, command=command):
                    self.assertEqual(self.launch("one", command=command, STUB_CHECK="0"), (0, "one\n", ""))
                    for status in (1, 2, 3, 255):
                        done = self.launch("one", command=command, STUB_CHECK=str(status))
                        self.assertEqual(done, (127, "", ""), status)
            remove()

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
        self.hide(self.root / "src" / "native" / "launch.sh")
        # The program of src/entry doesn't need it.
        status, out, text = self.launch("one", command=self.shells()[-1] if os.name == "nt" else None)
        self.assertEqual((status, out), (127, ""))
        self.assertIn("is not in this copy", text)

    if os.name == "posix":
        SHELLS = [[shutil.which(name), *more] for name, *more in (["sh"], ["bash"], ["dash"], ["zsh"], ["ksh"], ["busybox", "sh"])
                  if shutil.which(name)]

        def test_every_shell_takes_it(self):
            self.clone()
            for shell in self.SHELLS:
                with self.subTest(shell):
                    self.assertEqual(self.launch("a b", command=[*shell, self.launcher]), (0, "a b\n", ""))

        def system(self, name):
            """The PATH of a machine whose uname gives this name."""
            directory = tempfile.TemporaryDirectory()
            self.addCleanup(directory.cleanup)
            uname = Path(directory.name, "uname")
            uname.write_text(f"#!/bin/sh\necho '{name}'\n", encoding="utf-8")
            uname.chmod(0o755)
            return directory.name + os.pathsep + os.environ["PATH"]

        def test_a_system_that_the_releases_do_not_have_says_it_once(self):
            manifest = self.root / "bin" / "native" / "release.json"
            for shell in self.SHELLS:
                if self.launch("-c", "uname", command=shell, PATH=self.system("of PATH"))[1] != "of PATH\n":
                    continue  # The busybox of Ubuntu runs its own uname
                for name, release in itertools.product(("Darwin arm64", "Linux aarch64", "FreeBSD amd64"), (False, True)):
                    with self.subTest(shell, system=name, release=release):
                        place, options = self.fall_back(), {"command": [*shell, self.launcher], "PATH": self.system(name)}
                        if release:
                            manifest.write_bytes(b"{}\n")
                            self.addCleanup(manifest.unlink)
                        text = self.in_python(place, said=1, **options)
                        self.assertIn(f"{TOOL}: there is no working executable for {name}, so", text)
                        # build.py has no name for the last one, and nothing of a release is built.
                        self.assertEqual("build.py" in text, not release and not name.startswith("FreeBSD"), text)
                        self.in_python(place, said=0, **options)
                        self.assertEqual([entry.name for entry in place.iterdir()], [f"{TOOL}-python-{os.getuid()}"])
                        self.doCleanups()

        def test_only_a_directory_of_the_user_keeps_it_from_being_said(self):
            place, path = self.fall_back(), self.system("Darwin arm64")
            said = place / f"{TOOL}-python-{os.getuid()}"
            said.write_bytes(b"")
            self.in_python(place, said=1, PATH=path)
            said.unlink()
            (place / "other").mkdir()
            said.symlink_to("other")
            self.in_python(place, said=1, PATH=path)
            self.assertEqual(list((place / "other").iterdir()), [])
            # The directory is the one of the name, but this user, 12345 by that id, didn't make it.
            fake = Path(path.split(os.pathsep)[0], "id")
            fake.write_text("#!/bin/sh\necho 12345\n", encoding="utf-8")
            fake.chmod(0o755)
            (place / f"{TOOL}-python-12345").mkdir()
            self.in_python(place, said=1, PATH=path)
            fake.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
            before = sorted(place.iterdir())
            self.assertNotIn("said once", self.in_python(place, said=1, PATH=path))
            self.assertEqual(sorted(place.iterdir()), before)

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

        def test_a_file_without_permission_to_run_is_refused(self):
            self.addCleanup(self.executable.chmod, self.executable.stat().st_mode)
            self.executable.chmod(0o644)
            status, out, text = self.launch("one")
            self.assertEqual((status, out), (127, ""))
            self.assertIn("there is no working executable for ", text)

        def test_an_executable_for_macos_is_left_to_the_system(self):
            executable = self.root / "bin" / "native" / "darwin-arm64" / TOOL
            executable.parent.mkdir()
            self.addCleanup(shutil.rmtree, executable.parent)
            executable.write_bytes(bytes.fromhex("cffaedfe 0c000001 00000000 02000000") + bytes(100))
            executable.chmod(0o755)
            path = self.system("Darwin arm64")
            self.assertNotIn("there is no working executable", self.launch("one", PATH=path)[2])
            executable.write_bytes(b"\n")
            self.assertEqual(self.launch("one", PATH=path)[:2], (127, ""))

        def test_the_executable_takes_the_place_of_the_shell(self):
            self.change(self.executable, Path(shutil.which("sh")).read_bytes())
            with subprocess.Popen([self.launcher, "-c", "echo $$"], stdout=subprocess.PIPE, encoding="utf-8") as process:
                self.assertEqual(process.communicate(timeout=60)[0], f"{process.pid}\n")

        def test_ctrl_c_reaches_the_executable(self):
            self.change(self.executable, Path(shutil.which("sh")).read_bytes())
            script = "trap 'exit 5' INT; echo ready; while :; do sleep 0.1; done"
            # A shell can't trap a signal that was ignored when it started.
            with subprocess.Popen([self.launcher, "-c", script], stdout=subprocess.PIPE,
                                  preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL)) as process:
                self.addCleanup(process.kill)
                self.assertEqual(process.stdout.readline(), b"ready\n")
                process.send_signal(signal.SIGINT)
                self.assertEqual(process.wait(60), 5)

    if os.name == "nt":
        def test_git_bash_takes_the_shell_script(self):
            bash = Path(os.environ["ProgramFiles"], "Git", "bin", "bash.exe")
            command = [bash, (self.root / "bin" / TOOL).as_posix()]
            self.clone()
            self.assertEqual(self.launch("", "a b", command=command), (0, "\na b\n", ""))

        def test_git_bash_substitutes_no_command(self):
            """Each one is a process, which there costs more CPU than the launcher and a short call together."""
            bash = Path(os.environ["ProgramFiles"], "Git", "bin", "bash.exe")
            status, out, trace = self.launch("one", command=[bash, "-x", (self.root / "bin" / TOOL).as_posix()])
            self.assertEqual((status, out), (0, "one\n"), trace)
            # xtrace marks what runs in a substitution with a second +.
            self.assertEqual([line for line in trace.splitlines() if line.startswith("++")], [], trace)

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

        def test_a_batch_file_sees_the_status(self):
            path = f"{self.launcher.parent}{os.pathsep}{os.environ['PATH']}"
            with tempfile.TemporaryDirectory() as directory:
                script = Path(directory, "caller.bat")
                for arguments, backend, expected in (("--status 7 one", "", 7), ("one", "", 0), ("--status 2 one", "python", 2),
                                                     ("one", "wrong", 127)):
                    call = f"call {TOOL} {arguments} >nul 2>nul"
                    script.write_text(f"@echo off\n{call}\necho %ERRORLEVEL%\n{call} && echo worked || echo failed\n")
                    with self.subTest(arguments, backend=backend):
                        result = subprocess.run(["cmd", "/d", "/c", script], capture_output=True, encoding="utf-8", timeout=60,
                                                env={**os.environ, "PATH": path, "EXAMPLE_TOOL_BACKEND": backend})
                        self.assertEqual(result.stdout.split(), [str(expected), "failed" if expected else "worked"], result.stderr)

        def test_the_current_directory_is_not_searched(self):
            """Its files can come with what is being analyzed."""
            self.clone()
            with tempfile.TemporaryDirectory() as directory:
                place = Path(directory)
                for name in ("work/python.bat", "work/python.cmd"):
                    (place / name).parent.mkdir(parents=True, exist_ok=True)
                    (place / name).write_bytes(b"@echo planted\r\n@exit /b 0\r\n")
                (place / "work" / "python.exe").write_bytes(b"planted")
                path = f"{self.launcher.parent}{os.pathsep}{os.environ['PATH']}"
                for name in (TOOL, f'"{TOOL}"', f'"{self.launcher}"'):
                    for first in ("", ";", ".;", "..\\work;"):  # an empty entry of PATH is the current directory too
                        with self.subTest(name, first=first):
                            result = subprocess.run(f'cmd /d /s /c "{name} one"', capture_output=True, encoding="utf-8",
                                                    cwd=place / "work", env={**os.environ, "PATH": first + path}, timeout=60)
                            self.assertEqual((result.returncode, result.stdout, result.stderr), (0, "one\n", ""))

        def test_a_folder_mounted_as_in_a_container(self):
            """A bind link is what mounts it."""
            try:
                api = ctypes.WinDLL("bindfltapi.dll")
                create, remove = api.CreateBindLink, api.RemoveBindLink
            except (OSError, AttributeError):
                self.skipTest("this Windows has no bind links")
            with tempfile.TemporaryDirectory() as directory:
                mounted = Path(directory).resolve()
                status = create(ctypes.c_wchar_p(str(mounted)), ctypes.c_wchar_p(str(self.root)), 0, 0, None)
                if status:
                    self.skipTest(f"CreateBindLink gave {status & 0xffffffff:#x}, and it needs an administrator")
                try:
                    launcher = mounted / "bin" / self.launcher.name
                    self.assertEqual(self.launch("one", command=[launcher]), (0, "one\n", ""))
                finally:
                    remove(ctypes.c_wchar_p(str(mounted)))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--into"]:
        add_example(Path(sys.argv[2]))
    else:
        unittest.main()
