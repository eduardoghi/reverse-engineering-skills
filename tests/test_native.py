"""Tests for src/native, which builds, tests and launches the tools written in Rust.

Nothing here compiles. What needs the executable of a tool is in native_example.py. Run with
`python3 -m unittest discover -s tests`.
"""
import contextlib
import importlib.util
import io
import os
import struct
import subprocess
import sys
import tempfile
import unicodedata
import unittest
from pathlib import Path
from unittest import mock

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
NATIVE = Path(__file__).resolve().parent.parent / "src" / "native"


def load(name):
    spec = importlib.util.spec_from_file_location(f"native_{name}", NATIVE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    # suite.py and changed.py import build.py from their own directory.
    with mock.patch.object(sys, "path", [str(NATIVE), *sys.path]):
        spec.loader.exec_module(module)
    return module


build = load("build")

MANIFEST = """[package]
name = "{name}"
[package.metadata.native]
{settings}
"""


def write(path, text=""):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")
    return path


class TreeTests(unittest.TestCase):
    """Tests over a small source tree with one tool."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        for name in ("src/native/build.py", "src/native/common/text.rs", "src/native/suite.py", "src/ue-thing/src/main.rs",
                     "src/ue-thing/Cargo.lock", "bin/table.tsv"):
            write(self.root / name, name)
        self.manifest('inputs = ["bin/table.tsv"]')

    def manifest(self, settings, name="ue-thing"):
        write(self.root / "src" / name / "Cargo.toml", MANIFEST.format(name=name, settings=settings))

    def tool(self):
        return build.tools(self.root)["ue-thing"]


class ToolTests(TreeTests):
    def test_only_a_crate_with_the_table_is_a_tool(self):
        write(self.root / "src" / "other" / "Cargo.toml", '[package]\nname = "other"\n')
        write(self.root / "src" / "go-thing" / "go.mod")
        self.assertEqual(list(build.tools(self.root)), ["ue-thing"])

    def test_the_repository_leaves_bpl_xref_out(self):
        self.assertNotIn("bpl-xref", build.tools())

    def test_the_digest_follows_everything_that_reaches_the_executable(self):
        seen = {self.tool().digest()}
        for name in ("src/native/common/text.rs", "src/native/build.py", "src/ue-thing/src/main.rs", "src/ue-thing/Cargo.lock",
                     "src/ue-thing/Cargo.toml", "bin/table.tsv"):
            with self.subTest(name):
                with open(self.root / name, "a", encoding="utf-8") as output:
                    output.write("\n")
                digest = self.tool().digest()
                self.assertNotIn(digest, seen)
                seen.add(digest)
        write(self.root / "src" / "native" / "common" / "new.rs")
        self.assertNotIn(self.tool().digest(), seen)

    def test_the_digest_leaves_out_dates_and_what_is_not_compiled(self):
        before = self.tool().digest()
        for name in ("target/debug/x", "tests/x.rs", "reference/ue-thing", "README.md", "THIRD-PARTY-NOTICES"):
            write(self.root / "src" / "ue-thing" / name, "new")
        write(self.root / "src" / "native" / "suite.py", "changed")
        os.utime(self.root / "src" / "ue-thing" / "src" / "main.rs", (1, 1))
        self.assertEqual(self.tool().digest(), before)

    def test_a_checkout_with_crlf_has_the_same_digest(self):
        before = self.tool().digest()
        for name in self.tool().sources():
            path = self.root / name
            path.write_bytes(path.read_bytes().replace(b"\n", b"\r\n"))
        self.assertEqual(self.tool().digest(), before)

    def test_a_copy_has_the_same_digest(self):
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(self.tool().copy(Path(directory)).digest(), self.tool().digest())

    def test_an_executable_needs_the_record_of_this_source(self):
        path = self.root / "out" / "ue-thing"
        self.assertIn("no record", build.check(self.tool(), path))
        build.install(b"data", self.tool().digest(), path)
        self.assertEqual(path.read_bytes(), b"data")
        self.assertIsNone(build.check(self.tool(), path))
        path.write_bytes(b"other")
        self.assertIn("isn't the one that build.py wrote", build.check(self.tool(), path))
        write(self.root / "src" / "native" / "common" / "text.rs", "changed")
        self.assertIn("another version of the source", build.check(self.tool(), path))

    def test_an_interrupted_install_leaves_no_record(self):
        path = self.root / "out" / "ue-thing"
        build.install(b"old", "digest", path)
        with mock.patch.object(build.os, "replace", side_effect=KeyboardInterrupt), self.assertRaises(KeyboardInterrupt):
            build.install(b"new", "digest", path)
        self.assertEqual([entry.name for entry in path.parent.iterdir()], ["ue-thing"])


def wrappings(text):
    """The text as a binary can hold it, in 8 bits and in UTF-16 at both alignments."""
    for data in (text.encode(), text.encode("utf-16-le")):
        for before in (b"\0\0", b"\0\0\x01"):
            yield before + data + b"\0\0"


class HostPathTests(unittest.TestCase):
    def test_a_user_directory_is_found_in_every_spelling(self):
        for path in ("/home/someone/src/lib.rs", "/Users/someone/x", "C:\\Users\\someone\\x", "c:/users/someone/x",
                     "C:\\\\Users\\\\someone", "/root/.cargo/registry/x", "D:\\tools\\.rustup\\toolchains"):
            for data in wrappings(path):
                with self.subTest(path=path, data=data):
                    self.assertTrue(build.host_paths(data, []))

    def test_a_replaced_path_is_not_one_of_the_machine(self):
        for path in ("/cargo/registry/src/index.crates.io-0/memchr-2.8.4/src/lib.rs", "/source/src/ue-thing/src/lib.rs",
                     "/rustc/0123/library/std/src/io/mod.rs", "/home/", "Users\\"):
            for data in wrappings(path):
                with self.subTest(path=path, data=data):
                    self.assertEqual(build.host_paths(data, []), [])

    def test_a_directory_of_the_build_is_found_and_not_repeated(self):
        for directory, held in (("/opt/ci cache/cargo", "/opt/ci cache/cargo/registry"), ("/srv/jos\u00e9", "/srv/jos\u00e9/x"),
                                ("D:\\a\\project", "d:/A/Project/src")):
            for data in wrappings(held):
                with self.subTest(held=held, data=data):
                    found = build.host_paths(data, [("the cargo home", directory)])
                    self.assertEqual([line.split(" (")[0] for line in found], ["the cargo home"])

    def test_a_directory_in_the_name_of_a_symbol_is_found(self):
        for directory, name in (("/srv/ci/the-job", "_srv_ci_the_job"), ("D:\\a\\the.job", "D__a_the_job"),
                                ("/srv/jos\u00e9/x", "_srv_jos___x")):
            with self.subTest(directory):
                data = f"\0_head_{name}_rustcULRyu0_kernel32_dll_imports_lib\0btree_root\0".encode()
                found = build.host_paths(data, [("the build directory", directory), ("the home directory", "/root")])
                self.assertEqual(found, ["the build directory (8-bit)"])


class FlagTests(TreeTests):
    sysroot = Path("/opt/Jos\u00e9")

    def directories(self, **env):
        with mock.patch.dict(os.environ, env):
            return build.host_directories(self.tool(), self.root / "work", self.root / "sysroot")

    def test_the_directories_of_the_build_are_the_ones_searched(self):
        found = self.directories(CARGO_HOME=str(self.root / "cargo"), RUSTUP_HOME=str(self.root / "rustup"))
        self.assertLessEqual({("the source tree", str(self.root)), ("the cargo home", str(self.root / "cargo")),
                              ("the rustup home", str(self.root / "rustup")), ("the sysroot", str(self.root / "sysroot")),
                              ("the build directory", str(self.root / "work")),
                              ("the home directory", os.path.abspath(Path.home()))}, set(found))

    def test_a_filesystem_root_and_a_virtual_name_are_not_searched(self):
        found = self.directories(CARGO_HOME="/cargo", RUSTUP_HOME=os.path.abspath(os.sep))
        self.assertNotIn("/cargo", [directory for _, directory in found])
        self.assertNotIn("the rustup home", [label for label, _ in found])

    def test_the_cargo_home_follows_the_environment(self):
        with mock.patch.dict(os.environ, {"CARGO_HOME": "cache"}):
            self.assertEqual(build.cargo_home(self.root), self.root / "cache")
        with mock.patch.dict(os.environ, {"CARGO_HOME": ""}):
            self.assertEqual(build.cargo_home(self.root), Path.home() / ".cargo")

    def test_the_more_specific_prefix_is_given_last(self):
        for source, home, sysroot in ((Path("/w/source"), Path("/w/source/cache"), Path("/t")),
                                      (Path("/w/cache/plugin/source"), Path("/w/cache"), Path("/w"))):
            with self.subTest(source=source):
                flags = build.remap_flags(source, home, sysroot, "0123")
                library = sysroot / "lib" / "rustlib" / "src" / "rust"
                self.assertEqual(set(flags), {f"--remap-path-prefix={source}=/source", f"--remap-path-prefix={home}=/cargo",
                                              f"--remap-path-prefix={library}=/rustc/0123"})
                self.assertEqual(flags, sorted(flags, key=lambda flag: len(flag.split("=")[1])))

    def commands(self, target, offline, self_contained=False):
        """The commands of a build, with the environment of each."""
        calls = []

        def answer(command, **options):
            calls.append((command, options["env"]))
            # rustc writes UTF-8 whatever the locale says.
            text = f"{self.sysroot}\n" if command[-1] == "sysroot" else "rustc 1.99.0\ncommit-hash: 0123abcd\n"
            return subprocess.CompletedProcess(command, 0, text.encode().decode(options["encoding"]))

        write(self.root / "src" / "ue-thing" / "rust-toolchain.toml", '[toolchain]\nchannel = "1.99.0"\n')
        with mock.patch.object(build.subprocess, "run", side_effect=answer):
            build.compile_tool(self.tool(), target, self.root / "work", offline, self_contained)
        return calls

    def test_the_flags_of_rustc_are_the_ones_of_the_build(self):
        with mock.patch.dict(os.environ, {"CARGO_ENCODED_RUSTFLAGS": "--cfg\x1fmachine"}):
            linux, windows = (self.commands(target, False)[-1] for target in ("linux-amd64", "windows-amd64"))
        library = self.sysroot / "lib" / "rustlib" / "src" / "rust"
        flags = linux[1]["CARGO_ENCODED_RUSTFLAGS"].split("\x1f")
        self.assertEqual(len(flags), 3)
        self.assertIn(f"--remap-path-prefix={library}=/rustc/0123abcd", flags)
        self.assertEqual(windows[1]["CARGO_ENCODED_RUSTFLAGS"].split("\x1f"), [
            *flags, "-Cstrip=symbols", "-Clink-arg=-Wl,--no-insert-timestamp"])
        self.assertIn("x86_64-pc-windows-gnu", windows[0])

    def test_a_self_contained_build_links_with_nothing_of_the_machine(self):
        self.sysroot = self.root / "sysroot"
        with self.assertRaisesRegex(SystemExit, "needs the rust-mingw component"):
            self.commands("windows-amd64", True, True)
        write(self.sysroot / "lib/rustlib/x86_64-pc-windows-gnu/lib/self-contained/libmingw32.a")
        flags = self.commands("windows-amd64", True, True)[-1][1]["CARGO_ENCODED_RUSTFLAGS"].split("\x1f")
        self.assertLessEqual({"-Clinker=rust-lld", "-Clink-self-contained=yes", "-Clink-arg=--stack=2097152"}, set(flags))
        self.assertFalse([flag for flag in flags if "-Wl," in flag], "rust-lld is not a compiler")
        plain, given = (self.commands("linux-amd64", True, value)[-1][1]["CARGO_ENCODED_RUSTFLAGS"] for value in (False, True))
        self.assertEqual(plain, given)

    def test_offline_downloads_neither_crates_nor_a_toolchain(self):
        calls = self.commands("linux-amd64", True)
        self.assertIn("--frozen", calls[-1][0])
        for command, env in calls:
            with self.subTest(command=command):
                self.assertEqual(env.get("RUSTUP_AUTO_INSTALL"), "0")


def pe_file(*names, stack=2 << 20):
    """A 64-bit PE file with nothing but an import table that names these DLLs and the size of its stack."""
    header, start, address = 0x40, 0x200, 0x1000
    table = b"".join(struct.pack("<12xII", address + 20 * (len(names) + 1) + 40 * index, 0) for index in range(len(names)))
    body = table + bytes(20) + b"".join(name.encode().ljust(40, b"\0") for name in names)
    optional = (struct.pack("<H", 0x20B).ljust(72, b"\0") + struct.pack("<Q", stack)).ljust(120, b"\0") + struct.pack("<II", address if names else 0, len(table)) + bytes(112)
    data = b"MZ".ljust(0x3C, b"\0") + struct.pack("<I", header)
    data += b"PE\0\0" + struct.pack("<HH12xHH", 0x8664, 1, len(optional), 0x22) + optional
    data += b".idata\0\0" + struct.pack("<4I16x", len(body), address, len(body), start)
    return data.ljust(start, b"\0") + body


class ProblemTests(unittest.TestCase):
    def test_a_dll_that_is_not_of_windows_is_refused(self):
        system = ("KERNEL32.dll", "msvcrt.dll", "api-ms-win-core-synch-l1-2-0.dll")
        self.assertEqual(build.imported_dlls(pe_file(*system)), list(system))
        self.assertEqual(build.problems(pe_file(*system), "windows-amd64", [], None), [])
        self.assertEqual(build.problems(pe_file(), "windows-amd64", [], None), [])
        for name in ("libgcc_s_seh-1.dll", "libwinpthread-1.dll", "VCRUNTIME140.dll"):
            with self.subTest(name):
                self.assertEqual(build.problems(pe_file("KERNEL32.dll", name), "windows-amd64", [], None),
                                 [f"it needs {name}, which isn't part of Windows"])

    def test_a_smaller_stack_than_the_one_of_gnu_ld_is_refused(self):
        self.assertEqual(build.problems(pe_file(stack=1 << 20), "windows-amd64", [], None),
                         ["it reserves 1048576 bytes of stack, and not 2097152"])

    def test_a_newer_glibc_than_the_one_asked_for_is_refused(self):
        data = b"\x7fELF\0GLIBC_2.2.5\0GLIBC_2.34\0GLIBC_2.9\0"
        self.assertEqual(build.problems(data, "linux-amd64", [], build.glibc("2.28")), ["it needs glibc 2.34"])
        for limit in (None, (2, 34)):
            self.assertEqual(build.problems(data, "linux-amd64", [], limit), [])

    def test_a_path_of_the_machine_is_refused(self):
        self.assertEqual(build.problems(b"\0/home/someone/x\0", "linux-amd64", [], None),
                         ["it holds a path of this machine, a user directory (8-bit)"])


class DeliveryTests(TreeTests):
    def deliver(self, *contents, verify=False):
        """Run a build in which each compilation gives the next of these contents."""
        given = iter(contents)

        def compiled(tool, target, work, offline, self_contained):
            path = write(self.root / "work" / "ue-thing", next(given))
            return {"ue-thing": path}, self.root / "sysroot"

        out = self.root / "out"
        with mock.patch.object(build, "compile_tool", side_effect=compiled), contextlib.redirect_stdout(io.StringIO()):
            build.build(self.tool(), "linux-amd64", out, verify=verify)
        return out / "linux-amd64" / "ue-thing"

    def test_what_is_refused_is_not_delivered(self):
        for reason, contents in (("holds a path", ["/home/someone/x"] * 2), ("differs between two", ["one", "two"])):
            with self.subTest(reason), self.assertRaisesRegex(SystemExit, reason):
                self.deliver(*contents, verify=True)
            self.assertFalse((self.root / "out").exists())

    def test_an_edit_made_during_the_build_is_not_taken_for_built(self):
        source = self.root / "src" / "ue-thing" / "src" / "main.rs"

        def problems(*_):
            source.write_text("edited", encoding="utf-8")
            return []

        with mock.patch.object(build, "problems", side_effect=problems):
            path = self.deliver("one")
        self.assertIn("another version of the source", build.check(self.tool(), path))


SUITE = '''import os, runpy, subprocess, sys, unittest
from unittest import mock
TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "ue-thing")
class Tests(unittest.TestCase):
    def test_a_executable(self):
        self.assertEqual(subprocess.run([sys.executable, TOOL, "7"]).returncode, 7)
    def test_b_other_answer(self):
        self.assertEqual(subprocess.run([sys.executable, TOOL, "7"]).returncode, 8)
    def test_c_python(self):
        with open(TOOL, encoding="utf-8") as code:
            values = {"__name__": "ue_thing", "__file__": TOOL}
            exec(code.read(), values)
        self.assertEqual(values["VERSION"], "python")
    def test_d_skipped(self):
        self.skipTest("no reason")
    @unittest.expectedFailure
    def test_e_known(self):
        self.test_b_other_answer()
    def test_f_same_process(self):
        with mock.patch.object(sys, "argv", [TOOL, "0"]), self.assertRaises(SystemExit):
            runpy.run_path(TOOL, run_name="__main__")
    def test_g_switched(self):
        self.test_a_executable()
        with open(TOOL, encoding="utf-8") as code:
            values = {"__name__": "ue_thing", "__file__": TOOL}
            exec(code.read(), values)
        self.assertEqual(values["TABLE"], "table")
        with open(os.path.join(os.path.dirname(TOOL), "..", "src", "other", "reference", "other")) as code:
            self.assertEqual(code.read(), "python")
'''


class SuiteTests(TreeTests):
    def setUp(self):
        super().setUp()
        for name in ("build", "suite"):
            write(self.root / "src" / "native" / f"{name}.py", (NATIVE / f"{name}.py").read_text(encoding="utf-8"))
        write(self.root / "bin" / "ue-thing", 'VERSION = "python"\n')
        write(self.root / "tests" / "test_thing.py", SUITE)
        if os.name == "nt":
            self.executable = write(self.root / "thing.cmd", "@exit /b %1\r\n")
        else:
            self.executable = write(self.root / "thing", '#!/bin/sh\nexit "$1"\n')
            self.executable.chmod(0o755)

    def suite(self, *tests, differs="", explicit=True):
        self.manifest(f'tests = ["test_thing"]\n[package.metadata.native.differs]\n{differs}')
        command = [sys.executable, self.root / "src" / "native" / "suite.py", "ue-thing",
                   *(f"test_thing.Tests.{name}" for name in tests), *(["--exe", self.executable] if explicit else [])]
        result = subprocess.run(command, capture_output=True, encoding="utf-8", timeout=60)
        return result.returncode, result.stderr

    def test_the_tests_run_the_executable_and_import_the_python_code(self):
        status, text = self.suite("test_a_executable", "test_c_python", "test_f_same_process")
        self.assertEqual(status, 0, text)
        self.assertIn("3 tests, 2 of them ran the executable", text)

    def test_the_python_code_that_left_bin_is_found(self):
        moved = self.root / "src" / "ue-thing" / "reference"
        write(moved / "ue-thing", "from pathlib import Path\nTABLE = Path(__file__).with_name('table').read_text()\n")
        write(moved / "table", "table")
        write(self.root / "bin" / "ue-thing", "a launcher")
        write(self.root / "src" / "other" / "reference" / "other", "python")
        status, text = self.suite("test_g_switched")
        self.assertEqual(status, 0, text)

    def test_what_proves_nothing_fails(self):
        for names, reason in ((["test_b_other_answer"], "test_b_other_answer fails"), (["test_d_skipped"], "was skipped"),
                              (["test_c_python"], "no test ran the executable"), (["test_absent"], "test_absent fails"),
                              (["test_e_known"], "test_e_known fails")):
            with self.subTest(names=names):
                status, text = self.suite(*names)
                self.assertEqual(status, 1)
                self.assertIn(reason, text)

    def test_a_listed_difference_is_accepted_while_it_differs(self):
        line = '"test_thing.Tests.{}" = "a reason"'
        status, text = self.suite("test_b_other_answer", differs=line.format("test_b_other_answer"))
        self.assertEqual(status, 0, text)
        for name, reason in (("test_a_executable", "(a reason) and passes"), ("test_c_python", "(a reason) and passes")):
            with self.subTest(name):
                status, text = self.suite("test_a_executable", name, differs=line.format(name))
                self.assertEqual(status, 1)
                self.assertIn(reason, text)
        status, text = self.suite(differs=line.format("test_gone"))
        self.assertIn("test_gone is listed as different and isn't one of the tests", text)

    def test_the_executable_has_to_be_of_the_source(self):
        status, text = self.suite("test_a_executable", explicit=False)
        self.assertEqual(status, 1)
        self.assertIn("build: there is no ", text)
        target = build.host()
        path = build.executable("ue-thing", target, self.root / "bin" / "native")
        write(path)
        self.assertIn("no record of the source", self.suite("test_a_executable", explicit=False)[1])


class NoticeTests(TreeTests):
    def render(self, *crates, settings="", systems='["linux", "windows"]'):
        """The notices of a tool with these crates, each a name, a license and the texts of its files."""
        self.manifest(f"systems = {systems}\n[package.metadata.native.notices]\n{settings}")
        notices, packages = load("notices"), []
        for name, license, files in crates:
            for path, text in files.items():
                write(self.root / "registry" / name / path, text)
            packages.append({"name": name, "version": "1.0.0", "license": license,
                             "manifest_path": str(self.root / "registry" / name / "Cargo.toml")})
        return notices.render(self.tool(), packages)

    def test_every_legal_file_is_copied(self):
        files = {"license": "one\n", "COPYRIGHT.txt": "two  \r\n", "src/vendor/NOTICE.md": "three\n", "LICENSES/ISC.txt": "four\n",
                 "src/license.rs": "code\n", "README.md": "readme\n"}
        text = self.render(("a", "ISC", files))
        for line in ("a 1.0.0", "Offered under ISC.", "one", "two", "three", "four", "Unicode Character Database 16.0.0",
                     "UNICODE LICENSE V3"):
            self.assertIn(f"\n{line}\n", text)
        self.assertNotIn("code\n", text)
        self.assertNotIn("readme", text)

    def test_only_a_crate_that_offers_mit_drops_the_other_licenses(self):
        files = {"LICENSE-MIT": "mit terms\n", "LICENSE-APACHE": "apache terms\n", "NOTICE": "credits\n"}
        for license, dropped in (("Apache-2.0 OR MIT", True), ("MIT/Apache-2.0", True), ("MIT AND Apache-2.0", False),
                                 ("(Apache-2.0 OR MIT) AND BSD-3-Clause", False),
                                 ("Apache-2.0 AND (ISC OR MIT OR Zlib)", False), ("Apache-2.0", False)):
            with self.subTest(license):
                text = self.render(("a", license, files))
                self.assertEqual("apache terms" not in text, dropped)
                self.assertIn("mit terms", text)
                self.assertIn("credits", text)
        self.assertIn("apache terms", self.render(("b", "Apache-2.0 OR MIT", {"LICENSE-APACHE": "apache terms\n"})))

    def test_the_text_names_only_the_systems_of_the_tool(self):
        self.assertIn("\nThe Linux and Windows executables of ue-thing include what is below.", self.render())
        self.assertIn("\nThe Linux executable of ue-thing includes what is below.", self.render(systems='["linux"]'))

    def test_a_text_that_was_already_given_is_named(self):
        text = self.render(("a", "MIT", {"LICENSE": "same terms\n"}), ("b", "MIT", {"COPYING": "same\nterms\n"}))
        self.assertIn("COPYING is the same as LICENSE of a 1.0.0, above.", text)

    def test_a_crate_without_a_text_needs_one_from_the_tool(self):
        with self.assertRaisesRegex(SystemExit, "a 1.0.0 ships no license file"):
            self.render(("a", "MIT", {}))
        write(self.root / "src" / "ue-thing" / "terms.txt", "terms by hand\n")
        text = self.render(("a", "MIT", {}), settings='"a 1.0.0" = "terms.txt"\n"Opcode table" = "terms.txt"')
        self.assertIn("a 1.0.0\nOffered under MIT.\n\nterms.txt\n\nterms by hand\n", text)
        self.assertIn("\nOpcode table\n", text)

    def test_a_text_that_is_not_utf8_is_refused(self):
        path = write(self.root / "registry" / "a" / "NOTICE")
        path.write_bytes(b"caf\xe9")
        with self.assertRaisesRegex(SystemExit, "NOTICE of a isn't UTF-8"):
            self.render(("a", "MIT", {}))


class ChangedTests(TreeTests):
    def setUp(self):
        super().setUp()
        self.manifest('tests = ["test_ue_data.ThingTest"]\ninputs = ["bin/table.tsv"]')
        self.manifest('tests = ["test_perf"]\nsystems = ["linux"]', "perf-thing")
        self.changed = load("changed")

    def names(self, *paths):
        jobs = self.changed.jobs(list(build.tools(self.root).values()), paths)
        return [(job["tool"], job["target"].split("-")[2]) for job in jobs]

    def test_a_change_picks_the_tools_that_it_can_affect(self):
        both = [("ue-thing", "linux"), ("ue-thing", "windows")]
        for path in ("src/ue-thing/src/main.rs", "bin/ue-thing", "bin/ue-thing.cmd", "bin/table.tsv", "tests/test_ue_data.py"):
            with self.subTest(path):
                self.assertEqual(self.names("README.md", path), both)
        self.assertEqual(self.names("tests/test_perf.py"), [("perf-thing", "linux")])
        self.assertEqual(self.names("README.md", "src/bpl-xref/src/lib.rs", "tests/test_native.py"), [])

    def test_a_change_of_what_is_shared_picks_everything(self):
        everything = [("example-tool", "linux"), ("example-tool", "windows"), ("perf-thing", "linux"),
                      ("ue-thing", "linux"), ("ue-thing", "windows")]
        for path in ("src/native/common/text.rs", "src/native/build.py", ".github/workflows/native-tools.yml",
                     "tests/fixtures/ue/x.locres"):
            with self.subTest(path):
                self.assertEqual(self.names(path), everything)
        jobs = self.changed.jobs(list(build.tools(self.root).values()), None)
        self.assertEqual(len(jobs), len(everything))

    def test_a_change_of_the_program_of_windows_also_picks_the_example(self):
        self.assertEqual(self.names("src/entry/src/main.rs"), [("example-tool", "linux"), ("example-tool", "windows")])

    def test_a_file_that_moved_counts_under_both_names(self):
        def git(*arguments):
            subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@b", *arguments], cwd=self.root, check=True,
                           capture_output=True)

        # Git sets GIT_DIR for the hooks of a linked worktree, and the commits would go to that repository. The
        # configuration of the user can have hooks and signatures, and a file that doesn't exist takes its place.
        env = {name: value for name, value in os.environ.items() if not name.startswith("GIT")}
        env |= {"GIT_CONFIG_GLOBAL": "none", "GIT_CONFIG_NOSYSTEM": "1"}
        with mock.patch.dict(os.environ, env, clear=True):
            git("init")
            git("add", "-A")
            git("commit", "-m", "one")
            git("mv", "src/ue-thing/src/main.rs", "ol\u00e1 there.rs")
            git("commit", "-m", "two")
            self.assertEqual(sorted(self.changed.changed_since("HEAD~1", self.root)), ["ol\u00e1 there.rs", "src/ue-thing/src/main.rs"])


class CrateTests(unittest.TestCase):
    def test_the_launcher_can_read_the_systems_of_every_crate(self):
        """launch.sh takes them from one line of Cargo.toml."""
        for tool in build.tools().values():
            if "systems" in tool.settings:
                with self.subTest(tool.name):
                    text = (tool.crate / "Cargo.toml").read_text(encoding="utf-8")
                    named = ", ".join(f'"{system}"' for system in tool.settings["systems"])
                    self.assertEqual([line for line in text.splitlines() if line.startswith("systems")],
                                     [f"systems = [{named}]"])


class PrintableTests(unittest.TestCase):
    def test_the_table_is_the_one_that_python_gives(self):
        table = (NATIVE / "common" / "printable.rs").read_text(encoding="utf-8")
        if f"Unicode {unicodedata.unidata_version}." not in table:
            self.skipTest("this Python has another version of Unicode")
        self.assertEqual(table, load("gen_printable").render(), "run python3 src/native/gen_printable.py")


if __name__ == "__main__":
    unittest.main()
