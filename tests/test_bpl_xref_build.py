"""Tests for the host paths that src/bpl-xref/build.py keeps out of its executables.

The flag tests run Cargo with the toolchain that src/bpl-xref pins.
"""
import importlib.util
import os
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SOURCE = Path(__file__).resolve().parent.parent / "src" / "bpl-xref"
SPEC = importlib.util.spec_from_file_location("bpl_xref_build", SOURCE / "build.py")
build = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(build)

FLAG_VARIABLES = ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS")


def environment(**values):
    env = {name: value for name, value in os.environ.items()
           if name not in FLAG_VARIABLES and not name.endswith("_RUSTFLAGS")}
    env.update(values)
    return env


def wrappings(text):
    """The text as a binary can hold it, in 8 bits and in UTF-16 at both alignments."""
    for data in (text.encode(), text.encode("utf-16-le")):
        for before in (b"\0\0", b"\0\0\x01"):
            yield before + data + b"\0\0"


class HostPathTests(unittest.TestCase):
    def test_a_user_directory_is_found_in_every_spelling(self):
        for path in ("/home/someone/src/lib.rs", "/var/home/someone/x", "/Users/someone/x",
                     "C:\\Users\\someone\\x", "C:/Users/someone/x", "c:\\users\\someone\\x",
                     "C:\\\\Users\\\\someone", "/root/.cargo/registry/x", "/srv/ci/.cargo/registry/x",
                     "D:\\tools\\.rustup\\toolchains"):
            for data in wrappings(path):
                with self.subTest(path=path, data=data):
                    self.assertTrue(build.host_paths(data, []))

    def test_a_remapped_path_is_not_one_of_the_host(self):
        for path in ("/cargo/registry/src/index.crates.io-0/memchr-2.8.4/src/lib.rs",
                     "/bpl-xref/src/lib.rs", "/rustc/0123/library/std/src/io/mod.rs",
                     "library/alloc/src/collections/btree/root/x.rs", "/home/", "Users\\"):
            for data in wrappings(path):
                with self.subTest(path=path, data=data):
                    self.assertEqual(build.host_paths(data, []), [])

    def test_a_directory_of_the_build_is_found_and_not_repeated(self):
        for directory, held in (("/opt/ci cache/cargo", "/opt/ci cache/cargo/registry"),
                                ("/srv/jos\u00e9/cargo", "/srv/jos\u00e9/cargo"),
                                ("D:\\a\\project", "D:/a/project/src"),
                                ("D:\\a\\project", "d:\\A\\Project\\src"),
                                ("/opt/tools", "\\opt\\tools\\x")):
            for data in wrappings(held):
                with self.subTest(held=held, data=data):
                    found = build.host_paths(data, [("the cargo home", directory)])
                    self.assertEqual(len(found), 1, found)
                    self.assertTrue(found[0].startswith("the cargo home"), found)
                    self.assertNotIn("project", found[0])

    def test_the_directories_of_the_build_skip_a_filesystem_root(self):
        with mock.patch.object(build.Path, "home", return_value=Path(os.path.abspath(os.sep))):
            directories = build.host_directories(SOURCE, SOURCE / "work")
        self.assertNotIn(os.path.abspath(os.sep), [directory for _, directory in directories])
        labels = {label for label, _ in directories}
        self.assertLessEqual({"the source tree", "the cargo home", "the build directory"}, labels)


class RemapTests(unittest.TestCase):
    def test_the_more_specific_prefix_is_given_last(self):
        for source, cargo_home in ((Path("/w/source"), Path("/w/source/cache")),
                                   (Path("/w/cache/plugin/source"), Path("/w/cache"))):
            with self.subTest(source=source):
                flags = build.remap_flags(source, cargo_home)
                self.assertEqual(sorted(flags), sorted([f"--remap-path-prefix={source}=/bpl-xref",
                                                        f"--remap-path-prefix={cargo_home}=/cargo"]))
                self.assertEqual(flags, sorted(flags, key=lambda flag: len(flag.split("=")[1])))

    def test_the_cargo_home_follows_the_environment(self):
        with mock.patch.dict(os.environ, {"CARGO_HOME": "cache"}):
            self.assertEqual(build.cargo_home(SOURCE), SOURCE / "cache")
        with mock.patch.dict(os.environ, {"CARGO_HOME": ""}):
            self.assertEqual(build.cargo_home(SOURCE), Path.home() / ".cargo")


class MachineFlagTests(unittest.TestCase):
    def test_flags_of_the_machine_do_not_reach_rustc(self):
        with tempfile.TemporaryDirectory() as directory:
            crate = Path(directory).resolve()
            (crate / ".cargo").mkdir()
            (crate / "src" / "bin").mkdir(parents=True)
            shutil.copyfile(SOURCE / "rust-toolchain.toml", crate / "rust-toolchain.toml")
            (crate / "Cargo.toml").write_text(
                '[package]\nname = "bpl-xref"\nversion = "0.1.0"\nedition = "2024"\n\n[workspace]\n', encoding="utf-8")
            (crate / "Cargo.lock").write_text(
                'version = 4\n\n[[package]]\nname = "bpl-xref"\nversion = "0.1.0"\n', encoding="utf-8")
            for name in build.BINARIES:
                (crate / "src" / "bin" / f"{name}.rs").write_text(
                    '#[cfg(machine)]\ncompile_error!("a flag of the machine reached rustc");\nfn main() {}\n',
                    encoding="utf-8")
            (crate / ".cargo" / "config.toml").write_text(
                '[build]\nrustflags = ["--cfg", "machine"]\n'
                "[target.'cfg(all())']\n"
                'rustflags = ["--cfg", "machine"]\n', encoding="utf-8")
            for number, variables in enumerate(({}, {"RUSTFLAGS": "--cfg machine"},
                                                {"CARGO_ENCODED_RUSTFLAGS": "--cfg\x1fmachine"})):
                with self.subTest(variables=sorted(variables)), \
                        mock.patch.dict(os.environ, environment(**variables), clear=True), \
                        mock.patch.object(build.subprocess, "run", wraps=build.subprocess.run) as run:
                    build.build(crate, crate / f"target-{number}", offline=True)
                    flags = run.call_args.kwargs["env"]["CARGO_ENCODED_RUSTFLAGS"].split("\x1f")
                    self.assertEqual(flags, build.remap_flags(crate, build.cargo_home(crate)))


class CheckTests(unittest.TestCase):
    def test_an_executable_with_a_host_path_is_not_delivered(self):
        def fake(source, target, offline):
            target.mkdir(parents=True)
            paths = {name: target / name for name in build.BINARIES}
            for path in paths.values():
                path.write_bytes(b"\0/home/someone/.cargo/registry\0")
            return paths

        for option in ("--check-paths", "--verify"):
            with self.subTest(option=option), tempfile.TemporaryDirectory() as directory:
                out = Path(directory) / "out"
                with mock.patch.object(build, "build", side_effect=fake), \
                        mock.patch("sys.argv", ["build.py", option, "--out-dir", str(out)]):
                    with self.assertRaisesRegex(SystemExit, "holds a path of the host"):
                        build.main()
                self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
