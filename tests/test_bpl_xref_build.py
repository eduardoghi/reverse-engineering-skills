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


class UserFlagTests(unittest.TestCase):
    def flags(self, project, env):
        channel, triple = build.toolchain(SOURCE, env)
        with tempfile.TemporaryDirectory() as work:
            return build.user_rustflags(channel, triple, project, Path(work) / "probe", env)

    def test_flags_of_a_config_file_are_read_as_cargo_reads_them(self):
        with tempfile.TemporaryDirectory() as directory, tempfile.TemporaryDirectory() as home, \
                mock.patch.dict(os.environ, {"CARGO_HOME": home}):
            # An empty cargo home keeps the flags of the machine that runs the test out of it.
            project = Path(directory).resolve()
            (project / ".cargo").mkdir()
            config = project / ".cargo" / "config.toml"
            config.write_text('[build]\nrustflags = ["--cfg", "from_build"]\n', encoding="utf-8")
            self.assertIn("from_build", self.flags(project, environment()))
            # A target table that matches replaces build.rustflags.
            config.write_text('[build]\nrustflags = ["--cfg", "from_build"]\n'
                              "[target.'cfg(target_pointer_width = \"64\")']\n"
                              'rustflags = ["--cfg", "from_target"]\n', encoding="utf-8")
            flags = self.flags(project, environment())
            self.assertIn("from_target", flags)
            self.assertNotIn("from_build", flags)
            self.assertEqual(self.flags(project, environment(RUSTFLAGS="--cfg from_env")),
                             ["--cfg", "from_env"])
            self.assertEqual(self.flags(project, environment(CARGO_ENCODED_RUSTFLAGS='--cfg\x1fnote="two words"')),
                             ["--cfg", 'note="two words"'])

    def test_the_build_keeps_the_user_flags_and_remaps_after_them(self):
        calls = []
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.object(build, "user_rustflags", return_value=["--cfg", "mine"]) as probe, \
                mock.patch.object(build.subprocess, "run", side_effect=lambda command, **options: calls.append(options)), \
                mock.patch.object(build.subprocess, "check_output", return_value="host: some-triple\n"):
            copy = Path(directory)
            shutil.copyfile(SOURCE / "rust-toolchain.toml", copy / "rust-toolchain.toml")
            build.build(copy, copy / "target", offline=True)
        self.assertEqual(probe.call_args.args[2], build.HERE)
        flags = calls[-1]["env"]["CARGO_ENCODED_RUSTFLAGS"].split("\x1f")
        self.assertEqual(flags, ["--cfg", "mine", *build.remap_flags(copy, build.cargo_home(copy))])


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
