"""Tests for src/pe-emu/build.py and notices.py. They compile nothing and download nothing."""
import hashlib
import importlib.util
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest import mock

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
SOURCE = Path(__file__).resolve().parents[2] / "src" / "pe-emu"
sys.path.insert(0, str(SOURCE))
spec = importlib.util.spec_from_file_location("pe_emu_build", SOURCE / "build.py")
build = importlib.util.module_from_spec(spec)
spec.loader.exec_module(build)
notices = build.notices


class Skips(unittest.TestCase):
    def test_a_test_of_one_system_is_left_out_of_the_others(self):
        # tests/run_ci.py fails on a skipped test, so a decorator would break the job of the other system
        for file in Path(__file__).parent.glob("test_*.py"):
            self.assertNotIn("@unittest." + "skip", file.read_text(encoding="utf-8"), file.name)


class Flags(unittest.TestCase):
    def flags(self, windows, source, home, sysroot):
        with mock.patch.object(build, "WINDOWS", windows):
            return build.rust_flags(Path(source), Path(home), Path(sysroot), "abc")

    def test_the_longest_directory_is_remapped_last(self):
        flags = self.flags(False, "/a/b/cargo/tree", "/a/b/cargo", "/a")
        library = Path("/a") / "lib" / "rustlib" / "src" / "rust"
        self.assertEqual(flags, [f"--remap-path-prefix={Path('/a/b/cargo')}=/cargo",
                                 f"--remap-path-prefix={Path('/a/b/cargo/tree')}=/pe-emu",
                                 f"--remap-path-prefix={library}=/rustc/abc"])

    def test_windows_gets_the_runtime_inside_and_no_time_of_the_build(self):
        flags = self.flags(True, "/tree", "/home", "/sysroot")
        self.assertEqual(flags[3:], ["-Ctarget-feature=+crt-static", "-Clink-arg=/Brepro"])

    if os.name == "nt":         # a path of Windows
        def test_a_home_with_a_space_stays_one_c_flag_on_windows(self):
            self.assertEqual(build.c_flags(Path("C:/a b/cargo")),
                             "'\"/d1trimfile:C:\\a b\\cargo\\\\\"' '\"/d1trimfile:C:/a b/cargo/\"'")

    def test_the_c_flag_of_the_other_systems(self):
        with mock.patch.object(build, "WINDOWS", False):
            self.assertEqual(build.c_flags(Path("cargo")), "-ffile-prefix-map=cargo=/cargo")
            self.assertEqual(build.c_flags(Path("a cargo")), "")

    def test_flags_and_tools_of_the_machine_stay_out_of_the_build(self):
        replaced = ("RUSTFLAGS", "CFLAGS_x86_64-pc-windows-msvc", "HOST_CFLAGS", "CXXFLAGS", "LDFLAGS", "CPPFLAGS",
                    "ASMFLAGS", "CL", "_CL_", "LINK", "_LINK_", "CCC_OVERRIDE_OPTIONS", "CC", "HOST_CC",
                    "CC_x86_64_pc_windows_msvc", "TARGET_CXX", "AR", "RANLIB", "RC", "ASM_MASM", "CC_FORCE_DISABLE",
                    "CRATE_CC_NO_DEFAULTS", "CMAKE", "CMAKE_TOOLCHAIN_FILE", "CMAKE_GENERATOR",
                    "TARGET_CMAKE_PREFIX_PATH", "CMAKE_x86_64-pc-windows-msvc", "BINDGEN_EXTRA_CLANG_ARGS", "CLANG_PATH",
                    "CROSS_COMPILE", "MACOSX_DEPLOYMENT_TARGET", "RUSTC", "RUSTC_WRAPPER", "RUSTC_BOOTSTRAP", "RUSTFMT",
                    "CARGO_PROFILE_RELEASE_OPT_LEVEL", "CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER",
                    "CARGO_BUILD_RUSTC", "CARGO_BUILD_RUSTC_WRAPPER", "CARGO_BUILD_TARGET", "CARGO_UNSTABLE_BUILD_STD",
                    "CARGO_SOURCE_CRATES_IO_REPLACE_WITH")
        kept = ("PATH", "INCLUDE", "LIB", "LIBCLANG_PATH", "LLVM_CONFIG_PATH", "VCINSTALLDIR", "CARGO_HOME",
                "CARGO_BUILD_JOBS", "CARGO_TARGET_DIR", "CARGO_HTTP_PROXY", "CARGO_NET_RETRY",
                "CARGO_REGISTRIES_CRATES_IO_PROTOCOL", "CARGO_TERM_COLOR", "CARDINAL", "CCACHE_DIR", "ARCH")
        outside = dict.fromkeys(replaced, "other") | dict.fromkeys(kept, "kept") | {"PATH": os.environ["PATH"]}
        with mock.patch.dict(os.environ, outside, clear=True), mock.patch.object(build, "with_native_tools"), \
                mock.patch.object(build.Path, "home", return_value=Path("home")), \
                mock.patch.object(build.subprocess, "run") as run:
            build.build(SOURCE, Path("target"), ("1.0.0", "x86_64-unknown-linux-gnu", "abc", Path("sysroot")), True)
        env = {name.upper(): value for name, value in run.call_args.kwargs["env"].items()}
        self.assertEqual({name for name in replaced if env.get(name.upper()) == "other"}, set())
        self.assertEqual({name for name in kept if name not in env}, set())
        self.assertEqual({name for name in env if "FLAGS" in name},
                         {"CARGO_ENCODED_RUSTFLAGS", "CFLAGS", "CC_SHELL_ESCAPED_FLAGS"})
        self.assertIn("--frozen", run.call_args.args[0])


class Commands(unittest.TestCase):
    PINNED = ("1.0.0", "x86_64-unknown-linux-gnu", "abc", Path("sysroot"))

    def main(self, *arguments, failing=None, status=0):
        """Run build.py with these arguments and return how it exits and what it gave to Cargo. The command that
        has `failing` in it fails."""
        def run(command, **options):
            commands.append((command[2:], options["cwd"]))
            if failing in command and options.get("check"):
                raise subprocess.CalledProcessError(101, command)
            return subprocess.CompletedProcess(command, status)

        commands = []
        with mock.patch.object(sys, "argv", ["build.py", *arguments]), \
                mock.patch.object(build, "toolchain", return_value=self.PINNED), \
                mock.patch.object(build, "with_native_tools") as native, \
                mock.patch.object(build.subprocess, "run", side_effect=run), self.assertRaises(SystemExit) as exit:
            build.main()
        self.assertEqual(native.call_count, 1)
        return exit.exception.code, commands

    def test_a_failed_build_says_what_it_needs(self):
        message, commands = self.main(failing="build")
        self.assertEqual(len(commands), 1)
        for piece in ("C compiler", "libclang", "Visual Studio", "libclang-dev", "pkg-config"):
            self.assertIn(piece, message)

    def test_the_tests_of_the_crate_run_with_the_tools_of_a_build(self):
        code, commands = self.main("--test", status=101)
        self.assertEqual(code, 101)
        self.assertEqual(commands, [(["test", "--locked", "--release", "--no-run"], SOURCE),
                                    (["test", "--locked", "--release"], SOURCE)])
        self.assertEqual(self.main("--test", "--offline")[1][-1], (["test", "--frozen", "--release"], SOURCE))

    def test_tests_that_do_not_compile_say_what_a_build_needs(self):
        message, commands = self.main("--test", failing="--no-run")
        self.assertIn("libclang", message)
        self.assertEqual(len(commands), 1)


class Settings(unittest.TestCase):
    def test_the_files_that_cargo_reads_around_the_sources(self):
        top = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        one, two = top / "a" / "one", top / "b" / "two"
        expected = [top / "home" / "config.toml", top / "home" / "config", top / "a" / ".cargo" / "config", top / ".cargo" / "config.toml",
                    top / "b" / ".cargo" / "config.toml"]
        for file in (*expected, one / ".cargo" / "config.toml", top / "a" / "c" / ".cargo" / "config.toml", top / "a" / "config.toml"):
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text("", encoding="utf-8")
        with mock.patch.dict(os.environ, {"CARGO_HOME": str(top / "home")}):
            found = build.configurations(one, two)
        # The folders above belong to the machine
        self.assertEqual([file for file in found if top in file.parents], expected)

    def test_what_a_configuration_changes_in_a_build(self):
        file = Path(self.enterContext(tempfile.TemporaryDirectory())) / "config.toml"
        for text, names in (
                ("", []),
                ('[net]\ngit-fetch-with-cli = true\n[build]\njobs = 2\nrustflags = ["-w"]\n[env]\nLIBCLANG_PATH = "a"\n', []),
                ('[env]\nLIBCLANG_PATH = "a"\n_CL_ = "/Od"\nCFLAGS = "-w"\n', ["env._CL_", "env.CFLAGS"]),
                ('[env]\nLLVM_CONFIG_PATH = "a"\nUNICORN_NO_PKG_CONFIG = "1"\nlibclang_path = "a"\n', []),
                ('[env]\nCC = "a"\nCMAKE_TOOLCHAIN_FILE = "a"\nCRATE_CC_NO_DEFAULTS = "1"\n'
                 'BINDGEN_EXTRA_CLANG_ARGS = { value = "-w", force = true }\nINCLUDE = "a"\nSOMETHING_ELSE = "a"\n',
                 ["env.CC", "env.CMAKE_TOOLCHAIN_FILE", "env.CRATE_CC_NO_DEFAULTS", "env.BINDGEN_EXTRA_CLANG_ARGS",
                  "env.INCLUDE", "env.SOMETHING_ELSE"]),
                ("[profile.release]\noverflow-checks = true\n", ["profile"]),
                ('paths = ["../iced-x86"]\n[patch.crates-io]\na.path = "a"\n[source.crates-io]\nreplace-with = "b"\n',
                 ["paths", "patch", "source"]),
                ('include = ["other.toml"]\n[build]\nrustc-wrapper = "a"\n[target.x86_64-unknown-linux-gnu.unicorn]\n',
                 ["include", "target", "build.rustc-wrapper"])):
            with self.subTest(text):
                file.write_text(text, encoding="utf-8")
                self.assertEqual(build.foreign_settings([file]), [f"{name} in {file}" for name in names])

    def test_the_configuration_of_this_repository_changes_nothing(self):
        file = SOURCE.parents[1] / ".cargo" / "config.toml"
        self.assertIn(file, build.configurations(SOURCE))
        self.assertEqual(build.foreign_settings([file]), [])

    def test_a_build_is_not_verified_with_them(self):
        home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (home / "config.toml").write_text("[profile.release]\nopt-level = 1\n", encoding="utf-8")
        with mock.patch.dict(os.environ, {"CARGO_HOME": str(home)}), mock.patch.object(sys, "argv", ["build.py", "--verify"]), \
                mock.patch.object(build, "toolchain", return_value=("1.0.0", "x86_64-unknown-linux-gnu", "abc", home)), \
                mock.patch.object(build, "build", side_effect=AssertionError), self.assertRaisesRegex(SystemExit, "profile"):
            build.main()

    def test_nothing_is_built_with_a_file_that_takes_the_place_of_config_toml(self):
        source = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (source / ".cargo").mkdir()
        (source / ".cargo" / "config").write_text("", encoding="utf-8")
        with mock.patch.object(build, "HERE", source), mock.patch.object(sys, "argv", ["build.py"]), \
                mock.patch.object(build, "toolchain", side_effect=AssertionError), \
                self.assertRaisesRegex(SystemExit, "in place of the config.toml"):
            build.main()


class Sources(unittest.TestCase):
    FILES = {"some-1.0.0/Cargo.toml": b"[package]", "some-1.0.0/src/lib.rs": b"fn main() {}\r\n"}

    def setUp(self):
        """A source tree with one dependency, and a cargo home that has it unpacked."""
        self.source, self.home = (Path(self.enterContext(tempfile.TemporaryDirectory())) for _ in range(2))
        packed = io.BytesIO()
        with tarfile.open(fileobj=packed, mode="w:gz") as archive:
            for name, data in self.FILES.items():
                entry = tarfile.TarInfo(name)
                entry.size = len(data)
                archive.addfile(entry, io.BytesIO(data))
        checksum = hashlib.sha256(packed.getvalue()).hexdigest()
        lock = f'[[package]]\nname = "root"\nversion = "1.0.0"\n\n[[package]]\nname = "some"\nversion = "1.0.0"\nchecksum = "{checksum}"\n'
        (self.source / "Cargo.lock").write_text(lock, encoding="utf-8")
        self.archive = self.home / "registry" / "cache" / "index" / "some-1.0.0.crate"
        self.archive.parent.mkdir(parents=True)
        self.archive.write_bytes(packed.getvalue())
        self.unpacked = self.home / "registry" / "src" / "index"
        for name, data in {**self.FILES, "some-1.0.0/.cargo-ok": b"", "other-1.0.0/a": b"", "root-1.0.0/a": b""}.items():
            (self.unpacked / name).parent.mkdir(parents=True, exist_ok=True)
            (self.unpacked / name).write_bytes(data)

    def test_dependencies_as_they_were_packed(self):
        self.assertEqual(build.changed_sources(self.source, self.home), [])
        self.assertEqual(build.changed_sources(self.source, self.home / "absent"), [])

    def test_a_file_that_was_changed_added_or_removed(self):
        library, extra = self.unpacked / "some-1.0.0" / "src" / "lib.rs", self.unpacked / "some-1.0.0" / "build.rs"
        library.write_bytes(b"fn main() {}\n")
        self.assertEqual(build.changed_sources(self.source, self.home), ["some-1.0.0/src/lib.rs"])
        extra.write_bytes(b"")
        library.unlink()
        self.assertEqual(build.changed_sources(self.source, self.home), ["some-1.0.0/build.rs", "some-1.0.0/src/lib.rs"])

    def test_an_archive_that_is_not_the_one_of_the_lockfile(self):
        self.archive.write_bytes(self.archive.read_bytes() + b"\0")
        self.assertEqual(build.changed_sources(self.source, self.home), ["some-1.0.0.crate"])
        self.archive.unlink()
        self.assertEqual(build.changed_sources(self.source, self.home), ["some-1.0.0.crate"])


class Paths(unittest.TestCase):
    def test_a_directory_in_any_encoding_separator_and_case(self):
        directories = [("the tree", "Q:\\Work\\tree")]
        for text in ("Q:\\Work\\tree\\a.rs", "q:/work/TREE/a.c"):
            for encoding in ("latin-1", "utf-16-le"):
                for shift in (b"", b"\0"):
                    with self.subTest(text=text, encoding=encoding, shift=shift):
                        data = b"\x01\x02" + shift + text.encode(encoding) + b"\0\0"
                        self.assertTrue(any(kind.startswith("the tree") for kind in build.host_paths(data, directories)))

    def test_a_path_of_another_user_and_no_path(self):
        self.assertEqual(build.host_paths(b"\0/home/someone/x\0", []), ["a user directory (8-bit)"])
        self.assertEqual(build.host_paths(b"\0D:\\x\\.cargo\\registry\0", []), ["a user directory (8-bit)"])
        self.assertEqual(build.host_paths(b"\0/cargo/registry/x.rs\0/pe-emu/src/main.rs\0", [("x", "/nowhere")]), [])

    def test_the_directory_of_each_platform(self):
        for triple, directory in (("x86_64-pc-windows-msvc", "windows-amd64"), ("x86_64-unknown-linux-gnu", "linux-amd64"),
                                  ("aarch64-apple-darwin", "darwin-arm64")):
            self.assertEqual(build.platform_directory(triple), directory)
        for triple in ("i686-pc-windows-msvc", "x86_64-unknown-freebsd"):
            with self.assertRaises(SystemExit):
                build.platform_directory(triple)


class Notices(unittest.TestCase):
    def crate(self, license, files):
        directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name, text in files.items():
            path = directory / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        return {"name": "some", "version": "1.2.3", "license": license, "repository": "https://example.org/some",
                "manifest_path": str(directory / "Cargo.toml")}

    def test_only_what_the_executable_links(self):
        def node(name, *deps):
            return {"id": name, "deps": [{"pkg": pkg, "dep_kinds": [{"kind": kind} for kind in kinds]} for pkg, kinds in deps]}

        names = ("root", "a", "b", "c", "d", "e", "macro")
        packages = [{"id": name, "name": name, "version": "1", "targets": [{"kind": ["proc-macro" if name == "macro" else "lib"]}]}
                    for name in names]
        nodes = [node("root", ("a", [None]), ("b", ["build"]), ("d", ["dev"]), ("macro", [None])),
                 node("a", ("c", ["build", None]), ("root", [None])), node("b", ("e", [None])),
                 node("c"), node("d"), node("e"), node("macro", ("e", [None]))]
        found = notices.linked_crates({"packages": packages, "resolve": {"nodes": nodes, "root": "root"}})
        self.assertEqual([package["name"] for package in found], ["a", "c"])

    def test_a_crate_with_a_license_file(self):
        package = self.crate("Apache-2.0 OR MIT", {"LICENSE-MIT": "the text\r\n\r\n", "LICENSE-APACHE": "another"})
        self.assertEqual(notices.section(package, {}),
                         "some 1.2.3\nUnder Apache-2.0 OR MIT. https://example.org/some\n\nthe text\n")

    def test_a_crate_with_only_copyright_lines(self):
        package = self.crate("MIT", {"src/a.rs": "// Copyright (C) A\n", "src/b/c.rs": "//! Copyright (C) B\n// Copyright (C) A\n"})
        self.assertIn("\n\nCopyright (C) A\nCopyright (C) B\n\nPermission is hereby granted", notices.section(package, {}))

    def test_a_gpl_crate_has_all_its_legal_files_once(self):
        files = {"COPYING": "the gpl", "qemu/COPYING": "the gpl", "qemu/LICENSE": "parts", "src/copy.rs": "no"}
        text = notices.section(self.crate("GPL-2.0", files), {})
        self.assertEqual(text.count("the gpl"), 1)
        self.assertIn("[some/qemu/COPYING]\n\nThe same text as some/COPYING.\n", text)
        self.assertIn("[some/qemu/LICENSE]\n\nparts\n", text)

    def test_the_licenses_that_only_a_header_has(self):
        mit = "/*\n * Permission is hereby granted\n */"
        package = self.crate("GPL-2.0", {"COPYING": "the gpl", "one.c": f"/* other */\n{mit}\nint a;\n", "two.h": mit,
                                         "three.c": "/* Redistribution and use */\n/* Derivative works are acceptable */"})
        package["name"] = "unicorn-engine-sys"
        with mock.patch.object(notices, "OWN_NOTICES", ("one.c", "two.h", "three.c")):
            text = notices.section(package, {})
        self.assertTrue(text.endswith(
            "[unicorn-engine-sys/COPYING]\n\nthe gpl\n\n"
            f"[unicorn-engine-sys/one.c]\n\n{mit}\n\n"
            "[unicorn-engine-sys/two.h]\n\nThe same text as unicorn-engine-sys/one.c.\n\n"
            "[unicorn-engine-sys/three.c]\n\n/* Redistribution and use */\n\n"
            "[unicorn-engine-sys/three.c]\n\n/* Derivative works are acceptable */\n"), text)
        for listed in ("absent.c", "COPYING"):
            with self.subTest(listed), mock.patch.object(notices, "OWN_NOTICES", ("one.c", listed)), \
                    self.assertRaisesRegex(SystemExit, f"unicorn-engine-sys/{listed} has no license"):
                notices.section(package, {})

    def test_what_needs_a_look_stops_the_build(self):
        for license, files in (("Apache-2.0", {"LICENSE": "x"}), (None, {}), ("MIT", {}), ("GPL-3.0", {"COPYING": "x"})):
            with self.subTest(license), self.assertRaises(SystemExit):
                notices.section(self.crate(license, files), {})

    def test_the_crates_of_the_lockfile(self):
        if not shutil.which("rustup"):
            self.skipTest("needs rustup")
        self.enterContext(mock.patch.dict(os.environ, {"RUSTUP_AUTO_INSTALL": "0"}))
        try:
            channel, triple = build.toolchain()[:2]
        except subprocess.CalledProcessError:
            self.skipTest("needs the toolchain already installed")
        command = ["cargo", f"+{channel}", "metadata", "--format-version", "1", "--frozen", "--filter-platform", triple]
        metadata = subprocess.run(command, cwd=SOURCE, capture_output=True)
        if metadata.returncode:
            self.skipTest("needs the crates already downloaded")
        # Every file with a license of its own is listed, but those of other processors and what isn't compiled
        crate = next(Path(package["manifest_path"]).parent for package in json.loads(metadata.stdout)["packages"]
                     if package["name"] == "unicorn-engine-sys")
        other = re.compile(r"qemu/(target|tcg|hw)/(?!i386/)[^/]+/|(tests|samples|bindings|msvc)/")
        found = {path.relative_to(crate).as_posix() for suffix in ("c", "h", "asm", "S")
                 for path in crate.rglob(f"*.{suffix}")
                 if notices.LICENSE.search(path.read_text(encoding="utf-8", errors="replace"))}
        self.assertEqual({name for name in found if not other.match(name)}, set(notices.OWN_NOTICES))
        text = notices.render(SOURCE, channel, triple)
        for piece in ("[unicorn-engine-sys/qemu/fpu/softfloat.c]", "Redistributions in binary form must reproduce",
                      "[unicorn-engine-sys/qemu/tcg/tcg.c]", "Fabrice Bellard"):
            self.assertIn(piece, text)
        for piece in ("\nunicorn-engine-sys 2.1.5\nUnder GPL-2.0.", "GNU GENERAL PUBLIC LICENSE", "GNU LESSER GENERAL PUBLIC LICENSE",
                      "\niced-x86 1.22.0\nUnder MIT.", "Copyright (C) 2018-present iced project and contributors"):
            self.assertIn(piece, text)
        self.assertIn("the executable as a whole can only be distributed under that license", text)
        self.assertNotIn("\nbindgen ", text)
        self.assertNotIn(str(Path.home()), json.dumps(text))


if __name__ == "__main__":
    unittest.main()
