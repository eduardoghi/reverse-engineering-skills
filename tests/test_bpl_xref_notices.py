"""Tests for src/bpl-xref/THIRD-PARTY-NOTICES and notices.py, which writes it.

They run `cargo metadata` with the toolchain that src/bpl-xref pins, over the crates in Cargo.lock.
"""
import importlib.util
import os
import shutil
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest import mock

SOURCE = Path(__file__).resolve().parent.parent / "src" / "bpl-xref"
NOTICES = SOURCE / "THIRD-PARTY-NOTICES"


def load(name):
    spec = importlib.util.spec_from_file_location(f"bpl_xref_{name}", SOURCE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


notices = load("notices")


def toolchain_is_missing():
    """Say why the pinned toolchain cannot run here without a download, or return None."""
    if not shutil.which("cargo") or not shutil.which("rustc"):
        return "needs cargo and rustc on PATH"
    channel = tomllib.loads((SOURCE / "rust-toolchain.toml").read_text(encoding="utf-8"))["toolchain"]["channel"]
    env = {**os.environ, "RUSTUP_AUTO_INSTALL": "0"}
    for tool in ("cargo", "rustc"):
        if subprocess.run([tool, f"+{channel}", "--version"], env=env, capture_output=True).returncode:
            return f"needs the {channel} toolchain"
    return None


def crates_are_missing():
    """Say why `cargo metadata --offline` cannot read the locked crates here, or return None."""
    home = load("build").cargo_home(SOURCE)
    for package in tomllib.loads((SOURCE / "Cargo.lock").read_text(encoding="utf-8"))["package"]:
        name = f"{package['name']}-{package['version']}"
        if "source" in package and not any(home.glob(f"registry/src/*/{name}")) \
                and not any(home.glob(f"registry/cache/*/{name}.crate")):
            return "needs the crates of Cargo.lock downloaded, run cargo fetch in src/bpl-xref"
    return None


class NoticeTests(unittest.TestCase):
    def test_the_committed_notices_follow_cargo_lock(self):
        missing = toolchain_is_missing() or crates_are_missing()
        if missing:
            self.skipTest(missing)
        with mock.patch.dict(os.environ, {"RUSTUP_AUTO_INSTALL": "0"}):
            rendered = notices.render(offline=True)
        self.assertEqual(NOTICES.read_text(encoding="utf-8"), rendered, "run python src/bpl-xref/notices.py")

    def test_rendering_offline_downloads_nothing(self):
        missing = toolchain_is_missing()
        if missing:
            self.skipTest(missing)
        with tempfile.TemporaryDirectory() as home, \
                mock.patch.dict(os.environ, {"CARGO_HOME": home, "RUSTUP_AUTO_INSTALL": "0"}):
            os.environ.pop("CARGO_NET_OFFLINE", None)
            with self.assertRaises(subprocess.CalledProcessError):
                notices.render(offline=True)
            self.assertEqual(list(Path(home).glob("registry/cache/*/*.crate")), [])

    def test_every_locked_crate_and_the_unicode_data_have_a_notice(self):
        text = NOTICES.read_text(encoding="utf-8")
        lock = tomllib.loads((SOURCE / "Cargo.lock").read_text(encoding="utf-8"))["package"]
        crates = [package for package in lock if "source" in package]
        self.assertTrue(crates)
        for crate in crates:
            with self.subTest(crate=crate["name"]):
                self.assertIn(f"\n{crate['name']} {crate['version']}\n", text)
        self.assertIn("Unicode Character Database 16.0.0", text)
        self.assertIn("UNICODE LICENSE V3", text)

    def test_the_notices_say_what_they_leave_out(self):
        self.assertIn("The notices of the Rust standard library and of the C runtime linked into the executables "
                      "are not in it.", " ".join(NOTICES.read_text(encoding="utf-8").split()))

    def test_the_unicode_version_is_the_one_of_the_table(self):
        with tempfile.TemporaryDirectory() as directory:
            (Path(directory) / "src").mkdir()
            (Path(directory) / "src" / "unicode_printable.rs").write_text("//! version 99.1.2.\n", encoding="utf-8")
            with mock.patch.object(notices, "HERE", Path(directory)):
                self.assertIn("Unicode Character Database 99.1.2\n", notices.unicode_section())

    def test_the_notices_hold_no_path_of_the_host(self):
        self.assertEqual(load("build").host_paths(NOTICES.read_bytes(), []), [])


class SectionTests(unittest.TestCase):
    def section(self, license, files):
        with tempfile.TemporaryDirectory() as directory:
            for name, text in files.items():
                path = Path(directory) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            return notices.section("some-crate", "1.0.0", Path(directory), license)

    def test_the_shipped_text_and_the_header_copyrights_are_reproduced(self):
        header = "// SPDX-License-Identifier: MIT\n// Copyright 2000 Some Developers\n"
        text = self.section("Apache-2.0 OR MIT", {"LICENSE-MIT": "shipped text\n", "src/lib.rs": header,
                                                  "src/other.rs": header})
        self.assertEqual(text.count("Copyright 2000 Some Developers"), 1)
        self.assertIn("shipped text", text)
        self.assertNotIn(notices.MIT, text)

    def test_a_crate_without_a_license_file_takes_the_mit_text_with_its_copyright(self):
        text = self.section("MIT", {"src/lib.rs": "// Copyright (C) 2000 Some Developers\n"})
        self.assertIn("Copyright (C) 2000 Some Developers\n\n" + notices.MIT, text)

    def test_copyright_lines_are_read_in_every_source_and_comment_form(self):
        text = self.section("MIT", {"src/lib.rs": "//! Copyright 2001 Crate Docs\n",
                                    "src/a/b/deep.rs": "/// Copyright 2002 Item Docs\n"})
        self.assertIn("Copyright 2001 Crate Docs\nCopyright 2002 Item Docs\n", text)

    def test_the_known_license_files_and_rust_sources_are_accepted(self):
        text = self.section("Unlicense OR MIT", {"LICENSE-MIT": "shipped text\n", "LICENSE-APACHE": "other\n",
                                                 "COPYING": "other\n", "UNLICENSE": "other\n",
                                                 "src/license.rs": "", "src/notice.rs": ""})
        self.assertIn("shipped text", text)

    def test_a_crate_that_needs_a_notice_written_by_hand_is_refused(self):
        header = {"src/lib.rs": "// Copyright 2000 Some Developers\n"}
        shipped = {**header, "LICENSE-MIT": "shipped text\n"}
        not_mit, unknown, missing = "not offered under the MIT", "does not reproduce", "has no LICENSE-MIT"
        cases = [(not_mit, "Apache-2.0", header), (not_mit, "Apache-2.0", shipped), (not_mit, None, header),
                 (not_mit, "(MIT OR Apache-2.0) AND Unicode-3.0", header),
                 (not_mit, "(MIT OR Apache-2.0) AND Unicode-3.0", shipped),
                 (missing, "MIT", {"src/lib.rs": ""})]
        # Without LICENSE-MIT, any legal file means terms that the MIT text of this script would not be.
        cases += [(missing, "MIT", {**header, name: "other terms\n"})
                  for name in ("LICENSE-APACHE", "COPYING", "UNLICENSE")]
        cases += [(unknown, "MIT", {**files, name: "other terms\n"})
                  for files in (header, shipped)
                  for name in ("LICENSE", "LICENSE-BSD", "LICENSE-THIRD-PARTY", "LICENCE", "NOTICE", "COPYRIGHT",
                               "COPYING.LESSER", "UNLICENSE.txt", "license.md", "src/vendor/LICENSE",
                               "src/vendor/LICENSE-MIT")]
        for reason, license, files in cases:
            with self.subTest(license=license, files=sorted(files)):
                with self.assertRaisesRegex(SystemExit, reason):
                    self.section(license, files)


if __name__ == "__main__":
    unittest.main()
