"""Tests for src/bpl-xref/THIRD-PARTY-NOTICES and notices.py, which writes it.

They run `cargo metadata` with the toolchain that src/bpl-xref pins, over the crates in Cargo.lock.
"""
import importlib.util
import tempfile
import tomllib
import unittest
from pathlib import Path

SOURCE = Path(__file__).resolve().parent.parent / "src" / "bpl-xref"
NOTICES = SOURCE / "THIRD-PARTY-NOTICES"


def load(name):
    spec = importlib.util.spec_from_file_location(f"bpl_xref_{name}", SOURCE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


notices = load("notices")


class NoticeTests(unittest.TestCase):
    def test_the_committed_notices_follow_cargo_lock(self):
        self.assertEqual(NOTICES.read_text(encoding="utf-8"), notices.render(),
                         "run python src/bpl-xref/notices.py")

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

    def test_the_notices_hold_no_path_of_the_host(self):
        self.assertEqual(load("build").host_paths(NOTICES.read_bytes(), []), [])


class SectionTests(unittest.TestCase):
    def section(self, license, files):
        with tempfile.TemporaryDirectory() as directory:
            for name, text in files.items():
                path = Path(directory) / name
                path.parent.mkdir(exist_ok=True)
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

    def test_a_crate_that_needs_a_notice_written_by_hand_is_refused(self):
        header = {"src/lib.rs": "// Copyright 2000 Some Developers\n"}
        for license, files in (("Apache-2.0", header), ("(MIT OR Apache-2.0) AND Unicode-3.0", header),
                               (None, header), ("MIT", {"src/lib.rs": ""}),
                               ("MIT", {**header, "LICENSE": "other terms\n"}),
                               ("MIT", {**header, "COPYING": "other terms\n"})):
            with self.subTest(license=license, files=sorted(files)):
                with self.assertRaises(SystemExit):
                    self.section(license, files)


if __name__ == "__main__":
    unittest.main()
