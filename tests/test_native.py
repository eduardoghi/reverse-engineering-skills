"""Tests for src/native, what the tools written in Rust share.

Run with `python3 -m unittest discover -s tests`.
"""
import importlib.util
import unicodedata
import unittest
from pathlib import Path

NATIVE = Path(__file__).resolve().parent.parent / "src" / "native"


def load(name):
    spec = importlib.util.spec_from_file_location(f"native_{name}", NATIVE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class PrintableTests(unittest.TestCase):
    def test_the_table_is_the_one_that_python_gives(self):
        table = (NATIVE / "common" / "printable.rs").read_text(encoding="utf-8")
        if f"Unicode {unicodedata.unidata_version}." not in table:
            self.skipTest("this Python has another version of Unicode")
        self.assertEqual(table, load("gen_printable").render(), "run python3 src/native/gen_printable.py")


if __name__ == "__main__":
    unittest.main()
