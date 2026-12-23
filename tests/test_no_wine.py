"""Keep the tests away from the Wine prefix of whoever runs them.

Linux can be set to hand every file that starts with MZ to Wine, so a test that runs one, even by mistake, would start
Wine in ~/.wine and change it. Each test module sets WINEPREFIX to a path under a file, where nothing can be created, and
Wine refuses to start. .cargo/config.toml does the same for the tests in Rust. A test that needs Wine sets WINEPREFIX to a
temporary directory for that command.
"""
import os
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
TESTS = Path(__file__).resolve().parent


class NoWine(unittest.TestCase):
    def test_every_module_sets_the_prefix(self):
        line = 'os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py'
        for path in (*TESTS.glob("test_*.py"), *TESTS.glob("*/test_*.py"), TESTS / "native_example.py"):
            # The ones of bpl-xref have it from the others when the whole suite runs.
            if "bpl_xref" not in path.name:
                with self.subTest(path.name):
                    self.assertIn(line, path.read_text(encoding="utf-8").splitlines())

    def test_cargo_sets_only_the_prefix(self):
        # Every crate reads this file, and a profile or a flag in it would change their executables.
        settings = tomllib.loads((TESTS.parent / ".cargo" / "config.toml").read_text(encoding="utf-8"))
        self.assertEqual(settings, {"env": {"WINEPREFIX": {"value": os.environ["WINEPREFIX"], "force": True}}})

    if os.name == "posix":
        def test_a_windows_program_leaves_nothing_behind(self):
            # Without the setting this would start Wine, so it stops before that.
            self.assertTrue(os.environ["WINEPREFIX"].startswith("/dev/null/"))
            with tempfile.TemporaryDirectory() as home:
                program = Path(home, "program")
                program.write_bytes(b"MZ")
                program.chmod(0o755)
                try:
                    result = subprocess.run([program], env={**os.environ, "HOME": home}, capture_output=True, timeout=60)
                except OSError:
                    return  # This system doesn't hand it to anything.
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(os.listdir(home), ["program"])


if __name__ == "__main__":
    unittest.main()
