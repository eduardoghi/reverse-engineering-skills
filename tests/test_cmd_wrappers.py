"""No tool of bin/ has a .cmd or a .bat, and the ones in Rust have the shell launcher of the example.

On Windows a tool of bin/ is run with its interpreter or by the program that the release puts beside it.
"""

import os
import unittest
from pathlib import Path

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py
BIN = Path(__file__).resolve().parent.parent / "bin"
EXAMPLE = Path(__file__).resolve().parent / "fixtures" / "native" / "example" / "bin" / "example-tool"
# The default backend of a tool in Rust, unless it is listed here, as one that goes back to Python would be.
DEFAULT, OTHER_DEFAULTS = "rust-or-python", {}


class Launchers(unittest.TestCase):
    def test_bin_has_no_cmd_or_bat(self):
        self.assertEqual([path.name for path in BIN.iterdir() if path.suffix.lower() in (".cmd", ".bat")], [])

    def test_a_tool_in_rust_has_the_launcher_of_the_example(self):
        """tests/native_example.py tests it. Only the name and the default backend differ."""
        launchers = [path for path in BIN.iterdir()
                     if path.is_file() and not path.suffix and b"/src/native/launch.sh" in path.read_bytes()]
        for path in launchers:
            with self.subTest(path.name):
                name, default = path.name, OTHER_DEFAULTS.get(path.name, DEFAULT)
                expected = EXAMPLE.read_bytes()
                expected = expected.replace(b"launch example-tool rust ", f"launch example-tool {default} ".encode())
                expected = expected.replace(b"EXAMPLE_TOOL", name.upper().replace("-", "_").encode())
                self.assertEqual(path.read_bytes(), expected.replace(b"example-tool", name.encode()))


if __name__ == "__main__":
    unittest.main()
