"""Tests for what src/native/launch.sh knows about a release. They need nothing else.

  python3 -m unittest discover -s src/release/tests
"""
import re
import sys
import unittest

from repositories import RELEASE, ROOT

sys.path.insert(0, str(RELEASE))
import release  # noqa: E402


class Launcher(unittest.TestCase):
    def test_it_expects_an_executable_on_the_systems_that_a_release_has(self):
        launcher = (ROOT / "src" / "native" / "launch.sh").read_text(encoding="utf-8")
        self.assertEqual(sorted(re.findall(r"target=(\S+) released=yes", launcher)), sorted(release.TARGETS))


if __name__ == "__main__":
    unittest.main()
