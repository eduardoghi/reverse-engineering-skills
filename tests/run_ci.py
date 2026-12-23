"""Run the unittest suite and fail on skips.

usage: run_ci.py [FOLDER]

Without a folder it runs the tests next to this file. tests/ghidra is not a package, so it only runs
when given.
"""

import sys
import unittest
from pathlib import Path


def main(argv):
    folder = Path(argv[0]) if argv else Path(__file__).parent
    suite = unittest.defaultTestLoader.discover(str(folder.resolve()))
    if not suite.countTestCases():
        print("No tests discovered.", file=sys.stderr)
        return 1

    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if result.skipped:
        print("The complete suite requires zero skipped tests.", file=sys.stderr)
    return 0 if result.wasSuccessful() and not result.skipped else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
