"""Tests for bin/java-decompile, the bash wrapper around Vineflower.

A stand-in for Vineflower on PATH records the arguments it gets and writes one source file, so
the tests check what the wrapper asks Vineflower for without a JDK. The stand-in is a shell
script, so the tests run on Linux only. Run with `python3 -m unittest discover -s tests`.
"""
import os
import stat
import subprocess
import sys
import tempfile
import unittest
import zipfile

TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "java-decompile")

# Writes its arguments, one per line, and a source file in the output folder, its last argument.
VINEFLOWER = """#!/bin/sh
printf '%s\\n' "$@" > "$VINEFLOWER_ARGS"
for last; do :; done
mkdir -p "$last/com/foo" && echo 'class A {}' > "$last/com/foo/A.java"
"""

if sys.platform.startswith("linux"):
    class OnlyTest(unittest.TestCase):
        def setUp(self):
            self.tmp = tempfile.TemporaryDirectory()
            self.addCleanup(self.tmp.cleanup)
            folder = self.tmp.name
            fake = os.path.join(folder, "bin", "vineflower")
            os.makedirs(os.path.dirname(fake))
            with open(fake, "w") as output:
                output.write(VINEFLOWER)
            os.chmod(fake, os.stat(fake).st_mode | stat.S_IEXEC)
            self.jar = os.path.join(folder, "app.jar")
            with zipfile.ZipFile(self.jar, "w") as jar:
                jar.writestr("com/foo/A.class", b"\xca\xfe\xba\xbe")
                jar.writestr("com/foobar/B.class", b"\xca\xfe\xba\xbe")
            self.args = os.path.join(folder, "args.txt")
            self.env = dict(os.environ, PATH=os.path.dirname(fake) + os.pathsep + os.environ["PATH"],
                            VINEFLOWER_ARGS=self.args, TMPDIR=folder)

        def run_tool(self, *args):
            return subprocess.run(["bash", TOOL, *args], capture_output=True, text=True, env=self.env, timeout=60)

        def test_only_takes_a_package_and_not_every_name_that_starts_like_it(self):
            # Vineflower's --only matches the start of the path, so com/foo alone also takes com/foobar.
            for given in ("com/foo", "/com/foo/"):
                with self.subTest(given=given):
                    result = self.run_tool(f"--only={given}", self.jar, os.path.join(self.tmp.name, "out"), "--clean")
                    self.assertEqual(result.returncode, 0, result.stderr)
                    with open(self.args) as source:
                        self.assertIn("--only=com/foo/", source.read().splitlines())


if __name__ == "__main__":
    unittest.main()
