"""Tests for bin/example-tool, written for its Python version."""
import importlib.machinery
import importlib.util
import os
import subprocess
import sys
import unittest

TOOL = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "bin", "example-tool")


def run(*arguments):
    return subprocess.run([sys.executable, TOOL, *arguments], capture_output=True, timeout=60)


class OutputTests(unittest.TestCase):
    def test_each_argument_is_a_line(self):
        result = run("one", "", "two words", "Ol\u00e1", "100%", "a!b", "-")
        self.assertEqual((result.returncode, result.stderr), (0, b""))
        self.assertEqual(result.stdout.decode(), "one\n\ntwo words\nOl\u00e1\n100%\na!b\n-\n")

    def test_what_a_terminal_would_act_on_is_escaped(self):
        self.assertEqual(run("a\tb\x1b[2J\u202e\\").stdout, b"a\\tb\\u001b[2J\\u202e\\\n")

    def test_the_status_is_the_one_asked_for(self):
        self.assertEqual(run("--status", "7").returncode, 7)


class UsageTests(unittest.TestCase):
    def test_a_wrong_option_is_refused(self):
        result = run("--nope")
        self.assertEqual((result.returncode, result.stdout), (2, b""))

    def test_an_abbreviated_option_is_accepted(self):
        self.assertEqual(run("--stat", "7").returncode, 7)


class ModuleTests(unittest.TestCase):
    def test_the_python_version_is_imported_as_a_module(self):
        loader = importlib.machinery.SourceFileLoader("example_tool", TOOL)
        module = importlib.util.module_from_spec(importlib.util.spec_from_loader("example_tool", loader))
        loader.exec_module(module)
        self.assertEqual(module.escape("a\nb"), "a\\nb")


if __name__ == "__main__":
    unittest.main()
