"""Exercise the migration contracts in the current Python CI matrix."""

import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

from bpl_xref_contracts import check


class BplXrefContractsTest(unittest.TestCase):
    def test_reference_contracts(self):
        self.assertGreater(check(), 0)

    def test_diagnostic_requires_evidence(self):
        from bpl_xref_contracts import Case, observe

        case = Case("flags reversed range", (), "diagnostic", 2, ("END", "greater", "START"))
        self.assertEqual(observe(case, (2, "", "END must be greater than START")), 2)
        with self.assertRaises(AssertionError):
            observe(case, (2, "", "usage error START END"))

    def test_traceback_is_only_allowed_from_reference(self):
        from bpl_xref_contracts import Case, observe

        case = Case("missing file", (), "diagnostic", 1, ("No such file",), reference_traceback=True)
        observed = (1, "", "Traceback (most recent call last)\nNo such file")
        self.assertEqual(observe(case, observed, reference=True), 1)
        with self.assertRaises(AssertionError):
            observe(case, observed)

    def test_an_incomplete_candidate_must_have_the_status_and_the_reason_of_the_case(self):
        from bpl_xref_contracts import Case, incomplete_caveat

        case = Case("damaged", (), "json", candidate_status=2, candidate_stderr="why\n")
        self.assertEqual(incomplete_caveat(case, (2, "[]", "why\n")),
                         ((0, "[]", ""), ["status 2: why"]))
        for wrong in ((0, "[]", "why\n"), (2, "[]", ""), (2, "[]", "why\nmore\n")):
            with self.assertRaises(AssertionError):
                incomplete_caveat(case, wrong)

    def test_only_an_unknown_command_is_pending(self):
        from bpl_xref_contracts import supports

        script = textwrap.dedent("""
            import sys
            command = sys.argv[1]
            if command == "calls":
                print("usage: bpl-xref calls FILE")
            elif command == "case":
                print("usage: bpl-xref COMMAND ...", file=sys.stderr)
                print("bpl-xref: error: unknown command 'case'", file=sys.stderr)
                sys.exit(2)
            else:
                sys.exit(3)
        """)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = root / "fake.py"
            fake.write_text(script, encoding="utf-8")
            prefix = [sys.executable, str(fake)]
            self.assertTrue(supports(prefix, "calls", root))
            self.assertFalse(supports(prefix, "case", root))
            # A crash is not pending, so its cases still fail.
            self.assertTrue(supports(prefix, "fingerprint", root))
