"""Exercise the migration contracts in the current Python CI matrix."""

import unittest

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
