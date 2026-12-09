"""Exercise the migration contracts in the current Python CI matrix."""

import unittest

from bpl_xref_contracts import check


class BplXrefContractsTest(unittest.TestCase):
    def test_reference_contracts(self):
        self.assertGreater(check(), 0)
