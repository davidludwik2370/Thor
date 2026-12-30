"""The planning ledger must fail visibly when its evidence changes."""
import unittest

from . import memory_audit as audit


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inventory = audit.gate.inventory()
        cls.text = (audit.DOCS / 'memory-inventory.md').read_text()
        cls.production = audit.check.production_inventory()
        cls.ledger = audit.gate.load(audit.DOCS / 'audit/obligations.json')
        cls.report = (audit.DOCS / 'memory-audit.md').read_text()

    def test_current(self):
        audit.review_rules(self.inventory, self.text, self.report)
        audit.review_production(self.production, self.ledger, self.report)

    def test_missing_duplicate_or_relabelled(self):
        row = next(line for line in self.text.splitlines() if line.startswith('| [fn-input]'))
        for replacement in ('', row + '\n' + row, row.replace('P5', 'L5'),
                            row.replace('ThorCheckedFn.caller', 'VetVerdict.safe_exact')):
            with self.subTest(row=replacement), self.assertRaises(ValueError):
                audit.review_rules(self.inventory, self.text.replace(row, replacement), self.report)

    def test_gap_handoffs_even_when_counts_match(self):
        swapped = self.text.replace('| P2 | D2 |', '| D2 | P2 |', 1)
        with self.assertRaisesRegex(ValueError, 'definition gap handoffs'):
            audit.review_rules(self.inventory, swapped, self.report)
        for replacement in ('', '`expr-repeat/extent`', '`storage-access/extent`, `storage-access/extent`'):
            changed = self.report.replace('`storage-access/extent`', replacement)
            with self.subTest(item=replacement), self.assertRaisesRegex(ValueError, 'definition gap handoffs'):
                audit.review_rules(self.inventory, self.text, changed)

    def test_representation_counted_once(self):
        marker = '**index-sequence/representation · D2.**'
        for altered in (self.text.replace(marker, ''), self.text + '\n' + marker):
            with self.assertRaises(ValueError):
                audit.review_rules(self.inventory, altered, self.report)

    def test_observer_and_proofs_are_distinct(self):
        for name in ('observer', 'commands.vet', 'ordinaryDomain'):
            changed = self.report.replace(f'`{name}`', '`commands.valid`')
            with self.subTest(slot=name), self.assertRaises(ValueError):
                audit.review_production(self.production, self.ledger, changed)
        for field in ('proof_only', 'proved'):
            with self.assertRaises(ValueError):
                audit.review_production({**self.production, field: True}, self.ledger, self.report)
