"""Fast checks on the audited storage results. The release run separately rebuilds them."""
from copy import deepcopy
from pathlib import Path
import unittest
from unittest.mock import patch

from verification.practical import storage_proof as storage


class StorageProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = storage.recorded()
        cls.sources = storage.read_sources()

    def test_boundary(self):
        report = self.data
        self.assertEqual(len(report['handoffs']), 35)
        self.assertEqual(len(report['claims']), 166)
        self.assertEqual(sum(m.endswith('Checks') for m in report['claims'].values()), 31)
        self.assertEqual(len(report['guards']), 10)
        self.assertEqual(report['grid'], {'branch': 1024, 'range': 1800, 'write': 128})
        self.assertEqual(report['handoffs']['index-sequence/representation']['classification'], 'D2')
        production = storage.load(storage.phase.HERE/'production-inventory.json')
        self.assertFalse(production['proved'])
        self.assertEqual(len(production['open_proofs']), 28)

    def test_no_dropped_results_or_additional_assumptions(self):
        for name in ('Trace.captured','Trace.title_rights','source_growth','Aliases.covers',
                     'Call.guarded','Regions.cleanup','Tickets.lifecycle','Keys.changed'):
            theorem = storage.PREFIX + name
            for group, value in [('claims',None),('dependencies',['sorryAx']),
                                 ('dependencies',['trustMe']),('statements','True')]:
                changed = deepcopy(self.data)
                if value is None:
                    del changed[group][theorem]
                else:
                    changed[group][theorem] = value
                with self.subTest(theorem=name, group=group), self.assertRaises(ValueError):
                    storage.audit(changed, storage.PIN)

    def test_source_changes_require_new_evidence(self):
        for mod, field, replacement in [
            ('StorageHistory', 'theorem step', 'theorem steps'),
            ('StorageGraphChecks', '-- incomplete', '-- unlabelled guard'),
            ('StorageOperations', 'theorem last_writer', 'axiom last_writer'),
            ('StorageIdentity', 'def token', 'def ticket'),
            ('StorageLoanChecks', 'by decide +kernel', 'by sorry'),
            ('StorageGrid', '[0,8,16,32,40]', '[0,8,16]')]:
            changed = self.sources.copy()
            changed[mod] = changed[mod].replace(field, replacement, 1)
            self.assertNotEqual(changed[mod], self.sources[mod])
            with self.subTest(module=mod), patch.object(storage,'read_sources',return_value=changed):
                with self.assertRaises(ValueError):
                    storage.audit(self.data, storage.PIN)

    def test_routes_cannot_count_controls_as_proofs(self):
        doc = storage.DOC.read_text()
        row = next(x for x in doc.splitlines() if 'names-using/interaction' in x)
        mod = self.data['claims']
        controls = {n.removeprefix(storage.PREFIX) for n, m in mod.items() if m.endswith('Checks')}
        controls.update(self.data['guards'])
        assigned = storage.inventory(storage.INVENTORY.read_text())
        for replacement in ('', row+'\n'+row, row.replace('P2','L2'),
                            row.replace('Typed.embedding','Nonexistent.claim'),
                            row.replace('Typed.embedding','Checks.packed'),
                            row.replace('TypeChecks.fabricated_offset','Typed.embedding')):
            with self.subTest(row=replacement), self.assertRaises(ValueError):
                storage.routes(doc.replace(row, replacement), assigned, mod, controls)

    def test_exact_finite_observations(self):
        rows = list(storage.expected())
        for group, changed in [('branch', 'branch false'), ('range', 'range false'),
                               ('write', 'write 0 91')]:
            i = next(i for i, line in enumerate(rows) if line.startswith(group) and line != changed)
            with self.subTest(group=group), self.assertRaisesRegex(ValueError, 'observation'):
                storage.compare(rows[:i]+[changed]+rows[i+1:])
        for bad in (rows[:-1], rows+rows[:1], []):
            with self.assertRaisesRegex(ValueError, 'missing or extra'):
                storage.compare(bad)

    def test_multiline_lean_output_does_not_hide_changes(self):
        a, b = storage.PREFIX+'a', storage.PREFIX+'b'
        text = f'@{a} : ∀ x,\n{b} x = True\n{b} : True\n'
        self.assertEqual(storage.statements([a,b], text), {a:f'∀ x, {b} x = True', b:'True'})
        for bad in (text+text, text.splitlines()[0], text.replace(b+' :',a+' :'), 'warning\n'+text):
            with self.assertRaises(ValueError):
                storage.statements([a,b], bad)

    def test_replay_compares_current_kernel_output(self):
        for field in ('grid','statements','dependencies'):
            changed = deepcopy(self.data)
            changed[field] = {}
            with (self.subTest(field=field), patch.object(storage,'inspect',return_value=changed),
                  patch.object(storage,'recorded',return_value=self.data),
                  self.assertRaisesRegex(ValueError, 'replay changed')):
                storage.check_current(Path('.'), '')
