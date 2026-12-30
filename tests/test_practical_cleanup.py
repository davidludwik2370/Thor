"""Check the pinned Stage 3 evidence. Release replays Lean independently."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import unittest
from unittest.mock import patch

from verification.practical import cleanup_proof as proof


class CleanupProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = proof.recorded()
        cls.sources = proof.read_sources()

    def test_boundary(self):
        data = self.data
        self.assertEqual(len(data['modules']), 29)
        self.assertEqual(len(data['claims']), 114)
        self.assertEqual(sum(m.endswith('Checks') for m in data['claims'].values()), 9)
        self.assertEqual(len(data['guards']), 25)
        self.assertEqual(data['grid'], {'branch': 1024, 'delayed': 32, 'index': 864, 'rotation': 64})
        self.assertEqual(len(data['handoffs']), 39)
        self.assertEqual(len({k.split('/')[0] for k in data['handoffs']}), 30)
        self.assertEqual(data['handoffs']['fn-named/interaction']['classification'], 'D3')
        main = proof.load(proof.phase.HERE/'production-inventory.json')
        self.assertFalse(main['proved'])
        self.assertEqual(len(main['open_proofs']), 28)

    def test_dependencies(self):
        for name in ('Publication.inventory', 'Settlement.exactlyOnce', 'Review.pureBody',
                     'Rows.construction', 'Rows.conditional', 'Handoff.installed', 'Handoff.owned',
                     'Program.component', 'Retained.disposal', 'Custody.edited', 'LoopChecks.opposite'):
            full = proof.PREFIX + name
            self.assertTrue(self.data['statements'][full])
            self.assertLessEqual(set(self.data['dependencies'][full]), proof.own.ALLOWED)
        for key, contents in [('dependencies', ['sorryAx']), ('claims', 'CleanupCaseChecks'),
                              ('statements', 'True')]:
            other = deepcopy(self.data)
            other[key][proof.PREFIX+'Settlement.exactlyOnce'] = contents
            with self.subTest(field=key), self.assertRaises(ValueError):
                proof.audit(other, proof.PIN)

    def test_handoffs(self):
        text = proof.DOC.read_text()
        row = next(s for s in text.splitlines() if 'eval-exit/interaction' in s and s.startswith('| '))
        names, controls, guards = proof.storage.declarations(self.sources, proof.PREFIX, 'CleanupGrid')
        for change in ('', row+'\n'+row, row.replace('P3', 'L3'),
                       row.replace('Witness.both', 'FalseClaim'),
                       row.replace('Witness.both', 'Cases.accepts'),
                       row.replace('LoopChecks.opposite', 'Review.returned')):
            self.assertNotEqual(change, row)
            with self.subTest(change=change), self.assertRaises(ValueError):
                proof.storage.routes(text.replace(row, change), proof.inventory(), names,
                                     controls.union(guards), prefix=proof.PREFIX)

    def test_source_controls_and_dependencies_are_pinned(self):
        for mod, text, replacement in [
                ('CleanupReview', '(!p.fork q.2 ||', '(true ||'),
                ('CleanupReview', 'localEffect initial (event p q e).1', 'true'),
                ('CleanupReview', '| 0,_,_ => false', '| 0,_,_ => true'),
                ('CleanupFrame', 'settles xs c.links', 'true'),
                ('CleanupSettlement', 'theorem exactlyOnce', 'axiom exactlyOnce'),
                ('CleanupCaseChecks', 'by decide +kernel', 'by sorry'),
                ('CleanupExitChecks', '-- trap', '-- unlabeled control'),
                ('CleanupLoopChecks', 'decide +kernel', 'native_decide'),
                ('CleanupGrid', 'for y in [:32]', 'for y in [:16]')]:
            changed = self.sources.copy()
            changed[mod] = changed[mod].replace(text, replacement, 1)
            self.assertNotEqual(changed, self.sources, mod)
            with self.subTest(module=mod), patch.object(proof, 'read_sources', return_value=changed):
                with self.assertRaises(ValueError):
                    proof.audit(self.data, proof.PIN)
        with patch.object(proof.storage, 'recorded', side_effect=ValueError('stage 2 input')):
            with self.assertRaisesRegex(ValueError, 'stage 2 input'):
                proof.recorded()

    def test_matrix(self):
        rows = list(proof.expected())
        self.assertEqual(len(set(rows)), 1984)
        positives = Counter(row.split()[0] for row in rows if row.endswith(' true'))
        self.assertEqual(positives, {'branch': 64, 'index': 66, 'delayed': 8, 'rotation': 22})
        for known in ['index 2 2 2 1 true', 'index 2 2 2 2 false', 'index 2 2 3 1 false',
                      'delayed 10 true', 'delayed 26 false', 'rotation 0 true',
                      'rotation 1 false', 'rotation 30 false']:
            self.assertIn(known, rows)
        for group in positives:
            for outcome in ['true', 'false']:
                i = next(i for i, row in enumerate(rows)
                         if row.startswith(group) and row.endswith(outcome))
                altered = rows.copy()
                altered[i] = altered[i].replace(outcome, 'false' if outcome == 'true' else 'true')
                with self.subTest(row=i), self.assertRaisesRegex(ValueError, 'observation'):
                    proof.compare(altered)
        for missing in [rows[:-1], rows+rows[:1], []]:
            with self.assertRaisesRegex(ValueError, 'missing or extra'):
                proof.compare(missing)
        with self.assertRaisesRegex(ValueError, 'observation'):
            proof.compare([rows[1], rows[0], *rows[2:]])

    def test_release_replay_cannot_substitute_old_evidence(self):
        for field in ('dependencies','statements','handoffs','guards','grid','storage'):
            other = deepcopy(self.data)
            del other[field]
            with (self.subTest(field=field), patch.object(proof,'inspect',return_value=other),
                  patch.object(proof,'recorded',return_value=self.data),
                  self.assertRaisesRegex(ValueError, 'replay changed')):
                proof.check_current(Path('.'), '')
