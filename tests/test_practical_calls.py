"""Check the pinned Stage 4 evidence. Release replays Lean independently."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import unittest
from unittest.mock import patch

from verification.practical import call_proof as proof


class CallProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = proof.recorded()
        cls.sources = proof.read_sources()

    def test_boundary(self):
        data = self.data
        self.assertEqual(len(data['modules']), 24)
        self.assertEqual(len(data['claims']), 101)
        self.assertEqual(sum(m.endswith('Checks') for m in data['claims'].values()), 15)
        self.assertEqual(len(data['guards']), 24)
        self.assertEqual(data['grid'], {'targets': 512, 'payment': 256, 'input': 64,
                                        'recursive': 128, 'ranges': 1296})
        self.assertEqual(len(data['handoffs']), 34)
        self.assertEqual(len({k.split('/')[0] for k in data['handoffs']}), 27)
        self.assertEqual({k for k, v in data['handoffs'].items() if v['classification'] == 'D4'},
                         {'call-default/interaction', 'fn-callback/extent', 'fn-specialize/interaction'})
        main = proof.load(proof.phase.HERE/'production-inventory.json')
        self.assertFalse(main['proved'])
        self.assertEqual(len(main['open_proofs']), 28)

    def test_dependencies(self):
        for name in ('Targets.every', 'Targets.sufficient', 'Binding.nilGuard', 'Binding.nested',
                     'SourceLink.generic', 'Graph.assembled', 'Activation.valid', 'Join.enters',
                     'Dispatch.access', 'Dispatch.transfer', 'Resume.remaining', 'Contracts.recorded',
                     'Contracts.actual', 'Join.agreement', 'Stack.returns', 'Table.safe',
                     'Cycle.noOldAlias', 'Cycle.consumed', 'Recursive.arbitraryDepth',
                     'Rules.uncharged', 'Pool.completion', 'Pool.settled', 'Batch.drain',
                     'Ledger.carried', 'Ledger.exactEntry'):
            full = proof.PREFIX + name
            self.assertTrue(self.data['statements'][full])
            self.assertLessEqual(set(self.data['dependencies'][full]), proof.own.ALLOWED)
        for key, contents in [('dependencies', ['sorryAx']), ('claims', 'CallExampleChecks'),
                              ('statements', 'True')]:
            other = deepcopy(self.data)
            other[key][proof.PREFIX+'Dispatch.transfer'] = contents
            with self.subTest(field=key), self.assertRaises(ValueError):
                proof.audit(other, proof.PIN)

    def test_handoffs(self):
        text = proof.DOC.read_text()
        row = next(s for s in text.splitlines() if 'fn-result/interaction' in s and s.startswith('| '))
        names, controls, guards = proof.storage.declarations(self.sources, proof.PREFIX, 'CallGrid')
        for change in ('', row+'\n'+row, row.replace('P4', 'L4'),
                       row.replace('Dispatch.transfer', 'FalseClaim'),
                       row.replace('Dispatch.transfer', 'Example.reaches'),
                       row.replace('Example.observed', 'Dispatch.access')):
            self.assertNotEqual(change, row)
            with self.subTest(change=change), self.assertRaises(ValueError):
                proof.storage.routes(text.replace(row, change), proof.inventory(), names,
                                     controls.union(guards), prefix=proof.PREFIX)

    def test_source_controls_and_dependencies_are_pinned(self):
        for mod, text, replacement in [
                ('CallGraph', '| [r] => some r', '| r::_ => some r'),
                ('CallTargets', '| .unknown => false', '| .unknown => true'),
                ('CallScan', '| 0,_ => false', '| 0,_ => true'),
                ('CallDispatch', '&& v.ty == "owner"', ''),
                ('CallResume', ' ++ k.pending', ''),
                ('CallLedger', 'ledger entry [] events', 'ledger entry [] []'),
                ('CallStack', '| .gap => False', '| .gap => True'),
                ('CallTable', 'rows.all fun child', 'rows.any fun child'),
                ('CallContracts', 'r.target == k', 'true'),
                ('CallContracts', 'continuous f.after f.later', 'true'),
                ('CallPool', 'guard (task j req ∈ s.active)', 'guard true'),
                ('CallBatch', 'guard (j ∉ s.2.map Prod.fst)', 'guard true'),
                ('CallJoin', 'theorem enters', 'axiom enters'),
                ('CallExampleChecks', 'by decide +kernel', 'by sorry'),
                ('CallWorkerChecks', '-- correlation', '-- missing label'),
                ('CallContractChecks', 'decide +kernel', 'native_decide'),
                ('CallGrid', 'for i in [:128]', 'for i in [:64]')]:
            changed = self.sources.copy()
            changed[mod] = changed[mod].replace(text, replacement, 1)
            self.assertIn(text, self.sources[mod], mod)
            with self.subTest(module=mod), patch.object(proof, 'read_sources', return_value=changed):
                with self.assertRaises(ValueError):
                    proof.audit(self.data, proof.PIN)
        with patch.object(proof.cleanup, 'recorded', side_effect=ValueError('stage 3 input')):
            with self.assertRaisesRegex(ValueError, 'stage 3 input'):
                proof.recorded()

    def test_matrix(self):
        rows = list(proof.expected())
        self.assertEqual(len(set(rows)), 2256)
        positives = Counter(row.split()[0] for row in rows if row.endswith(' true'))
        self.assertEqual(positives, {'targets': 312, 'payment': 38, 'input': 11,
                                     'recursive': 1, 'ranges': 286})
        for known in ['targets 8 true', 'targets 9 false', 'targets 35 false', 'targets 99 true',
                      'payment 1 33 true', 'payment 2 33 false', 'payment 2 34 true',
                      'input 1 true', 'input 5 false', 'input 6 false', 'input 17 false',
                      'recursive 15 true', 'recursive 14 false', 'recursive 47 false',
                      'ranges 0 2 2 4 true', 'ranges 0 3 2 4 false', 'ranges 1 4 2 2 true']:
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
        for field in ('dependencies','statements','handoffs','guards','grid','cleanup'):
            other = deepcopy(self.data)
            del other[field]
            with (self.subTest(field=field), patch.object(proof,'inspect',return_value=other),
                  patch.object(proof,'recorded',return_value=self.data),
                  self.assertRaisesRegex(ValueError, 'replay changed')):
                proof.check_current(Path('.'), '')
