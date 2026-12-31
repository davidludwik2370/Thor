"""Targeted proof handoffs and controls. Release also rebuilds all Lean declarations."""
from copy import deepcopy
import unittest

from verification.practical import hardening_proof as proof


class HardeningProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = proof.recorded()
        cls.rows = list(proof.expected())

    def test_every_handoff_has_a_checked_statement_and_dependencies(self):
        self.assertEqual(len(self.data['claims']), 97)
        self.assertEqual(len(self.data['controls']), 43)
        self.assertEqual(len(self.data['imports']), 15)
        for label in ('Join.admitted', 'Join.exactRead', 'Storage.allBranches',
                      'Storage.noRevival', 'Storage.deferred', 'Storage.relocation',
                      'Summary.custody', 'Summary.moved', 'Summary.exclusive', 'Dispatch.selected',
                      'Dispatch.slice', 'Dispatch.saved', 'Stage.exactHelper',
                      'Stage.whole', 'Cache.entireSound', 'Cache.arbitraryHistory',
                      'Cache.concatenate', 'Edit.sameBytes', 'Edit.remapped',
                      'Edit.invalidated', 'Bridge.afterEdit'):
            key = proof.PREFIX + label
            self.assertTrue(self.data['statements'][key])
            self.assertLessEqual(set(self.data['dependencies'][key]), proof.own.ALLOWED)
        for name in ('crossed', 'cannotMoveTwice', 'staleOnRefusal', 'copied', 'replaced', 'borrowed', 'reversed', 'otherBranch',
                     'absent', 'outside', 'indirect', 'danglingOutside', 'lostRead',
                     'closing', 'overlapping', 'addedEdge', 'failedRead'):
            self.assertIn('Controls.' + name, self.data['controls'])

    def test_unchecked_shortcuts_are_rejected(self):
        for shortcut in ('sorry', 'admit', 'native_decide', 'axiom', 'unsafe'):
            code = proof.sources()
            code['HBridge'] += '\n' + shortcut + '\n'
            with self.subTest(shortcut=shortcut), self.assertRaises(ValueError):
                proof.manifest(code)
        for name in proof.MODULES:
            code = proof.sources()
            del code[name]
            with self.subTest(omitted=name), self.assertRaises(ValueError):
                proof.manifest(code)

    def test_record_cannot_silently_change_the_proposition_or_inputs(self):
        key = proof.PREFIX + 'Bridge.afterEdit'
        for field, name, wrong in (
                ('modules', 'HDispatch', 'changed'), ('imports', 'OwnEffects', 'changed'),
                ('dependencies', key, ['sorryAx']), ('statements', key, 'True'),
                ('claims', key, 'HGrid'), ('grid', 'digest', 'changed')):
            record = deepcopy(self.data)
            record[field][name] = wrong
            with self.subTest(field=field), self.assertRaises(ValueError):
                proof.audit(record, proof.PIN)
        changed = deepcopy(self.data)
        changed['dependencies'][key] = ['sorryAx']
        with self.assertRaises(ValueError):
            proof.audit(changed, proof.fingerprint(changed))

    def test_full_grid_and_independent_sentinels(self):
        self.assertEqual(proof.compare(self.rows), self.data['grid'])
        self.assertEqual(len(self.rows), 6672)
        # Unrelated slot versus stale copy, only one result accounted for,
        # updated table versus saved target, inactive versus reachable failure,
        # missing dependencies, stale nested reads and half-open insertions.
        for row in ('life 3 1', 'life 19 0', 'life 51 1', 'life 195 0',
                    'transfer 43 0', 'transfer 107 1', 'transfer 235 0',
                    'callback 16 0', 'callback 528 1', 'callback 784 0',
                    'stage 1024 1', 'stage 1026 0', 'partial 16 3', 'partial 18 0',
                    'history 0 4', 'history 1 2', 'history 2 0',
                    'edit 143 5 7 [10, 11, 7, 7, 7, 12, 13, 9, 9, 9]'):
            self.assertIn(row, self.rows)

    def test_replay_rejects_lost_duplicated_reordered_or_altered_observations(self):
        for wrong in (self.rows[1:], self.rows + self.rows[:1], self.rows[::-1],
                      [self.rows[1], *self.rows[1:]]):
            with self.assertRaises(ValueError):
                proof.compare(wrong)
        for label in self.data['grid']['counts']:
            wrong = self.rows.copy()
            index = next(i for i,row in enumerate(wrong) if row.startswith(label + ' '))
            wrong[index] += ' changed'
            with self.subTest(group=label), self.assertRaises(ValueError):
                proof.compare(wrong)
