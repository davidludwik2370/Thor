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
        self.assertEqual(len(self.data['claims']), 437)
        self.assertEqual(len(self.data['controls']), 239)
        self.assertEqual(len(self.data['imports']), 16)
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

    def test_mixed_routes_and_cleanup(self):
        for law in ('success','destination','roundTrip','simulation','normal','bypass',
                    'nesting','lifo','scopes','delivered','reachable','exactTable','fromExpression'):
            key = proof.PREFIX + 'Mixed.' + law
            self.assertEqual(self.data['claims'][key], 'HMixed')
            self.assertLessEqual(set(self.data['dependencies'][key]), proof.own.ALLOWED)
        for name in ('wrongLabel','wrongTable','missingTag','lostError','wrongSource',
                     'wrongScope','wrongOrder','sameChannel','skipped','completed'):
            self.assertIn('MixedChecks.' + name, self.data['controls'])
        self.assertEqual(self.data['grid']['counts']['mixed'], 216)
        self.assertIn('mixed 140 189 77 0 1', self.rows)
        self.assertIn('mixed 167 12879 77 1 2', self.rows)
        site = self.rows.index('mixed 194 1238579 77 1 3')
        for changed in ('123879 77 1 3', '1238579 77 1 2', '1238579 1 1 3',
                        '1238579 77 0 3', '1235879 77 1 3', '123857 77 1 3'):
            rows = self.rows.copy()
            rows[site] = 'mixed 194 ' + changed
            with self.subTest(observation=changed), self.assertRaisesRegex(ValueError, 'mixed 194'):
                proof.compare(rows)

    def test_order_laws_and_observable_prefixes(self):
        for law in ('sameRule','preserve','exactResult','stop','call','order','afterFirst',
                    'branch','erased','once','borrowed','returned','unwound','nesting'):
            key = proof.PREFIX + 'Order.' + law
            self.assertEqual(self.data['claims'][key], 'HOrder')
            self.assertLessEqual(set(self.data['dependencies'][key]), proof.own.ALLOWED)
        for name in ('lostEffect','reordered','duplicated','swallowed','wrongSite',
                     'witnessOnly','afterStop','firstHitStillStops','lowMissStillStops'):
            self.assertIn('OrderChecks.' + name,self.data['controls'])
        self.assertEqual(self.data['grid']['counts']['order'],384)
        for row in ('order 192 0 0 8 512378','order 200 2 0 8 512378','order 336 77 3 8 51238'):
            self.assertIn(row,self.rows)

    def test_order_controls_require_the_whole_trace(self):
        site = self.rows.index('order 336 77 3 8 51238')
        for changed in ('0 3 8 51238', '77 2 8 51238', '77 3 1 51238',
                        '77 3 8 51328', '77 3 8 512378', '77 3 8 5123'):
            rows = self.rows.copy()
            rows[site] = 'order 336 ' + changed
            with self.subTest(observation=changed), self.assertRaisesRegex(ValueError, 'order 336'):
                proof.compare(rows)

    def test_budget_proof_requires_real_outcomes_and_exact_coverage(self):
        for name in ('schedule','full','seen','witness','lengthCost','firstWitness','witnessWindow',
                     'exactCover','complete','safe',
                     'noStitch','violation','cutoff','bypassExact','continued','validity','ownership'):
            key = proof.PREFIX + 'Limits.' + name
            self.assertEqual(self.data['claims'][key], 'HLimits')
            self.assertLessEqual(set(self.data['dependencies'][key]), proof.own.ALLOWED)
        for name in ('noWork','pending','partials','firstHit','laterHit','hypothetical',
                     'hidden','absent','beforeCleanup','earlierVisit','laterVisit'):
            self.assertIn('LimitsChecks.' + name,self.data['controls'])

    def test_returns_are_derived_from_transitions(self):
        for name in ('Execution.safePrefix', 'Execution.frame', 'Execution.death',
                     'Execution.retirements', 'Returns.survivors', 'Returns.restore',
                     'Returns.balance', 'Returns.derive', 'Returns.sound',
                     'Linked.selectedPaths', 'Linked.replay', 'Control.returnSnapshot',
                     'Explore.exactRows', 'Explore.frontier', 'Explore.completePaths',
                     'Route.exact', 'Route.refusal', 'Route.accepted', 'Route.replay',
                     'Projection.exact', 'Projection.frame', 'Projection.windowRead',
                     'Growth.shrink', 'Growth.cleared', 'Growth.failed', 'Growth.savedAlias',
                     'Growth.resized', 'Growth.staleForever', 'Alias.shared', 'Alias.retained',
                     'Alias.reloaded', 'Alias.choices', 'Alias.histories',
                     'Alias.inhabited', 'Alias.storageTrace', 'Alias.stillExpired', 'Alias.coverage',
                     'Alias.commonRoom', 'Alias.consumed', 'Alias.batch', 'Alias.reserveLength',
                     'Specialize.solve', 'Specialize.unique', 'Selection.saved', 'Selection.replaced',
                     'Selection.total', 'Selection.collected', 'Selection.refusal', 'Selection.coverage',
                     'CallFrame.actualRead', 'CallFrame.entry', 'CallFrame.position', 'CallFrame.untouched',
                     'CallFrame.restored', 'CallFrame.discharge', 'CallFrame.composed',
                     'Compose.descent', 'Compose.chain', 'Compose.result', 'Compose.coverage', 'Compose.demand', 'Compose.scalarExit'):
            claim = proof.PREFIX + name
            self.assertIn(claim, self.data['statements'])
            self.assertLessEqual(set(self.data['dependencies'][claim]), proof.own.ALLOWED)
        for name in ('wrongLayout', 'scalarHole', 'reused', 'lost', 'replacement',
                     'staleAfterMove', 'passBorrow', 'longChain', 'secondRequired',
                     'tooShort', 'badStop', 'badReturn', 'narrowCall', 'wrongInstance'):
            self.assertIn('ComposeChecks.' + name, self.data['controls'])
        # Require the disposition to be a conclusion. Merely projecting it
        # from an accepted dispatch record would miss fabricated receipts.
        for name in ('Returns.derive', 'Returns.balance'):
            statement = self.data['statements'][proof.PREFIX + name]
            premises, conclusion = statement.rsplit(' → ', 1)
            self.assertIn('Summary.paid', conclusion)
            for circular in ('Summary.paid', 'Dispatch.acceptable', 'Returns.Sound'):
                self.assertNotIn(circular, premises)
        for name in ('inventedReceipt', 'lateDeath', 'lateRebind', 'staleStop', 'missingArm',
                     'nilArm', 'lostLocal', 'lostSuccessor', 'oldAlias', 'splitExits',
                     'splitLeak', 'order', 'reusedCell', 'bothForwarded', 'bothReleased',
                     'duplicateSource', 'lostSecond', 'staleSecond', 'scalarBorrow',
                     'validEntry', 'verifiedSplit', 'cachedSplit', 'changedExit', 'missingRead'):
            self.assertIn('ReturnChecks.' + name, self.data['controls'])

    def test_handoff_matrix_distinguishes_aliases_order_and_stop(self):
        cases = {int(i): int(result) for row in self.rows
                 for group, i, result in [row.split()[:3]] if group == 'handoff'}
        self.assertEqual(set(cases), set(range(1024)))
        self.assertEqual(sum(cases.values()), 56)
        for keep in (1, 2):
            for rebind in (0, 8):
                valid = keep | rebind
                self.assertEqual(cases[valid], 1)
                self.assertEqual(cases[valid ^ 1], 0)  # deferred drop kills result
                self.assertEqual(cases[valid | 4], 0)  # reversed order
                self.assertEqual(cases[valid | 512], 0)  # other prefix consumes borrow
                for mode in range(8):
                    case = valid | (mode << 6)
                    self.assertEqual(cases[case], int(mode in (0, 1, 5, 6)))
                    self.assertEqual(cases[case | 16], int(mode in (5, 6)))
                    self.assertEqual(cases[case | 16 | 32], cases[case])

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
        self.assertEqual(len(self.rows), 11082)
        # Unrelated slot versus stale copy, only one result accounted for,
        # updated table versus saved target, inactive versus reachable failure,
        # missing dependencies, stale nested reads and half-open insertions.
        for row in ('limit 0 0', 'limit 304 1', 'limit 303 2', 'limit 308 0',
                    'limit 448 1', 'bypass 7 0', 'bypass 15 0', 'bypass 23 1', 'bypass 503 1',
                    'compose 0 2 [4, 5] 1', 'compose 1 2 [4, 5] 0', 'compose 2 2 [4, 5] 1',
                    'compose 80 2 [5, 4] 1', 'compose 140 2 [5, 4] 1',
                    'compose 320 2 [4] 1', 'compose 479 3 [5] 0',
                    'dispatch 0 0,1:int true', 'dispatch 2 0,1:int false',
                    'dispatch 35 0:i32,1:i32:i32 false', 'dispatch 108 0 true', 'life 3 1', 'life 19 0', 'life 51 1', 'life 195 0',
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
