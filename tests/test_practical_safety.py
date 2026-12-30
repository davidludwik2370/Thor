"""Offline regression checks. The release gate additionally invokes the Lean kernel."""
from copy import deepcopy
import unittest

from verification.practical import safety_proof as proof


class CompositionalMemory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = proof.recorded()
        cls.sources = proof.read_sources()

    def test_checked_functions(self):
        for name in ('Image.exactArgs', 'Image.edge', 'Image.live', 'Image.keep', 'Image.projection',
                     'Entry.throughBody', 'Entry.throughReturn', 'Entry.reader',
                     'Cells.sound', 'Cells.overwritten', 'Cells.everyRead', 'Cells.invalidated',
                     'Install.storedEdge', 'Install.namedChild', 'Install.hidden',
                     'Debt.imported', 'Debt.exit', 'Stack.guarded', 'Stack.summary', 'Stack.safe',
                     'Finite.closed', 'Checked.safety', 'DepthChecks.anyDepth', 'DepthChecks.terminates'):
            full = proof.PREFIX + name
            self.assertTrue(self.data['statements'][full])
            self.assertLessEqual(set(self.data['dependencies'][full]), proof.own.ALLOWED)
        self.assertEqual(self.data['grid']['nested'], 64)
        self.assertEqual(self.data['grid']['choices'], 324)
        self.assertIn('NestedChecks.unseen', self.data['guards'])
        self.assertIn('StackChecks.omitted', self.data['guards'])

    def test_changed_claims_cannot_reuse_the_record(self):
        for field, value in [('dependencies', ['sorryAx']), ('statements', 'True'),
                             ('claims', 'MsDepthChecks')]:
            other = deepcopy(self.data)
            other[field][proof.PREFIX+'Checked.safety'] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                proof.audit(other, proof.PIN)
        for bad in ('sorry', 'axiom', 'admit', 'native_decide'):
            changed = dict(self.sources)
            changed['MsChecked'] += '\ntheorem wrong : False := by ' + bad + '\n'
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                proof.manifest(changed)

    def test_short_reordered_or_inverted_grid(self):
        rows = list(proof.expected())
        for broken in (rows[1:], rows + rows[:1], rows[::-1],
                       ['nested 0 false', *rows[1:]], ['nested 1 true', *rows[1:]]):
            with self.assertRaises(ValueError):
                proof.compare(broken)

    def test_project_obligations(self):
        for name in ('Inspect.arena', 'Inspect.sold', 'Table.original', 'Table.detached',
                     'Table.insertCoverage', 'Table.inspected', 'Table.shared', 'Table.distinct',
                     'Growth.oldAlias', 'Growth.disjoint', 'Growth.unpack', 'Lift.returned',
                     'Lift.allows', 'Cut.allIterations', 'Cut.joined', 'Fragment.late',
                     'Fragment.summary', 'Methods.arms', 'Methods.allRoutes', 'Methods.independent'):
            self.assertTrue(self.data['statements'][proof.PREFIX + name])
        for key in ('StorageChecks.snapshots', 'FragmentChecks.loopScope', 'MethodChecks.staleResult',
                    'MethodChecks.domain', 'MethodChecks.completeAlternatives'):
            self.assertIn(key, self.data['guards'])
        for family in ('exit', 'table'):
            self.assertEqual(self.data['grid'][family], 32)
            rows = list(proof.expected())
            i = next(i for i, s in enumerate(rows) if s.startswith(family) and s.endswith('false'))
            rows[i] = rows[i].replace('false', 'true')
            with self.assertRaises(ValueError):
                proof.compare(rows)

    def test_production_routes_and_limits(self):
        # A change here calls for reviewing the route inventory. This is
        # an accounting check, separate from the proof about resolved states.
        import re
        root = proof.phase.ROOT / 'rust' / 'src'
        decision = (root / 'memory_decision.rs').read_text().split('enum Kind')[0]
        rows = re.findall(r'\(([a-z, ]+)\) => "([a-z]+)"', decision)
        self.assertEqual(len(rows), 16)
        self.assertEqual({k for k, v in rows if v == 'safe'}, {
            'true, false, true, false', 'true, false, false, true', 'true, false, true, true'})
        verdict = (root / 'memory_verdict.rs').read_text()
        self.assertEqual(re.findall(r'report\.verdict\s*=(?!=)\s*([^;]+);', verdict),
                         ['decision::verdict(closed_start && verified, witness, complete, alternative)'])
        self.assertEqual(verdict.count('alternative = true;'), 2)
        self.assertIn('complete = !alternative && pending.is_empty() && report.trace.is_empty()', verdict)
        scalar = (root / 'memory_scalar.rs').read_text().split('pub(super) fn main(')[1].split('\n}')[0]
        self.assertEqual(re.findall(r'(?:check\.|ownership::)(\w+)\(', scalar),
                         ['clone_graph', 'closed_partition', 'stmt', 'verify', 'finish_numbers'])
        limits = verdict + (root / 'memory_values.rs').read_text()
        for key, value in [('EXECUTIONS', 32), ('EXECUTION_STEPS', 16384),
                           ('WORK_LIMIT', 4096), ('NESTING_LIMIT', 80)]:
            match = re.search(rf'const {key}: usize = ([\d_]+);', limits)
            self.assertEqual(int(match.group(1)), value)

    def test_cross_model_cases(self):
        cross = proof.cross
        cases = list(cross.scenarios())
        self.assertEqual(self.data['grid']['mixed'], len(cases))
        self.assertEqual(len(cases), 4358)
        self.assertEqual(len(set(map(cross.packet, cases))), len(cases))
        self.assertEqual(len({p.source for s in cases for p in s.entries()}), 3 * len(cases))
        for name in ('Mirror.covered', 'Fault.reached', 'Fault.impossible'):
            self.assertTrue(self.data['statements'][proof.PREFIX + name])
        self.assertIn('MirrorChecks.widths', self.data['guards'])
        self.assertIn('MirrorChecks.badTag', self.data['guards'])
        first = next(cross.mixed.scenarios(*cross.EXTRA))
        self.assertEqual(cross.packet(first), '2 0 0 0 7 19 51 99 31 4')
        self.assertEqual(list(cross.expected([first])), ['mixed 0 22 read'])
        from dataclasses import replace
        for bad in (replace(first, reader='missing'), replace(first, shape='unknown'),
                    replace(first, actions=[replace(first.actions[0], offset=3)])):
            with self.assertRaises(ValueError):
                cross.packet(bad)

    def test_cross_rejects_bad_answers(self):
        cross = proof.cross
        first = next(cross.mixed.scenarios(*cross.EXTRA))
        plan = first.entries()
        def row(index, command, result, trace=(), errors=()):
            return dict(name=plan[index].name, expected='invalid' if plan[index].fault else 'valid',
                        command=command, result=result, trace=trace, errors=errors, reason='')
        errors = [['thor/fn-safety', 36, 'invalid read']]
        rows = [row(0, 'vet', 'safe'), row(1, 'vet', 'unsafe', [3, 36]),
                row(2, 'transpile', 'refused', errors=errors), row(2, 'vet', 'refused', errors=errors)]
        cross.check_production(plan, rows)
        for index, patch in ((0, dict(result='unsafe', trace=[36])),
                             (1, dict(result='safe', trace=[])),
                             (1, dict(result='undetermined', trace=[], reason='incomplete')),
                             (1, dict(trace=[3, 35])), (1, dict(trace=[])),
                             (2, dict(result='accepted', errors=[])), (3, dict(command='transpile')),
                             (3, dict(errors=[['thor/fn-safety', 35, 'wrong line']]))):
            changed = deepcopy(rows)
            changed[index].update(patch)
            with self.subTest(index=index, patch=patch), self.assertRaises(ValueError):
                cross.check_production(plan, changed)
        for bad in (rows[1:], rows[:-1], rows[::-1], rows + [rows[0]]):
            with self.assertRaises(ValueError):
                cross.check_production(plan, bad)

    def test_all_products_have_a_model(self):
        from collections import Counter
        from verification.practical import memory_products as p
        cross = proof.cross
        cases = list(cross.container_cases())
        self.assertEqual(self.data['grid']['containers'], 5760)
        self.assertEqual(Counter(words.split()[0] for words, _, _ in cases),
                         dict(zip('0123456789', (768, 384, 144, 288, 960, 768, 768, 768, 576, 336))))
        expected = Counter(proof.digest(entry.source.encode()) for group in
                           (p.round_one, p.round_two, p.round_three) for entry in group())
        self.assertEqual(Counter(d for _, _, sources in cases for d in sources), expected)
        paths = [o for _, paths, _ in cases for o in paths]
        self.assertEqual(len(paths), 11520)
        self.assertTrue(any(o.fault for o in paths))
        self.assertFalse(any(o.outstanding for o in paths))
        self.assertNotIn('gap', ' '.join(cross.container_rows()))

    def test_altered_model_observations(self):
        rows = list(proof.expected())
        for family in ('mixed', 'containers'):
            i = next(i for i, s in enumerate(rows) if s.startswith(family) and 'read' in s)
            for wrong in ('0', 'release', 'gap'):
                altered = rows.copy()
                altered[i] = rows[i].replace('read', wrong, 1)
                with self.assertRaises(ValueError):
                    proof.compare(altered)

    def test_lowering_composition(self):
        for name in ('Buffers.bounds', 'Buffers.cloned', 'Buffers.distinct', 'Buffers.expired',
                     'Relocation.commute', 'Relocation.oldViews', 'Unwind.exit', 'Unwind.lowered',
                     'Helpers.simultaneous', 'Helpers.staged', 'Dispatch.exactTargets',
                     'Dispatch.guarded', 'Staged.build', 'Staged.packed', 'Target.observed',
                     'Target.covered', 'Target.one', 'Target.transfer', 'Target.safeReport',
                     'Chain.protectedNil', 'Bundle.installed', 'Chain.segment',
                     'Chain.entering', 'Chain.results', 'Chain.attempts', 'Assurance.prefixSafe',
                     'Assurance.exitSafe', 'Assurance.stagedTwice', 'LowerChecks.recursive',
                     'LowerChecks.delivery', 'LowerChecks.throughReplay', 'LowerChecks.captured'):
            key = proof.PREFIX + name
            self.assertTrue(self.data['statements'][key])
            self.assertLessEqual(set(self.data['dependencies'][key]), proof.own.ALLOWED)
        for tag in ('loweredCopy', 'loweredGrowth', 'loweredReplay', 'exitModes'):
            self.assertIn('LowerChecks.' + tag, self.data['guards'])

    def test_reordered_cleanup_and_frozen_results(self):
        rows = list(proof.expected())
        self.assertEqual(self.data['grid']['lowered'], 128)
        for mask, answer, changed in ((65, '2', 1), (69, '2', 71), (73, 'stale', 65),
                                      (121, 'fault', 89), (71, '1', 69)):
            with self.subTest(mask=mask):
                index = rows.index(f'lowered {mask} {answer}')
                wrong = rows.copy()
                wrong[index] = f'lowered {mask} {proof.observed_exit(changed)}'
                with self.assertRaises(ValueError):
                    proof.compare(wrong)
