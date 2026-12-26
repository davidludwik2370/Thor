"""Accounting failures must remain visible even when other tests pass."""
import io
import unittest
from unittest.mock import patch

from . import batch, interactions, measure, modes, suite
from tools import translation_gate as gate
from verification.phase3 import definition_audit


class Outcomes(unittest.TestCase):
    def setUp(self):
        self.roster = dict(selected=['nested','second'], archived=[dict(test='old')])
        self.packet = dict(**self.roster, mode='native', success=True, tests=2, skipped=[], failures=[],
                           errors=[], test_seconds=dict(nested=0, second=0),
                           outcomes=dict(nested='passed', second='passed'))

    def test_direct_evidence_required(self):
        got = measure.test_outcomes(self.packet,self.roster)
        self.assertEqual(got['nested'], 'passed')
        for edit in [dict(aborted=True),dict(mode='reference'),dict(selected=['second']*2),dict(archived=[]),
                     dict(test_seconds={'nested':1}),dict(tests=3),dict(outcomes={'second':'passed'}),
                     dict(errors=[dict(test='setUpClass (nested)')]),dict(success=False),
                     dict(failures=[dict(test='nested (index=2)')]),dict(skipped=[dict(test='second')])]:
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                measure.test_outcomes(dict(self.packet,**edit),self.roster)

    def test_preserve_skips_and_nested_failures(self):
        pkt = dict(self.packet,success=False,outcomes={'nested':'failed','second':'skipped'},
                   skipped=[dict(test='second (i=1)')],failures=[dict(test='nested (i=3)')])
        result = measure.test_outcomes(pkt,self.roster)
        summary = measure.totals(['nested','nested','second'],result)
        self.assertEqual(summary,dict(total=2,failed=1,skipped=1))

    def test_actual_result_callbacks(self):
        class Fixture(unittest.TestCase):
            def test_pass(self):
                pass

            def test_skip(self):
                with self.subTest(i=1):
                    self.skipTest('intentional')
                with self.subTest(i=2):
                    pass

            def test_partial(self):
                with self.subTest(i=1):
                    self.skipTest('intentional')
                with self.subTest(i=2):
                    self.fail('intentional')

            @unittest.expectedFailure
            def test_known(self):
                self.fail('intentional')

        with patch.object(suite.Results,'outcomes',{}):
            runner = unittest.TextTestRunner(stream=io.StringIO(), resultclass=suite.Results)
            result = runner.run(unittest.defaultTestLoader.loadTestsFromTestCase(Fixture))
            actual = {key.split('.')[-1]:v for key,v in result.outcomes.items()}
        self.assertEqual(actual,dict(test_pass='passed',test_skip='skipped',
                                    test_partial='failed',test_known='expected-failure'))

    def test_disjoint_shards_only(self):
        packet = dict(self.packet, compiler='a',floor='b',seconds=1)
        with self.assertRaises(ValueError):
            batch.merge([packet,packet])
        with self.assertRaisesRegex(ValueError,'incomplete'):
            batch.merge([dict(packet,aborted=True)])
        for key in ('compiler','floor','mode'):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError,'inconsistent'):
                batch.merge([packet,dict(packet,**{key:'different'})])

    def test_sharding_keeps_modules_together(self):
        names = [f'tests.test_{m}.C.{i}' for i in range(4) for m in ['translation_a','b','c','d']]
        chunks = batch.split(dict(selected=names,archived=[dict(test='tests.test_c.C.extra')]),3)
        ids = [n for chunk in chunks for n in chunk]
        self.assertCountEqual(ids,names+['tests.test_c.C.extra'])
        self.assertEqual(sum(any('test_c.' in n for n in chunk) for chunk in chunks),1)

    def test_rerun_must_preserve_all_siblings_and_history(self):
        a,b,c = 'tests.m.C.a','tests.m.D.b','tests.other.C.c'
        def packet(outcomes):
            return dict(self.packet,compiler='build',floor='inventory',selected=list(outcomes),
                        archived=[],tests=len(outcomes),test_seconds=dict.fromkeys(outcomes,1),
                        outcomes=outcomes,success='failed' not in outcomes.values())
        initial = packet({a:'failed',b:'passed',c:'passed'})
        repeat = packet({a:'passed',b:'failed'})
        rows, first = measure.reconcile(initial,initial,repeat)
        self.assertEqual(first,{a:'failed',b:'passed'})
        self.assertEqual(rows,{a:'passed',b:'failed',c:'passed'})
        self.assertEqual(initial['outcomes'][a],'failed')
        for invalid in [packet({a:'passed'}),packet({a:'passed',b:'passed',c:'passed'}),
                        dict(repeat,compiler='new'),dict(repeat,floor='changed')]:
            with self.assertRaises(ValueError):
                measure.reconcile(initial,initial,invalid)

    def test_kernel_comparison_families_are_distinct_and_nonempty(self):
        rows = ['All 3 '+key+' agree with Lean.' for key in [
            'three-way verdicts','ownership samples','cleanup samples','composition cases','worker cases']]
        results = measure.comparisons(['other line',*rows])
        self.assertEqual(results, rows)
        for invalid in [rows[:-1],rows[1:]+[rows[1]],rows[:-1]+['All 0 worker cases agree with Lean.']]:
            with self.assertRaises(ValueError):
                measure.comparisons(invalid)

    def test_statement_changes_cannot_reuse_an_old_signature(self):
        manifest = measure.check_vet_proof.correspondence
        data = {'interfaces': {'I': {'modules': ['M']}}}
        theorem = dict(module='M',private=False,signature='statement',binders=[],references=[])
        packet = dict(theorem={'M.example':theorem}, structure={})
        signed = measure.check_vet_proof.premise_index(packet,data)
        packet['signatures'] = signed
        sources = {manifest.SIGNATURES:signed, manifest.LEDGER:data}
        report = dict(theorems=['M.example'])
        with patch.object(gate,'load',side_effect=sources.__getitem__):
            result = measure.proofs(packet,report)
            self.assertEqual(result['declarations'],1)
            theorem['signature']='different'
            with self.assertRaisesRegex(ValueError,'kernel signatures'):
                measure.proofs(packet,report)


class Matrix(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = gate.inventory()
        cls.audit = definition_audit.audit(cls.report)
        cls.config = cls.audit['configurations']
        cls.floor = gate.reviewed(cls.report,gate.projects())
        cls.roster = batch.lists(cls.floor)
        cls.catalog = interactions.catalogue(cls.audit,cls.roster['selected'])
        src, cls.expected = modes.programs()
        cls.cells = {}
        for cmd, profile, policy, h in modes.cells(cls.config):
            row = dict(status='passed',syntax_hits=int(h=='warm'))
            if cmd=='vet':
                if profile=='release':
                    row = dict(status='unsupported',exit=2,reason='vet rejects -o')
                else:
                    row['verdict'] = 'undetermined' if profile=='unchecked' else 'safe'
            cls.cells['/'.join((cmd,profile,policy,h))] = row
        cls.matrix = dict(cells=cls.cells,compiler='f'*64,host='darwin_arm64',
                          plan=gate.fingerprint([cls.config,src,cls.expected]))

    def counts(self,cells):
        return measure.matrix_counts(dict(self.matrix,cells=cells),self.config,self.audit['rules'])

    def test_fixed_denominators(self):
        result = self.counts(self.cells)
        self.assertEqual(len(result['unrun_targets']),5)
        self.assertEqual(result['traces'],dict(passed=17280,excluded=360))
        self.assertEqual(result['verdicts'],dict(safe=24,undetermined=8))
        self.assertEqual(result['commands']['vet'],dict(passed=32,unsupported=8))
        self.assertEqual(len(result['pairs']),48)
        self.assertEqual(result['pairs']['array/format']['passed'],9*40)
        self.assertEqual(result['by_rule']['index-sequence']['run/debug/normal/cold']['passed'],13*9)
        self.assertEqual(result['by_family']['choice']['run/debug/normal/cold']['passed'],48*9)
        self.assertNotIn('parallel-map',result['by_family'])
        self.assertEqual(result['histories']['vet'],dict(pairs=16,more_hits=16))
        equal = dict(self.cells)
        key = 'build/release/aggressive/warm'
        equal[key] = dict(equal[key],syntax_hits=0)
        revised = self.counts(equal)
        self.assertEqual(revised['histories']['build'],dict(pairs=20,more_hits=19))
        self.assertEqual(revised['commands']['build'],dict(passed=40))

    def test_trace_observes_order_and_count(self):
        expected = {'a':'7|1,2,','b':'7|3,'}
        wrong = modes.differences(expected,'7|2,1,\n7|3,\n')
        self.assertEqual(wrong,['a'])
        with self.assertRaisesRegex(ValueError,'trace lines'):
            modes.differences(expected,'7|1,2,\n')

    def test_mode_and_history_cannot_disappear(self):
        key = 'run/checked/normal/warm'
        changed = self.cells.copy()
        changed.pop(key)
        with self.assertRaisesRegex(ValueError,'mode cell'):
            self.counts(changed)
        for name, edit in [(key,dict(status='unsupported')), (key,dict(status='passed',syntax_hits=0,mismatches=['x'])),
                          ('vet/release/required/cold',dict(status='passed',syntax_hits=0,verdict='safe')),
                          ('vet/unchecked/normal/cold',dict(status='passed',syntax_hits=0,verdict='safe')),
                          ('vet/checked/normal/warm',dict(status='passed',syntax_hits=0,verdict='unknown'))]:
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.counts({**self.cells,name:edit})

    def test_failures_do_not_vanish_in_other_modes(self):
        bad = 'array/format/2/1'
        result = self.counts({**self.cells,'run/checked/normal/cold':dict(status='failed',mismatches=[bad]),
                              'run/debug/normal/cold':dict(status='skipped')})
        self.assertEqual(result['traces'],dict(passed=17280-433,failed=1,skipped=432,excluded=360))
        self.assertEqual(result['pairs']['array/format']['failed'],1)
        self.assertEqual(result['pairs']['format/array']['failed'],0)
        with self.assertRaises(ValueError):
            self.counts({**self.cells,'run/checked/normal/cold':dict(status='failed',mismatches=[bad,bad])})

    def test_discovery_and_citations_are_not_results(self):
        untouched = dict.fromkeys(self.roster['selected'],'not-run')
        view = measure.coverage(self.report,self.audit,self.catalog,dict(matrix=self.matrix,tests=untouched))
        self.assertFalse(view['production_claim'])
        self.assertEqual(sum(r['tested'] for r in view['families'].values()),0)
        self.assertEqual(sum(r['open'] for r in view['families'].values()),189)
        self.assertEqual(len(view['contexts']),332)
        self.assertEqual(len(view['rules']),94)
        self.assertEqual(len(view['families']),41)
        self.assertEqual({view['rules'][k]['family'] for e in self.catalog.values() for k in e['rules']},
                         set(view['families']))
        self.assertEqual({e['status'] for e in view['interactions'].values()},{'not-run'})
        self.assertTrue(any(r['common_tests'] and not r['examples'] for r in view['contexts'].values()))
        self.assertEqual({v['area'] for v in self.catalog.values()},set(view['formal_joins']))
        self.assertTrue(all('passed' not in v['results'] for v in view['contexts'].values()))
        self.assertEqual(sum(bool(v['typed_domain']) for v in view['rules'].values()),17)
        self.assertEqual(sum(len(v['replays']) for v in view['rules'].values()),294)
        for row in view['rules'].values():
            self.assertEqual(set(row['scopes']), set(row['proved']) | set(row['open']))
            self.assertTrue(all(row['scopes'][k]['model'] for k in row['proved']))
            self.assertFalse(any(row['scopes'][k]['model'] for k in row['open']))

    def test_joint_registration_needs_real_names(self):
        selected = set(self.roster['selected'])
        selected.remove(interactions.CASES[0].test)
        with self.assertRaisesRegex(ValueError,'unresolved interaction'):
            interactions.catalogue(self.audit,selected)
        with self.assertRaisesRegex(ValueError,'kernel premise'):
            measure.proofs(dict(theorem={},structure={}),self.report)

    def test_report_shows_gaps_without_promoting_unrun_cases(self):
        outcomes = dict.fromkeys(self.roster['selected'],'not-run')
        item = interactions.CASES[0]
        outcomes[item.test] = 'skipped'
        evidence = dict(matrix=self.matrix, tests=outcomes, date='fixture', first_attempt={},
                        kernel=dict(declarations=0,comparisons=[]),
                        projects={'local/test':'unsupported'},
                        unsupported={'local/test':dict(linked='unknown form',saved='unknown form')})
        view = measure.coverage(self.report,self.audit,self.catalog,evidence)
        text = measure.render(view,evidence,self.floor,self.roster)
        self.assertIn('0/94 rules',text)
        self.assertIn('0 have every listed obligation proved, 90 have some proved and 4 have none',text)
        self.assertIn('0/294 obligation-to-replay links passed',text)
        self.assertIn('0/1 verified in the linked project model',text)
        self.assertIn('| `local/test` | unknown form |',text)
        self.assertIn(f'`{item.test}` — skipped',text)
        self.assertEqual(view['interactions'][item.label]['status'],'skipped')
        self.assertEqual(view['contexts'][item.context]['results']['skipped'],1)

    def test_project_failures_are_not_unsupported(self):
        paths = {'examples/a':gate.ROOT/'examples/a'}
        row = dict(file=str(paths['examples/a']),compiler_sha256='c',iteration=1,scope='project',
                   comptime='normal',status='unsupported',detail='outside grammar')
        floor = {'examples/a':'unsupported'}
        got = gate.check_matrix([row],paths,floor,'c',False)
        self.assertEqual(got,floor)
        for problem in ['mismatch','error','timeout','verified']:
            with self.subTest(problem=problem),self.assertRaises(ValueError):
                gate.check_matrix([dict(row,status=problem)],paths,floor,'c',False)
