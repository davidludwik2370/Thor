"""Consumers of the release theorem and negative tests of the release criteria."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import translation_gate as gate
from tools import translation_production
from tools.check_vet_source import kernel


class Kernel(unittest.TestCase):
    def test_release_signatures(self):
        with kernel(translation_production.modules()) as (lean, _):
            lean('tests/translation_gate.lean')


class Floor(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = gate.load(gate.FLOOR)

    def test_checked_report_and_public_limits(self):
        report = gate.inventory()
        floor = gate.reviewed(report, gate.projects(), gate.FLOOR)
        cited = {goal['replay']['test'] for rule in report['rules'].values()
                 for goal in rule['obligations'].values() if goal['replay']}
        base = gate.test_names(gate.RELEASE_MODULES)
        self.assertEqual(set(floor['tests']), set(base) | cited)
        sources = gate.load(gate.BASE/'translation-review.json')['sources']
        for module in {test.split('.')[1] for test in cited}:
            self.assertEqual(sources[f'tests/{module}.py']['group'], 'audit')
        text = gate.render(report)
        self.assertEqual(len(floor['rules']), report['counts']['rules'])
        for key, rule in report['rules'].items():
            row, = [line for line in text.splitlines() if line.startswith(f'| [`{key}`]')]
            self.assertIn(rule['typed_replay'] or 'Unsupported', row)
            for goal, info in rule['obligations'].items():
                self.assertEqual(f'`{key}/{goal}`' in row, not info['model'])

    def test_replay_selection_uses_exact_names_and_requires_discovery(self):
        name = 'tests.test_other.Storage.test_case'
        native = 'tests.test_translation_example.Check.test_case'
        goals = {'open': {'replay': None}, 'base': {'replay': {'test': native}}}
        report = {'rules': {'example': {'obligations': goals}}}
        self.assertEqual(gate.release_match(report), gate.RELEASE_MODULES)
        for key in ('first', 'second'):
            goals[key] = {'replay': {'test': name}}
        pattern = gate.release_match(report)
        self.assertEqual(gate.replay_tests(report), {name, native})
        for test in (name, native, 'tests.test_semantics.Check.test_case'):
            self.assertRegex(test, pattern)
        for test in ('prefix'+name, name+'_other', name.replace('.', '_')):
            self.assertNotRegex(test, pattern)
        with patch.object(gate, 'test_names', return_value=[native]):
            with self.assertRaisesRegex(ValueError, 'missing release replays'):
                gate.snapshot(report, {})

    def test_same_totals_do_not_hide_losses(self):
        for field in ('theorems', 'tests', 'assumptions', 'cases', 'rules', 'projects'):
            after = deepcopy(self.before)
            values = after[field]
            if isinstance(values, list):
                values[0] = 'replacement'
            else:
                values['replacement'] = values.pop(next(iter(values)))
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'lost ' + field):
                gate.preserve(self.before, after)

    def test_rule_proofs_and_scope_are_not_fungible(self):
        for field in ('proved', 'model', 'domain', 'review', 'cases', 'theorems',
                      'obligations', 'target', 'tests'):
            after = deepcopy(self.before)
            rule = next(r for r in after['rules'].values() if r[field])
            if field == 'proved':
                rule[field][next(iter(rule[field]))] = 'weakened'
            elif isinstance(rule[field], list):
                rule[field].pop()
            else:
                rule[field] = None
            with self.subTest(field=field), self.assertRaises(ValueError):
                gate.preserve(self.before, after)
        for field in ('assumptions','cases'):
            after = deepcopy(self.before)
            after[field][next(iter(after[field]))] = 'changed'
            with self.assertRaisesRegex(ValueError, 'boundary'):
                gate.preserve(self.before, after)

    def test_project_promotion_and_demotion(self):
        after = deepcopy(self.before)
        projects = after['projects']
        gain = next(k for k,v in projects.items() if v == 'unsupported')
        loss = next(k for k,v in projects.items() if v == 'verified')
        projects[gain] = 'verified'
        gate.preserve(self.before, after)
        projects[loss] = 'unsupported'
        with self.assertRaisesRegex(ValueError, 'regression'):
            gate.preserve(self.before, after)

    def test_release_dependency_precedes_writes(self):
        workflows = gate.ROOT/'.github/workflows'
        for name, job in [('portable-release','prepare'), ('patch-release','prepare'),
                          ('refresh-installer','linux')]:
            text = (workflows/(name+'.yml')).read_text()
            self.assertIn('  translation:\n    uses: ./.github/workflows/translation.yml', text)
            self.assertIn(f'  {job}:\n    needs: translation\n', text)
        flow = (workflows/'translation.yml').read_text()
        for term in ('workflow_call:', 'translation_gate.py run', '--previous-floor',
                     'actions/upload-artifact', 'HEAD^1'):
            self.assertIn(term, flow)
        self.assertNotIn('--core-only', flow)


class Evidence(unittest.TestCase):
    def test_no_partial_or_skipped_native_run(self):
        result = dict(mode='native', success=True, failures=[], errors=[], skipped=[],
                      selected=['x'], tests=1, test_seconds={'x': 2})
        count = gate.check_tests(['x'], [result])
        self.assertEqual(count, 1)
        for change in [dict(mode='legacy'), dict(success=False), dict(skipped=['x']),
                       dict(selected=['x','x'], tests=2), dict(test_seconds={}),
                       dict(tests=0), dict(archived=['x']), dict(errors=['x']), dict(failures=['x'])]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                gate.check_tests(['x'], [{**result, **change}])
        for results in [[], [result, result], [result]]:
            with self.assertRaises(ValueError):
                gate.check_tests(['x','y'], results)

    @staticmethod
    def rows(saved):
        common = dict(iteration=1, checks=1, hits=0, compiler_sha256='compiler', comptime='normal', scope='project')
        if saved:
            common.update(scope='certificate', certificate_bytes=100,
                          certificate=dict(sha256='a'*64, profile='checked', comptime='normal',
                                           schema='thor-control-v1'))
        return [dict(common,file='a',status='verified',
                     theorem='ThorCertificate.preserve' if saved else 'ThorLink.project'),
                dict(common,file='b',status='unsupported',detail='unmodeled operator')]

    def test_no_fallback_or_wrong_target(self):
        roster = {'a':'verified','b':'unsupported'}
        paths = {name:Path(name) for name in roster}
        for saved in [False, True]:
            a,b = self.rows(saved)
            got = gate.check_matrix([b,a], paths, roster, 'compiler', saved)
            self.assertEqual(got, roster)
            invalid = [[a], [b,b], [a,a,b], [dict(a,file='b'),dict(b,file='a')],
                       [a,dict(b,theorem=a['theorem'])], [a,dict(b,detail='')]]
            for k,v in [('theorem','different'),('iteration',2),('status','exhausted'),
                        ('status','mismatch'),('status','error'),('comptime','off'),
                        ('scope','structural'),('compiler_sha256','stale'),
                        ('file','unknown'),('checks',0),('hits',-1),('certificate_bytes',0)]:
                invalid.append([dict(a,**{k:v}),b])
            if saved:
                invalid.append([dict(a,certificate=dict(a['certificate'],profile='release')),b])
            for rows in invalid:
                with self.subTest(rows=rows), self.assertRaises(ValueError):
                    gate.check_matrix(rows, paths, roster, 'compiler', saved)

    def test_fresh_and_saved_must_agree_even_on_new_support(self):
        def replay(cmd, **kwargs):
            saved = '--certificates' in cmd
            a,b = self.rows(saved)
            if saved:
                b = dict(a,file='b')
            Path(cmd[cmd.index('--output')+1]).write_text(json.dumps(a)+'\n'+json.dumps(b))
            return type('Result', (), {'returncode':0 if saved else 2})
        with tempfile.TemporaryDirectory() as tmp, patch.object(gate, 'locations',
                return_value={'a':Path('a'),'b':Path('b')}), patch.object(gate, 'digest',
                return_value='compiler'), patch.object(gate.subprocess,'run',side_effect=replay):
            with self.assertRaisesRegex(ValueError, 'verdicts disagree'):
                gate.corpus(Path(tmp), {'a':'verified','b':'unsupported'}, None)


class Timing(unittest.TestCase):
    def test_balanced_finite_pairs_and_cutoff(self):
        pairs = [dict(candidate=105, reference=100) if i%2 else dict(reference=100,candidate=105)
                 for i in range(8)]
        at_limit = gate.score(pairs)
        self.assertTrue(at_limit['passed'])
        above = gate.score([dict(p,candidate=105.001) for p in pairs])
        self.assertFalse(above['passed'])
        for rows in [pairs[:6],pairs+[pairs[0]],pairs[::-1],
                     *[[dict(pairs[0],candidate=t)]+pairs[1:] for t in [0,-1,True,float('inf'),float('nan')]]]:
            with self.assertRaises(ValueError):
                gate.score(rows)

    def test_warm_reuse_cold_isolation_and_one_bad_cell(self):
        calls = []
        def run(binary, root, source, cache, work):
            warm = (cache/'primed').exists()
            calls.append((binary,cache,work,warm))
            cache.mkdir(exist_ok=True)
            (cache/'primed').touch()
            return 2 if warm and binary == gate.ROOT/gate.COMPILER else 1
        with tempfile.TemporaryDirectory() as tmp, patch.object(gate,'WORKLOADS',('parallel',)), \
                patch.object(gate,'compiler_run',side_effect=run):
            output = Path(tmp)/'results.json'
            ref = Path(tmp)/'old'
            ref.write_bytes(b'old')
            with self.assertRaisesRegex(ValueError,'above 5%'):
                gate.benchmark(ref, Path(tmp), 8, output)
            report = gate.load(output)
        self.assertFalse(report['passed'])
        self.assertTrue(report['workloads']['parallel']['cold']['passed'])
        self.assertFalse(report['workloads']['parallel']['warm']['passed'])
        self.assertEqual([r[3] for r in calls], [False]*18 + [True]*16)
        self.assertEqual(len({r[1] for r in calls[18:]}), 2)
        self.assertFalse(any(c.exists() or w.exists() for _,c,w,_ in calls))


class Pipeline(unittest.TestCase):
    def test_fresh_run_rechecks_inputs_and_never_reuses_success(self):
        from contextlib import ExitStack
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as tmp, ExitStack() as patches:
            root = Path(tmp)
            opts = SimpleNamespace(output=root/'release', sdk=root, baseline=root/'before',
                                   baseline_root=root, pairs=8, previous_floor=None,
                                   local_projects=None, core_only=False)
            commands = []
            replay = 'tests.test_other.Storage.test_case'
            report = dict(counts={}, rules={'example': {'obligations': {'x': {'replay': {'test': replay}}}}})
            def command(cmd, **kwargs):
                commands.append(cmd[1])
                if '--output' in cmd:
                    self.assertRegex(replay, cmd[cmd.index('--match')+1])
                    gate.save(cmd[cmd.index('--output')+1], dict(mode='native', selected=[replay],
                              tests=1, test_seconds={replay:1}, success=True, skipped=[], errors=[], failures=[]))

            patches.enter_context(patch.object(gate.subprocess,'run',side_effect=command))
            for name, value in [('inventory',report), ('reviewed',{'tests':[replay]}),
                                ('projects',{'example':'verified'}), ('render','report'),
                                ('corpus',{'example':'verified'}), ('benchmark',{})]:
                patches.enter_context(patch.object(gate,name,return_value=value))
            gate.run(opts)
            result = gate.load(opts.output/'summary.json')
            self.assertEqual(result['mode'],'release')
            self.assertEqual(commands,['tools/check_language_reference.py','tools/translation_scope.py',
                                       'tools/check_vet_proof.py','-m','tools/test_compiler.py'])
            with self.assertRaises(FileExistsError):
                gate.run(opts)
            for case, name, values, reason in [
                ('drift', 'reviewed', [{'tests':[replay]}, {'new':1}], 'release inputs changed'),
                ('omission', 'reviewed', [{'tests':[replay,'missing']}], 'missing release tests'),
                ('coverage', 'corpus', [{'example':'unsupported'}], 'corpus baseline'),
            ]:
                opts.output = root/case
                with patch.object(gate,name,side_effect=values), self.assertRaisesRegex(ValueError, reason):
                    gate.run(opts)
                self.assertFalse((opts.output/'summary.json').exists())
