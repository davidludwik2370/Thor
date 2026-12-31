"""The rotating panel must preserve its oracle, failure identity and fixed regressions."""
from contextlib import redirect_stdout
from copy import deepcopy
from dataclasses import replace
import io
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tools import test_tiers
from verification.practical import continuous as c, rotation as r


def agree(t):
    """Small stand-in at the observation boundary. Never chooses the input or oracle."""
    source, expected = t.prepare()
    if t.scenario:
        p = t.scenario.entries()[t.entry]
        n = min(c.campaign.observation_sites(p))
        if p.fault:
            verdict = 'refused' if p.checked else 'unsafe'
        else:
            verdict = 'safe' if t.vet else 'accepted'
        return dict(name=p.name,command=t.command,result=verdict,
                    expected='invalid' if p.fault else 'valid',reason='',
                    trace=[n] if verdict=='unsafe' else [],
                    errors=[['thor/fn-safety',n,'first fault']] if verdict=='refused' else [])
    if t.reason:
        return c.controls.evidence(source,t.profile,None,expected)
    task = c.task_for(t,source,expected)
    step = dict(rows=expected,exit=0,native_source=None)
    return dict(**task.identity,runs={h:deepcopy(step) for h in task.history})


def false_safe(t):
    return dict(agree(t),result='safe',trace=[],errors=[])


def trial(name):
    return next(t for t in c.schedule(0,'fast') if t.name==name)


def retained_count():
    return len(c.load(c.CORPUS/'cases.json'))


class Rotation(unittest.TestCase):
    def test_cycle_boundaries_and_no_hidden_randomness(self):
        for bad in (True, -1, 2**32, r.MAX_CYCLE+1, '123'):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                list(r.plan(bad,'release'))
        with self.assertRaises(ValueError):
            list(r.plan(1,'short'))
        def split(cycle):
            groups = list(c.schedule(cycle,'fast'))
            return {t.name:t.identity() for t in groups if not t.name.startswith('rotating/')}, {
                t.identity()['source'] for t in groups if t.name.startswith('rotating/')}
        with patch.object(subprocess,'run',side_effect=AssertionError('executed during planning')):
            first = split(0)
            repeat = split(0)
            last = split(r.MAX_CYCLE)
        self.assertEqual(first,repeat)
        self.assertIn('retained/alias-copy',first[0])
        self.assertIn('retained/branch-return',first[0])
        self.assertEqual(len(first[0]),18+retained_count())
        self.assertEqual(first[0],last[0])
        self.assertTrue(first[1].isdisjoint(last[1]))

    def test_rotation_visits_every_layout_profile_and_control(self):
        coverage, profiles, reasons = set(),set(),set()
        for i in range(r.BLOCK):
            for t in r.plan(i,'fast'):
                if t.name.startswith('rotating/') and t.family=='runtime':
                    coverage.update(case.factors for case in t.cases)
                if t.reason:
                    reasons.add(t.reason)
        self.assertEqual(coverage,set(r.gen.MATRIX))
        self.assertEqual(reasons,set(r.gen.CONTROLS))
        for i in range(len(r.PROFILES)):
            tests = list(c.schedule(i,'release'))
            self.assertEqual(len(tests),424+retained_count())
            self.assertEqual(len({t.name for t in tests}),len(tests))
            for t in tests:
                if t.family=='runtime' and t.name.startswith('rotating/'):
                    profiles.update((case.factors,t.profile) for case in t.cases)
        self.assertEqual(len(profiles),len(r.gen.MATRIX)*len(r.PROFILES))

    def test_rejections_never_request_an_executable_on_unexpected_success(self):
        bad = trial('fixed/diagnostic')
        for stderr in ('{"errors":[]}', '', '{}', '{"errors": [null]}'):
            result = subprocess.CompletedProcess([],0,'',stderr)
            with self.subTest(stderr=stderr), patch.object(subprocess,'run',return_value=result) as runner:
                observed = c.observe(bad,'compiler')
            runner.assert_called_once()
            self.assertEqual(runner.call_args.args[0][1],'check')
            self.assertEqual(c.discrepancy(bad,observed)[:2], ['diagnostic',bad.reason])

    def test_runtime_probe_distinguishes_bad_output_from_nonzero_exit(self):
        t = trial('fixed/results')
        for code,kind in [(0,'line-count'),(1,'exit')]:
            result = subprocess.CompletedProcess([],code,'','')
            error = c.ex.ExecutionDifference('warm',result,'different')
            with patch.object(c.ex,'observe',side_effect=error):
                observed = c.observe(t,'compiler')
            self.assertEqual(c.discrepancy(t,observed)[-1][:2],['warm',kind])

    def test_no_native_command_on_invalid_storage(self):
        for t in c.retained():
            if t.name not in ('retained/alias-copy','retained/branch-return'):
                continue
            with patch.object(c.memory,'inspect_case',return_value=agree(t)) as inspect, \
                    patch.object(c.ex,'observe',side_effect=AssertionError('native path')):
                observed = c.observe(t,'compiler')
            self.assertIsNone(c.discrepancy(t,observed))
            self.assertTrue(inspect.call_args.kwargs['through_vet'])
            self.assertTrue(inspect.call_args.args[0].fault)


class Reduction(unittest.TestCase):
    def test_reduced_memory_case_reaches_a_fixed_point_without_changing_branch(self):
        for index in (1,2):
            t = trial(f'fixed/memory/2/{index}/vet')
            problem = c.discrepancy(t,false_safe(t))
            self.assertEqual(problem[0],'false safe')
            small = c.shrink(t,problem,false_safe)
            self.assertEqual(small['status'],'fixed-point')
            self.assertTrue(small['steps'])
            final = r.replay_steps(t,small['steps'])
            self.assertLess(len(final.prepare()[0]),len(t.prepare()[0]))
            self.assertEqual(c.discrepancy(final,false_safe(final)),problem)
            self.assertFalse(list(r.valid_reductions(final)))
        self.assertEqual(problem[2],['','read'])

    def test_runtime_fold_route_profile_history_and_trace_are_distinct(self):
        t = trial('fixed/results')
        rows = t.prepare()[1]
        def wrong(candidate,field=0,route=2,state='warm'):
            if r.FIXED[2] not in [x.seed for x in candidate.cases]:
                return agree(candidate)
            idx = next(i for i,x in enumerate(candidate.cases) if x.seed==r.FIXED[2])*4+route
            expected = candidate.prepare()[1]
            parts = list(expected)
            if field==0:
                parts[idx] = '999 '+parts[idx].split(' ',1)[1]
            else:
                parts[idx] += '99,'
            return dict(difference=c.row_difference(candidate,state,expected,'\n'.join(parts)+'\n'))
        sig = c.discrepancy(t,wrong(t))
        self.assertEqual(sig[-1][:4],['warm',r.FIXED[2],2,'runtime'])
        for other in (wrong(t,field=1),wrong(t,route=3),wrong(t,state='cold')):
            self.assertNotEqual(c.discrepancy(t,other),sig)
        self.assertNotEqual(c.discrepancy(replace(t,profile='release'),wrong(t)),sig)
        self.assertEqual(c.row_difference(t,'cold',rows,'\n'.join(rows)),['cold','newline'])
        self.assertEqual(c.row_difference(t,'warm',rows,'\n'.join(rows[:-1])),['warm','line-count',-1])
        minimized = c.shrink(t,sig,wrong,8)
        small = r.replay_steps(t,minimized['steps'])
        self.assertEqual([x.seed for x in small.cases],[r.FIXED[2]])
        self.assertLess(len(small.prepare()[0]),len(t.prepare()[0]))
        self.assertEqual(c.discrepancy(small,wrong(small)),sig)

    def test_reductions_rescore_the_original_diagnostic(self):
        for t in r.plan(9,'release'):
            if not t.reason:
                continue
            with self.subTest(reason=t.reason):
                old = t.prepare()
                first = next(iter(r.valid_reductions(t)),None)
                self.assertIsNotNone(first)
                _,reduced = first
                actual = reduced.prepare()
                self.assertLess(len(actual[0]),len(old[0]))
                self.assertEqual(actual[1]['code'],old[1]['code'])
                self.assertEqual(actual[1]['message'],old[1]['message'])
                self.assertEqual(reduced.reason,t.reason)

    def test_same_failure_required_on_both_replays_and_search_is_bounded(self):
        t = trial('fixed/memory/2/2/vet')
        problem = c.discrepancy(t,false_safe(t))
        gone = c.shrink(t,problem,agree)
        self.assertEqual(gone['status'],'unstable')
        limited = c.shrink(t,problem,false_safe,1)
        self.assertEqual((limited['trials'],limited['status']),(1,'bounded'))
        replies = iter([false_safe(t),agree(t)])
        last = c.shrink(t,problem,lambda _:next(replies),0)
        self.assertEqual(last['status'],'unstable')
        with self.assertRaises(ValueError):
            r.replay_steps(t,['action100'])
        with self.assertRaises(ValueError):
            r.replay_steps(t,['action0']*(r.BUDGET+1))

    def test_witness_is_regenerated_replayed_and_retained_only_after_repair(self):
        t = trial('fixed/memory/2/2/vet')
        sig = c.discrepancy(t,false_safe(t))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            c.preserve(root,t,0,'fast',sig,false_safe,1)
            witness = root/'failure-1/reduced.json'
            reduced,failure = c.restore(witness)
            self.assertEqual(sig,failure)
            with patch.object(c,'observe',side_effect=lambda t,_:false_safe(t)) as repeat:
                c.confirm(witness,None,fixed=False)
                self.assertEqual(repeat.call_count,2)
                with self.assertRaises(ValueError):
                    c.confirm(witness,None,fixed=True)
            folder = shutil.copytree(c.CORPUS,root/'saved')
            with patch.object(c,'observe',side_effect=lambda t,_:agree(t)):
                c.retain(witness,'verified',None,folder)
                with self.assertRaises(ValueError):
                    c.retain(witness,'verified',None,folder)
                with self.assertRaises(ValueError):
                    c.retain(witness,'../other',None,folder)
            examples = list(c.retained(folder))
            self.assertEqual(examples[-1].prepare(),reduced.prepare())
            witness.with_suffix('.thor').write_text('main :: proc() {}')
            with self.assertRaisesRegex(ValueError,'changed witness'):
                c.restore(witness)
            (folder/'verified.thor').unlink()
            with self.assertRaisesRegex(ValueError,'case list'):
                list(c.retained(folder))


class Reporting(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.compiler = self.root/'compiler'
        self.compiler.write_bytes(b'test compiler')
        self.directory = self.root/'comparison'

    def execute(self, respond=agree):
        with patch.object(c,'observe',side_effect=lambda t,_:respond(t)), redirect_stdout(io.StringIO()):
            c.run(self.directory,0,'fast',self.compiler)

    def test_missing_reordered_forged_and_stale_evidence(self):
        self.execute()
        summary = c.check(self.directory,self.compiler)
        self.assertEqual(summary['samples'],dict(fixed=18,rotating=50,retained=retained_count()))
        self.assertEqual(summary['exercised']['results']['runtime paths'],80)
        self.assertEqual(summary['trials'],68+retained_count())
        self.assertEqual(summary['model'],dict(proved=437,open=189))
        self.assertEqual(summary['production_open'],28)
        self.assertEqual(len(summary['exercised']['rules'])+len(summary['untested']['rules']),94)
        self.assertEqual(summary['exercised']['profile_cells']+summary['untested']['profile_cells'],800)
        path = self.directory/'observations.jsonl'
        lines = path.read_text().splitlines(keepends=True)
        first = json.loads(lines[0])
        first['observed']['runs']['warm']['rows'][0] += '9'
        for changed in (lines[:-1],lines[::-1],lines+lines[:1],[json.dumps(first)+'\n',*lines[1:]]):
            path.write_text(''.join(changed))
            with self.assertRaises(ValueError):
                c.check(self.directory,self.compiler)
        path.write_text(''.join(lines))
        self.compiler.write_bytes(b'other compiler')
        with self.assertRaisesRegex(ValueError,'compiler'):
            c.check(self.directory,self.compiler)
        self.compiler.write_bytes(b'test compiler')
        summary['model']['proved'] += 1
        c.save(self.directory/'summary.json',summary)
        with self.assertRaisesRegex(ValueError,'report'):
            c.check(self.directory,self.compiler)
        with self.assertRaises(FileExistsError):
            self.execute()

    def test_combine_requires_verified_reports_and_does_not_reward_retries(self):
        self.execute()
        other = self.root/'second'
        with patch.object(c,'observe',side_effect=lambda t,_:agree(t)), redirect_stdout(io.StringIO()):
            c.run(other,1,'fast',self.compiler)
        merged = c.combine([self.directory,self.directory,other],self.compiler)
        self.assertEqual(merged['trials'],118+retained_count())
        self.assertEqual(merged['run']['cycle'],[0,1])
        self.assertEqual(merged['samples']['fixed'],18)
        self.assertEqual(merged['samples']['rotating'],100)
        self.assertEqual(merged['exercised']['results']['runtime paths'],120)
        self.assertEqual(merged,c.combine([other,self.directory],self.compiler))
        (other/'summary.md').write_text('wrong count')
        with self.assertRaisesRegex(ValueError,'changed report'):
            c.combine([self.directory,other],self.compiler)
        with self.assertRaisesRegex(ValueError,'no reports'):
            c.combine([],self.compiler)

    def test_fixed_inputs_cannot_silently_rotate_with_the_sample(self):
        with patch.object(r,'FIXED',(1,*r.FIXED[1:])):
            with self.assertRaisesRegex(ValueError,'changed fixed regression inputs'):
                self.execute()

    def test_unknown_is_neither_a_safe_verdict_nor_an_automatic_fix(self):
        def abstain(t):
            if t.family=='proc' and t.name.startswith('rotating/'):
                return dict(agree(t),result='undetermined',reason='check exhausted',trace=[])
            return agree(t)
        self.execute(abstain)
        summary = c.check(self.directory,self.compiler)
        self.assertEqual(len(summary['unsupported']['unresolved']),24)
        self.assertEqual(summary['exercised']['results']['proc/vet/undetermined'],24)
        t = trial('fixed/memory/2/1/vet')
        record = dict(agree(t),result='undetermined',reason='budget',trace=[])
        self.assertEqual(c.discrepancy(t,record)[0],'lost fixed decision')
        record['reason'] = ''
        self.assertEqual(c.discrepancy(t,record)[0],'missing explanation')
        rotating = next(t for t in r.plan(0,'fast') if t.family=='proc' and
                        t.name.startswith('rotating/') and t.scenario.entries()[t.entry].fault)
        sig = c.discrepancy(rotating,false_safe(rotating))
        c.preserve(self.root,rotating,0,'fast',sig,false_safe,1)
        with patch.object(c,'observe',side_effect=lambda t,_:abstain(t)):
            with self.assertRaisesRegex(ValueError,'unverified'):
                c.confirm(self.root/'failure-1/reduced.json',self.compiler,fixed=True)

    def test_a_false_safe_fails_the_job_even_if_the_reducer_succeeds(self):
        name = 'fixed/memory/2/2/vet'
        with self.assertRaisesRegex(ValueError,'comparison failed'):
            self.execute(lambda t:false_safe(t) if t.name==name else agree(t))
        summary = c.load(self.directory/'summary.json')
        self.assertEqual(summary['failures'],[name])
        item = self.directory/'failure-1/reduced.json'
        reduced, problem = c.restore(item)
        self.assertEqual(problem[0],'false safe')
        self.assertLess(len(reduced.scenario.actions),len(trial(name).scenario.actions))

    def test_an_interruption_cannot_publish_success(self):
        def timeout(t):
            raise subprocess.TimeoutExpired('compiler',60)
        with self.assertRaises(subprocess.TimeoutExpired):
            self.execute(timeout)
        self.assertTrue((self.directory/'interrupted.thor').is_file())
        self.assertFalse((self.directory/'summary.json').exists())
        self.assertFalse((self.directory/'failure-1').exists())

    def test_release_requires_the_right_compiler_cycle_and_sample(self):
        job = test_tiers.Run(test_tiers.arguments(['release']),self.root)
        job.summary['compiler'] = 'expected'
        for change in ({'size':'fast'}, {'cycle':-1}, {'compiler':'previous'}, {}):
            def check(directory,binary):
                args = command.call_args.args
                self.assertEqual(directory,self.root/'continuous')
                self.assertEqual(args[-2:],('--size','release'))
                run = dict(compiler='expected',cycle=int(args[-3]),size='release')
                return dict(run={**run,**change},trials=426)
            with patch.object(job,'command') as command, patch.object(job,'log'), \
                    patch.object(c,'check',side_effect=check):
                if change:
                    with self.assertRaises(ValueError):
                        job.continuous_checks()
                    self.assertNotIn('continuous',job.summary)
                else:
                    job.continuous_checks()
                    self.assertEqual(job.summary['continuous']['trials'],426)
