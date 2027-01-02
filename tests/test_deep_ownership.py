"""Independent checks on generated programs, their answers, and saved observations."""
from collections import Counter
from copy import deepcopy
from dataclasses import replace
import subprocess
from pathlib import Path
import json
import tempfile
import unittest
from unittest.mock import patch

from tools import test_tiers
from tools.translation_gate import ROOT
from verification.practical import deep_cases as gen, deep_run as runner


def simulate(case, flip, stop):
    # Direct execution with mutable cells, separate from the closed form.
    n = case.k + (case.bias if flip else 0)
    first = [n + 1]
    second = first if case.repeated else [n + 3]
    x, y = first.copy(), second.copy()
    for i in range(2):
        try:
            for j in range(3):
                try:
                    x[0] += y[0]
                    if i == 1 and j == case.slot:
                        if stop == 'break':
                            break
                        if stop == 'return':
                            return x[0]*100 + y[0]
                        continue
                finally:
                    if case.double_first:
                        x[0] *= 2
                        x[0] += 1
                    else:
                        x[0] += 1
                        x[0] *= 2
        finally:
            y[0] += 2
    return x[0]*100 + y[0]


class NestedGeneration(unittest.TestCase):
    def test_release_inputs_and_replay_are_pinned(self):
        histories = {n:[r.record(r.answer) for r in h] for n,h in runner.plan(0)}
        self.assertEqual(runner.fingerprint(histories),
                         '32c7fd5a4821ddb6fc1d647ccaaa446aad2fbf13f5ca5fdba931a2a062ba1c25')
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            task = test_tiers.Run(test_tiers.arguments(['release']),root)
            task.summary['compiler'] = 'new'
            data = dict(version=1, start=0, compiler='old', sources=runner.revision(ROOT),
                        host=runner.host(), histories=histories)
            path = root/'deep-ownership.json'
            with patch.object(task,'command') as command, patch.object(task,'log'):
                runner.save(path,data)
                with self.assertRaises(ValueError):
                    task.deep_ownership_checks(4)
                self.assertNotIn('deep_ownership',task.summary)
                runner.save(path,dict(data,compiler='new'))
                task.deep_ownership_checks(4)
                self.assertEqual(command.call_args.args[-4:],('run',path,'--jobs','3'))
                self.assertEqual(task.summary['deep_ownership']['commands'],344)

    def test_recurrence_matches_sequenced_execution(self):
        for seed in range(96):
            c = gen.generate(seed)
            for case in (c, c.edited(), replace(c, double_first=not c.double_first)):
                for args in gen.ROUTES:
                    actual = gen.predict(case, *args)
                    self.assertEqual(actual, simulate(case, *args), (case, args))
            self.assertNotEqual(gen.expected(c), gen.expected(c.edited()))
            self.assertNotEqual(gen.expected(c), gen.expected(replace(c, double_first=not c.double_first)))
            self.assertEqual(gen.expected(c)[:3], gen.expected(c.edited())[:3])

    def test_independent_examples(self):
        c = gen.Case(False, False, True, True, 2, 1)
        self.assertEqual([gen.predict(c, *r) for r in gen.ROUTES],
                         [91309,44909,22407,167313,82513,41211])
        repeated = replace(c, repeated=True)
        self.assertEqual([gen.predict(repeated,*r) for r in gen.ROUTES],
                         [66107,32507,16205,142111,70111,35009])
        # A break on the last iteration has the same effects as a continue.
        for flip in (True,False):
            late = replace(c, slot=2)
            self.assertEqual(gen.predict(late, flip, 'break'), gen.predict(late, flip, 'continue'))
            self.assertNotEqual(gen.predict(late, flip, 'break'), gen.predict(late, flip, 'return'))

    def test_factor_product_and_seed_windows(self):
        for start in (0, 7, 20261231, 2**32-16):
            items = [gen.generate(i) for i in range(start, start+16)]
            self.assertEqual(len(set((c.array,c.repeated,c.double_first,c.split) for c in items)),16)
            self.assertEqual({c.slot for c in items}, {0,1,2})
            self.assertEqual(len(dict(runner.plan(start))), 52)
        for invalid in (-1, True, 2**32-15):
            with self.assertRaises(ValueError):
                list(runner.plan(invalid))

    def test_fn_controls_cannot_run(self):
        for seed in range(16):
            history = list(runner.fn_history(seed))
            rejected = [r for r in history if 'errors' in r.answer]
            self.assertEqual(Counter(r.cmd for r in rejected), {'vet':3, 'transpile':3})
            for r in rejected:
                self.assertNotIn('#run', ''.join(r.files.values()))
                for _,_,(name,line,col) in r.answer['errors']:
                    target = r.files[name].splitlines()[line-1][col-1:]
                    self.assertTrue(target.startswith(('v[0]', 'pair :=', 'delete(pair')), target)
            runs = [r for r in history if r.cmd == 'run']
            self.assertEqual({r.profile for r in runs}, {'checked','no-assert','unchecked'})
            for r in runs:
                self.assertEqual(len(r.answer['rows']),6)
                self.assertEqual(r.files['main.thor'].count('#runtime'),6)
                self.assertEqual(r.files['main.thor'].count('#run '),6)

    def test_import_only_edits_and_clean_comparisons(self):
        for seed in (1,15):
            by_key = {r.label:r for r in runner.fn_history(seed)}
            original = by_key['cold/checked']
            for kind in ('producer', 'order'):
                dirty = by_key[kind+'/checked']
                clean = by_key[kind+'-clean/checked']
                self.assertEqual(dirty.files['main.thor'], original.files['main.thor'])
                self.assertNotEqual(dirty.files, original.files)
                self.assertEqual(dirty.files, clean.files)
                self.assertFalse(dirty.fresh)
                self.assertTrue(clean.fresh)
                self.assertEqual(clean.answer,dirty.answer)
                self.assertNotEqual(clean.answer,original.answer)
            self.assertEqual(original.files,by_key['restore/checked'].files)
            self.assertEqual(original.files,by_key['warm/checked'].files)

    def test_equal_length_edits_preserve_timestamps(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            history = dict(runner.plan(0))['fn-15']
            records = []
            for r in history:
                if r.cmd != 'run' or r.profile != 'checked':
                    continue
                runner.write_revision(root,r.files)
                records.append({f:((root/f).stat().st_mtime_ns,(root/f).stat().st_size) for f in r.files})
                self.assertEqual({f:(root/f).read_text() for f in r.files},r.files)
            self.assertEqual(len(records),7)
            self.assertTrue(all(x == records[0] for x in records))

    def test_caller_paths_and_source_locations(self):
        cases = gen.callers()
        self.assertEqual(Counter(c.verdict for c in cases),{'safe':36,'unsafe':36})
        self.assertEqual(len({tuple(gen.procedure(c).values()) for c in cases}),len(cases))
        for c in cases:
            req = runner.caller_request(c,'caller',True)
            code = ''.join(req.files.values())
            self.assertEqual(c.verdict=='unsafe', code.index('v = b') < code.index('_ = v[0]'))
            if c.verdict=='unsafe':
                name,line,col = req.answer['access']
                self.assertEqual(name,'tasks/logic.thor' if c.split else 'main.thor')
                self.assertTrue(req.files[name].splitlines()[line-1][col-1:].startswith('v[0]'))

    def test_incomplete_or_changed_reports_fail_replay(self):
        data = dict(version=1, start=0, compiler='candidate', sources=runner.revision(ROOT), host=runner.host(),
                    histories={name:[r.record(r.answer) for r in h] for name,h in runner.plan(0)})
        counts = runner.audit(data,'candidate')
        self.assertEqual(counts,dict(histories=52,commands=344,native_commands=60,
                                    paired_observations=360,rejected=96,safe=116,unsafe=72))
        corruptions = [
            lambda h:h.pop('fn-0'),
            lambda h:h['fn-1'].pop(),
            lambda h:h['fn-15'].reverse(),
            lambda h:h['fn-3'][0]['observed']['rows'].__setitem__(1,'99 99'),
            lambda h:h['fn-0'][0]['flags'].append('-disable-assert'),
            lambda h:h['fn-4'][4]['observed']['errors'].clear(),
            lambda h:h['caller-2'][1]['observed'].update(verdict='safe'),
            lambda h:h['caller-0'][2]['observed']['access'].__setitem__(1,1),
            lambda h:h['caller-1'][2].update(fresh=False),
            lambda h:h['caller-9'][3].update(files={}),
        ]
        for mutate in corruptions:
            bad = deepcopy(data)
            mutate(bad['histories'])
            with self.assertRaises(ValueError):
                runner.audit(bad,'candidate')
        with self.assertRaises(ValueError):
            runner.audit(data,'other')

    def test_witness_requires_same_owner_and_correct_order(self):
        root = Path.cwd()
        case = next(c for c in gen.callers() if c.verdict=='unsafe')
        req = runner.caller_request(case,'bad',True)
        def event(role, text):
            f,line,column = req.answer[role]
            return dict(message=text,pos=dict(file=str(root/f),line=line,column=column))
        origin = event('allocation','Allocate 1 integers (allocation 1).')
        release = event('release','Release allocation 1.')
        read = event('access','Use of allocation 1 after its release.')
        def observe(trace):
            data = dict(errors=[],memory_safety=dict(verdict='unsafe',trace=trace,undetermined=[]))
            proc = subprocess.CompletedProcess([],3,'',json.dumps(data))
            return runner.observe(root,req,proc)
        self.assertEqual(observe([origin,release,read]),req.answer)
        for seq in ([read], [release,read], [release,origin,read], [origin,read,release],
                    [origin,release,dict(read,message='Use of allocation 2 after its release.')]):
            with self.assertRaises(ValueError):
                observe(seq)
