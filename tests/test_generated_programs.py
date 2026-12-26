"""Executable controls for Step 3. Negative fixtures are compile-only."""
from collections import Counter
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as native
from verification.practical import campaign as c, programs as g

FIXTURE = c.HERE / 'regressions' / 'scope-diagnostic.thor'


class Generator(unittest.TestCase):
    def test_fixed_sample_covers_calls_crossed_with_cleanup(self):
        kinds = Counter()
        exits = Counter()
        nesting = Counter()
        for seed in c.SEEDS:
            p = g.generate(seed)
            kinds[p.producer[2].expr.op, p.cleanup] += 1
            exits[p.producer[4].body[0].op, p.producer[5].op] += 1
            nesting[sum(s.op == 'block' for s in g.items(p.consumer))] += 1
        # Guard the advertised denominators independently of the campaign report.
        matrix = [[kinds[read,cleanup] for cleanup in g.CLEANUPS]
                  for read in ('read','generic','callback')]
        self.assertEqual(matrix, [[9,17,7],[11,10,4],[18,12,8]])
        self.assertEqual(nesting,{1:30,2:28,3:38})
        self.assertEqual(exits, {('delete','delete'):28, ('defer','defer'):26,
                                 ('delete','defer'):21, ('defer','delete'):21})

    def test_seed_replay_and_bounds(self):
        for seed in (-1, 2**32, True, '42', 3.5):
            with self.assertRaisesRegex(ValueError, '32-bit'):
                g.generate(seed)
        batch, rows = c.case((0, 2**32-1), '')
        solo, expected = c.case((0,), '')
        again, after = c.case((0, 2**32-1), '')
        self.assertEqual((batch, rows), (again, after))
        self.assertEqual(rows[:2], expected)
        self.assertEqual(expected, ['16 7|6,5,7,8,12,10,9,', '42 22|4,3,1,5,7,8,9,'])
        self.assertEqual(batch.count('#run'), 1)
        self.assertIn('values[3] = fold_4294967295(true)', batch)
        self.assertIn('verify(run_0, true, folded[1])', solo)
        self.assertNotIn('assert(', batch)
        self.assertIn('panic("unbalanced allocation")', batch)

    def test_both_routes_transfer_exactly_one_and_clean_it_once(self):
        forms = set()
        cleanups = Counter()
        for seed in range(512):
            program = g.generate(seed)
            forms.update(program.features())
            cleanups[program.cleanup] += 1
            owners = set()
            for flag in g.ROUTES:
                fn = g.Execution(flag, True)
                row = fn.run(program.producer)
                owners.add(row.owner)
                self.assertEqual(fn.cleanup, ['b' if row.owner == 'a' else 'a'])
                self.assertFalse(fn.live or fn.trace)
                self.assertTrue(row.whole)
                caller = g.Execution(flag, False, row)
                result = caller.run(program.consumer)
                self.assertIs(type(result), int)
                self.assertEqual(caller.cleanup, ['row'])
                self.assertEqual(caller.names, {'flag': flag})
                self.assertFalse(caller.live)
                self.assertIsNone(caller.received)
                self.assertGreater(len(caller.trace), 0)
                self.assertEqual(len(caller.trace), len(set(caller.trace)))
                self.assertLessEqual(max(caller.trace), g.TRACE_LIMIT)
            self.assertEqual(owners, {'a','b'})
        self.assertEqual(set(cleanups), set(g.CLEANUPS))
        self.assertFalse(set(g.OPS) - forms)

    def test_mutations_and_isolation(self):
        for seed in range(128):
            program = g.generate(seed)
            before = g.outcomes(program)
            for fault in g.FAULTS:
                changed = g.invalidate(program, fault)
                with self.assertRaisesRegex(g.Invalid, '^'+fault+'$'):
                    g.outcomes(changed)
                with self.assertRaisesRegex(ValueError, 'one reviewed fault'):
                    g.invalidate(changed, fault)
                src = g.source([changed])
                self.assertNotIn('#run', src)
                self.assertTrue(src.endswith('main :: proc() {\n}\n'))
            after = g.outcomes(program)
            self.assertEqual(before, after)
        with self.assertRaisesRegex(ValueError, 'reviewed'):
            g.invalidate(program, 'unclassified')
        for group in ([], [program,program], [changed,g.generate(0)]):
            with self.assertRaises(g.Invalid):
                g.source(group)

    def test_return_capture_and_lifo_unwind(self):
        def note(i):
            return g.Stmt('note', expr=g.num(i))
        ret = g.Stmt('return', expr=g.Expr('watch', (g.num(0),), 4))
        nested = g.Stmt('block', body=(note(2),note(3),ret,note(99)))
        caller = g.Execution(False, False)
        value = caller.run((note(1), nested, note(98)))
        self.assertEqual(value, 0)
        self.assertEqual(caller.trace, [4,3,2,1])

    def test_lazy_arguments_are_checked_but_not_evaluated(self):
        def watched(i):
            return g.Expr('watch', (g.num(i),), i)
        flag = g.var('flag')
        test = g.Expr('less', (watched(1), watched(2)))
        for op, args, value, sites in [
                ('and', (flag, test), False, []),
                ('or', (g.Expr('negate',(flag,)), test), True, []),
                ('choice', (flag, watched(3), watched(4)), 4, [4]),
                ('fallback', (watched(3), flag, watched(4)), 4, [3,4]),
                ('fallback', (watched(3), test, watched(4)), 3, [3,1,2]),
                ('switch', (watched(10), watched(3), watched(4)), 4, [10,4]),
                ('array', (watched(1), watched(2), watched(-2)), 1, [1,2,-2]),
                ('call', (test, watched(3), watched(4)), 7, [1,2,3,4])]:
            expr = g.Expr(op,args)
            caller = g.Execution(False, False)
            caller.check(expr)
            actual = caller.eval(expr)
            self.assertEqual((actual,caller.trace), (value,sites), op)
        for bad, reason in [(flag,'wrong-type'),(g.var('missing'),'out-of-scope')]:
            with self.assertRaisesRegex(g.Invalid,reason):
                caller.check(g.Expr('choice',(flag,bad,watched(7))))
        with self.assertRaisesRegex(g.Invalid,'effect in fn'):
            g.Execution(True, True).check(watched(1))

    def test_limits_and_lifetimes_are_checked_independently(self):
        row = g.Stmt('fresh', 'data', g.num(7))
        view = g.Stmt('bind', 'view', g.Expr('tail',(g.var('data'),)))
        give = g.Stmt('return', expr=g.var('data'))
        drop = g.Stmt('delete', 'data')
        for body, reason in [
                ((row, row, give), 'duplicate name'),
                ((row,), 'missing return'),
                ((row, view, g.Stmt('delete','view'), give), 'release of borrow'),
                ((row, view, g.Stmt('return',expr=g.var('view'))), 'borrowed-result'),
                ((row, replace(drop,op='defer'), give), 'released-result'),
                ((row, drop, drop, give), 'released-read'),
                ((row, g.Stmt('if',expr=g.num(1)), give), 'uncovered guard')]:
            with self.assertRaisesRegex(g.Invalid,reason):
                g.Execution(True,True).run(body)
        too_many = (g.Stmt('note',expr=g.num(1)),)*(g.TRACE_LIMIT+1)
        with self.assertRaisesRegex(g.Invalid,'trace overflow'):
            g.Execution(True,False).run((*too_many, g.Stmt('return',expr=g.num(0))))
        with self.assertRaisesRegex(g.Invalid,'index'):
            g.Execution(True,False).check(g.Expr('array',(g.num(0),g.num(0),g.num(-3))))


class Accounting(unittest.TestCase):
    def test_saved_failure_replays(self):
        record = json.loads(FIXTURE.with_suffix('.json').read_text())
        self.assertEqual(record['version'], g.VERSION)
        src, rows = c.case((record['seed'],), record['fault'])
        self.assertEqual(rows, [])
        self.assertEqual(sha256(src.encode()).hexdigest(), record['original']['sha256'])
        data = FIXTURE.read_bytes()
        self.assertEqual(sha256(data).hexdigest(), record['reduced']['sha256'])
        self.assertLess(len(data), len(src))
        for group in ['original','reduced']:
            evidence = record[group]
            self.assertGreater(len(evidence['before']), 1)
            self.assertEqual(evidence['expected'][0]['error'], 'Undeclared name: source')

    def test_rejection_requires_the_original_diagnostic(self):
        program = c.invalid(0, 'out-of-scope')
        src = g.source([program])
        path = FIXTURE.resolve()
        pos = dict(file=str(path), line=51, column=17)
        err = dict(type='error', pos=pos, msgs=['Undeclared name: source'])
        def verdict(*errors, exitcode=1):
            proc = subprocess.CompletedProcess([], exitcode, '', json.dumps(dict(errors=errors)))
            return c.rejected(proc,path,src,program)
        self.assertTrue(verdict(err))
        self.assertTrue(verdict(err, dict(err,type='note')))
        self.assertFalse(verdict(err,exitcode=0))
        self.assertFalse(verdict(err,err))
        self.assertFalse(verdict(dict(err,pos=dict(pos,line=52))))
        self.assertFalse(verdict(dict(err,pos=dict(pos,file='generated.odin'))))
        self.assertFalse(verdict(dict(err,msgs=['Unrelated error'])))
        self.assertFalse(verdict(dict(err,code='thor/fn-safety-unverified')))

    def test_negative_case_never_invokes_a_binary_even_if_accepted(self):
        def accepts(argv, **kwargs):
            path = next(arg[5:] for arg in argv if str(arg).startswith('-out:'))
            Path(path).touch()
            return subprocess.CompletedProcess(argv, 0, '', '')
        with patch.object(c.subprocess,'run',side_effect=accepts) as run:
            rows = c.pair('compiler', (0,), 'wrong-type', 'checked', 'normal')
        self.assertEqual(run.call_count, 2)
        self.assertEqual([x.args[0][1] for x in run.call_args_list], ['build','build'])
        self.assertEqual([r['status'] for r in rows.values()], ['failed','failed'])

    def test_denominators_and_corrupt_records(self):
        # A tiny in-memory schedule exercises the accounting without referring
        # to a published report or relying on the current compiler.
        with patch.object(c,'SEEDS',range(2)), patch.object(c,'NEGATIVE',(0,)), \
             patch.object(c,'CONFIG',dict(targets=['host','other'],profiles={'checked':[]},modes=['normal'])):
            plan = c.manifest()
            cells = {}
            for seeds,fault,profile,policy in c.schedule():
                group = c.key(seeds,fault)
                if fault:
                    program = c.invalid(seeds[0],fault)
                    row = dict(status='rejected',exit=1,line=c.expected_line(program,g.source([program])))
                else:
                    row = dict(status='passed',exit=0,observations=plan['groups'][group]['observations'])
                cells[f'{group}/{profile}/{policy}'] = dict(cold=row.copy(),warm=row.copy())
            data = dict(plan=plan, cells=cells, host='host')
            report = c.summarize(data)
            self.assertEqual(report['valid'], {'passed':8})
            self.assertEqual(report['negative'], {'rejected':10})
            self.assertEqual(report['unrun'], ['other'])
            self.assertEqual(report['by_configuration']['checked/normal/warm']['features']['array'],{'passed':2})
            group = cells['0/valid/checked/normal']
            cold = group.pop('cold')
            with self.assertRaisesRegex(ValueError,'missing history'):
                c.summarize(data)
            group['cold'] = dict(cold,observations='changed')
            with self.assertRaisesRegex(ValueError,'observation mismatch'):
                c.summarize(data)
            group['cold'] = dict(status='failed',error='no binary')
            report = c.summarize(data)
            self.assertEqual(report['valid'], {'passed':4,'failed':4})
            diff = dict(seed=1,flag=False,got='missing',want='result')
            group['cold'] = dict(status='failed',mismatches=[diff])
            report = c.summarize(data)
            self.assertEqual(report['valid'], {'passed':7,'failed':1})
            group['cold']['mismatches'].append(diff)
            with self.assertRaisesRegex(ValueError,'invalid mismatch'):
                c.summarize(data)
            group['cold'] = cold
            negative = cells['0/wrong-type/checked/normal']
            negative['warm']['line'] += 1
            with self.assertRaisesRegex(ValueError,'missing rejection'):
                c.summarize(data)


class NativePrograms(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def test_nested_effects_and_owner_transfer(self):
        for profile,mode in zip(c.CONFIG['profiles'], ('normal','required','aggressive','override','normal')):
            with self.subTest(profile=profile,mode=mode):
                rows = c.pair(native.RUST, (0,1,2,4,11), '', profile, mode)
                self.assertEqual([r['status'] for r in rows.values()], ['passed','passed'],rows)

    def test_all_invalid_families_in_checked_and_unchecked(self):
        for profile in ('checked','unchecked'):
            for fault in g.FAULTS:
                with self.subTest(profile=profile,fault=fault):
                    rows = c.pair(native.RUST, (11,), fault, profile, 'normal')
                    self.assertEqual([r['status'] for r in rows.values()], ['rejected','rejected'],rows)

    def test_scope_error_keeps_its_original_span_with_build_options(self):
        record = json.loads(FIXTURE.with_suffix('.json').read_text())
        for name in ['reduced','original']:
            src = FIXTURE.read_text() if name=='reduced' else c.case((record['seed'],), record['fault'])[0]
            self.source.write_text(src)
            for flags in [[], *([s] for s in record['flags']), ['-o:size','-disable-assert','-no-entry-point']]:
                with self.subTest(case=name, flags=flags):
                    binary = self.root/('never built'+c.EXE_SUFFIX)
                    result = self.invoke('rust','build', ['-json-errors','-out:'+str(binary), *flags])
                    self.assertEqual(result.returncode,1,result.stderr)
                    self.assertFalse(binary.exists())
                    errors = [e for e in json.loads(result.stderr)['errors'] if e['type']=='error']
                    self.assertEqual(len(errors),1,result.stderr)
                    error = errors[0]
                    pos = error['pos']
                    self.assertEqual(Path(pos['file']).resolve(),self.source)
                    expected = record[name]['expected'][0]
                    self.assertEqual((pos['line'],pos['column']),(expected['line'],expected['column']))
                    self.assertIn(expected['error'],error['msgs'][0])
                    self.assertEqual(pos['end_column']-pos['column'], len('source'))

    def test_native_diagnostic_retains_proven_cleanup_failure(self):
        self.source.write_text(FIXTURE.read_text()+"""
independent :: fn() -> int {
    allocated := make([]int, 3)
    return 42
}
""")
        result = self.invoke('rust','build', ['-json-errors','-o:speed'])
        self.assertEqual(result.returncode,1,result.stderr)
        errors = [e for e in json.loads(result.stderr)['errors'] if e['type']=='error']
        self.assertEqual({(e.get('code'), e['pos']['line']) for e in errors},
                         {(None,4),('thor/fn-owner-cleanup',9)}, result.stderr)

    def test_auxiliary_check_in_test_mode(self):
        self.source.write_text(FIXTURE.read_text())
        for flags in ([], ['-o:speed']):
            result = self.invoke('rust','test',['-json-errors',*flags])
            self.assertEqual(result.returncode,1,result.stderr)
            errors = [e for e in json.loads(result.stderr)['errors'] if e['type']=='error']
            self.assertEqual(len(errors),1,result.stderr)
            self.assertEqual(errors[0]['pos']['line'],4)
            self.assertIn('Undeclared name: source',errors[0]['msgs'][0])

    def test_auxiliary_check_sees_the_selected_configuration(self):
        self.source.write_text("""package main
when #config(BAD, false) {
    bad :: fn(xs: []int) -> int {
        { source := xs[:] }
        return source[0]
    }
}
main :: proc() {}
""")
        flags = ['-json-errors','-o:speed','-build-mode:exe']
        selected = self.invoke('rust','build',[*flags,'-define:BAD=true'])
        self.assertEqual(selected.returncode,1,selected.stderr)
        errors = [e for e in json.loads(selected.stderr)['errors'] if e['type']=='error']
        self.assertEqual(len(errors),1,selected.stderr)
        self.assertEqual(errors[0]['pos']['line'],5)
        self.assertIn('Undeclared name: source',errors[0]['msgs'][0])
        omitted = self.invoke('rust','build',[*flags,'-define:BAD=false'])
        self.assertEqual(omitted.returncode,0,omitted.stderr)

