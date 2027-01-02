"""Tests for the independent source, ownership, execution and release boundaries."""
import copy
from dataclasses import replace
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tools import test_tiers
from verification.practical import composition_run as runner
from verification.practical import compositions as gen
from verification.practical import programs as p


class Trees(unittest.TestCase):
    def test_cartesian_product_and_all_dynamic_paths(self):
        inventory = runner.inventory()
        self.assertEqual(len(inventory['cases']), 160)
        rows = {tuple(c['factors']) for c in inventory['cases']}
        self.assertEqual(rows, set(itertools.product(
            ('named','pair','direct','distinct','repeated'), ('if','switch'), ('bare','explicit'),
            ('first','last'), ('positive','negative'), ('direct','inverted'))))
        self.assertEqual(sum(inventory['modeled_paths'].values()), 640)
        self.assertEqual(set(inventory['modeled_paths']), {
            '/'.join(x) for x in itertools.product(('first','last'), ('a','b'), ('row','slot'))})
        self.assertEqual(set(inventory['observer_syntax']), set(p.OPS) | {'int','ref'})
        self.assertEqual(inventory['exclusions'], {
            **dict.fromkeys(gen.BASE + gen.MODEL_ONLY, 160),
            **dict.fromkeys(gen.ALIASES, 96), **dict.fromkeys(gen.PEERS, 64)})
        for case in map(gen.generate, range(160)):
            obs = gen.observations(case)
            self.assertEqual([(x.flag, x.accept) for x in obs], list(gen.ROUTES))
            self.assertEqual({x.callback for x in obs}, {'first', 'last'})
            for a, b in (obs[:2], obs[2:]):
                self.assertEqual(a.folded, b.folded)
                self.assertEqual((a.score, b.score), (-a.folded, a.folded))
                self.assertEqual(a.cleanup, b.cleanup)
                tail = ('peer', 'row') if case.peer else ('row',)
                self.assertEqual(a.cleanup[1:], (a.owner, *tail))
                self.assertCountEqual(a.cleanup, ('a', 'b', *tail))

    def test_replay_offsets_and_bounds(self):
        seed = 2**32-len(gen.MATRIX)
        window = runner.inventory(seed)
        other = runner.inventory(1 + seed % len(gen.MATRIX))
        for report in (window, other):
            seeds = report['control_seeds']
            self.assertEqual({k % 160 for k in seeds}, {0,31,32,63,64,95,96,127,128,159})
            self.assertTrue(set(seeds) <= {item['seed'] for item in report['cases']})
        self.assertEqual(runner.inventory(seed), window)
        self.assertNotEqual(window['cases'][0]['tree'], other['cases'][-1]['tree'])
        self.assertEqual(window['cases'][0]['factors'], other['cases'][-1]['factors'])
        for value in (seed+1, -1, True, 1.5):
            with self.subTest(value=value), self.assertRaises(ValueError):
                runner.inventory(value)
        case = gen.generate(63)
        with self.assertRaisesRegex(p.Invalid, 'ambiguous batch'):
            gen.source((case, case))
        with self.assertRaisesRegex(p.Invalid, 'isolate controls'):
            gen.source((case, gen.generate(0)), control='wrong-type')

    def test_frozen_examples_and_deferred_effects(self):
        expected = ['239826 -239826|-239826,16,15,17,18,34,32,26,20,21,22,19,',
                    '239826 239827|239826,16,15,17,18,34,33,19,',
                    '94311 -94292|-94311,14,8,6,4,2,5,7,1,15,17,18,19,',
                    '94311 3|94311,14,9,1,15,17,18,19,']
        case = gen.generate(0)
        # Neither the renderer nor the compiler is allowed to supply the oracle.
        with patch.object(p, 'render_expr', side_effect=AssertionError('rendered')), \
             patch.object(subprocess, 'run', side_effect=AssertionError('compiled')):
            observed = [o.line() for o in gen.observations(case)]
        self.assertEqual(observed, expected)
        body = (p.Stmt('note', expr=p.num(71)), p.Stmt('block', body=(
            p.Stmt('note', expr=p.num(72)), p.Stmt('note', expr=p.num(73)),
            p.Stmt('return', expr=p.var('score')))))
        obs = gen.observe(replace(case, observer=body), True, False)
        self.assertEqual(obs.trace, (73, 72, 71))

    def test_model_rejects_bad_lifetimes_types_and_missing_bindings(self):
        for seed, reason in ((i, r) for i in runner.NEGATIVE
                             for r in gen.controls(gen.generate(i)) + gen.MODEL_ONLY):
            with self.subTest(seed=seed, reason=reason):
                bad = gen.invalid(gen.generate(seed), reason)
                with self.assertRaisesRegex(p.Invalid, '^'+reason+'$'):
                    gen.observations(bad)
        # A declaration in a nested block cannot supply an outer reference.
        case = gen.generate(17)
        inner = p.Stmt('bind', 'inside', p.num(1))
        block = p.Stmt('block', body=(inner,))
        ret = p.Stmt('return', expr=p.var('inside'))
        with self.assertRaisesRegex(p.Invalid, 'out-of-scope'):
            gen.observations(replace(case, observer=(block, ret)))
        unselected = p.Expr('choice', (p.var('flag'), p.num(1), p.var('inside')))
        with self.assertRaisesRegex(p.Invalid, 'out-of-scope'):
            gen.observe(replace(case, observer=(replace(ret, expr=unselected),)), True, False)

    def test_direct_transfers_and_caller_aliases(self):
        for seed in (64, 95, 96, 127, 128, 159):
            with self.subTest(seed=seed):
                case = gen.generate(seed)
                src, lines = runner.batch([seed])
                self.assertNotIn('forward_', src)
                self.assertEqual(src.count(f':= give_{seed}(flag)'), 2)
                self.assertIn('view := alias[:]', src)
                self.assertIn('return -(view[0]', src)
                self.assertIn(f'(&slot, {case.transfer}, accept)', src)
                self.assertEqual(len(lines), 4)
                bad = {r: (text, site) for r, text, site in runner.controls(seed)}
                self.assertEqual(set(bad), set(gen.BASE + gen.ALIASES + (gen.PEERS if case.peer else ())))
                for reason, (text, site) in bad.items():
                    self.assertNotIn('#run', text)
                    self.assertIn('main :: proc() {\n}', text)
                    line = text.splitlines()[site['line']-1][site['column']-1:]
                    if reason in ('moved-view', 'moved-alias'):
                        self.assertTrue(line.startswith(reason.split('-')[1]+'[0]'))
                    if reason == 'discard-peer':
                        self.assertTrue(line.startswith('_,'))
        with self.assertRaisesRegex(ValueError, 'does not apply'):
            gen.invalid(gen.generate(0), 'moved-view')
        with self.assertRaisesRegex(p.Invalid, 'isolate controls'):
            gen.source([gen.generate(0)], control='moved-view')

    def test_repeated_owner_is_promoted_before_a_shallow_caller_copy(self):
        # Independent of the producer spelling, both observers must see the
        # old row head and the incremented peer head, including swapped slots.
        for seed, values in [(96, (32088611, 32231625)), (128, (10088711, 21201722)),
                             (159, (28269929, 10093811))]:
            case = gen.generate(seed)
            obs = gen.observations(case)
            self.assertEqual(tuple(x.folded for x in obs[::2]), values)
            self.assertEqual([x.score for x in obs], [i for n in values for i in (-n,n)])
        self.assertIn('saved, peer: []int, mark: int', gen.source([gen.generate(128)]))
        self.assertIn('peer, row, stamp := give_159', gen.source([gen.generate(159)]))

    def test_renderer_and_positive_batches_are_replayable(self):
        seeds = (63, 0)
        src, lines = runner.batch(seeds)
        self.assertEqual(src.count('#run'), 1)
        self.assertEqual(src.count('sample := through(a, reader)'), 2)
        self.assertIn('row, stamp := give_63(flag)', src)
        self.assertIn('.take(data) if !failed', src)
        self.assertIn('mark', src)
        self.assertIn('defer delete(', src)
        self.assertIn('switch flag', src)
        self.assertIn('tracking_allocator_destroy', src)
        self.assertNotIn('assert(', src)
        for i, seed in enumerate(seeds):
            alone, expected = runner.batch([seed])
            self.assertEqual(expected, lines[4*i:4*i+4])
            self.assertEqual(alone, gen.source([gen.generate(seed)]))
        for reason, bad, site in runner.controls(63):
            self.assertNotIn('#run', bad)
            self.assertIn('main :: proc() {\n}', bad)
            self.assertGreater(site['column'], 0)
            self.assertIn(reason, gen.CONTROLS)


class Campaign(unittest.TestCase):
    @staticmethod
    def packet(start=0):
        return dict(compiler='local', host=runner.host(), inventory=runner.inventory(start),
                    observed={key: runner.evidence(*args) for key, *args in runner.plan(start)})

    def test_fresh_release_cannot_omit_a_build_control_or_path(self):
        packet = self.packet()
        counts = runner.audit(packet, 'local')
        self.assertEqual(counts, dict(configurations=160, paths=640, executions=1920,
                                      rejections=92, diagnostics=94))
        with self.assertRaisesRegex(ValueError, 'compiler'):
            runner.audit(packet, 'old')
        for key in ('0/checked', '0/no-assert', '56/unchecked', '63/wrong-release',
                    '64/moved-view', '96/alias-release', '159/discard-peer', '152/no-assert'):
            bad = copy.deepcopy(packet)
            del bad['observed'][key]
            with self.assertRaisesRegex(ValueError, 'observations'):
                runner.audit(bad, 'local')
        for key in ('flags', 'paths', 'stdout', 'exit', 'source'):
            bad = copy.deepcopy(packet)
            bad['observed']['8/checked'][key] = 'changed'
            with self.assertRaisesRegex(ValueError, 'observations'):
                runner.audit(bad, 'local')
        bad = copy.deepcopy(packet)
        bad['inventory']['cases'].pop()
        with self.assertRaisesRegex(ValueError, 'inventory'):
            runner.audit(bad, 'local')

    def test_wrong_error_or_location_never_counts(self):
        _, src, site = next(runner.controls(0))
        path = Path('source.thor').resolve()
        pos = dict(file=str(path), line=site['line'], column=site['column'])
        entry = dict(pos=pos, type='error', code=site['code'], msgs=[site['message']])
        def result(*errors):
            return subprocess.CompletedProcess([], 1, stderr=json.dumps(dict(errors=errors)))
        runner.check_diagnostic(result(entry), path, site)
        self.assertIn(':= fresh(', src.splitlines()[pos['line']-1])
        for change in (dict(code=None), dict(msgs=['wrong']), dict(type='warning'),
                       dict(pos=dict(pos, line=1)), dict(pos=dict(pos, column=1)),
                       dict(pos=dict(pos, file='elsewhere.thor'))):
            with self.assertRaises(ValueError):
                runner.check_diagnostic(result(dict(entry, **change)), path, site)
        with self.assertRaises(ValueError):
            runner.check_diagnostic(result(entry, entry), path, site)

    def test_repeated_return_requires_both_rejections_at_the_return(self):
        path = Path('main.thor').resolve()
        for seed in (128, 159):
            site = next(site for reason, _, site in runner.controls(seed) if reason == 'released-result')
            pos = dict(file=str(path), line=site['line'], column=site['column'])
            a, b = [dict(type='error', code=site['code'], pos=pos, msgs=[msg]) for msg in site['slots']]

            def result(*entries):
                return subprocess.CompletedProcess([], 1, stderr=json.dumps(dict(errors=entries)))

            runner.check_diagnostic(result(b, a), path, site)
            for errors in ((a,), (a, a), (b, b), (a, b, b), (a, dict(b, pos=dict(pos, column=1)))):
                with self.assertRaises(ValueError):
                    runner.check_diagnostic(result(*errors), path, site)

    def test_unexpected_acceptance_cannot_run_control(self):
        _, src, site = next(runner.controls(32))
        ok = subprocess.CompletedProcess([], 0, stderr='{"errors":[]}')
        with patch.object(subprocess, 'run', return_value=ok) as invoke:
            with self.assertRaises(ValueError):
                runner.run_one(src, 'checked', None, site, 'compiler')
        self.assertEqual(invoke.call_count, 1)
        args = invoke.call_args.args[0]
        self.assertEqual(args[1], 'check')
        self.assertFalse(any(str(arg).startswith('-out:') for arg in args))
        self.assertFalse(invoke.call_args.kwargs['cwd'].exists())

    def test_wrong_observation_is_a_failure(self):
        src, expected = runner.batch([1])
        def compile_or_run(cmd, **kwargs):
            if len(cmd) != 1:
                Path(cmd[-1].split(':', 1)[1]).touch()
                return subprocess.CompletedProcess(cmd, 0, '', '{"error_count":0}')
            return subprocess.CompletedProcess(cmd, 0, '\n'.join(reversed(expected)), '')
        with patch.object(subprocess, 'run', side_effect=compile_or_run):
            with self.assertRaisesRegex(ValueError, 'path 0'):
                runner.run_one(src, 'unchecked', expected, None, 'compiler')

    def test_release_requires_the_fixed_matrix_and_matching_compiler(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            task = test_tiers.Run(test_tiers.arguments(['release']), root)
            task.summary['compiler'] = 'local'
            packet = self.packet()
            def command(name, *args, **kwargs):
                if name == 'compositions':
                    self.assertEqual(args[-2:], ('run', root/'compositions.json'))
                    args[-1].write_text(json.dumps(packet))
            with patch.object(task, 'command', side_effect=command) as calls, patch.object(task, 'log'), \
                    patch.object(task, 'deep_ownership_checks') as ownership, \
                    patch.object(task, 'execution_checks') as execution, \
                    patch.object(task, 'continuous_checks') as continuous:
                task.campaign(2)
                self.assertEqual([c.args[0] for c in calls.call_args_list], ['campaign','compositions'])
                self.assertEqual(task.summary.pop('compositions')['paths'], 640)
                packet['compiler'] = 'different'
                with self.assertRaisesRegex(ValueError, 'compiler'):
                    task.campaign(2)
                packet = self.packet(1)
                with self.assertRaisesRegex(ValueError, 'fixed'):
                    task.campaign(2)
                self.assertNotIn('compositions', task.summary)
                ownership.assert_called_once_with(2)
                execution.assert_called_once_with()
                continuous.assert_called_once_with()
