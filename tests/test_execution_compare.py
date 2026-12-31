"""Regression tests for the Stage 3 comparisons. The full matrix runs in release."""
from copy import deepcopy
from dataclasses import replace
import itertools
import json
from pathlib import Path
import queue
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as native
from tools import test_tiers
from verification.practical import execution_compare as runner, execution_editor as editor
from verification.practical import compositions as gen, execution_sources as src


class Forms(unittest.TestCase):
    def test_odin_is_independent_and_effects_are_sequenced(self):
        cases = tuple(map(gen.generate, range(160)))
        with patch.object(gen.p, 'render_expr', side_effect=AssertionError), \
                patch.object(gen, 'source', side_effect=AssertionError), \
                patch.object(gen, 'observe', side_effect=AssertionError):
            reference = src.reference(cases)
        for forbidden in ('#run', '#runtime', 'fn(', '[-1]', 'through(', 'Reader(', 'pick(',
                          ' or_else ', ' :> ', ' ~:= ', '@(contract', '__thor'):
            self.assertNotIn(forbidden, reference)
        self.assertEqual(reference.count('observe(produce_'), 640)
        self.assertEqual(reference.count(' :: proc(flag: bool) -> int'), 160)
        self.assertIn('record(t, ', reference)
        self.assertIn('defer record(t, ', reference)
        self.assertIn('if !accept { score = -score }', reference)
        self.assertIn('bad_free_array', reference)

    def test_rewrite_is_an_involution_across_all_layouts_and_aliases(self):
        for seed in range(160):
            case = gen.generate(seed)
            changed = src.rewrite(case)
            self.assertEqual(src.rewrite(changed), case)
            self.assertEqual(changed.caller, case.caller[::-1])
            self.assertEqual({k for k in case.config if case.config[k] != changed.config[k]},
                             {'branch','guard','test','exit'})
            self.assertEqual(gen.observations(case), gen.observations(changed))
            self.assertNotEqual(gen.source([case]), gen.source([changed]))

    def test_forms_change_calls_and_staging_without_changing_the_prediction(self):
        cases = tuple(map(gen.generate, runner.baseline.control_seeds(0)))
        variants = {form: src.variant(cases, form) for form in src.FORMS}
        self.assertEqual(len(set(variants.values())), 8)
        for form, code in variants.items():
            self.assertEqual(code.count(' := #runtime fold_'), 20)
            self.assertEqual(code.count('fmt.print(runtime_'), 40)
            self.assertEqual(code.count('#run fold_all()'), 1)
            self.assertEqual('[]$T' in code, not form.specialized)
            self.assertEqual('through :: fn(xs: []int,' in code, form.specialized)
            self.assertEqual('reader: Reader' in code, not form.direct)
            self.assertEqual('pick(' in code, not form.direct)
            self.assertEqual('combine(' in code, form.direct)
            self.assertEqual('through(a, !flag)' in code, form.direct)
            self.assertEqual('through(a, flag)' in code, form.direct)
            self.assertEqual('Reader(' in code, not form.direct)
            self.assertNotIn('assert(', code)
        # Reject a bogus rewrite even if all native backends would agree on it.
        bad = replace(cases[0], bases=(1, 2))
        with patch.object(src, 'rewrite', return_value=bad):
            with self.assertRaisesRegex(ValueError, 'bad rewrite'):
                src.variant(cases[:1], src.FORMS[-1])

    def test_denominators_and_rotated_seed_groups(self):
        for start in (0, 20261230):
            tasks = list(runner.plan(start))
            self.assertEqual(len({t.key for t in tasks}), 72)
            for cmd, profile in itertools.product(('odin','transpile'), ('checked','release')):
                group = [t for t in tasks if (t.command, t.profile) == (cmd, profile)]
                self.assertEqual([s for t in group for s in t.seeds], list(range(start,start+160)))
                self.assertEqual(sum(len(t.expected) for t in group), 640)
            variants = [t for t in tasks if t.command == 'run']
            self.assertEqual(len(variants), 32)
            self.assertEqual({t.profile for t in variants}, {'checked','no-assert','unchecked','release'})
            self.assertEqual(len({t.expected for t in variants}), 1)
            self.assertEqual(len({t.source for t in variants}), 8)
            for t in variants:
                self.assertEqual([i % 160 for i in t.seeds], [0,31,32,63,64,95,96,127,128,159])
                self.assertEqual(t.identity['comptime'], 'required')
                for row in t.expected:
                    runtime, staged, _ = row.split(' ')
                    self.assertEqual(runtime, staged)


def observed(task):
    native = {'transpile':'a'*64, 'odin':task.identity['source'], 'run':None}[task.command]
    return dict(**task.identity, runs={k: dict(rows=list(task.expected), exit=0, native_source=native)
                                       for k in task.history})


def edited(edit):
    rows = [dict(type='warning' if edit.repaired else 'error', pos=edit.primary, msgs=[message],
                 code=edit.site['code'] or 'thor', related=[dict(message=m, pos=p) for m,p in edit.notes])
            for message in edit.site.get('slots', [edit.site['message']])]
    if edit.site['code'] is None:
        for item in rows:
            del item['code']
    return dict(source=runner.digest(edit.src.encode()), exit=0 if edit.repaired else 1,
                cli=rows, tls=editor.from_cli(edit, rows))


class Execution(unittest.TestCase):
    def test_missing_history_reordered_effects_wrong_staging_and_output_drift(self):
        task = runner.Task('sample', 'transpile', 'checked', (0,), 'source', ('10 7|4,5,6,',))
        good = observed(task)
        runner.check_task(task, good)
        for field, value in (('rows', ['10 7|5,4,6,']), ('rows', ['10 7|4,6,']),
                             ('rows', ['10 7|4,4,5,6,']), ('rows',['11 7|4,5,6,']),
                             ('rows', ['10 8|4,5,6,']), ('native_source','b'*64), ('exit', 1)):
            packet = deepcopy(good)
            packet['runs']['warm'][field] = value
            with self.assertRaises(ValueError):
                runner.check_task(task, packet)
        for key in ('warm','cold'):
            packet = deepcopy(good)
            del packet['runs'][key]
            with self.assertRaises(ValueError):
                runner.check_task(task, packet)
        for changes in (dict(flags=['-o:speed']), dict(source='b'*64), dict(seeds=[1]), dict(comptime='override')):
            with self.assertRaises(ValueError):
                runner.check_task(task, dict(good, **changes))

    def test_transpile_requires_original_bytes_and_no_fallback_or_stale_output(self):
        task = runner.Task('sample', 'transpile', 'checked', (0,), 'source', ('1 1|1,',))
        for mode in ('pass', 'reject', 'replace', 'drift', 'stale', 'no-cache'):
            calls = []
            def invoke(argv, cwd, **kwargs):
                calls.append(argv)
                target = cwd/'out/main.odin'
                if argv[0] == 'compiler':
                    self.assertFalse(target.exists())
                    self.assertFalse((cwd/('result'+runner.EXE_SUFFIX)).exists())
                    if len(calls) == 1:
                        self.assertFalse((cwd/'cache').exists())
                        (cwd/'cache').mkdir()
                        if mode != 'no-cache':
                            (cwd/'cache/state').touch()
                    else:
                        self.assertTrue((cwd/'cache/state').is_file())
                    target.parent.mkdir()
                    if mode != 'stale' or len(calls) == 1:
                        target.write_text('changed' if len(calls)>1 and mode=='drift' else 'emitted')
                    return subprocess.CompletedProcess(argv,0,str(target)+'\n','')
                if argv[0] == 'odin':
                    self.assertEqual(argv[1:4], ['build',target,'-file'])
                    if mode == 'reject':
                        return subprocess.CompletedProcess(argv,1,'','rejected')
                    if mode == 'replace':
                        target.write_text('repair')
                    Path(argv[4].removeprefix('-out:')).touch()
                    return subprocess.CompletedProcess(argv,0,'','')
                return subprocess.CompletedProcess(argv,0,'1 1|1,\n','')
            with patch.object(subprocess, 'run', side_effect=invoke):
                if mode == 'pass':
                    runner.observe(task, 'compiler', 'odin')
                else:
                    with self.assertRaises(ValueError):
                        runner.observe(task, 'compiler', 'odin')
            self.assertEqual(len(calls), {'reject':2, 'replace':2, 'stale':4, 'no-cache':3}.get(mode,6))

    def test_malformed_cli_or_acceptance_never_runs_a_rejected_program(self):
        edit = next(editor.edits(0))
        for result in (subprocess.CompletedProcess([],0,'','{"error_count":0,"errors":[]}'),
                       subprocess.CompletedProcess([],1,'','{"error_count":1,"errors":[]}')):
            with tempfile.TemporaryDirectory() as tmp, patch.object(subprocess, 'run', return_value=result) as run:
                with self.assertRaises(ValueError):
                    editor.cli_check(edit, 'compiler', Path(tmp)/'input.thor', {})
                self.assertEqual(run.call_count, 1)
                self.assertEqual(run.call_args.args[0][1], 'check')


class Diagnostics(unittest.TestCase):
    def test_every_edit_has_an_unambiguous_document_anchor(self):
        counts = [0,0,0,0]
        endings = {}
        for seed in runner.baseline.control_seeds(0):
            previous = set()
            for edit in editor.edits(seed):
                packet = edited(edit)
                editor.check(edit, packet)
                pos = edit.primary
                anchor = (pos['line'],pos['column'],edit.site['message'])
                self.assertNotIn(anchor, previous)
                previous.add(anchor)
                data = edit.src.encode()
                prefix = data[:pos['offset']].decode()
                self.assertEqual(prefix.count('\n')+1,pos['line'])
                line = prefix.split('\n')[-1]
                token = data[pos['offset']:pos['end_offset']].decode()
                self.assertEqual(pos['column'],len(line.encode('utf-16-le'))//2+1)
                self.assertEqual(pos['end_column'],pos['column']+len(token))
                if edit.repaired:
                    counts[3] += 1
                    self.assertIn('#run fold_all()',edit.src)
                else:
                    self.assertIn('λ😀',line)
                    self.assertNotIn('#run',edit.src)
                    self.assertNotIn('    verify(',edit.src)
                    endings.setdefault(edit.reason,set()).add('\r\n' in edit.src)
                    counts[0] += 1
                    counts[1] += len(packet['tls'])
                    counts[2] += len(packet['tls'])*len(edit.notes)
        self.assertEqual(counts, [92,94,56,10])
        self.assertTrue(all(v == {False, True} for v in endings.values()))

    def test_endpoints_note_origins_and_duplicate_results(self):
        for seed in (128,159):
            edit = next(e for e in editor.edits(seed) if e.reason == 'released-result')
            packet = edited(edit)
            packet['cli'].reverse()
            editor.check(edit, packet)
            for source in ('cli','tls'):
                for field in ('duplicate', 'omit', 'origin', 'end', 'message', 'code'):
                    current = deepcopy(packet)
                    rows = current[source]
                    if field == 'duplicate':
                        rows[1] = deepcopy(rows[0])
                    elif field == 'omit':
                        rows.pop()
                    elif field == 'origin':
                        rows[0]['related'].pop()
                    elif field == 'end':
                        if source == 'cli':
                            rows[0]['pos']['end_offset'] -= 1
                        else:
                            rows[0]['range']['end']['character'] -= 1
                    elif field == 'message' and source == 'cli':
                        rows[0]['msgs'] = ['wrong']
                    else:
                        rows[0][field] = 'wrong'
                    with self.assertRaises(ValueError):
                        editor.check(edit,current)
            # Even two implementations agreeing on the wrong span must fail.
            current = deepcopy(packet)
            current['cli'][0]['related'][0]['pos']['column'] += 1
            current['tls'][0]['related'][0]['range']['start']['character'] += 1
            with self.assertRaises(ValueError):
                editor.check(edit,current)

    def test_stale_empty_and_unrelated_publications_are_not_evidence(self):
        uri = 'file:///edit/main.thor'
        wrong = 'file:///saved/main.thor'
        class Client:
            def __init__(self, events):
                self.events = iter(events)
            def next(self, timeout):
                msg = next(self.events,None)
                if msg is None:
                    raise queue.Empty()
                return msg

        def message(items, doc=uri):
            rows = deepcopy(items)
            for d in rows:
                d['relatedInformation'] = [dict(message=n['message'],location=dict(uri=doc,range=n['range']))
                                           for n in d.pop('related')]
            return dict(method='textDocument/publishDiagnostics', params=dict(uri=doc,diagnostics=rows))

        changes = {e.reason:e for e in editor.edits(128)}
        old = edited(changes['moved-read'])['tls']
        for reason in ('moved-alias','repair'):
            edit = changes[reason]
            fresh = edited(edit)['tls']
            stale = [dict(method='window/logMessage'),message([]),message(old),message(fresh,wrong)]
            with self.assertRaisesRegex(ValueError,'missing current'):
                editor.publication(Client(stale),uri,edit)
            current = message(fresh)
            result = editor.publication(Client(stale+[current]),uri,edit)
            self.assertEqual(result,fresh)
            if edit.notes:
                current['params']['diagnostics'][0]['relatedInformation'][0]['location']['uri'] = wrong
                with self.assertRaisesRegex(ValueError, 'related URI'):
                    editor.publication(Client([current]),uri,edit)


class Release(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.hashes = dict(compiler='main', odin='native', tls='editor')
        cls.data = dict(start=0, host=runner.host(), tools=cls.hashes,
                        executions={t.key:observed(t) for t in runner.plan(0)},
                        edits={str(k):{e.reason:edited(e) for e in editor.edits(k)}
                               for k in runner.baseline.control_seeds(0)})

    def test_release_consumes_complete_fixed_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            job = test_tiers.Run(test_tiers.arguments(['release']),root)
            job.summary['compiler'] = 'main'
            def command(name,*args):
                self.assertEqual(name,'execution')
                self.assertEqual(args[-3:],('verification.practical.execution_compare','run',root/'execution.json'))
                args[-1].write_text(json.dumps(packet))
            with patch.object(job,'command',side_effect=command), patch.object(job,'log'), \
                    patch.object(runner,'tools',return_value={}), patch.object(runner,'signatures',return_value=self.hashes):
                packet = self.data
                job.execution_checks()
                self.assertEqual(job.summary.pop('execution'),dict(configurations=160,forms=8,tasks=72,
                                 paths=dict(odin=1280,transpile=2560,run=2560),rejections=92,errors=94,related=56,repairs=10))
                for key, value in [('start',1), ('host','other'), ('tools',dict(self.hashes,tls='other')),
                                   ('tools',dict(self.hashes,odin='other')),('tools',dict(self.hashes,compiler='other'))]:
                    packet = dict(self.data, **{key:value})
                    with self.assertRaises(ValueError):
                        job.execution_checks()
                job.summary['compiler'] = 'replaced'
                packet = self.data
                with self.assertRaisesRegex(ValueError, 'compiler changed'):
                    job.execution_checks()
                self.assertNotIn('execution',job.summary)

    def test_missing_extra_and_mismatched_records_fail_replay(self):
        for section in ('edits','executions'):
            for action in ('drop','extra','omit-one'):
                packet = deepcopy(self.data)
                records = packet[section]
                key = next(iter(records))
                if action == 'drop':
                    del records[key]
                elif action == 'extra':
                    records['extra'] = records[key]
                elif section == 'edits':
                    del records[key]['repair']
                else:
                    records[key]['runs']['native']['rows'].pop()
                with self.assertRaises(ValueError):
                    runner.audit(packet,self.hashes)


class NativeDivergence(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def test_real_backends_detect_wrong_but_well_defined_outputs(self):
        cases = (gen.generate(128),)
        paths = runner.tools()
        mutations = (
            ('odin', 'checked', src.reference(cases),
             'record(&t, score)', 'record(&t, score); record(&t, score)'),
            ('transpile', 'no-assert', gen.source(cases),
             'peer[0] = peer[0] + 1', 'peer[0] = peer[0] + 2'),
            ('run', 'unchecked', src.variant(cases, src.FORMS[-1]),
             'fmt.print(runtime_0,', 'fmt.print(runtime_0 + 1,'),
        )
        for command, profile, original, old, new in mutations:
            with self.subTest(command=command):
                changed = original.replace(old,new,1)
                self.assertNotEqual(changed, original)
                expected = runner.predictions(cases, runtime=command=='run')
                task = runner.Task('control', command, profile, (128,), changed, expected)
                # A rejected source or failed native build is not a detection.
                with self.assertRaisesRegex(ValueError, 'row 0: expected'):
                    runner.observe(task, paths['compiler'], paths['odin'])
