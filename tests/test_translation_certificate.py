"""Independent replay from untrusted Rust witness data and saved Odin."""
from contextlib import redirect_stdout
from copy import deepcopy
import hashlib
import io
import json
import shutil
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as base
from tests.test_translation_composition import fixture
from tools import translation_artifacts, verify_translation as v
from tools.translation_matrix import Replay, one
from tools.translation_certificate import Certificate as Saved
from tools.translation_project import collect


QUAD = 'package main\nquad :: fn(x: int) -> int { 4 * x }\nmain :: proc() {}\n'


def program(sig, body, name='scale'):
    return f'''package main
import "core:fmt"
// Non-ASCII trivia before both definitions. λ 🍋
{name} :: fn({sig}) -> int {{ {body} }}
main :: proc() {{
    x := 3
    y := 5
    z := {name}(x,y)
    fmt.println(z)
}}
'''


class Certificate(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cls.engine = None
        cls.kernel = staticmethod(v.kernel)

    @classmethod
    def context(cls):
        if cls.engine is None:
            cm = cls.kernel(v.PROJECT_MODELS)
            cls.engine = Replay(cm.__enter__())
            cls.addClassCleanup(cm.__exit__, None, None, None)
        return cls.engine

    def emit(self, path=None, *, enabled=True, mode='normal', folder='out'):
        self.out = self.root / folder
        self.manifest = self.out / 'thor-certificate.json'
        self.entry = path or self.app
        args = [str(base.RUST), 'transpile', str(self.entry), '--output-dir', str(self.out),
                '--cache-dir', str(self.root/'cache'), '--source-maps', '--comptime=' + mode]
        if enabled:
            args.append('--certificate')
        run = subprocess.run(args, text=True, capture_output=True, timeout=120)
        self.assertEqual(run.returncode, 0, run.stderr)
        if enabled:
            return json.loads(self.manifest.read_bytes())

    def replay(self, expected='verified', *, mode='normal', engine=None, extra=()):
        # A fresh producer invocation, including "check", would make the
        # detached test circular. Only the existing parser is a dependency.
        calls = []
        original = subprocess.run

        def limited(argv, *args, **kwargs):
            if Path(argv[0]).resolve() == base.RUST.resolve():
                calls.append(argv[1])
                if argv[1] != 'ast':
                    self.fail(f'producer invoked during replay: {argv}')
            return original(argv, *args, **kwargs)

        def driver(models):
            return (engine or self.context()).kernel(models)

        argv = ['verify-translation', '--project', '--compiler', str(base.RUST), str(self.entry),
                '--certificate', str(self.out), '--comptime=' + mode, '--json', *extra]
        with patch.object(sys, 'argv', argv), patch.object(v, 'kernel', driver), \
                patch.object(subprocess, 'run', limited), redirect_stdout(io.StringIO()) as text:
            code = v.main()
        report = json.loads(text.getvalue())
        self.assertEqual(report['scope'], 'certificate')
        self.assertEqual(report['status'], expected, report['detail'])
        self.assertEqual(code, {'verified': 0, 'mismatch': 1, 'unsupported': 2, 'malformed': 3}[expected])
        if expected == 'verified':
            self.assertGreaterEqual(len(calls), 2)
            self.assertEqual(report['theorem'], 'ThorCertificate.preserve')
            self.assertEqual(report['resolution']['status'], 'checked')
        return report

    def test_scalar(self):
        for body in ('4 * x', 'return 4 * x'):
            with self.subTest(body=body):
                self.source.write_text(QUAD.replace('4 * x', body))
                cert = self.emit()
                report = self.replay()
                self.assertEqual(report['certificate']['steps'], 3)
                expected = 'explicit' if body.startswith('return') else 'tail'
                self.assertEqual([s['rule'] for s in cert['files'][0]['steps']], ['fn', expected, 'proc'])
        for i, (sig, body) in enumerate([
            ('x, y: int', 'return 4 * y + x'),
            ('x: int, y: int', '5 * x + y'),
            ('x: int, y: int', 'if x < 0 { return y }\n    x * 2 + y'),
        ]):
            with self.subTest(body=body):
                self.source.write_bytes(program(sig, body, f'fresh_{i}').replace('\n','\r\n').encode())
                self.emit()
                self.replay()

    def test_data_and_inventory(self):
        self.source.write_text(QUAD)
        doc = self.emit()
        self.replay('mismatch', mode='required')
        self.replay('unsupported', extra=['--odin', str(self.out)])
        self.manifest.write_text('{"schema":0,"schema":1}')
        self.replay('malformed')
        for field, value in [('schema', 'v2'), ('arch', 'other'), ('profile', 'unchecked'), ('system','other')]:
            self.manifest.write_text(json.dumps({**doc, field: value}))
            self.replay('malformed' if field == 'schema' else 'mismatch')
        for field, value, expected in [
            ('rule', 'proc', 'mismatch'), ('node', 98765, 'mismatch'),
            ('source', [21,47], 'mismatch'), ('target', [21,47], 'mismatch'),
            ('inputs', [[39,48],[21,38]], 'mismatch'), ('next', 1, 'mismatch'),
            ('next', 0, 'malformed'), ('inputs', [[True, 3]], 'malformed'),
            ('node', False, 'malformed'), ('target', [-1, 1], 'malformed'),
            ('rule', 'theorem fake', 'malformed'), ('extra', 'unknown', 'malformed'),
        ]:
            with self.subTest(field=field, value=value):
                forged = deepcopy(doc)
                forged['files'][0]['steps'][0][field] = value
                self.manifest.write_text(json.dumps(forged))
                self.replay(expected)
        for case in ('missing','repeat','file','extra','swap'):
            with self.subTest(case=case):
                forged = deepcopy(doc)
                row = forged['files'][0]
                ops = row['steps']
                if case == 'missing':
                    ops.pop(1)
                    ops[-1]['next'] -= 1
                elif case == 'repeat':
                    ops.append(ops[0])
                elif case == 'swap':
                    ops[0]['target'], ops[-1]['target'] = ops[-1]['target'], ops[0]['target']
                elif case == 'file':
                    row['file'] = '../other.odin'
                else:
                    forged['files'].append(row)
                self.manifest.write_text(json.dumps(forged))
                self.replay('malformed' if case in ('repeat','extra') else 'mismatch')
        self.manifest.write_text(json.dumps(doc))
        self.source.write_text(QUAD.replace('4 *','8 *'))
        self.replay('mismatch')
        self.source.write_text(QUAD)
        (self.out/'unrelated.odin').write_text('package main\n')
        self.replay('mismatch')

    def corrupt(self, doc, before, after, suffix=''):
        index, = [i for i, item in enumerate(doc['files']) if item['file'].endswith(suffix)]
        f = doc['files'][index]
        dest = self.out/f['file']
        data = dest.read_bytes()
        self.assertEqual(data.count(before), 1, before)
        wrong = data.replace(before, after)
        dest.write_bytes(wrong)
        # A faulty producer can supply the right hash AND adjust its
        # witness offsets. Neither should authorize a semantic change.
        bad = deepcopy(doc)
        row = bad['files'][index]
        row['target'] = hashlib.sha256(wrong).hexdigest()
        end = data.index(before) + len(before)
        for step in row['steps']:
            step['target'] = [i + (len(after)-len(before) if i >= end else 0) for i in step['target']]
        self.manifest.write_text(json.dumps(bad))
        try:
            return self.replay('mismatch')
        finally:
            dest.write_bytes(data)
            self.manifest.write_text(json.dumps(doc))

    def test_index_stops_are_located_and_distinct_from_rejection(self):
        from verification.practical.independent_cases import CASES
        audit = base.ROOT/'verification/practical/indexing-audit.jsonl'
        samples = {c['name']:c['source'] for c in map(json.loads, audit.read_text().splitlines())}
        samples.update({case.name:case.sources()['main.thor'] for case in CASES})
        # Exercise byte-to-column conversion and ignore an operator in trivia.
        samples['division'] = samples['sum-index'].replace('i+j', 'i /* 🌊 / */ / j')
        for name, fragments in [
            ('unsigned', ('main.thor(5:10)', 'native type int')),
            ('switch i', ('main.thor(5:23)', 'ordinary switch values')),
            ('switch i+j', ('main.thor(5:25)', 'ordinary switch values')),
            ('division', ('main.thor(5:22)', "unsupported subscript operator '/'")),
            ('symbol-record', ('main.thor(6:9)', 'scalar generic read', 'main.thor(3:45)')),
        ]:
            with self.subTest(name=name):
                self.source.write_bytes(samples[name].encode())
                check = subprocess.run([base.RUST, 'check', self.app, '--cache-dir', self.root/'cache',
                                        '--output-dir', self.root/'checked', '-thread-count:1'],
                                       cwd=self.root, capture_output=True, timeout=60)
                self.assertEqual(check.returncode, 0, check.stderr)
                self.emit(folder=name)
                saved = self.replay('unsupported')
                live = one(self.context(), base.RUST, self.app, 'normal')
                for row in (live, saved):
                    self.assertEqual(row['status'], 'unsupported', row)
                    self.assertNotIn('theorem', row)
                    for part in fragments:
                        self.assertIn(part, row['detail'])
        # The original subtraction stop should still be resolved.
        self.source.write_text(samples['body N-1'])
        self.emit(folder='repaired')
        self.replay()
        live = one(self.context(), base.RUST, self.app, 'normal')
        self.assertEqual(live['status'], 'verified', live['detail'])

    def test_wrong_access_points_to_the_subscript_or_extent(self):
        from verification.practical.independent_cases import CASES
        cases = {c.name:c for c in CASES}
        exceptions = {
            'wrong-local': '(2:40) array length [52, 55]',
            'fold-runtime': '(9:10) initializer [185, 202]',
            'different-argument': '(3:10) initializer [54, 67]',
            'erase-alias': '(7:9) type [156, 159]',
        }
        for name, default in [('sum-index','(5:10) subscript [71, 74]'),
                              ('extent-expression','(2:29) array length [41, 44]'),
                              ('symbol-last','(2:40) subscript [52, 55]'),
                              ('symbol-folded-read', None)]:
            case = cases[name]
            self.source.write_bytes(case.sources()['main.thor'].encode())
            doc = self.emit(folder=name)
            self.replay()
            for label, before, after in case.changes:
                with self.subTest(name=name, edit=label):
                    expected = exceptions.get(label, default)
                    row = self.corrupt(doc, before.encode(), after.encode(), suffix='main.odin')
                    self.assertIn('main.thor'+expected, row['detail'])
                    self.assertIn('target byte', row['detail'])
                    self.assertNotIn('theorem', row)
                    # The live comparison has no saved control records. It
                    # should identify the same operation from the source.
                    file, = self.out.rglob('main.odin')
                    candidate = self.root/'changed.odin'
                    candidate.write_bytes(file.read_bytes().replace(before.encode(), after.encode()))
                    argv = ['verify-translation', '--project', '--compiler', str(base.RUST), str(self.app),
                            '--odin', str(candidate), '--json']
                    with patch.object(sys, 'argv', argv), patch.object(v, 'kernel', self.context().kernel), \
                            redirect_stdout(io.StringIO()) as text:
                        code = v.main()
                    live = json.loads(text.getvalue())
                    self.assertEqual((code, live['status']), (1, 'mismatch'), live['detail'])
                    self.assertIn('main.thor'+expected, live['detail'])
                    self.assertIn('target byte', live['detail'])
            self.replay()

    def test_wrong_translation(self):
        self.source.write_text(program('x, y: int', '4 * x + y'))
        doc = self.emit()
        self.replay()
        for edit in (b'4 + x + y', b'4 * y + y', b'400 * x + y', b'4 * x - y'):
            with self.subTest(edit=edit):
                report = self.corrupt(doc, b'4 * x + y', edit)
                self.assertIn('target byte', report['detail'])
                self.assertIn('main.thor(4:', report['detail'])
                self.assertIn('tail [', report['detail'])
                self.assertIn('main.odin [', report['detail'])
        self.corrupt(doc, b'return 4 * x + y', b'4 * x + y')
        self.corrupt(doc, b'scale(x,y)', b'scale(y,x)')
        self.corrupt(doc, b'-> int', b'-> u64')

    def test_kernel_mutations(self):
        # Bypass the Python witness checks. Even if they accepted malformed
        # sites the independently checked term must reject them.
        self.source.write_text(QUAD)
        self.emit()
        saved = Saved(self.out, self.app, 'normal')
        project = collect(base.RUST, self.app, v.Unit, certificate=saved)
        saved.check(base.RUST, project)
        engine = self.context()
        project.replay(engine, engine.script, saved)
        with engine.script.open('a') as script:
            script.write('''
open ThorCertificate
def w := witnesses[0]
def dropReturn := { w with src := w.src.take 1 ++ w.src.drop 2 }
def relabel := { w with src := w.src.map (fun (s : ThorCertificate.Site) =>
    match s.rule with | .tail => {s with rule := .explicit} | _ => s) }
def shiftTarget := { w with dst := w.dst.map (fun (s : ThorCertificate.Site) => {s with start := s.start + 1}) }
example : ¬ validate units [] := by decide +kernel
example : ¬ validate units [w,w] := by decide +kernel
example : ¬ validate units [dropReturn] := by decide +kernel
example : ¬ validate units [relabel] := by decide +kernel
example : ¬ validate units [shiftTarget] := by decide +kernel
example : ¬ validate units [{w with dst := w.dst.reverse}] := by decide +kernel
def altered : List String := units[0].target.map (fun s => if s == "*" then "+" else s)
example : ¬ agrees {units[0] with target := altered} w := by decide +kernel
''')
        engine(str(engine.script))

    def test_named_cleanup(self):
        doc = self.emit(fixture('named_array'))
        report = self.replay()
        self.assertEqual(report['certificate']['steps'], 5)
        for before, after in [
            (b'defer board[0] = 99', b'board[0] = 99'),
            (b'board[0] = 99', b'board[1] = 99'),
            (b'if early do return', b'if false do return'),
            (b'board[i] = i', b'board[i] = 0'),
        ]:
            with self.subTest(before=before):
                self.corrupt(doc, before, after)

    def test_composed(self):
        for name in ('implicit_returns', 'pure_callbacks', 'slice_access', 'scoped_owners',
                     'comptime_modes', 'or-else-lists', 'string-repetition'):
            with self.subTest(example=name):
                self.emit(base.ROOT/'examples'/name, folder=name+'-out')
                self.replay()

    def test_lifted_callback(self):
        doc = self.emit(base.ROOT/'examples/default_callbacks')
        result = self.replay()
        self.assertEqual(result['certificate']['steps'], 13)
        file, = doc['files']
        owner, exit_, helper, body = file['steps'][:4]
        self.assertLess(helper['source'][0], exit_['source'][0])
        self.assertGreater(helper['target'][0], owner['target'][1])
        self.assertEqual([owner['next'], helper['next'], body['next']], [2, 4, 4])
        for old, new in [
            (b'return i < j', b'return j < i'),
            (b'proc(i, j: $E)', b'proc(i, j: int)'),
            (b'return i > j', b'return i < j'),
            (b'return a.age < b.age', b'return a.age < a.age'),
        ]:
            with self.subTest(old=old):
                self.corrupt(doc, old, new)
        # A matching callback type does not authorize substituting a
        # different declaration. Nor may a child move into its former parent.
        for field, value in [('next', 4), ('target', helper['target'])]:
            bad = deepcopy(doc)
            bad['files'][0]['steps'][0][field] = value
            self.manifest.write_text(json.dumps(bad))
            self.replay('mismatch')

    def test_new_comparator(self):
        src = (base.ROOT/'examples/default_callbacks/demo.thor').read_text()
        self.source.write_text(src.replace('sorted', 'ordered').replace('less', 'cmp')
                               .replace('i < j', 'i <= j'))
        doc = self.emit()
        self.replay()
        self.corrupt(doc, b'return i <= j', b'return i < j')
        data = (self.out/doc['files'][0]['file']).read_bytes()
        injection = data.split(b'ordered(numbers, cmp=', 1)[1].split(b')', 1)[0]
        self.corrupt(doc, b'ordered(numbers, cmp='+injection+b')', b'ordered(numbers)')

    def test_distinct_defaults(self):
        src = (base.ROOT/'examples/default_callbacks/demo.thor').read_text()
        first, last = src.index('sorted ::'), src.index('Person ::')
        other = src[first:last].replace('sorted ::', 'other ::').replace('i < j', 'i > j')
        self.source.write_text((src[:last]+other+src[last:]).replace(
            'ascending := sorted(numbers)',
            'second := other(numbers)\n    defer delete(second)\n    ascending := sorted(numbers)'))
        doc = self.emit()
        self.replay()
        data = (self.out/doc['files'][0]['file']).read_bytes()
        one = data.split(b'sorted(numbers, less=', 1)[1].split(b')', 1)[0]
        two = data.split(b'other(numbers, less=', 1)[1].split(b')', 1)[0]
        self.assertNotEqual(one, two)
        # Both helpers are in scope and have the same generic type.
        self.corrupt(doc, b'other(numbers, less='+two, b'other(numbers, less='+one)

    def test_runtime_packages(self):
        for example in ('imports', 'deepclone', 'switch_comparisons', 'no_alloc_io'):
            with self.subTest(example=example):
                doc = self.emit(base.ROOT/'examples'/example, folder=example+'-out')
                report = self.replay()
                support = report['certificate']['runtime']
                self.assertEqual(set(support), {'basic/basic.thor', 'intrinsics/intrinsics.thor',
                                                'parallel/pmap.thor'})
                self.assertEqual(support['parallel/pmap.thor']['defaults'], 4)
                self.assertGreater(support['basic/basic.thor']['fields'], 0)
                self.assertEqual(report['certificate']['runtime_steps'],
                                 sum(len(row['steps']) for row in doc['files'] if '/runtime/' in row['file']))

    def test_runtime_layout_changes(self):
        source = '''package main
import * "thor:basic"
Novel :: struct { novel_item: int, _: u64 }
main :: proc(){ print(42) }
'''
        snapshots = []
        for decl in ('struct { novel_item: int, _: u64 }',
                     'struct #raw_union { novel_item: int, alternative: u64 }'):
            self.source.write_text(source.replace('struct { novel_item: int, _: u64 }', decl))
            doc = self.emit()
            report = self.replay()
            snapshots.append(report['certificate']['runtime']['basic/basic.thor'])
            self.corrupt(doc, b'a.novel_item,b.novel_item,Site', b'a.novel_item,a.novel_item,Site', 'basic.odin')
        self.assertEqual(snapshots[0]['raw_unions'] + 1, snapshots[1]['raw_unions'])
        self.assertEqual(snapshots[0]['padded_layouts'], snapshots[1]['padded_layouts'] + 1)
        self.assertEqual(snapshots[0]['fields'] + 1, snapshots[1]['fields'])
        self.corrupt(doc, b'align_of(T)){novel_item:', b'align_of(T)){novel_iteM:', 'basic.odin')

    def test_kernel_runtime_and_callback(self):
        engine = self.context()
        engine.script.write_text('''import ThorCertificate
open ThorCertificate
def fields : List String := ["x","y"]
def first : FieldStep := ⟨"x","x","x","x"⟩
def second : FieldStep := ⟨"y","y","y","y"⟩
example : [first,second] = fieldPlan fields := by decide +kernel
example : [second,first] ≠ fieldPlan fields := by decide +kernel
example : [first] ≠ fieldPlan fields := by decide +kernel
example : [first,first] ≠ fieldPlan fields := by decide +kernel
example : [first,{second with right := "x"}] ≠ fieldPlan fields := by decide +kernel
example : [first,{second with guard := "x"}] ≠ fieldPlan fields := by decide +kernel
example : [first,{second with dest := "x"}] ≠ fieldPlan fields := by decide +kernel
''')
        engine(str(engine.script))
        self.emit(base.ROOT/'examples/default_callbacks')
        saved = Saved(self.out, self.entry, 'normal')
        project = collect(base.RUST, self.entry, v.Unit, certificate=saved)
        saved.check(base.RUST, project)
        project.replay(engine, engine.script, saved)
        with engine.script.open('a') as proof:
            proof.write('''
open ThorCertificate
def w := witnesses[0]
def omitLifts (xs : List ThorCertificate.Site) := xs.filter fun s => s.rule != .liftedProc
def forged := { w with src := omitLifts w.src, dst := omitLifts w.dst }
example : ¬ validate units [forged] := by decide +kernel
example : ¬ validate units [{ w with dst := w.dst.dropLast }] := by decide +kernel
''')
        engine(str(engine.script))

    def test_runtime_tampering(self):
        from tools.translation_runtime import prefix
        doc = self.emit(base.ROOT/'examples/imports')
        self.replay()
        field = b'padding_type_0,"value")!='
        qualified = prefix(base.ROOT/'runtime/basic/basic.thor').encode() + b'builtin.rawptr'
        for unit, old, new in [
            ('basic', field + qualified, field + b'rawptr'),
            ('basic', field + qualified, field + b'other.rawptr'),
            ('basic', b'slice.sort_by(ret, less)', b'slice.sort_by(ret, nil)'),
            ('basic', b'copy(ret, data)', b'copy(data, ret)'),
            ('basic', b'offset_of(T,_denominator)', b'offset_of(T,_numerator)'),
            ('basic', b'a._numerator,b._numerator,Site', b'a._numerator,a._numerator,Site'),
            ('basic', b'padding_type_0_base::struct', b'padding_type_1_base::struct'),
            ('pmap', b'engine.map_actions_static(', b'engine.map_actions('),
            ('intrinsics', b'return T', b'return int'),
        ]:
            with self.subTest(unit=unit, old=old):
                self.corrupt(doc, old, new, '/'+unit+'.odin')
        for unit in ('basic', 'pmap', 'intrinsics'):
            for case in ('missing', 'source', 'target', 'inputs'):
                with self.subTest(unit=unit, case=case):
                    bad = deepcopy(doc)
                    file = next(row for row in bad['files'] if row['file'].endswith('/'+unit+'.odin'))
                    if case == 'missing':
                        bad['files'].remove(file)
                    elif case == 'inputs':
                        file['steps'][0]['inputs'] = []
                    else:
                        file['steps'][0][case][0] += 1
                    self.manifest.write_text(json.dumps(bad))
                    self.replay('mismatch')

    def test_dependencies(self):
        doc = self.emit(fixture('deep_diamond'))
        self.replay()
        self.replay()
        fresh = Replay((self.context().lean, self.context().script))
        self.replay(engine=fresh)
        row = next(f for f in doc['files'] if 'alpha/lib' in f['file'])
        dest = self.out/row['file']
        data = dest.read_bytes()
        dest.write_bytes(data + b'\n')
        self.replay('mismatch')
        dest.write_bytes(data)
        doc['files'].remove(row)
        self.manifest.write_text(json.dumps(doc))
        self.replay('mismatch')

    def test_batch(self):
        session = self.context()
        app = self.root/'diamond'
        shutil.copytree(fixture('deep_diamond'), app)
        first = one(session, base.RUST, app, 'normal', certificates=True)
        self.assertEqual(first['status'], 'verified', first['detail'])
        self.assertGreater(first['certificate_bytes'], 0)
        repeat = one(session, base.RUST, app, 'normal', certificates=True)
        self.assertEqual(repeat['status'], 'verified', repeat['detail'])
        self.assertEqual(repeat['certificate'], first['certificate'])
        self.assertGreater(repeat['hits'], 0)
        dep = app/'common/add.odin'
        dep.write_text(dep.read_text().replace('x + 1', 'x + 8'))
        changed = one(session, base.RUST, app, 'normal', certificates=True)
        self.assertEqual(changed['status'], 'verified', changed['detail'])
        self.assertNotEqual(changed['certificate']['sha256'], first['certificate']['sha256'])
        self.assertGreater(changed['checks'], 0)

    def test_configurations(self):
        self.source.write_text(QUAD)
        for mode in ('required', 'aggressive', 'override'):
            self.emit(mode=mode)
            self.replay(mode=mode)
            self.replay('mismatch')
        # A syntax error cannot be repaired by a certificate with a fresh hash.
        self.source.write_text('package main\nmain :: proc( {')
        run = subprocess.run([str(base.RUST), 'transpile', str(self.app), '--certificate',
                              '--output-dir', str(self.root/'invalid')], text=True, capture_output=True, timeout=60)
        self.assertNotEqual(run.returncode, 0)
        self.assertFalse((self.root/'invalid/thor-certificate.json').exists())

    def test_maps_and_flags(self):
        self.source.write_text(QUAD)
        self.emit(enabled=False)
        self.assertFalse(self.manifest.exists())
        files = {p:p.read_bytes() for p in self.out.rglob('*') if p.is_file() and
                 (p.suffix == '.odin' or p.name.endswith('.map.json'))}
        self.assertTrue(any(p.name.endswith('.map.json') for p in files))
        self.emit()
        for p, original in files.items():
            data = p.read_bytes()
            self.assertEqual(original, data)
        self.emit(enabled=False)
        self.assertFalse(self.manifest.exists())
        for args in (['build'], ['transpile', '-no-bounds-check'], ['transpile', '-disable-assert']):
            proc = subprocess.run([str(base.RUST), *args, '--certificate', str(self.app),
                                   '--output-dir', str(self.out)], capture_output=True, text=True, timeout=60)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn('--certificate', proc.stderr)

    def test_observations(self):
        self.source.write_text(program('x: int, y: int', 'if x < 0 { return y }\n    x * 2 + y'))
        for app, expected in [(self.app, '11'), (fixture('named_array'), '[4, 0, 0] [4, 1, 2]')]:
            for profile, flags in translation_artifacts.PROFILES.items():
                with self.subTest(app=app.name, profile=profile):
                    run = subprocess.run([str(base.RUST), 'run', str(app), '--output-dir', str(self.root/'native'),
                                          '--cache-dir', str(self.root/'cache'), *flags],
                                         capture_output=True, text=True, timeout=120)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout.strip(), expected)
