"""Cross delivery checks. Native references may use collection paths only."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest

from tests import test_rust_compiler as native
from verification.phase3 import standalone
from verification.practical.disagreements import catalog, EXE, FIXTURES, replaced


CASES = {c.name: c for c in catalog()}
PROFILES = [(), ('-disable-assert',), tuple(native.UNCHECKED)]


class Boundaries(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp

    def call(self, *args, status=0):
        command = (native.RUST, *args) if args[0] in ('build', 'vet', 'run', 'check', 'transpile') else args
        res = subprocess.run(command, cwd=self.app, text=True, capture_output=True, timeout=90,
                             env=dict(os.environ, THOR_ROOT=str(native.ROOT)))
        self.assertEqual(res.returncode, status, (args, res.stdout, res.stderr))
        return res

    def compare_delivery(self, text, expected, verdicts=('safe', 'undetermined')):
        self.source.write_text(text)
        output = self.call('transpile')
        emitted = Path(output.stdout.strip()).resolve()
        before = standalone.observe_all(self.app, emitted, True, True)
        collections = standalone.collection_args(self.app, emitted)
        for flags in PROFILES:
            with self.subTest(profile=flags):
                direct = self.call('odin', 'run', emitted, *collections, *flags)
                self.assertEqual(direct.stdout, expected)
                self.assertEqual(standalone.observe_all(self.app, emitted, True, True), before)
        for flags in PROFILES:
            with self.subTest(profile=flags):
                self.call('build', *flags)
                exe = self.call(self.app / ('input'+EXE))
                run = self.call('run', *flags)
                self.assertEqual((exe.stdout, run.stdout), (expected, expected))
                vet = self.call('vet', '-json-errors', *(f for f in flags if not f.startswith('-o:')))
                info = json.loads(vet.stderr)['memory_safety']
                self.assertIn(info['verdict'], verdicts)
                self.assertFalse(info['trace'])
        self.assertEqual(self.source.read_text(), text)

    def test_import_precedence_local_shadow_and_sibling_edits(self):
        case = CASES['selected-alias']
        lib = self.app / 'lib.thor'
        lib.write_text(case.sibling)
        self.compare_delivery(case.source, case.expected)
        self.source.write_text(case.source.replace('read())', 'read()); if true {sqrt := 12; fmt.println(sqrt)}'))
        for value in (5, 13, 7):
            lib.write_text(case.sibling.replace(':: 7', f':: {value}'))
            for flags in [(), ('--no-cache',)]:
                res = self.call('run', *flags)
                self.assertEqual(res.stdout, f'3 {value}\n12\n')
        self.source.write_text(case.source + 'sqrt :: 12\n')
        res = self.call('check', status=1)
        self.assertIn('conflicts with', res.stderr)

    def test_row_spread_and_inline_results(self):
        for name in ('row-spread', 'fixed-capacity', 'query-size', 'contract-product-handoff'):
            with self.subTest(program=name):
                case = CASES[name]
                self.compare_delivery(case.source, case.expected)

    def test_column_storage_order_and_captured_headers(self):
        case = CASES['named-zip']
        self.compare_delivery(case.source, case.expected)
        marked = replaced(case.source, 'main :: proc()', '''order: int
mark :: proc(i: int, xs: []int) -> []int { order = 10*order + i; return xs }
main :: proc()''')
        marked = marked.replace('y=b[:], x=col','y=mark(1,b[:]), x=mark(2,col)').replace(
            'fmt.println(len(view)', 'fmt.println(order, len(view)')
        self.compare_delivery(marked, '12 '+case.expected)
        for callee in ('soa_zip', 'combine'):
            src = marked.replace('basic.zip(y=', callee+'(y=')
            if callee == 'combine':
                src += 'combine :: basic.zip\n'
            self.source.write_text(src)
            run = self.call('run')
            self.assertEqual(run.stdout, '12 '+case.expected)
        for invalid in ('x=col,x=col', 'y=b[:], unknown=col'):
            self.source.write_text(case.source.replace('y=b[:], x=col', invalid))
            self.call('check', status=1)

    def test_changed_dependencies_callbacks_flags_and_idempotent_vet(self):
        lib = self.app / 'ops'
        lib.mkdir()
        helper = lib / 'data.thor'
        self.source.write_text('''package main
import "core:fmt"
import "ops"
OTHER :: #config(OTHER, false)
apply :: proc(x: $T, op: proc(T)->T) -> T {return op(x)}
main :: proc() {
    x := 7
    when OTHER {fmt.println(apply(x,ops.second))} else {fmt.println(apply(x,ops.first))}
}
''')
        for first, second, flag in [(3, 8, False), (4, 8, False), (4, 8, True), (4, 9, True)]:
            helper.write_text(f'''package ops
first :: proc(x: int) -> int {{ return x + {first} }}
second :: proc(x: int) -> int {{ return x + {second} }}
''')
            define = '-define:OTHER='+str(flag).lower()
            expected = str(7+(second if flag else first))+'\n'
            for flags in [(), ('--no-cache',), ()]:
                result = self.call('run', define, *flags)
                self.assertEqual(result.stdout, expected)
            self.call('vet', '--apply', '--vet=immutable', define)
            after = (self.source.read_bytes(), helper.read_bytes())
            self.call('vet', '--apply', '--vet=immutable', define)
            self.assertEqual((self.source.read_bytes(), helper.read_bytes()), after)
            after_run = self.call('run', define)
            self.assertEqual(after_run.stdout, expected)
        self.assertIn('x :> 7', self.source.read_text())

    def test_formation_diagnostics_before_the_backend(self):
        for field in ('R','[2]R','[dynamic; 4]R','Other'):
            extra = 'Other :: struct { r: R }\n' if field == 'Other' else ''
            self.source.write_text('package main\nR :: struct { v: '+field+' }\n'+extra+'main::proc(){}\n')
            with self.subTest(field=field):
                result = self.call('check', '-json-errors', status=1)
                cause, = json.loads(result.stderr)['errors']
                self.assertIn('Recursive value layout', cause['msgs'][0])
        for field in ('^R','[]R','[dynamic]R'):
            self.source.write_text('package main\nR :: struct { v: '+field+' }\nmain::proc(){}\n')
            self.call('check')
        for stmt in ('return', 'if false {return}', 'for false {return}',
                     'ys := [x*x for x in 0..<3]; delete(ys); return'):
            self.source.write_text('package main\nmain::proc(){defer {'+stmt+'}}\n')
            result = self.call('vet', '-json-errors', status=1)
            cause, = json.loads(result.stderr)['errors']
            self.assertIn('Cannot return from a deferred', cause['msgs'][0])
            self.assertEqual(cause['pos']['offset'], self.source.read_bytes().index(b'return'))
        self.source.write_text('package main\nwhen false {R::struct{v:R}}\nmain::proc(){when false {defer {return}}; defer (proc(){return})()}\n')
        self.call('check')
        self.source.write_text('package main\nmain::proc(){xs:=[]int{1,2}; defer {ys:=[x*x for x in xs];delete(ys)}}\n')
        for command in ('check', 'vet'):
            self.call(command)
        shutil.copytree(FIXTURES / 'specialize', self.app, dirs_exist_ok=True)
        model = self.app/'models/data.thor'
        original = model.read_text()
        self.call('check')
        model.write_text(original.replace('amount: Amount','amount: Reading'))
        for cmd in ('build','vet'):
            result = self.call(cmd, '-json-errors', status=1)
            cause, = json.loads(result.stderr)['errors']
            self.assertEqual(Path(cause['pos']['file']).resolve(), model)
            self.assertEqual(cause['pos']['offset'], model.read_bytes().index(b'amount: Reading')+8)
        model.write_text(original)
        self.call('check')

    def test_diagnostic_controls(self):
        self.source.write_text('''package main
R :: struct {n:int}
a :: proc(using arg:$T) -> int {return n}
b :: proc(using arg:$T) -> int {return 1}
main :: proc() { _ = a(R{}) + b(R{}) }
''')
        vet = self.call('vet','-json-errors')
        lines = [e['pos']['line'] for e in json.loads(vet.stderr)['errors']
                 if "'arg' declared but not used" in e['msgs'][0]]
        self.assertEqual(lines,[4])
        case = (FIXTURES/'header-blank/main.thor').read_text().replace('f"bye {3}"','false')
        self.source.write_text(case.replace('fmt.println(a)','fmt.println(a); n: int = "other"; _ = n'))
        bad = self.call('check','-json-errors',status=1)
        spans = [self.source.read_bytes()[e['pos']['offset']:e['pos']['end_offset']]
                 for e in json.loads(bad.stderr)['errors']]
        self.assertEqual(sorted(spans), [b'"other"', b'false'])
