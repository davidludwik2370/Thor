"""Relate checked cache packets and full Odin files to the original request."""
import itertools
import json
import re
import subprocess
import unittest

from tests import test_rust_compiler as native
from tests.cache_paths import entries
from tools import translation_input as reader, verify_translation as driver
from tools.translation_artifacts import MODES, PROFILES
from tools.translation_package import Package
from tools.translation_sites import Mismatch, Outside

def program(call='#run scale(7)', *, body='return x*2+1', kind='proc', ty='int',
            bind=':=', post='_ = result'):
    return f'''package main
scale :: {kind}(x: int) -> {ty} {{ {body} }}
main :: proc() {{
    result {bind} {call}
    {post}
}}
'''


SLICE = program(body='a:=make([]int,2);a[0]=x;a[1]=x+1;return a', ty='[]int', post='delete(result)')
ARRAY = program(body='return [2]int{x,x+1}', ty='[2]int')
ROWS = program(body='a:=make([][]int,2);a[0]=make([]int,1);a[0][0]=x;'
               'a[1]=make([]int,1);a[1][0]=x+1;return a', ty='[][]int')
SELECT = program('#switch ODIN_DEBUG {case: #run scale(1); case true: #run scale(7)}')
NESTED = program('#switch 1 {case 1: #switch 2 {case 3: #run scale(0); case: #run scale(7)}; '
                 'case: #run scale(0)}', body='if x == 0 { panic("zero") }; return x*2+1')
ROOT = '''package main
import lib "lib"
main :: proc() {
    result := #run lib.calc(3)
    _ = result
}
'''
MODULE = '''package lib
import sub "sub"
calc :: proc(x: int) -> int { return sub.inc(x)+2 }
'''
ENV = '''import ThorRunPackage
open ThorFresh ThorReuse ThorRunInput
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def ctx : Env := ⟨.normal,false,[8],[8],[],[[3]],1⟩
'''


def canonical(value):
    return list(json.dumps(value, separators=(',', ':'), sort_keys=True).encode())


class Phase(unittest.TestCase):
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        native.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(reader.EVALUATION_MODELS)
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def lean(self, text):
        run, script = self.engine
        script.write_text(ENV + text)
        run(str(script))

    def emit(self, src, mode='normal', profile='checked'):
        self.source.write_text(src)
        return driver.extract(native.RUST, self.source, mode=mode, cache=self.root/'cache',
                              emission_flags=PROFILES[profile]).odin

    def replay(self, src, target, mode='normal', profile='checked'):
        return reader.replay(src.encode(), target.encode(), self.source, *self.engine,
                             evaluation=True, mode=mode, profile=profile)

    def accept(self, src, mode='normal', profile='checked'):
        target = self.emit(src, mode, profile)
        row = self.replay(src, target, mode, profile)
        self.assertEqual(row['theorem'], 'ThorRunInput.checked')
        return target

    def edits(self, src, *edits):
        target = self.accept(src)
        for a, b in edits:
            with self.subTest(change=b):
                changed = target.replace(a, b, 1)
                self.assertNotEqual(changed, target)
                with self.assertRaises(Mismatch):
                    self.replay(src, changed)

    def test_mandatory(self):
        self.edits(program(), (')(15)', ')(16)'), ('scale(7)', 'scale(8)'),
                   ('type_proc_return_type', 'type_elem_type'), ('x*2+1','x*2+2'))
        self.accept(program(bind='::'), 'required')

    def test_fn(self):
        src = program('scale(7)', kind='fn')
        folded = self.accept(src)
        residual = self.accept(src, profile='debug')
        self.assertIn(')(15)', folded)
        self.assertIn('result := scale(7)', residual)
        with self.assertRaises(Mismatch):
            self.replay(src, folded, profile='debug')
        self.accept(program('scale(7)', kind='fn', bind='::'), mode='required', profile='debug')

    def test_barrier(self):
        src = program('#runtime scale(7)')
        a = self.accept(src, 'aggressive')
        b = self.accept(src, 'override')
        self.assertIn('result := scale(7)', a)
        self.assertIn(')(15)', b)
        with self.assertRaises(Mismatch):
            self.replay(src, b, 'normal')

    def test_profiles(self):
        src = program('scale(7)')
        for mode in MODES:
            with self.subTest(mode=mode):
                out = self.accept(src, mode, 'unchecked')
                self.assertEqual(')(15)' in out, mode in ('aggressive','override'))

    def test_selection(self):
        a = self.accept(SELECT)
        b = self.accept(SELECT, profile='debug')
        self.assertIn(')(3)', a)
        self.assertIn(')(15)', b)
        for wrong, profile in [(b,'checked'),(a,'debug')]:
            with self.assertRaises(Mismatch):
                self.replay(SELECT,wrong,profile=profile)

    def test_patterns(self):
        src = program('#switch 4 {case: #run scale(2); case 1, 4, 6: #run scale(7)}')
        self.edits(src, ('case 4:', 'case 5:'), ('== (4)', '== (5)'), (')(15)', ')(5)'))
        self.accept(src.replace('switch 4', 'switch 5'))
        self.lean('''
example : tests 4 [1,4,6] = ([1,4],true) := by decide +kernel
example : tests 5 [1,4,6] = ([1,4,6],false) := by decide +kernel
''')

    def test_nested(self):
        self.edits(NESTED, ('(0 when','(42 when'), (')(15)',')(0)'), ('case 3:', 'case 2:'),
                   ('((2) == (3))','((2) != (3))'))
        inactive = NESTED.replace('#switch 1', '#switch 0').replace('case: #run scale(0)}', 'case: #run scale(1)}')
        self.accept(inactive)

    def test_arrays(self):
        self.edits(ARRAY, ('))(7)', '))(8)'), ('))(8)', '))(7)'), ('type_elem_type', 'type_base_type'))

    def test_slice(self):
        self.edits(SLICE, ('[1]=','[0]='), ('Result,2,true','Result,1,true'),
                   ('delete(result)','_ = result'), ('Result)(8)', 'Result)(7)'))

    def test_nested_storage(self):
        self.edits(ROWS, ('_1[1]=','_1[0]='), ('Result))(8)', 'Result))(0)'),
                   ('Result),1,true', 'Result),2,true'))
        out = self.emit(ROWS)
        # Preserve every allocation and write, but install the first row twice.
        suffix = re.search(r'(_1\[1\]=\w+)_3\n',out)
        self.assertIsNotNone(suffix)
        with self.assertRaises(Mismatch):
            self.replay(ROWS,out.replace(suffix[0], suffix[1]+'_2\n'))

    def test_unmodeled(self):
        for src in (program(body='return x/2'), program(body='return x+4-1'),
                    program('#run scale(999999999)', body='return x*4'),
                    program(body='return x+1').replace('scale(7)', 'scale(1+6)')):
            target = self.emit(src)
            with self.assertRaises(Outside):
                self.replay(src,target)

    def test_cache_payloads(self):
        for src in (program(), ARRAY, SLICE, ROWS):
            old = set(entries(self.root/'cache','eval-v1'))
            output = self.emit(src)
            warm = self.emit(src)
            self.assertEqual(output,warm)
            added = set(entries(self.root/'cache','eval-v1')) - old
            self.assertEqual(len(added),1)
            record = json.loads(next(iter(added)).read_bytes())
            value = record['value']
            altered = json.loads(json.dumps(value))
            entry = altered
            while 'values' in entry:
                entry = entry['values'][-1]
            entry['value'] = '999'
            self.lean(f'''
def sourceBytes : ThorInput.Bytes := {list(src.encode())}
example : packet ctx sourceBytes [1] {canonical(value)} = true := by decide +kernel
example : packet ctx sourceBytes [1] {canonical(altered)} = false := by decide +kernel
example : packet ctx sourceBytes [1] {canonical(value)[:-1]} = false := by decide +kernel
''')

    def test_selected_failure(self):
        src = NESTED.replace('case 3:', 'case 2:')
        self.source.write_text(src)
        proc = self.invoke('rust','check',['-json-errors'])
        self.assertNotEqual(proc.returncode,0)
        info = json.loads(proc.stderr)['errors'][0]
        self.assertIn('zero',str(info['msgs']))
        self.assertEqual(info['pos']['offset'], src.index('#run scale(0)'))
        self.lean(f'''
def bad := ThorRunInput.read {list(src.encode())} [0]
example : bad.map (fun u => fresh (inputs ctx u [] [])) = some .failed := by decide +kernel
example : packet ctx {list(src.encode())} [0] (integer 15) = false := by decide +kernel
''')

    def test_mode_matrix(self):
        # Independent policy oracle over all 192 configurations, plus
        # nested demand with inactive traps and both fallback polarities.
        rows = []
        for mode, demand, fn, eligible, blocked, debug in itertools.product(
                MODES, ('optional','constant','explicitRun'), *([(False, True)]*4)):
            auto = mode in ('override','aggressive') or (fn and
                   (demand == 'constant' or (mode == 'normal' and not debug)))
            execute = eligible and (not blocked or mode == 'override') and (demand == 'explicitRun' or auto)
            expect = 'execute' if execute else 'runtime' if demand == 'optional' else 'reject'
            bits = ','.join(str(b).lower() for b in (fn,eligible,blocked,debug))
            rows.append(f'#guard ThorSemantics.selectPhase ⟨.{mode},.{demand},{bits}⟩ == .{expect}')
        self.lean('\n'.join(rows))

    def test_reuse(self):
        self.lean('''
def job : Job := ⟨⟨.scalar,[[.add 1]],false⟩,false,false,.call ⟨6,true,false,0,5,10⟩⟩
def units : List ThorReuse.Unit := [⟨[1],[5],[[2]],[]⟩, ⟨[2],[6],[[3]],[]⟩, ⟨[3],[7],[],[[9]]⟩]
def i : Inputs := ⟨ctx,units,[([9],none)],job⟩
def hit : Record := ⟨i,integer 7⟩
def wrong : Record := ⟨i,integer 8⟩
example : check i hit = some ⟨.scalar,[7]⟩ := by decide +kernel
#guard (check i wrong).isNone
#guard (check {i with files := [([9],some [])]} hit).isNone
#guard (check {i with job := {job with fn := true}} hit).isNone
#guard !(covered {i with units := units.take 2})
#guard !(covered {i with units := units ++ units})
#guard !(covered {i with files := []})
#guard !(covered {i with files := [([9],none),([9],some [])]})
#guard (check {i with units := units.set 2 ⟨[3],[8],[],[[9]]⟩} hit).isNone
#guard (check {i with env := {ctx with flags := [[5]]}} hit).isNone
#guard (check {i with env := {ctx with mode := .override}} hit).isNone
#guard (check {i with env := {ctx with tools := [[9]]}} hit).isNone
#guard (check {i with env := {ctx with schema := 2}} hit).isNone
#guard (check {i with env := {ctx with debug := true}} hit).isNone
def other : Inputs := {i with env := {ctx with target := [0]}}
#guard (check other ⟨other,integer 7⟩).isNone
def events : List Event := [.beginWrite 0 hit,.beginWrite 1 wrong,.read i,.publish 1,
  .read i,.interrupt 0,.publish 0,.read i,.replace none,.read i,.replace (some hit),.read i]
example : trace true {} events = List.replicate 5 (.folded ⟨.scalar,[7]⟩) := by decide +kernel
''')

    def test_reconstruction_order(self):
        self.lean('''
open ThorRunOutput ThorRunPackage
def tree : Invocation := .wrap (.wrap (.leaf [.square]) [.add 5]) [.mul 2]
example : tree.call 3 = 28 := by decide +kernel
example : tree.steps.foldl Step.exec 3 = 28 := by decide +kernel
-- Applying the outer factor first would change the return value.
example : run 3 [.mul 2,.square,.add 5] ≠ tree.call 3 := by decide +kernel
def table : ThorFresh.Value := ⟨.rows,[3,7,3]⟩
example : stores table = [3,7,3] := by decide +kernel
-- Repeated values still require a separate backing allocation and index.
example : ([(3,0),(7,1),(3,0)] : List (Nat × Nat)).foldl write [0,0,0] ≠
    stores table := by decide +kernel
example : (ThorStorage.roots (restore table 7)).length = 4 := by decide +kernel
''')

    def package(self, src, *, replay=True):
        self.source.write_text(src)
        folder = self.root/'generated'
        package = Package(self.app)
        package.read()
        proc = subprocess.run([native.RUST, 'transpile', self.app, '--output-dir', folder,
                               '--cache-dir', self.root/'cache'], text=True, capture_output=True,
                              cwd=self.root, timeout=90)
        self.assertEqual(proc.returncode,0,proc.stderr)
        package.bind(folder/'input',container=folder)
        if replay:
            verdict = package.replay(*self.engine, evaluation=True)
            self.assertEqual(verdict['theorem'],'ThorRunPackage.package_checked')
        return package

    def setup_chain(self, leaf):
        branch = self.app/'lib'
        sub = branch/'sub'
        sub.mkdir(parents=True)
        (branch/'lib.thor').write_text(MODULE)
        (sub/'sub.thor').write_text('package sub\n' + leaf + '\n')
        return sub/'data'

    def test_singleton(self):
        p = self.package(SLICE)
        p.output[self.source] = p.output[self.source].replace(b'[1]=',b'[0]=')
        with self.assertRaises(Mismatch):
            p.replay(*self.engine, evaluation=True)

    def test_transitive(self):
        asset = self.setup_chain('inc :: proc(x:int) -> int {return x*2+1}')
        p = self.package(ROOT)
        before = p.output[self.source]
        self.assertIn(b')(9)', before)
        other = asset.parent/'sub.thor'
        dst = p.output[other]
        p.output[other] = dst.replace(b'x*2',b'x*3')
        with self.assertRaises(Mismatch):
            p.replay(*self.engine, evaluation=True)
        other.write_text(other.read_text().replace('x*2','x*3'))
        q = self.package(ROOT)
        self.assertIn(b')(12)', q.output[self.source])
        q.output[self.source] = before
        with self.assertRaises(Mismatch):
            q.replay(*self.engine, evaluation=True)

    def test_load(self):
        asset = self.setup_chain('K :: #load("data")\ninc :: proc(x:int) -> int {return x+len(K)}')
        asset.write_bytes(b'a\x00b')
        p = self.package(ROOT)
        before = p.output[self.source]
        self.assertIn(b')(8)', before)
        # Same size, different bytes. The captured input must change even
        # though this particular function only uses the length.
        asset.write_bytes(b'c\x00d')
        with self.assertRaises(Mismatch):
            p.check()
        asset.write_bytes(b'hello')
        q = self.package(ROOT)
        self.assertIn(b')(10)', q.output[self.source])
        q.output[self.source] = before
        with self.assertRaises(Mismatch):
            q.replay(*self.engine, evaluation=True)

    def test_existence(self):
        asset = self.setup_chain('K :: #exists("data")\ninc :: proc(x:int) -> int {return x+int(K)}')
        for present in (False, True, False):
            if present:
                asset.write_bytes(b'')
            else:
                asset.unlink(missing_ok=True)
            p = self.package(ROOT)
            self.assertIn(b')(6)' if present else b')(5)', p.output[self.source])

    def test_native(self):
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.source.write_text(ROWS.replace('_ = result','''defer delete(result)
    defer delete(result[0])
    defer delete(result[1])
    second := #run scale(7)
    defer delete(second)
    defer delete(second[0])
    defer delete(second[1])
    result[0][0] = 2
    if second[0][0] != 7 || second[1][0] != 8 || result[1][0] != 8 {panic("contents")}'''))
                for _ in range(2):
                    r = self.invoke('rust','run',flags)
                    self.assertEqual(r.returncode,0,r.stderr)
