"""Cross-check the source adapter, Lean and ordinary vet. Never run a negative fixture."""
from dataclasses import dataclass
import hashlib
import shutil
import unittest

from tests import test_project_memory_verdict as projects
from tests import test_rust_compiler as base
from tests import test_vet_capabilities as guide
from tools import check_vet_source as proof


@dataclass
class Example:
    name: str
    body: str
    verdict: str
    access: bool
    cleanup: bool
    helper: str = ''

    def source(self, element):
        text = 'package main\n' + self.helper + '\nmain :: proc() {\n' + self.body + '\n}\n'
        return text.replace('[]T', '[]' + element).encode('ascii')


A = 'a := make([]T, 4) or_panic; '
B = 'b := make([]T, 4) or_panic; '
SCOPED = 'a ~:= make([]T, 4) or_panic; '
DIRECT = 'tail :: proc(x: []T) -> []T { return x[1:] }'
NAMED = 'tail :: proc(x: []T) -> (out: []T) { out = x[1:]; return }'
LONG = 'a := make([]T, 100001) or_panic; defer delete(a); '
LIVE = ('safe', True, True)
STALE = ('unsafe', False, False)
LEAK = ('safe', True, False)


def examples():
    alias = A + 'b := a[1:4]; c := b[:2]; d := c; '
    yield Example('nested views', alias+'d[1]=1; _=c[0]; delete(a)', *LIVE)
    yield Example('stale grandchild', alias+'delete(a); _=d[1]', *STALE)
    yield Example('bounds trap before stale read', alias+'delete(a); _=d[2]', *LIVE)
    yield Example('partial release', alias+'delete(b)', 'undetermined', False, False)
    yield Example('missing cleanup', A+'_=a[0]', *LEAK)
    yield Example('alias cleanup', A+'b:=a[:]; defer delete(b); _=a[0]', *LIVE)
    yield Example('two registrations', A+'defer delete(a); defer delete(a)', *STALE)
    yield Example('final binding', A+B+'defer delete(a); delete(a); a=b', *LIVE)
    yield Example('final binding used', A+B+'{defer delete(a); delete(a); a=b}; _=b[0]', *STALE)
    yield Example('lost allocation', A+B+'defer delete(a); a=b', *LEAK)
    yield Example('fresh generations', A+'delete(a); a=make([]T, 4) or_panic; _=a[0]; delete(a)', *LIVE)
    yield Example('retired generation', A+'b:=a; delete(a); a=make([]T, 4) or_panic; _=b[0]', *STALE)
    yield Example('before registration', A+'if a[0]==0 {return}; defer delete(a)', *LEAK)
    yield Example('early exit', A+'defer delete(a); if a[0]==0 {return}; _=a[2]', *LIVE)
    yield Example('both scoped forms', SCOPED+'{b~ :> make([]T, 3) or_panic; _=b[2]}; _=a[0]', *LIVE)
    yield Example('nested control', SCOPED+B+'''
        defer delete(b)
        if b[0] == 1 {return} else {a[0]=3}
        switch a[0] { case 0,1: _=b[1]; case: return }''', *LIVE)
    yield Example('stale switch arm', A+'switch a[0] {case 0: delete(a); _=a[0]; case: delete(a)}', *STALE)
    yield Example('store through alias', A+'b:=a[1:]; b[0]=255; switch a[1] {case 255: delete(a); _=a[0]; case: delete(a)}', *STALE)
    yield Example('lost owner on one arm', A+B+'if a[0]==0 {delete(a)}; delete(b)', *LEAK)
    yield Example('absent default', A+'switch a[0] {case 1: delete(a)}', *LEAK)
    yield Example('disjoint branch owners', A+B+'if a[0]==0 {delete(a); a=b} else {delete(b)}; _=a[0]; delete(a)', *LIVE)
    for label, sig in [('direct', DIRECT), ('named', NAMED)]:
        use = A+'v:=a[:]; b:=tail(v); '
        yield Example(label+' borrow', use+'_=b[0]; delete(a)', *LIVE, sig)
        yield Example(label+' invalidation', use+'delete(a); _=b[0]', *STALE, sig)
        yield Example(label+' stable iteration', LONG+'for i in 0..<100000 { b:=tail(a); _=b[i] }', *LIVE, sig)
    for label, ret in [('expression', 'return x'), ('view', 'return x[:]'), ('bare', 'out=x; return')]:
        sig = 'take :: proc(x:[]T) -> (out:[]T) { defer delete(out); if true {'+ret+'}; return }'
        yield Example('named deferred '+label, A+'b:=take(a); _=b[0]', *STALE, sig)
    alloc = 'fresh :: proc(x: []T) -> (y: []T) { y=make([]T, 2) or_panic; return }'
    yield Example('fresh result', A+'b:=fresh(a); delete(a); _=b[1]; delete(b)', *LIVE, alloc)
    yield Example('lost result', A+'b:=fresh(a); delete(a); _=b[1]', *LEAK, alloc)
    forward = DIRECT + '\nforward :: proc(v: []T) -> []T {return tail(v)}'
    yield Example('forwarding helper', SCOPED+'b:=forward(a); _=b[0]', *LIVE, forward)
    yield Example('forwarding stale', A+'b:=forward(a); delete(a); _=b[0]', *STALE, forward)
    choose = '''choose :: proc(x: []T) -> (y: []T) {
        if x[0]==1 {return x[:]} else {y=x[1:]; return}
    }'''
    yield Example('inline alternatives', SCOPED+'b:=choose(a); _=b[0]', *LIVE, choose)
    yield Example('inline stale', A+'b:=choose(a); delete(a); _=b[0]', *STALE, choose)
    yield Example('loop header', LONG+'v:=a[1:]; for i in 0..<len(v) {v[i]=1; _=v[i]}', *LIVE)
    yield Example('return during iteration', SCOPED+'for i in 0..<4 {if a[0]==0 {return}; _=a[i]}', *LIVE)
    yield Example('later iteration', A+'for i in 0..<2 {_=a[i]; delete(a)}', *STALE)
    yield Example('zero path', A+'empty:=a[:0]; for i in 0..<len(empty) {delete(a)}; _=a[0]; delete(a)', 'safe', False, False)
    yield Example('failed invariant', A+'for i in 0..<1 {delete(a)}', 'safe', False, False)


class SourceFloor(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cls.matrix = []
        for element in ('int', 'u8'):
            for example in examples():
                raw = example.source(element)
                try:
                    result = proof.extract(base.RUST.resolve(), raw)
                except Exception as exc:
                    raise RuntimeError(f'{element} {example.name}: {raw!r}') from exc
                cls.matrix.append((element, example, result))

    def test_vet_and_translation(self):
        for element, example, result in self.matrix:
            with self.subTest(element=element, case=example.name):
                self.assertEqual(result.verdict['verdict'], example.verdict, result.verdict)
                self.assertEqual(result.digest, hashlib.sha256(example.source(element)).hexdigest())
                trace = result.verdict['trace']
                self.assertEqual(bool(trace), example.verdict == 'unsafe')
                if example.name.startswith('named deferred'):
                    pos = trace[-1]['pos']
                    self.assertEqual(pos['line'], 4)
                    self.assertIn('after', trace[-1]['message'])
                if example.name == 'fresh result':
                    self.assertIn('(supply ', result.term)
                if example.name.endswith('stable iteration'):
                    self.assertIn('(loop ', result.term)
                    self.assertIn('(borrow ', result.term)
                    self.assertIn('(indexed ', result.term)
                if example.name == 'inline alternatives':
                    self.assertIn('(call ', result.term)
                    self.assertIn('(fork ', result.term)
                if example.name == 'missing cleanup':
                    self.assertGreater(sum(result.verdict['leaks'].values()), 0)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean to check formal certificates')
    def test_kernel_replays_every_positive_claim(self):
        example_file = proof.extract(base.RUST.resolve(), guide.example('stable-loop').encode('ascii'))
        source, answers = proof.prove([r for _, _, r in self.matrix] + [example_file])
        self.assertEqual(len(answers), len(self.matrix) + 1)
        self.assertEqual(answers.pop(), (True, True))
        self.assertEqual(example_file.verdict['verdict'], 'safe')
        for i, ((element, example, result), answer) in enumerate(zip(self.matrix, answers, strict=True)):
            with self.subTest(element=element, case=example.name):
                self.assertEqual(answer, (example.access, example.cleanup), result.term)
                self.assertIn(result.digest, source)
                self.assertEqual(f'theorem safe{i} :' in source, example.access)
                self.assertEqual(f'theorem clean{i} :' in source, example.cleanup)


class FloorBoundaries(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = projects.ProjectMemoryVerdictTests.check

    def test_reject_unsupported_instead_of_omitting(self):
        for code in ('b:=a[1:]; b[0]+=1', 'defer {delete(a)}', 'a[0]=a[1]',
                     'for i in 0..<4 {break}', 'for i in 0..<4 {_=a[i+1]}',
                     'if true {_=a[1]} else {delete(a[:])}', 'switch a[0] {case a[1]: return}',
                     'if a[0]==0 {delete(a)} else if true {return}', 'a:=a[:]',
                     'b:=make([]int,0) or_panic', 'b:=make([]int,2)', 'b:=a[1+1:]',
                     'if a[0]==0 {return}; '*6, '#no_bounds_check _=a[2]', 'b:=rec(a)'):
            with self.subTest(code=code):
                helper = 'rec :: proc(x:[]int) -> []int {return rec(x)}' if 'rec(' in code else ''
                raw = Example('rejected', A+code, *LIVE, helper).source('int')
                with self.assertRaises(proof.OutsideFloor):
                    proof.extract(base.RUST.resolve(), raw)

    def test_both_origins_survive_named_result_summary(self):
        helper = '''pick :: proc(a,b: []int, first: bool) -> (out: []int) {
            if first {out=a[:]} else {out=b[:]}
            return
        }'''
        for flag, owner in [('true', 'a'), ('false', 'b')]:
            call = (A+B+f'v:=pick(a,b,{flag}); ').replace('[]T', '[]int')
            with self.subTest(flag=flag):
                self.check(call+'for i in 0..<100000 {_=v[0]}; delete(b); delete(a)', 'safe',
                           declarations=helper)
                self.check(call+f'delete({owner}); _=v[0]', 'unsafe', declarations=helper)
                self.check(call+f'for i in 0..<100000 {{_=v[0]}}; delete({owner}); _=v[0]',
                           'undetermined', declarations=helper)

    def test_byte_values_follow_their_storage(self):
        for element in ('u8', 'byte', 'Octet'):
            with self.subTest(element=element):
                a = A.replace('[]T', '[]'+element)
                helper = 'Octet :: u8' if element == 'Octet' else ''
                self.check(a+'for &v in a {v=2}; if a[1]==2 {delete(a); _=a[0]}; delete(a)',
                           'unsafe', declarations=helper)
                self.check(a+'v:=a[1:]; v[0]=255; if a[1]==255 {delete(a); return}; delete(a)',
                           'safe', declarations=helper)
                # Widening before the addition would give 256 and miss the release.
                for expr in ('a[1]+1', '1+a[1]', 'x+y', '(x+2)+255'):
                    with self.subTest(expr=expr):
                        prefix = a+'a[1]=255; x:=a[1]; a[0]=1; y:=a[0]; '
                        self.check(prefix+f'if {expr}==0 {{delete(a)}}; _=a[0]',
                                   'unsafe', declarations=helper)
                        self.check(prefix+f'if {expr}!=0 {{delete(a)}}; _=a[0]; delete(a)',
                                   'safe', declarations=helper)
                # A byte from a fixed array has no concrete value in this model.
                # Overwrite an earlier known value even through an interior alias.
                opaque = a+f'b:=[1]{element}{{0}}; '
                self.check(opaque+'other:=b[0]; a[1]=255; v:=a[1:]; v[0]=other; '
                           'if a[1]==0 {delete(a)}; _=a[0]', 'undetermined', declarations=helper)
                # A later untyped assignment must not turn a byte into an int.
                # Check both lost precision and a value whose width was never known.
                for bind in ('x:=a[0]; x=b[0]', 'x:=b[0]', 'other:=b[0]; a[0]=other; x:=a[0]'):
                    with self.subTest(bind=bind):
                        self.check(opaque+bind+'; x=255; if x+1==0 {delete(a)}; _=a[0]',
                                   'undetermined' if bind == 'x:=b[0]' else 'unsafe', declarations=helper)
                # When the destination width is known, a new value can restore
                # an exact comparison without allowing widened arithmetic.
                self.check(opaque+'x:=a[0]; x=b[0]; x=255; if x==255 {delete(a)}; _=a[0]',
                           'unsafe', declarations=helper)

    def test_byte_reassignment_preserves_width_in_backend(self):
        # Confirm the branch condition independently. Never run the invalid read.
        self.source.write_text('''package main
import "core:fmt"
main :: proc() {
    a ~:= make([]u8, 4) or_panic
    b := [1]u8{0}
    x := a[0]
    x = b[0]
    x = 255
    fmt.println(x, x+1, x+1==0)
}
''', encoding='utf-8')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.split(), ['255', '0', 'true'])

    def test_named_slice_is_empty_until_assigned(self):
        helper = 'empty :: proc() -> (out: []int) {defer delete(out); return}'
        self.check('b:=empty(); if len(b)!=0 {delete(b)}', 'safe', declarations=helper)

    def test_named_slot_assignment_order_in_backend(self):
        # Observe lengths only. Check independently of vet and runtime assertions.
        self.source.write_text('''package main
import "core:fmt"
choose :: proc(a,b: []int) -> (out: []int) {
    out=a
    defer fmt.println(len(out))
    if true {
        defer fmt.println(len(out))
        return b
    }
    return
}
main :: proc() {
    a ~:= make([]int, 2) or_panic
    b ~:= make([]int, 3) or_panic
    v:=choose(a,b)
    fmt.println(len(v))
}
''', encoding='utf-8')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.split(), ['3', '3', '3'])
