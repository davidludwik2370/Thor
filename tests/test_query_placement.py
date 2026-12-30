"""Staging checks use observable outputs and never depend on native assertions."""
import json
import unittest

from tests import test_rust_compiler as native
from verification.practical.disagreements import queries


HEADER = '''package main
import "core:fmt"
import ti "thor:intrinsics"
fail :: proc(n: int) -> int {
    if n == 0 do panic("unevaluated value")
    return n
}
probe :: proc(n: int) -> bool {
    if n == 0 do panic("unevaluated guard")
    return true
}
use :: proc(n: int) -> int { return n }
'''
EXAMPLES = {case.name: case.source for case in queries()}
PROFILES = [[], ['-disable-assert'], native.UNCHECKED]


class QueryPlacementTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def launch(self, src, command='run', flags=(), *, fail='', output=None):
        self.source.write_text(src, encoding='utf-8')
        process = self.invoke('rust', command, flags)
        detail = process.stdout + process.stderr
        self.assertEqual(process.returncode, int(bool(fail)), detail)
        if fail:
            self.assertIn(fail, detail)
        if output is not None:
            self.assertEqual(process.stdout, output, detail)
        return process

    def test_queries_below_defaults_callbacks_generics_and_lazy_choices(self):
        src = HEADER + '''
measure :: size_of
Q :: ti.result_type_of
defaulted :: proc(x: int = size_of(#run fail(0))) -> int { return x }
wrapped :: proc(x: $T) -> int { return align_of(#run fail(0)) }
through :: proc(cb: proc(n: int)->int) -> int {
    v: Q(cb(#run fail(0))) = 17
    return v
}
main :: proc() {
    a: type_of(#run fail(0)) = 4
    b: Q(use(#run fail(#run fail(0)))) = 9
    n := size_of(#run fail(0) if #run probe(0) else 1)
    m := measure(#run fail(0 if probe(0) else 1))
    x := false && size_of(#run fail(0)) != 0
    y := true || #run probe(0)
    fmt.println(a,b,n == size_of(int),m == n,x,y)
    fmt.println(through(use),defaulted()==n,wrapped(1)==align_of(int),wrapped(true)==align_of(int))
    fmt.println(#run use(size_of(#run fail(0))) == n)
}
'''
        for index, mode in enumerate(('required', 'normal', 'aggressive', 'override')):
            options = ['--comptime='+mode, *PROFILES[index % len(PROFILES)]]
            with self.subTest(mode=mode):
                self.launch(src, flags=options, output='4 9 true true false true\n17 true true true\ntrue\n')
                self.launch(src, 'vet', [f for f in options if not f.startswith('-o:')])

    def test_cached_host_value_never_decides_placement(self):
        src = HEADER + '''main :: proc() {
    a: ti.result_type_of(use(#run fail(0))) = 3
    fmt.println(a, #run fail(7))
}
'''
        for flags in (['--clear-cache'], [], ['--no-cache']):
            self.launch(src, flags=flags, output='3 7\n')
        changed = src.replace('return n\n', 'return n+2\n')
        for _ in range(2):
            self.launch(changed, output='3 9\n')
        reached = changed.replace('#run fail(7)', '#run fail(0)')
        for flags in ([], ['--no-cache']):
            report = self.launch(reached, 'check', [*flags, '--diagnostic-format=json'],
                                 fail='unevaluated value')
            issue = json.loads(report.stderr)['errors'][0]
            self.assertEqual(issue['pos']['offset'], reached.rindex('#run fail(0)'), issue)
        self.launch(changed, output='3 9\n')

    def test_phase_and_native_type_errors_survive_erasure(self):
        for arg, message in (
            ('#run fail(false)', 'false'),
            ('#run fail(n)', 'runtime storage'),
            ('#run fail(n=n)', 'runtime storage'),
            ('#run fail(#runtime 1)', 'runtime storage'),
            ('#run 1', 'direct eligible'),
            ('#run both()', 'returns 2'),
            ('#run int(1)', 'resolved direct call'),
        ):
            for wrapper in ('size_of({})', 'size_of(ti.result_type_of(use({})))'):
                with self.subTest(arg=arg, wrapper=wrapper):
                    src = HEADER + 'both::proc()->(int,int){return 1,2}\n'
                    src += 'main::proc(){n:=1;_=n;_=' + wrapper.format(arg) + '}\n'
                    report = self.launch(src, 'check', ['--diagnostic-format=json'], fail=message)
                    error = json.loads(report.stderr)['errors'][0]
                    self.assertIn(message, ' '.join(error['msgs']))
                    self.assertNotIn('execution failed', report.stderr)
                    self.assertGreaterEqual(error['pos']['offset'], src.index(arg))

    def test_inactive_outer_when_still_excludes_the_entire_query(self):
        src = HEADER + "main::proc(){when false { _=size_of(#run missing(1)) }}\n"
        self.launch(src, 'check')
        self.launch(src.replace("when false", "when true"), 'check', fail="resolved direct call")

    def test_shadowing_does_not_suppress_reached_run(self):
        for name in ('size_of', 'align_of', 'type_of', 'result_type_of'):
            with self.subTest(name=name):
                src = HEADER + 'main::proc(){' + name + '::use;fmt.println(' + name + '(#run fail(0)))}\n'
                self.launch(src, 'check', fail='unevaluated value')

    def test_one_call_shape_and_inner_result_expansion(self):
        self.launch(EXAMPLES['query-outer-spread'], 'check', fail='result_type_of requires')
        src = HEADER + '''
sum :: proc(xs: ..int)->int { panic("variadic operand") }
pair :: proc(x: $T)->(n:T,ok:bool){ panic("inner operand") }
record :: proc(n:int,ok:bool)->(id:int,kept:bool){ panic("outer operand") }
main :: proc(){
    values := [2]int{4,5}
    x: ti.result_type_of(sum(..values[:])) = 3
    y: ti.result_type_of(record(pair(2))) = {id=7,kept=true}
    fmt.println(x,y.id,y.kept)
}
'''
        self.launch(src, output='3 7 true\n')
        self.launch(EXAMPLES['query-pack'], output='')
        self.launch(src.replace('pair(2)', 'pair(false)'), 'check', fail='bool')
        self.launch(src.replace('record(pair(2))', 'record(use(2))'), 'check',
                    fail='cannot resolve')
        self.launch(src.replace('record(pair(2))', 'record(pair(2),true)'), 'check', fail='Error')

    def test_fixed_generic_return_keeps_original_call_obligation(self):
        src = EXAMPLES['query-parameter']
        self.launch(src, output='')
        out = self.launch(src, 'transpile')
        files = list((self.root/'rust').rglob('main.odin'))
        self.assertEqual(len(files), 1, out.stdout)
        self.assertEqual(files[0].read_text().count('procedure_of(use('), 1)
        changed = src.replace('use(x,a,read)', 'use(x,a,false)')
        report = self.launch(changed, 'vet', ['--diagnostic-format=json'], fail='false')
        error = json.loads(report.stderr)['errors'][0]
        self.assertEqual(error['pos']['offset'], changed.index('false'))
        self.launch(src.replace('x:$T', 'x:int'), output='')

    def test_fixed_capacity_live_prefix_and_nested_storage(self):
        src = '''package main
import "core:fmt"
Deck :: [dynamic; 4]int
Bag :: struct { items: Deck, n: int }
create :: fn(x:int)->Deck { return Deck{1,x} }
empty :: proc()->Deck { return {} }
full :: proc()->Deck { return {1,2,3,4} }
package_it :: proc(x:int)->Bag { return {create(x), x} }
main :: proc(){
    a := #run create(2)
    b := #run package_it(9)
    c := #run empty()
    d := #run full()
    append(&a, 7)
    fmt.println(len(a),cap(a),a[1],a[2],len(b.items),b.items[1],b.n)
    fmt.println(len(c),cap(c),len(d),cap(d),d[3])
}
'''
        for flags in PROFILES:
            with self.subTest(flags=flags):
                self.launch(src, flags=flags, output='3 4 2 7 2 9 9\n0 4 4 4 4\n')
        self.launch(EXAMPLES['fixed-capacity'], flags=['--comptime=required'], output='2 4 1 2\n')
        self.launch(EXAMPLES['fixed-capacity'].replace('#run ', ''), flags=['--comptime=aggressive'],
                    output='2 4 1 2\n')
        for elem in ('[]int', '^int', 'string'):
            with self.subTest(elem=elem):
                bad = 'package main\nwork::fn()->[dynamic;2]' + elem + '{return {}}\nmain::proc(){_=work()}'
                self.launch(bad, 'check', fail='Error')
