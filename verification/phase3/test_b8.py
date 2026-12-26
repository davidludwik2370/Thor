"""Regression checks for the last B compatibility and diagnostic review."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from . import operator_diagnostics, permissions, standalone
from .test_pilot import PROFILES

GROUP = '''package main
put::proc(a:[]int)->int{a[0]=1;return a[0]}
use::proc(x:$T,a:[]int,read:proc(#ro a:[]int)->int)->int{return read(a)}
number::proc(a:int)->int{return a}
selected::proc{put,number}
main::proc(){a:=[42];v:=use(1,a[:],selected);_=v}
'''

MIXED = '''package main
import "core:fmt"
import s "core:strings"
import m "core:math"
import a "core:math/linalg"
import t "core:time"
r::fn(x:[3]f32)->f32{return a.length(x)}
v::fn(x:f64)->f64{return m.sin(x)}
f::fn(d:t.Duration)->f64{return t.duration_seconds(d)}
g::fn(x:string)->bool{return s.has_prefix(x,"ab")}
main::proc(){x:=[3]f32{3,4,0};d:=t.Second;k:="abc";y:=0.0;fmt.println(r(x),f(d),g(k),v(y))}
'''

RESULT = '''package main
import ti "thor:intrinsics"
calls: int
increment :: proc(n: int) -> int { calls += 1; return n+1 }
use_int :: proc(f: proc(n: int) -> int) -> int { return f(41) }
use_flag :: proc(f: proc(n: bool) -> bool) -> bool { return f(true) }
pick :: proc{use_int, use_flag}
main :: proc() {
    value: ti.result_type_of(pick(increment)) = pick(increment)
    if value != 42 || calls != 1 { panic("bad call or type query") }
}
'''


class Compatibility(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(prefix='thor-b8-')
        self.addCleanup(folder.cleanup)
        self.cwd = Path(folder.name).resolve()
        self.path = self.cwd / 'main.thor'

    def invoke(self, *cmd, status=0):
        p = subprocess.run(cmd, cwd=self.cwd, capture_output=True, text=True, timeout=120)
        self.assertEqual(p.returncode, status, (cmd, p.stdout, p.stderr))
        return p

    def reject(self, source, phrase, cmd='check', flags=()):
        self.path.write_text(source)
        result = self.invoke(standalone.THOR, cmd, '--diagnostic-format=json', *flags, status=1)
        first = next(e for e in json.loads(result.stderr)['errors'] if e['type'] == 'error')
        self.assertIn(phrase, first['msgs'][0], first)
        self.assertEqual(Path(first['pos']['file']).resolve(), self.path)
        return first

    def test_readonly_overloads_and_aliases(self):
        alias = GROUP.replace('selected);', 'alias);').replace('main::', 'alias::selected\nmain::')
        for text, name in [(GROUP, 'selected'), (GROUP.replace('put,number', 'number,put'), 'selected'),
                           (alias, 'alias'), (GROUP.replace('x:$T', 'x:int'), 'selected')]:
            for cmd in ('check', 'build', 'vet'):
                with self.subTest(cmd=cmd, source=text):
                    first = self.reject(text, '#ro', cmd)
                    pos = first['pos']
                    self.assertEqual((pos['offset'], pos['end_offset']),
                                     (text.rindex(name), text.rindex(name) + len(name)))
                    related = first['related'][0]['pos']
                    self.assertEqual(related['offset'], text.index('a:[]int'))
        # A mutating candidate with the wrong element type is irrelevant.
        pure = GROUP.replace('a[0]=1;', '')
        separate = pure.replace('a:int)->int{return a}', 'a:[]f64)->int{a[0]=0;return 1}')
        for text in (pure, separate):
            self.path.write_text(text.replace('_=v', 'if v!=42{panic("wrong overload")}'))
            self.invoke(standalone.THOR, 'run')

    def test_command_profiles(self):
        invalid = permissions.FIXTURE.read_text().replace('proxy(a, b)', 'proxy(b, #runtime(a[:]))')
        concat = (standalone.HERE / 'fixtures/typed-concatenation/main.thor').read_text()
        for flags in PROFILES:
            with self.subTest(flags=flags):
                self.reject(invalid, 'Cannot pass a read-only slice', 'build', flags)
                self.reject(GROUP, '#ro', 'build', flags)
                for _, source, reason, expected in operator_diagnostics.cases():
                    first = self.reject(source, reason, 'build', flags)
                    pos = first['pos']
                    self.assertEqual(source.encode()[pos['offset']:pos['end_offset']], expected.encode())
                for source, output in ((MIXED, '5 1 true 0\n'), (concat, '[1, 0.25]\n[1, 2, 3]\n')):
                    self.path.write_text(source)
                    observed = self.invoke(standalone.THOR, 'run', *flags)
                    self.assertEqual(observed.stdout, output)

    def test_constant_exponent_with_runtime_base(self):
        for expr in ('v ** -1', 'v ** (1-2)', 'v ** int(-3)', 'v ** N', 'v ** #config(E,-1)'):
            with self.subTest(expr=expr):
                source = 'package main\nN::int(-4)\nmain::proc(){v:=2;_=' + expr + '}\n'
                self.reject(source, 'nonnegative exponent')
        generic = 'package main\nf::proc(n:int,$K:int)->int{return n**K}\nmain::proc(){_=f(2,-1)}\n'
        for flags in PROFILES:
            with self.subTest(flags=flags):
                self.reject(generic, 'nonnegative exponent', 'build', flags)
                self.reject('package main\nmain::proc(){v:=2; v **= -1}\n',
                            'nonnegative exponent', 'build', flags)

    def test_power_exceptions_and_single_evaluation(self):
        self.path.write_text('''package main
calls: int
power :: proc()->int { calls+=1; return 3 }
calc :: proc(n:int, $K:int)->int { return n**K }
main::proc() {
    v:=2
    f:f64=2
    f **= -1
    if f != 0.5 || calc(v,3) != 8 || v ** (2-2) != 1 {panic("constant")}
    if v ** power() != 8 || calls != 1 {panic("repeated exponent")}
    v **= power()
    if v != 8 || calls != 2 {panic("assignment")}
    _=type_of(v ** -1)
    _=false && v ** -1 == 0
    _=true ? 0 : v ** -1
}
''')
        for flags in PROFILES:
            self.invoke(standalone.THOR, 'run', *flags)
        # A dynamic exponent remains a runtime obligation. Do not run this one.
        self.path.write_text('package main\nmain::proc(){v:=2;_=v**#runtime(-1)}\n')
        self.invoke(standalone.THOR, 'check')

    def test_utf8_predicate_span(self):
        for prefix in ('', 'T in [int], '):
            clause = 'T in [int, bool] && T not_in [int]'
            text = ('package main\n// λ ☀\naccept :: fn(x: $T) -> T where ' + prefix + clause +
                    ' { x }\nmain :: proc() { _ = accept(1) }\n')
            first = self.reject(text, 'clause evaluated to false')
            span = first['pos']
            self.assertEqual(text.encode()[span['offset']:span['end_offset']], clause.encode())

    def test_unevaluated_overloaded_result(self):
        for text in (RESULT, RESULT.replace('use_int, use_flag', 'use_flag, use_int')):
            self.path.write_text(text)
            for flags in PROFILES:
                self.invoke(standalone.THOR, 'run', *flags)
        bad = RESULT.replace('pick(increment))', 'pick(123))')
        self.path.write_text(bad)
        self.invoke(standalone.THOR, 'check', status=1)

    def test_overload_queries_follow_the_ordinary_call(self):
        # Each side has exactly one result but the answers have distinct
        # types. This rules out taking the type from the first declaration.
        for a, b, setup, call, result in (
                ('x:[]int,n:int', 'x:[]int,n:bool', '', 'pick(both())', '42'),
                ('x:[]int', 'x:[]int,n:int=0', 'x:[]int;', 'pick(x)', '42'),
                ('x:[]int,n:i8', 'x:[]int,n:u8', 'x:[]int;', 'pick(x,128)', 'true'),
                ('x:int', 'xs:..int', 'x:[]int;', 'pick(..x)', 'true'),
                ('x:int', 'xs:..int', 'x:[]int;', 'pick(xs=x)', 'true'),
                ('x:[]$T', 'x:$S/[]$E', 'x:[]int;', 'pick(x)', 'true'),
                ('x:$T', 'x:$F/proc(x:$V)->$R', '', 'pick(inc)', 'true')):
            for order in ('left,right', 'right,left'):
                with self.subTest(a=a, b=b, call=call, order=order):
                    self.path.write_text(f'''package main
import ti "thor:intrinsics"
inc::proc(n:int)->int{{return n+1}}
both::proc()->([]int,int){{x:[]int;return x,3}}
left::proc({a})->int{{return 42}}
right::proc({b})->bool{{return true}}
pick::proc{{{order}}}
main::proc(){{{setup}r:ti.result_type_of({call})={call};if r!={result}{{panic("selection")}}}}
''')
                    self.invoke(standalone.THOR, 'run')

    def standalone_run(self, source, expected, *options):
        self.path.write_text(source)
        t = self.invoke(standalone.THOR, 'transpile', *options)
        entry = Path(t.stdout.strip())
        flags = standalone.collection_args(self.cwd, entry)
        before = standalone.observe_all(self.cwd, entry, True, True)
        native = self.invoke('odin', 'run', entry, *flags)
        after = standalone.observe_all(self.cwd, entry, True, True)
        self.assertEqual(native.stdout, expected)
        self.assertEqual(before, after)
        return entry

    def test_shared_sdk_and_indirect_clients(self):
        # fmt, linalg and the Thor runtime must agree on native package identity.
        for opts in ((), ('--no-cache',), ()):
            with self.subTest(opts=opts):
                entry = self.standalone_run(MIXED, '5 1 true 0\n', *opts)
                self.assertIn('.thor-sdk-standalone-', (entry / 'main.odin').read_text())
                self.invoke(standalone.THOR, 'check')
        self.standalone_run('package main\nmain::proc(){}\n', '')

    def test_sdk_views_and_in_place_operations(self):
        self.standalone_run('''package main
import "core:slice"
r::fn(n:int)->int{values:=[]int{n,n+1};slice.reverse(values);return values[0]}
main::proc(){x:=3;if r(x)!=4{panic("reverse")}}
''', '')
        owned = '''package main
import "core:strings"
import pure "thor:pure"
r::fn(x:string)->string{return pure.clone(strings.trim_prefix(x, "hi"))}
main::proc(){a:="hi42";b:=r(a);defer delete(b);if b!="42"{panic("string")}}
'''
        self.standalone_run(owned, '')
        borrowed = owned.replace('pure.clone(strings.trim_prefix(x, "hi"))',
                                 'strings.trim_prefix(x, "hi")').replace('import pure "thor:pure"\n', '')
        self.path.write_text(borrowed)
        self.invoke(standalone.THOR, 'check', status=1)

