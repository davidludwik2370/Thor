"""Cross-feature checks for the closed entry proof and procedure lifetime lint."""
from pathlib import Path
import json
import unittest
from tests import test_lifetime_vet as lifetime
from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base


class ExtensionProofs(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check
    reviewed_sdk = verdict.ProjectMemoryVerdictTests.reviewed_sdk
    vet = lifetime.LifetimeVetTests.vet

    def test_set_compound_operations_keep_table_identity(self):
        for setup in ('staff: set[string]', 'staff := set[string]{"a"}'):
            for update in ('staff += "a"', 'staff += "a"; staff -= "a"',
                           'staff += "a"; staff += "b"; staff += "a"',
                           'other := set[string]{"a"}; defer delete(other); '
                           'staff += "b"; staff |= other; staff &= other; staff ~= other; staff -= other'):
                with self.subTest(setup=setup, update=update):
                    findings = self.vet('main :: proc() { ' + setup + '; defer delete(staff); ' + update + ' }',
                                        flags=['--unverified'])
                    self.assertFalse([f for f in findings if f['certainty'] == 'definite'], findings)

    def test_set_lazy_bulk_insertion_has_known_cleanup(self):
        for other in ('b: set[string]', 'b := set[string]{"b"}'):
            for op in ('|=', '~='):
                with self.subTest(other=other, op=op):
                    body = f'a: set[string]; {other}; defer delete(a); defer delete(b); a {op} b'
                    findings = self.vet('main :: proc() { ' + body + ' }', flags=['--unverified'])
                    self.assertFalse(findings, findings)

    def test_set_updates_do_not_hide_lifetime_findings(self):
        for setup in ('staff: set[string]; staff += "a"', 'staff := set[string]{"a"}'):
            for tail in ('delete(copy); delete(staff)', 'delete(copy); staff += "c"',
                         'delete(staff); for k in copy { _ = k }'):
                with self.subTest(setup=setup, tail=tail):
                    findings = self.vet('main :: proc() { ' + setup + '; copy := staff; staff += "b"; ' + tail + ' }')
                    self.assertIn('thor/lifetime', [f['code'] for f in findings], findings)
        findings = self.vet('main :: proc() { s: set[string]; s += "k" }')
        self.assertIn('thor/leak-unknown', [f['code'] for f in findings], findings)
        findings = self.vet('main :: proc() { k := f"k"; s: set[string]; defer delete(s); '
                            's += k; delete(k); for key in s { _ = key } }', flags=['--unverified'])
        self.assertTrue(any(f['code'].startswith('thor/lifetime') for f in findings), findings)

    def test_checked_in_constants_are_inert_only_for_plain_values(self):
        declarations = '''Pair :: struct {x,y: uint}
bump :: fn(pair: Pair) -> Pair { pair + {1,2} }
A :: Pair{3,4} + {1,2}
B :: #run bump(A)
C :: bump(A)
N :: #config(COUNT, 2)
X :: ("é" + "!") * N
Y :: 2 * X
pi :: fn(x: f64) -> f64 { x+x }
P :: pi(1.5)'''
        for mode in ('required', 'normal', 'override'):
            with self.subTest(mode=mode):
                self.check('v := Pair{1,2}; v <<= {1,2}; v **= {2,3}; '
                           'if C != B { panic("value") }; assert(P==3); assert(Y=="é!é!é!é!")',
                           'safe', declarations=declarations, flags=['--comptime='+mode])
        self.check('x:=make([]int,1); delete(x); _=x[0]', 'unsafe', declarations=declarations)
        self.check('', 'undetermined', declarations='init_data :: proc "contextless" ()->int { return 3 }\n'
                   'DATA := init_data()')

    def test_string_assertion_helper_requires_read_only_body(self):
        self.check('assert(times("å", 2) == "åå")', 'safe',
                   declarations='times :: proc($s:string, $n:int) -> string { return n*s }')
        self.check('assert(times("å", 2) == "åå")', 'undetermined',
                   declarations='times :: proc($s:string, $n:int) -> string { '
                   'x:=make([]int,1); delete(x); return n*s }')

    def test_runtime_directive_preserves_argument_effects(self):
        decl = 'id :: proc(n:int)->int {return n}'
        for mode in ('normal', 'required', 'aggressive', 'override'):
            with self.subTest(mode=mode):
                self.check('v := 1; n := #runtime id(v); _=n', 'safe',
                           declarations=decl, flags=['--comptime='+mode])
                self.check('v:=make([]int,1); delete(v); n:=#runtime id(v[0]); _=n',
                           'unsafe', declarations=decl, flags=['--comptime='+mode])
        self.check('a:=[1,2]; #no_bounds_check { _ = a[0] }', 'undetermined')

    def test_printf_synchronous_string_borrows(self):
        self.reviewed_sdk()
        decl = 'import "core:fmt"'
        self.check('buf:[32]byte; n:=3; fmt.printf("%% %d %s\\n", n, string(buf[:n]))',
                   'safe', declarations=decl)
        self.check('fmt.printf("%s/%s", "ok", "good")', 'safe', declarations=decl)
        for body in ('format:="%s"; fmt.printf(format, "x")', 'fmt.printf("%s", "x","y")',
                     'buf:[8]byte; fmt.printf("%s", string(buf[:maximum()]))'):
            with self.subTest(body=body):
                self.check(body, 'undetermined', declarations=decl+'\nmaximum :: proc()->int { '
                           'x:=make([]int,1); delete(x); return x[0] }')
        self.check('s:=make([]byte,2); delete(s); fmt.printf("%s",string(s))', 'undetermined', declarations=decl)

    def test_fixed_inference_and_literal_storage(self):
        for source,alias in [('a := [?]int{2,4}', 'a[:]'), ('a := []int{2,4}', 'a')]:
            with self.subTest(source=source):
                self.check(source+'; b:='+alias+'; b[0]=3; _=a[0]', 'safe')
                self.check(source+'; b:='+alias+'; delete(b)', 'unsafe')
                self.check('v:[]int; { '+source+'; v='+alias+' }; _=v[0]', 'unsafe')
                self.check(source+'; b:='+alias+'; b[0]=9; x:=make([]int,1); '
                           'if a[0]==9 { delete(x) }; _=x[0]', 'unsafe')
        self.check('v:[]int; { a:=[]int{3}; v=a; a=make([]int,2); delete(a) }; _=v[0]', 'unsafe')
        self.check('x:=make([]int,2); { a:=[]int{3}; a=x; _=a[1] }; _=x[0]; delete(x)', 'safe')

    def test_generic_callback_assignment_and_forwarding(self):
        decl = '''Op :: fn(x:int)->int
Alias :: Op
inc :: fn(x:$T)->T { x+1 }
neg :: fn(x:int)->int { -x }
invoke :: fn(x:$T, cb:fn(T)->T)->T { cb(x) }
K :: #run invoke(3,inc)'''
        self.check('cb:Alias=inc; n:=4; if n>0 { cb=neg }; m:=invoke(n,cb); _=m',
                   'safe', declarations=decl)
        self.check('cb:Op=inc; n:=4; cb=neg; x:=make([]int,1); delete(x); _=invoke(x[0],cb)',
                   'unsafe', declarations=decl)

    def test_reductions_follow_the_actual_plan(self):
        for flags in ([], ['-disable-assert']):
            self.check('a := [?]int{7, 1, 2}; v := a[:]; x, ok := min(..v); '
                       'b := max(**a); c := max(4, ..[]int{5, 3}); empty: []int; '
                       'd := min(..empty) or_else 9; assert(x==1 && b==7 && ok && c==5 && d==9)',
                       'safe', flags=flags)
        for body in ('x:=make([]int,2); delete(x); _=min(..x)',
                     'x:=make([]int,2); view:=x[:]; delete(x); _=max(0,..view)',
                     'x:=make([]int,2); delete(x); _=min(x[0], ..[]int{3,4})'):
            with self.subTest(body=body):
                self.reject_safe(body)
        self.reject_safe('a := [1,2]; _=max(**a)', declarations=
                         'max :: proc(x,y:int)->int { v:=make([]int,1); delete(v); return v[0] }')

    def reject_safe(self, body, declarations=''):
        self.source.write_text(f'package main\n{declarations}\nmain :: proc() {{\n{body}\n}}\n')
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
        self.assertIn(run.returncode, (0, 3), run.stderr)
        packet = json.loads(run.stderr)['memory_safety']
        self.assertIn(packet['verdict'], ('unsafe', 'undetermined'), packet)

    def test_checked_slice_owner_last_use(self):
        self.reviewed_sdk()
        decl = '''import "core:slice"
dup :: fn(xs:[]int)->[]int { slice.clone(xs) }
tail :: proc(xs:[]int)->[]int { return xs[1:] }'''
        setup = 'a := [1,2]; v:=dup(a[:]); '
        self.check(setup+'b:=tail(v); assert(len(v)==2 && b[0]==2 && a==[1,2]); delete(v)',
                   'safe', declarations=decl)
        for tail in ('delete(v); _=v[0]', 'delete(v); delete(v)', 'delete(v); defer delete(v)',
                     'defer delete(v); delete(v)', 'b:=tail(v); delete(v); _=b[0]',
                     'if a[0]>0 {delete(v)}; _=v[0]', 'for i in 0..<2 { delete(v) }',
                     'delete(v); _=min(..v)'):
            with self.subTest(tail=tail):
                self.reject_safe(setup+tail, decl)
        self.reject_safe('a := [1,2]; v ~:= dup(a[:]); delete(v)', decl)

    def test_projected_slice_with_numeric_out_parameter(self):
        decl = '''project :: proc(n:^int, xs:[]int) -> []int {
    n^ = n^*10+1
    return xs[1:]
}'''
        self.check('a := [?]int{1,2,3}; i:=0; v:=project(&i,a[:]); _=v[0]; '
                   'x,ok:=max(..project(&i,a[:])); assert(x==3 && ok)', 'safe', declarations=decl)
        self.reject_safe('a := [?]int{1,2,3}; p:^int; _=max(..project(p,a[:]))',decl)
        self.reject_safe('a := [?]int{1,2,3}; i:=0; _=max(..project(&i,a[:]))',
                         decl.replace('n^ = n^*10+1','delete(xs)'))
        self.reject_safe('a := [?]int{1,2,3}; i:=0; _=max(..project(&i,a[:]))',
                         decl.replace('n^ = n^*10+1','local := make([]int, 2); delete(local); n^=local[0]'))

    def test_example_proofs(self):
        self.reviewed_sdk()
        root = Path(__file__).resolve().parents[1] / 'examples'
        for name in ('comptime_modes', 'extrema', 'no_alloc_io', 'pure_callbacks',
                     'pure_calls', 'string-repetition', 'struct_arithmetic', 'switch_comparisons'):
            with self.subTest(name=name):
                source, = (root / name).glob('*.thor')
                self.source.write_bytes(source.read_bytes())
                run = self.invoke('rust','vet',['--unverified','-json-errors'])
                self.assertEqual(run.returncode, 0, run.stderr)
                report = json.loads(run.stderr)['memory_safety']
                self.assertEqual(report['verdict'], 'safe', report)
                self.assertEqual(report['leaks'], {'definite': 0, 'unverified': 0}, report)

    def test_checked_and_unchecked_execution(self):
        self.source.write_text('''package main
import "core:fmt"
Op :: fn(int)->int
twice :: fn(x:$T)->T { x+x }
apply :: fn(x:$T, op:fn(T)->T)->T { op(x) }
WIDTH :: #run apply(2,twice)
main :: proc() {
    names: set[string]
    defer delete(names)
    names += "a"
    names += "a"
    if len(names)!=1 { panic("set") }
    op: Op = twice
    values := [?]int{8, WIDTH, 6}
    low := min(**values)
    high, ok := max(..values[:])
    if !ok || high!=8 || low!=4 { panic("bounds") }
    output := #runtime apply(low,op)
    fmt.printf("%d %s%%", output, "done")
}''')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run=self.invoke('rust','run',flags)
                self.assertEqual(run.returncode,0,run.stderr)
                self.assertEqual(run.stdout.strip(),'8 done%')

    def test_config_override_is_not_a_path_assumption(self):
        decl = 'CHECK :: #config(CHECK_STORAGE, false)'
        body = 'xs:=make([]int,1); if CHECK { delete(xs) }; _=xs[0]'
        # Changing the build definition can activate the bad branch even
        # though the default value is false.
        self.reject_safe(body, decl.replace('false','true'))
        self.source.write_text('package main\n'+decl+'\nmain :: proc() { '+body+' }\n')
        run = self.invoke('rust', 'vet', ['-define:CHECK_STORAGE=true','--unverified','-json-errors'])
        self.assertIn(run.returncode, (0,3), run.stderr)
        result = json.loads(run.stderr)['memory_safety']
        self.assertIn(result['verdict'], ('unsafe','undetermined'), result)

    def test_specializations_and_unknown_callbacks_stay_distinct(self):
        decl = '''Op :: fn(x:int) -> int
Alias :: Op
inc :: fn(x:$T) -> T { x+1 }
apply :: fn(x:$T, cb:fn(T)->T) -> T { cb(x) }
choose :: proc()->Op { return nil }'''
        self.check('i:=2; f:=3.0; a:=apply(i,inc); b:=apply(f,inc); _=a; _=b',
                   'safe', declarations=decl)
        self.reject_safe('i:=2; cb: Alias = inc; if i>0 { cb=choose() }; _=apply(i,cb)', decl)
        self.reject_safe('i:=2; cb: Alias = inc; x:=make([]int,1); _=apply(i,cb); '
                         'delete(x); _=x[0]', decl)

    def test_reduction_declaration_shadows_native_name(self):
        decl = 'min :: proc(a,b:int)->int { return a+b }'
        self.check('x:=min(3,4); _=x', 'safe', declarations=decl)
        self.reject_safe('x:=min(3,4); _=x', decl.replace('return a+b',
                         'xs:=make([]int,1); delete(xs); return xs[0]'))
