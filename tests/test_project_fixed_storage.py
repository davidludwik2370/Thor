"""A fixed local owns its slots. A view keeps the identity of those slots."""
import unittest

from tests import test_rust_compiler as base
from tests import test_project_memory_verdict as verdict


class FixedStorageTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check

    def test_fixed_array_of_slice_types_has_no_package_initializer(self):
        for declaration in ('Grid :: [2][]int', 'Grid :: [4][]string',
                            'Grid :: [2][3][]rune',
                            'N :: 1\nRow :: []u8\nGrid :: [N+1]Row\nMore :: Grid'):
            with self.subTest(declaration=declaration):
                self.check('', 'safe', declarations=declaration)
                report = self.check('x:=make([]int,1); delete(x); _=x[0]', 'unsafe',
                                    declarations=declaration)
                self.assertIn('after its release', report['trace'][-1]['message'])

    def test_slice_type_does_not_prove_storage_plain(self):
        for statement in ('items: Grid', 'items: [2][]int', 'items :> Grid{}'):
            with self.subTest(statement=statement):
                report = self.check('', 'undetermined', declarations='Grid :: [2][]int\n'+statement)
                self.assertTrue(any("declaration 'items'" in e['message'] for e in report['undetermined']))
                self.assertFalse(any("declaration 'Grid'" in e['message'] for e in report['undetermined']))
        self.check('', 'undetermined', declarations='Opaque :: [2][]^int')

    def test_array_copy_and_view_matrix(self):
        for init in ('a:=[3,4]', 'a:=[2]int{3,4}', 'a:[2]int; a[0]=3; a[1]=4'):
            for update, seen in (('', 4), ('a=b;', 5), ('a=[0,5];', 5), ('a=a;', 4)):
                for target in (4, 5):
                    with self.subTest(init=init, update=update, target=target):
                        body = (init+'; v:=a[:]; b:=a; b[1]=5; '+update+
                                'xs:=make([]int,1); if v[-1]=='+str(target)+
                                ' { delete(xs) }; _=xs[0]; delete(xs)')
                        self.check(body, 'unsafe' if target == seen else 'safe')

    def test_local_lifetime_and_cleanup(self):
        self.check('a:=[1,2]; v:=a[:]; { b:=a; b[0]=3 }; _=v[0]', 'safe')
        self.check('v:[]int; { a:=[1,2]; v=a[:] }; _=v[0]', 'unsafe')
        self.check('a:=[1,2]; v:=a[:]; delete(v)', 'unsafe')
        self.check('a:=[1,2]; defer delete(a[:])', 'unsafe')
        self.check('a:=[1,2]; h:=new(H) or_panic; h.x=a[:]; _=h.x[1]; free(h)', 'safe',
                   declarations='H :: struct { x: []int }')
        self.check('h:=new(H) or_panic; { a:=[1,2]; h.x=a[:] }; _=h.x[1]; free(h)', 'unsafe',
                   declarations='H :: struct { x: []int }')

    def test_view_updates_and_parameter_identity(self):
        decl = 'write :: proc(v: []int) { v[-1]=8 }'
        for dest in ('a', 'b'):
            self.check('a:[2]int; b:=a; write('+dest+'[:]); xs:=make([]int,1); '
                       'if a[-1]==8 { delete(xs) }; _=xs[0]; delete(xs)',
                       'unsafe' if dest=='a' else 'safe', declarations=decl)

    def test_copy_semantics_at_runtime(self):
        self.source.write_text("""package main
main :: proc() {
    a:=[3,4]
    v:=a[:]
    b:=a
    b[1]=5
    if v[-1]!=4 { panic("copy aliases source") }
    a=b
    if v[-1]!=5 { panic("view lost after assignment") }
    a=[0,6]
    if v[1]!=6 || b[1]!=5 { panic("array replacement") }
    for x, i in a {
        a[i]=9
        if i==0 {
            a[1]=7
            if x!=0 { panic("iteration copy") }
        } else if x!=7 { panic("iteration load") }
    }
    for &x, i in v {
        a[i]=8
        if x!=8 { panic("iteration alias") }
        x+=i
    }
    if a[0]!=8 || a[1]!=9 { panic("iteration write") }
}
""")
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stdout+run.stderr)

    def test_defer_is_reached_only_on_an_actual_exit(self):
        self.check('a:=[3,4]; if a[0]==3 {return}; defer delete(a[:])', 'safe')
        report = self.check('a:=[3,4]; defer delete(a[:]); a=[5,6]; if a[0]==5 { return }', 'unsafe')
        self.assertIn('local array', report['trace'][-1]['message'])

    def test_iteration_over_a_live_view_or_a_copy(self):
        for location in ('xs', 'ys'):
            for use_slot in ('v', '&v'):
                with self.subTest(location=location, binding=use_slot):
                    decl = ('add :: proc(row:[]int) { for &v, i in row { v+=i } }')
                    self.check('xs:=[2,3,4]; ys:=xs; add('+location+'[-2:]); '
                               'buf:=make([]int,1); for '+use_slot+' in xs { '
                               'if v==5 { delete(buf) } }; _=buf[0]; delete(buf)',
                               'unsafe' if location=='xs' else 'safe', declarations=decl)
        self.check('a:=[2,3]; x:=0; #reverse for v,i in a { x=v }; '
                   'buf:=make([]int,1); if x==2 {delete(buf)}; _=buf[0]', 'unsafe')
        self.check('a:=[2,3]; v:=a[:]; for &x,i in v { a[i]=9; if x==9 {delete(v)} }', 'unsafe')

    def test_iteration_over_released_storage(self):
        head = 'xs:=make([]int,3); '
        self.check(head+'for v in xs { delete(xs); _=v; return }', 'safe')
        self.check(head+'for &v in xs { delete(xs); _=v; return }', 'unsafe')
        self.check(head+'for v in xs { delete(xs); _=v }', 'unsafe')
        self.check(head+'for &v in xs { delete(xs); v=12; return }', 'unsafe')

    def test_named_scalar_result_and_no_alloc_do_not_bypass_input_proofs(self):
        decl = '''@(no_alloc)
sum :: fn(xs: []int) -> (total:int) {
    for v in xs { total+=v }
    return
}'''
        self.check('xs:=[2,3]; _=sum(xs[:])', 'safe', declarations=decl)
        out = self.check('xs:=make([]int,1); delete(xs); _=sum(xs)', 'undetermined', declarations=decl)
        self.assertTrue(any('live input' in f['message'] for f in out['undetermined']))
        self.check('a:=make([]int,1); delete(a); use(a)', 'unsafe',
                   declarations='@(no_alloc) use :: proc(xs: []int) { _=xs[0] }')

    def test_fn_preconditions_hold_after_all_argument_effects(self):
        for index_first in (True, False):
            for aliased in (True, False):
                for kind in ('fn', 'proc'):
                    with self.subTest(index_first=index_first, aliased=aliased, kind=kind):
                        params = 'i:int, row:[]int' if index_first else 'row:[]int, i:int'
                        decl = ('choose :: proc(row:[]int)->int { delete(row); return 0 }\n'
                                f'get :: {kind}({params})->int {{ return row[i] }}')
                        effect = 'choose(xs)' if aliased else 'choose(ys)'
                        call = effect+',alias' if index_first else 'alias,'+effect
                        verdict_name = ('undetermined' if kind=='fn' else 'unsafe') if aliased else 'safe'
                        out = self.check('xs:=make([]int,2); ys:=make([]int,2); alias:=xs[-1:]; '
                                         '_=get('+call+'); delete('+('ys' if aliased else 'xs')+')',
                                         verdict_name, declarations=decl)
                        if verdict_name=='undetermined':
                            self.assertTrue(any(e['operation']=='alias' and 'call entry' in e['message']
                                                for e in out['undetermined']))

    def test_compiled_scalar_constants_and_cache_changes(self):
        for expr, condition in (('quad(3)', 'K==12'), ('#run quad(3)', 'K==12'),
                                ('#run flag(4)', 'K'), ('flag(4)', 'K'),
                                ('#run square(4)', 'K==16')):
            decl = ('quad :: fn(x:int)->int { 4*x }\nflag :: fn(x:int)->bool { x>3 }\n'
                    'square :: fn(x:$T)->T { x*x }\nK :: '+expr)
            for expected in (True, False):
                with self.subTest(expr=expr, expected=expected):
                    test = condition if expected else '!('+condition+')'
                    self.check('xs:=make([]int,1); if '+test+' { delete(xs) }; _=xs[0]; delete(xs)',
                               'unsafe' if expected else 'safe', declarations=decl)
        body = 'xs:=make([]int,1); if K==12 { delete(xs) }; _=xs[0]; delete(xs)'
        for factor in (3, 4, 3):
            self.check(body, 'unsafe' if factor==4 else 'safe',
                       declarations=f'quad :: fn(x:int)->int {{ {factor}*x }}\nK :: #run quad(3)')

    def test_independent_subscripts_and_configured_result(self):
        decl = 'square :: fn(n:$T)->T { n*n }\nK :: #run square(#config(INPUT,2))'
        body = ('a:=[2,4]; view:=a[:]; b:=a; b[0]=3; a=b; i:=0; xs:=make([]int,1); '
                'if view[i]*a[-2]==K {delete(xs)}; _=xs[0]; delete(xs)')
        for mode in ('required', 'normal', 'aggressive', 'override'):
            for value in (2,3,2):
                with self.subTest(mode=mode, value=value):
                    self.check(body, 'unsafe' if value==3 else 'safe', declarations=decl,
                               flags=['--comptime='+mode, '-define:INPUT='+str(value)])
        head = 'row:=make([]int,2); a:=[2,3]; delete(row); '
        for expr in ('row[0]+a[1]', 'a[1]+row[0]'):
            self.check(head+'_=('+expr+')', 'unsafe')
        # A competing trap or computed subscript cannot supply an ordered witness.
        for expr in ('a[i]+row[0]', 'row[0]+a[i]'):
            self.check(head+'i:=4; _=('+expr+')', 'undetermined')

    def test_both_integer_operands_are_checked_before_a_trap_verdict(self):
        # A checked trap suffices only if the other operand cannot touch dead
        # storage first. Keep side effects and short-circuiting separate.
        for pair in ("ta[i] + tb[0]", "tb[0] - ta[i]", "ta[i] == tb[0]", "tb[0] * ta[i]"):
            for index in (2, -3):
                with self.subTest(pair=pair, index=index):
                    setup = f"ta:=[1,2]; i:={index}; tb:=make([]int,1); "
                    self.check(setup + f"_=({pair}); delete(tb); _=tb[0]", "safe")
                    report = self.check(setup + f"delete(tb); _=({pair})", "undetermined")
                    issues = [event for event in report["undetermined"]
                              if "which happens first" in event["message"]]
                    self.assertEqual(len(issues), 1, report)
                    self.assertEqual(issues[0]["operation"], pair)
                    self.check(setup + f"_=({pair})", "undetermined", flags=["-no-bounds-check"])
        for pair in ("ta[i] + tb[i]", "tb[i] + ta[i]"):
            self.check("ta:=[1,2]; i:=3; tb:=make([]int,2); delete(tb); _=(" + pair + ")", "safe")
        for pair in ("ta[i] + get(tb)", "get(tb) + ta[i]"):
            self.check("ta:=[1,2]; i:=3; tb:=make([]int,1); delete(tb); _=(" + pair + ")",
                       "undetermined", declarations="get :: proc(v:[]int)->int { return v[0] }")

    def test_ordered_reads_with_a_stale_input_and_a_trap(self):
        for op in ("&&", "||"):
            setup = "ta:=[1,2]; i:=3; tb:=make([]int,1); delete(tb); "
            self.check(setup + "if ta[i]>0 " + op + " tb[0]>0 {}", "safe")
            self.check(setup + "if tb[0]>0 " + op + " ta[i]>0 {}", "unsafe")
