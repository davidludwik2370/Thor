"""Stage 4. Observe both sides of a checked call. Execute only valid inputs."""
from copy import deepcopy
import json
import unittest

from tests import test_rust_compiler as base
from verification.practical import compose_cases as gen, compose_replay as replay


SELECTED = """package main
Reader :: fn(x, y: []int) -> ([]int, int, []int)
left :: fn(x, y: []int) -> ([]int, int, []int) {
    a := make([]int,1)
    b := make([]int,1)
    a[0] = x[0]
    b[0] = 7
    return a, 1, b
}
right :: fn(x: []$T, y: []T) -> ([]T, int, []T) {
    a := make([]T,1)
    b := make([]T,1)
    a[0] = y[0]
    b[0] = T(9)
    return a, 2, b
}
select_one :: fn(x, y: []int, rev: bool) -> []int {
    f: Reader = left
    if rev { f = right }
    a, _, b := f(x,y)
    defer delete(b)
    return a
}
other :: fn(x,y: []int, rev: bool) -> []int {
    return select_one(y,x,rev)
}
use_it :: fn(rev:bool) -> int {
    x := make([]int,1)
    y := make([]int,1)
    x[0] = 12
    y[0] = 14
    defer delete(x)
    defer delete(y)
    z := other(x,y,rev)
    defer delete(z)
    return z[0]
}
main :: proc() {
    a := #runtime use_it(true)
    b := #runtime use_it(false)
    if a != 12 || b != 14 { panic("selection") }
}
"""


def batches():
    # Keep each generated program small. Prefix declarations, including call
    # references, so specializations cannot be shared between test cases.
    for route in gen.ORDERS:
        routines = ['package main']
        checks = ['main :: proc() {']
        for t in gen.trials():
            if t.route != route or t.fault != 'live':
                continue
            name = f'c{len(routines)}_'
            routines.append(t.source(prefix=name,entry=False).removeprefix('package main\n'))
            checks.extend([f'    {name}a := {name}probe()',
                           f'    {name}b := #runtime {name}probe()',
                           f'    if {name}a != {t.answer} || {name}b != {t.answer} {{ panic("{t.name}") }}'])
        yield route, '\n'.join(routines+checks+['}'])


class CompositionCompilerTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    command_timeout = 150

    def native(self,src):
        self.source.write_text(src,newline='')
        for flags in ([],['-disable-assert'],base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust',flags=flags)
                self.assertEqual(result.returncode,0,result.stderr[:1200])
                self.assertEqual(result.stdout,'')

    def vet(self,src):
        self.source.write_text(src,newline='')
        result = self.invoke('rust','vet',flags=['--unverified','--vet=lifetime,leak','-json-errors'])
        self.assertIn(result.returncode,(0,3),result.stderr[:1000])
        packet = json.loads(result.stderr)
        self.assertEqual(packet['error_count'],0)
        return packet['memory_safety'],packet['errors']

    def test_all_live_selections_and_positions_in_three_modes(self):
        total = 0
        for route,src in batches():
            with self.subTest(route=route):
                self.native(src)
            total += src.count('panic(')
        self.assertEqual(total,96)

    def test_checked_call_rejection_is_at_the_responsible_site(self):
        for route,fault in [('direct','right'),('named','expired'),('alias','omitted'),
                            ('last','right'),('first','expired'),('swap','omitted')]:
            t = gen.Trial(route,False,True,0,'i32',fault)
            self.source.write_text(t.source(),newline='')
            expected = replay.predict(t)[1]
            for command in ('build','check','vet','transpile'):
                with self.subTest(command=command,case=t.name):
                    result = self.invoke('rust',command,flags=['-json-errors'])
                    self.assertEqual(result.returncode,1,result.stderr[:500])
                    packet = json.loads(result.stderr)
                    self.assertNotIn('memory_safety',packet)
                    errors = [e for e in packet['errors'] if e['type']=='error']
                    self.assertEqual(len(errors),1)
                    e = errors[0]
                    self.assertEqual([1,e['code'],e['pos']['offset'],e['pos']['end_offset'],e['msgs'][0]],expected)

    def test_generic_owned_and_scalar_results_from_proc(self):
        for route in gen.ORDERS:
            t = gen.Trial(route,True,True,1,'i32','live')
            app = gen.project(t)
            for src in [app,app.replace(':= relay(',':= #runtime relay('),
                        app.replace('first=r','first=l'),
                        app.replace('m, tag','m, _').replace('tag*10','5*10')]:
                with self.subTest(case=t.name,decl=src.split('m, ')[-1][:55]):
                    report,errors = self.vet(src)
                    self.assertEqual(report['verdict'],'safe',report)
                    self.assertEqual(errors,[])
                    self.assertEqual(report['leaks'],{'definite':0,'unverified':0})

    def test_procedure_cannot_reuse_proof_after_release_or_discard(self):
        app = gen.project(gen.Trial('named',True,True,1,'int','live'))
        for old,new in [('defer delete(m)','delete(m)'),('defer delete(k)','delete(k)'),
                        ('defer delete(r)','delete(r)'),('defer delete(k)','defer delete(m)'),
                        ('first=r','first=r[:]')]:
            with self.subTest(old=old,new=new):
                report,errors = self.vet(app.replace(old,new))
                self.assertIn(report['verdict'],('undetermined','unsafe'))
                if old.startswith('defer'):
                    self.assertTrue(any('lifetime:' in e['msgs'][0] for e in errors),errors)
        skipped = app.replace('m, tag, k','_, tag, k').replace('defer delete(m)','').replace('int(m[0])','5')
        report,_ = self.vet(skipped)
        self.assertNotEqual(report['verdict'],'safe')
        self.assertEqual(report['leaks']['unverified'],1)
        report,errors = self.vet(app.replace('defer delete(k)',''))
        self.assertEqual(report['verdict'],'safe')
        self.assertEqual(report['leaks']['unverified'],1)
        self.assertTrue(any('leak:' in e['msgs'][0] for e in errors))

    def test_grouped_output_and_cross_call_owners(self):
        src = """package main
make_two :: fn() -> (a, b: []int, count: int) {
    a = make([]int, 1)
    b = make([]int, 1)
    a[0] = 7
    b[0] = 23
    return a, b, 2
}
main :: proc() {
    x, y, n := make_two()
    defer delete(x)
    defer delete(y)
    a, b, _ := make_two()
    defer delete(a)
    defer delete(b)
    if x[0]+y[0]+a[0]+b[0]+n != 62 { panic("wrong owner") }
}
"""
        self.native(src)
        report,errors = self.vet(src)
        self.assertEqual(report['verdict'],'safe',report)
        self.assertEqual(errors,[])
        for name in ('x','y','a','b'):
            report,_ = self.vet(src.replace(f'defer delete({name})',f'delete({name})'))
            self.assertNotEqual(report['verdict'],'safe')

    def test_compile_time_and_runtime_forward_through_aliases(self):
        t = gen.Trial('alias',True,False,1,'int','live')
        src = t.source(entry=False)+f"""main :: proc() {{
    at_compile_time :: #run probe()
    at_runtime := #runtime probe()
    if at_compile_time != {t.answer} || at_runtime != {t.answer} {{ panic("handoff") }}
}}
"""
        self.native(src)

    def test_both_selected_bodies_through_two_wrappers(self):
        self.native(SELECTED)
        for owner,site in [('x','other(x,y,rev)'),('y','other(x,y,rev)'),('z','z[0]')]:
            with self.subTest(owner=owner):
                src = SELECTED.replace(f'defer delete({owner})',f'delete({owner})')
                self.source.write_text(src,newline='')
                result = self.invoke('rust','check',flags=['-json-errors'])
                self.assertEqual(result.returncode,1,result.stderr[:400])
                e, = (e for e in json.loads(result.stderr)['errors'] if e['type']=='error')
                self.assertEqual(e['code'],'thor/fn-safety')
                pos = e['pos']
                self.assertEqual(src[pos['offset']:pos['end_offset']],site)
                self.assertIn('released',e['msgs'][0])

    def test_flat_tuple_proof_has_a_boundary(self):
        # A nested slice needs a proof about the inner graph. Even an
        # allocation with no live children must not be treated as flat.
        nested = """package main
boxes :: fn() -> ([][]int,int) {
    x := make([][]int,2)
    return x, 1
}
main :: proc() {
    xs, n := boxes()
    defer delete(xs)
    _ = len(xs) + n
}
"""
        report,_ = self.vet(nested)
        self.assertEqual(report['verdict'],'undetermined')
        t = gen.Trial('first',True,False,0,'int','live')
        self.source.write_text(gen.project(t),newline='')
        result = self.invoke('rust','vet',flags=['-no-bounds-check','--unverified','-json-errors'])
        self.assertEqual(result.returncode,0,result.stderr[:300])
        decision = json.loads(result.stderr)['memory_safety']
        self.assertEqual(decision['verdict'],'undetermined')
        self.assertTrue(any('-no-bounds-check' in v['message'] for v in decision['undetermined']))


class CompositionEvidenceTests(unittest.TestCase):
    def test_complete_schedule_and_negative_controls(self):
        cases = replay.schedule()
        rows = list(map(replay.predict,cases))
        report = replay.audit(rows)
        self.assertEqual(report['counts'],dict(ok=192,input=96,expired=96,omitted=96))
        self.assertEqual((report['programs'],report['projects'],report['commands']),(576,96,1632))
        self.assertEqual(report['events']['consume'],1344)
        self.assertEqual(report['events']['call'],1344)
        self.assertEqual(len(set(report['refused'])),36)
        for alternate in (rows[1:],rows+[rows[0]],rows[::-1]):
            with self.assertRaises(ValueError):
                replay.audit(alternate)

    def test_named_remapping_preserves_ordered_provenance(self):
        for route,order in gen.ORDERS.items():
            t = gen.Trial(route,True,True,0,'i32','live')
            row = replay.predict(t)
            calls = [e for e in row[3] if e[0]=='call']
            self.assertEqual(len(calls),4)
            self.assertEqual(calls[0][4],[[['input',1]],[['input',0]]])
            source = t.source()
            self.assertEqual(calls[1][4],[[[source.index('make([]i32',source.index('r :=')),0]],
                                           [[source.index('make([]i32'),0]]])
            relay = [e for e in row[3] if e[0]=='exit'][1]
            self.assertEqual(relay[2][1],[])
            self.assertEqual(tuple(v[0][1] for v in relay[2] if v),order)
            self.assertEqual(t.required,0)
            altered = deepcopy(row)
            altered[4][1][0][4][0] = 1
            with self.assertRaises(ValueError):
                replay.validate(t,altered)

    def test_no_orphaned_cleanup_can_be_hidden_by_a_successful_summary(self):
        t = gen.Trial('last',False,True,1,'int','omitted')
        row = replay.predict(t)
        self.assertEqual(row[3][-1],['publish',t.source().index('fn()'),[True,[],[[]]]])
        self.assertEqual(row[1][1],'thor/fn-owner-cleanup')
        row[1:3] = [[0],[0,'safe',[]]]
        with self.assertRaises(ValueError):
            replay.validate(t,row)
