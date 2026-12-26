"""Compare source-derived body and signature decisions to the production loader."""
import copy
import json
import subprocess
import unittest

from tests import test_translation_calls as scalar
from tests import test_translation_graph as graph

IDENTITY = 'id :: proc(x:$T)->T{return x}\n'


class Bodies(unittest.TestCase):
    setUpClass = classmethod(graph.Graph.setUpClass.__func__)
    setUp = graph.Graph.setUp
    prove = graph.Graph.prove
    replay = graph.Graph.replay
    invoke = graph.Graph.invoke

    def check(self, source, types, mutations=()):
        _, calls = self.replay({'input/main.thor':'package main\n'+IDENTITY+source+'\nmain :: proc(){}\n'},
                               mutations=mutations)
        self.assertEqual([row[3] for row in calls], types)
        return calls

    def reject(self, source):
        image = graph.entries({'input/main.thor':'package main\n'+IDENTITY+source+'\nmain :: proc(){}\n'})
        self.prove(f'''def img : Image := ⟨{image},[],[],"darwin","arm64",false⟩
example : replay img "input" [] = none := by decide +kernel
''')

    def test_sibling_bindings(self):
        self.check('''show :: proc(x:int)->int{return x}
check :: proc(x:int)->bool{return true}
probe :: proc(n:int,f:f64){
 x:=id(n)
 if check(x) { x:=id(f); _=id(x) } else { x:=id(x); _=id(x) }
 for check(x) { x:=id(f); _=id(x); break }
 defer show(x)
}''', ['int','bool','f64','f64','int','int','bool','f64','f64','int'],
                   [lambda p,c: c[5].__setitem__(3,'f64'), lambda p,c: c.pop(1)])

    def test_early_exit_and_shadow(self):
        self.check('''probe :: proc(x:int,f:f64,b:bool)->int {
 if b {
    { x := id(f); _ = id(x) }
    return id(x)
 }
 return id(id(x))
}''', ['f64','f64','int','int','int'])

    def test_local_scope_errors(self):
        for body in ['x:=id(n); x:=id(n)', 'if b { x:=id(n) }; _=id(x)',
                     'if b { x:=id(n) } else { _=id(x) }', 'x:=id(x)']:
            self.reject('probe :: proc(n:int,b:bool){'+body+'}')

    def test_defaults_variadics(self):
        calls = self.check('''sum :: proc(n:int, scale:int=3, rest:..int)->int{return n}
pack :: proc(items:..$T)->T{return items[0]}
probe :: proc(n:int){
 _ = sum(n)
 _ = sum(n,4,n,n)
 _ = sum(scale=n,n=2)
 _ = pack(id(n),id(n))
}''', ['int']*6, [lambda p,c: c[0][2][0][2][1].clear(),
                  lambda p,c: c[1][2][0][2][2].reverse(),
                  lambda p,c: c[0][2][0][2][2].append([0,0])])
        self.assertEqual([len(x) for x in calls[0][2][0][2]], [1,1,0])
        self.assertEqual(calls[3][2][0][2], [[calls[4][0],calls[5][0]]])

    def test_packed_variadic(self):
        rows = self.check("""pack :: proc(items:..$T)->T{return items[0]}
probe :: proc(n:int,xs:[]int){
 _=pack(items=xs)
 _=pack(..xs)
 _=pack(xs)
 _=pack(n,..xs)
 _=pack(..id(xs))
 _=pack(items=n)
 _=pack(..n)
 _=pack(n,xs)
}""", ['int','int','[]int','int','int','[]int','?','?','?'],
                          [lambda p,c:c[0][2][0][1][0].__setitem__(1,'[]int')])
        self.assertEqual(rows[2][2][0][1], [['T','[]int']])
        self.assertEqual([row[2] for row in rows[-3:]], [[],[],[]])

    def test_empty_generic_pack(self):
        header = "pack :: proc(items:..$T)->T{return items[0]}\n"
        self.check(header + "probe :: proc(){_=pack(); _=pack(2)}", ['Generic','?int'])
        self.reject(header + "probe :: proc(){x:=pack(); _=id(x)}")

    def test_bool_default(self):
        self.check("""choose :: proc(x:$T, flag:bool=false)->T{return x}
probe :: proc(n:int){
 _=choose(n)
 _=choose(true,flag=false)
 _=choose(flag=true,x=n)
}""", ['int','?bool','int'])

    def test_parameter_order(self):
        self.check("""total :: proc(n:int, scale:int=3, rest:..int)->int{return n}
probe :: proc(n:int,xs:[]int) {
 _=total(n,scale=2)
 _=total(n,rest=xs)
 _=total(rest=xs,n=n)
 _=total(n,n=2)
 _=total(n,scale=n,n)
 _=total(n,rest=n)
 _=total()
}""", ['int']*3 + ['?']*4)

    def test_imported_default_location(self):
        lib = 'package sub\napply :: proc(x:$T, b:T=0)->T{return x}\n'
        disk = {'input/main.thor':'''package main
import "sub"
probe :: proc(n:int) { _=sub.apply(n); _=sub.apply(n,b=2) }
main :: proc(){}
''','input/sub/lib.thor':lib}
        _, calls = self.replay(disk)
        self.assertEqual(calls[0][2][0][2][1], [[1,lib.index('0')]])
        self.assertEqual(calls[1][2][0][2][1][0][0], 0)

    def test_omitted_default_not_scored(self):
        calls = self.check('''a :: proc(n:int, y:int=3)->int{return n}
b :: proc(n:int)->int{return n}
choose :: proc{a,b}
probe :: proc(n:int){ _=choose(n); _=choose(n,4) }
''', ['int','int'])
        self.assertEqual([len(c[2]) for c in calls], [2,1])


class Instances(unittest.TestCase):
    setUp = graph.Graph.setUp
    invoke = graph.Graph.invoke

    @classmethod
    def setUpClass(cls):
        graph.front.Frontend.setUpClass.__func__(cls)
        resources = graph.ExitStack()
        cls.addClassCleanup(resources.close)
        cls.proof = resources.enter_context(graph.kernel(graph.front.modules('ThorFrontSpecialize')))

    def prove(self, script):
        lean, path = self.proof
        path.write_text("""import ThorFrontSpecialize
open ThorFrontSpecialize
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
""" + script)
        lean(str(path))

    @staticmethod
    def report(data):
        plain, wide, narrow, links = data
        d = graph.dispatch
        rows = [d.seq(map(d.observation, group)) for group in (plain, wide, narrow)]
        refs = d.seq(f'({pos},{d.location(target)})' for pos, target in links)
        return '⟨' + ','.join(rows+[refs]) + '⟩'

    def replay(self, text, changes=(), check="accepts"):
        self.source.write_bytes(text.encode())
        lib = self.root/'lib/intrinsics/intrinsics.thor'
        lib.parent.mkdir(exist_ok=True, parents=True)
        lib.write_bytes((graph.base.ROOT/'runtime/intrinsics/intrinsics.thor').read_bytes())
        request = self.root/'input.json'
        request.write_text(json.dumps([str(self.root), str(self.app), str(self.root/'cache'),
                                       ['-collection:thor='+str(self.root/'lib')], {}]))
        runs = json.loads(subprocess.check_output([self.observer, '--instances', request], timeout=90))
        self.assertEqual(len(runs), 2)
        self.assertEqual(runs[0], runs[1])
        listing, queries, links = runs[0]
        self.assertEqual(listing[0], ['input/main.thor', True])
        self.assertEqual(len(queries), 5)
        self.assertEqual(queries[0], queries[4])
        self.assertEqual(queries[1], queries[3])
        for first, again in queries:
            self.assertEqual(first, again)
        data = [[row for row in q[0] if row[0][0] == 0] for q in queries[:3]] + [links]
        script = [f'def src : ThorInput.Bytes := {list(text.encode())}',
                  f'def native : Report := {self.report(data)}',
                  f'example : {check} src native = true := by decide +kernel']
        for change in changes:
            bad = copy.deepcopy(data)
            change(bad)
            self.assertNotEqual(bad, data)
            script.append(f'example : {check} src {self.report(bad)} = false := by decide +kernel')
        self.prove('\n'.join(script)+'\n')
        return data

    def check_emission(self, text, *, redirect=False):
        data = self.replay(text)
        target = scalar.driver.extract(graph.base.RUST, self.source).odin.encode()
        lean, path = self.proof
        script = ('import ThorFrontSpecialize\n'
                  + scalar.reader.definitions(text.encode(), target, self.source)
                  + scalar.reader.call_hints(target) + f"""
open ThorFrontSpecialize
set_option maxHeartbeats 18000000
def opts : ThorCallInput.Input :=
  ⟨src,filePath,runtimeRoot,callHints (if salt.isEmpty then List.replicate 12 48 else salt)⟩
def native : Report := {self.report(data)}
theorem agrees : paired opts native dst = true := by decide +kernel
example := emitted agrees
""")
        if redirect:
            # Change only one side at a time. Both callbacks have the same type.
            other = target.replace(b'apply(a,plus,', b'apply(a,minus,', 1)
            self.assertNotEqual(target, other)
            bad = copy.deepcopy(data)
            ref = next(link for pos, link in bad[3] if pos == text.rindex('plus'))
            ref[1] = text.index('minus')
            script += f"""
example : paired opts native {list(other)} = false := by decide +kernel
example : paired opts {self.report(bad)} dst = false := by decide +kernel
"""
        path.write_text(script)
        lean(str(path))

    def test_native_to_emission(self):
        cases = {
            'guard': (scalar.GUARD, scalar.BOTH),
            'overload': scalar.OVERLOADS,
            'pure': (scalar.PURE, scalar.PLUS.replace('proc', 'fn'), scalar.CALL.replace('proc', 'fn')),
            'forwarded': (scalar.PLUS, scalar.MINUS, scalar.APPLY, scalar.RELAY,
                          scalar.CALL.replace('apply', 'relay')),
            'lifted': (scalar.INLINE, scalar.PLUS,
                       scalar.CALL.replace('apply(a, plus)', 'apply(apply(a), f=plus)')),
            'recursion': (scalar.RECURSE,),
            'dependent': (scalar.IMPORT, scalar.PLUS, scalar.MINUS, scalar.DEP, scalar.CALL),
            'override': (scalar.IMPORT, scalar.PLUS, scalar.DEP, scalar.CALL.replace('plus)', 'plus, R=int)')),
        }
        for name, parts in cases.items():
            with self.subTest(case=name):
                self.check_emission(scalar.program(*parts), redirect=name == 'dependent')

    def test_specializations(self):
        text = scalar.program(scalar.GUARD, 'work :: proc(a:$T)->T{return identity(a)}')
        self.replay(text, [lambda r: r.__setitem__(2,r[1]),
                           lambda r: r[1][0][2][0][1][0].__setitem__(1,'i32'),
                           lambda r: r[2].clear(), lambda r: r[1].append(r[1][0])])

    def test_forwarding(self):
        text = scalar.program(scalar.PLUS, scalar.MINUS, scalar.APPLY, scalar.RELAY,
                             scalar.CALL.replace('apply','relay'))

        def redirect(r):
            ref = next(target for pos, target in r[3] if pos == text.rindex('plus'))
            self.assertEqual(ref, [0,text.index('plus')])
            ref[1] = text.index('minus')

        self.replay(text, [redirect, lambda r: r[0][0][1].__setitem__(1,text.index('plus')),
                           lambda r: r[3].clear()])

    def test_dependent(self):
        self.replay(scalar.program(scalar.IMPORT,scalar.PLUS,scalar.DEP,scalar.CALL),
                    [lambda r: r[0][-1][2][0][1][0].__setitem__(1,'i32'),
                     lambda r: r[0][-1][2][0][2].pop()])

    def test_lifted(self):
        self.replay(scalar.program(scalar.INLINE,scalar.CALL.replace(', plus','')),
                    [lambda r: r[0][-1][2][0][2].pop(),lambda r: r[2].clear()])

    def test_recursion(self):
        self.replay(scalar.program(scalar.RECURSE),[lambda r:r[0].clear()])

    def test_overloads(self):
        self.replay(scalar.program(*scalar.OVERLOADS),[lambda r:r[0][0][2].clear()])

    def test_shadow_links(self):
        text = scalar.program(IDENTITY, '''probe :: proc(n:int,b:bool){
 x:=id(n)
 if b { x:=id(x); _=id(x) } else { x:=id(x); _=id(x) }
 _=id(x)
}''')
        outer = text.index('x:=')
        inner = text.index('x:=',outer+1)

        def change(pos, new):
            def replace(r):
                ref = next(ref for site,ref in r[3] if site == pos)
                ref[1] = new
            return replace

        self.replay(text, [change(text.index('id(x)')+3,inner),
                           change(text.index('_=id(x)')+5,outer),
                           change(text.rindex('id(x)')+3,inner)], check='locals')

    def test_mutual(self):
        first = scalar.RECURSE.replace('sum ::','left ::').replace('sum(n','right(n')
        second = scalar.RECURSE.replace('sum ::','right ::').replace('sum(n','left(n')
        self.replay(scalar.program(first,second),[lambda r:r[0].pop()])

    def test_explicit_result(self):
        text = scalar.program(scalar.IMPORT,scalar.PLUS,scalar.DEP,scalar.CALL.replace('plus)','plus, R=int)'))
        self.replay(text, [lambda r:r[0][-1][2][0][2][-1][0].__setitem__(1,text.index('ti.result'))])

    def test_pure_handler(self):
        self.replay(scalar.program(scalar.PLUS.replace('proc','fn'),scalar.PURE,scalar.CALL),
                    [lambda r:r[0][0][2].clear()])

    def test_runtime_variants(self):
        self.source.write_text("""package main

import ti "thor:intrinsics"
import "core:fmt"

identity :: proc(x: $T) -> T where T in [int, i32] { return x }
plus :: proc(x: int) -> int { return x + 1 }
minus :: proc(x: int) -> int { return x - 1 }
apply :: proc(x: int, f: proc(int) -> int, $R: typeid = ti.result_type_of(f(x))) -> R { return f(x) }
relay :: proc(y: int, g: proc(int) -> int) -> int { return apply(y, g) }
lift :: proc(x: $T, f := proc(a: T) -> T { return a }) -> T { return f(x) }
sum :: proc(n: int) -> int { if n == 0 { return n }
    return n + sum(n - 1) }
total :: proc(n:int, scale:int=3, rest:..int)->int{
    result := n * scale
    for item in rest { result += item }
    return result
}
main :: proc() {
    x := identity(6)
    if x == 6 {
        x := identity(x + 1)
        if x != 7 { panic("inner") }
    }
    if x != 6 { panic("outer") }
    cb := plus
    if relay(x,cb) != 7 || relay(x,minus) != 5 { panic("relay") }
    if lift(x) != 6 || lift(i32(3)) != 3 { panic("lift") }
    if sum(5) != 15 { panic("recursive") }
    if total(4) != 12 || total(scale=2,n=4) != 8 || total(4,2,3,7) != 18 { panic("default") }
    fmt.println("passed")
}
""")
        for flags in ([], ['-disable-assert'], graph.base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust',flags=flags,directory=True)
                self.assertEqual(result.returncode,0,result.stdout+result.stderr)
                self.assertEqual(result.stdout.strip(),'passed')

    def test_disallowed_capture(self):
        self.source.write_text("""package main
outer :: proc(x:int)->int{
    inner :: proc()->int{return x}
    return inner()
}
main :: proc(){ _=outer(5) }
""")
        result = self.invoke('rust','check',directory=True)
        self.assertNotEqual(result.returncode,0)
        self.assertIn('Undeclared name: x',result.stdout+result.stderr)

    def test_constraint_diagnostic(self):
        self.source.write_text("""package main
identity :: proc(x:$T)->T where T in [int] { return x }
main :: proc(){ _=identity(i32(4)) }
""")
        result = self.invoke('rust','check',directory=True)
        self.assertNotEqual(result.returncode,0)
        self.assertIn("'where' clause evaluated to false",result.stdout+result.stderr)
        self.assertIn("i32",result.stdout+result.stderr)

    def test_unsupported(self):
        rows = [
            (scalar.GUARD.replace('[int, i32]','[int]'),scalar.BOTH),
            (scalar.APPLY,scalar.CALL),
            (scalar.PURE,scalar.PLUS,scalar.CALL),
            (scalar.IMPORT,scalar.DEP,scalar.PLUS,scalar.CALL.replace('plus)','plus,R=i32)')),
            (scalar.INLINE.replace('return a','return x'),scalar.CALL.replace(', plus','')),
        ]
        self.prove('\n'.join(f'example : (ThorCallParse.read {list(scalar.program(*parts).encode())}).isSome'
                             ' = false := by decide +kernel' for parts in rows))
