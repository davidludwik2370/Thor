"""Source-derived, typed, cross-file call graphs checked against the native resolver."""
import copy
import json
import re
import subprocess
import unittest

from tests import test_translation_calls as scalar
from tests import test_translation_graph as graph
from tests.test_translation_dispatch import location, observation, seq


def row(value):
    proc, subst, calls, facts, refs, indirect = value
    bindings = seq(f'({json.dumps(k)},{json.dumps(v)})' for k, v in subst)
    expressions = seq('⟨' + ','.join(map(json.dumps, fact)) + '⟩' for fact in facts)
    links = seq(f'({site},{location(target)})' for site, target in refs)
    return f'⟨{location(proc)},{bindings},{seq(map(observation, calls))},{expressions},{links},{seq(map(observation, indirect))}⟩'


def report(value):
    paths, rows = value
    paths = seq(f'({json.dumps(p)},{str(active).lower()})' for p, active in paths)
    return f'⟨{paths},{seq(map(row, rows))}⟩'


class Composed(unittest.TestCase):
    setUp = graph.Graph.setUp
    invoke = graph.Graph.invoke

    @classmethod
    def setUpClass(cls):
        graph.front.Frontend.setUpClass.__func__(cls)
        resources = graph.ExitStack()
        cls.addClassCleanup(resources.close)
        cls.proof = resources.enter_context(graph.kernel(graph.front.modules('ThorFrontJoin','ThorFrontTargets')))

    def replay(self, disk, *, flags=(), overlay=None, changes=(), outside=False, emitted=None, checks=''):
        for name, text in disk.items():
            path = self.root/name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode())
        overlay = overlay or {}
        options = ['-target:darwin_arm64'] + [f'-define:{k}={str(v).lower()}' for k, v in flags]
        request = self.root/'query.json'
        request.write_text(json.dumps([str(self.root), str(self.app), str(self.root/'cache'), options,
                                       {str(self.root/k): v for k, v in overlay.items()}]))
        runs = json.loads(subprocess.check_output([self.observer, '--composed', request], timeout=90))
        self.assertEqual(len(runs), 2)
        self.assertEqual(runs[0], runs[1])
        paths, (first, again) = runs[0]
        self.assertEqual(first, again)
        evidence = (paths, first)
        settings = seq(f'({json.dumps(k)},{str(v).lower()})' for k, v in flags)
        collections = '[]'
        intrinsic = 'runtime/intrinsics/intrinsics.thor'
        if any(name == intrinsic for name, _ in paths):
            collections = '[("thor","runtime")]'
            disk = {**disk, intrinsic:(graph.base.ROOT/intrinsic).read_text()}
        script = f"""import ThorFrontCompose
open ThorFrontCompose ThorFrontDiscovery ThorFrontFiles
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
def img : Image := ⟨{graph.entries(disk)},{graph.entries(overlay)},{collections},"darwin","arm64",false⟩
def flags : Flags := {settings}
def native : Report := {report(evidence)}
example : accepts img "input" flags native = {str(not outside).lower()} := by decide +kernel
"""
        for change in changes:
            wrong = copy.deepcopy(evidence)
            change(*wrong)
            self.assertNotEqual(evidence, wrong)
            script += f'example : accepts img "input" flags {report(wrong)} = false := by decide +kernel\n'
        if emitted:
            index = next(i for i, (name, _) in enumerate(paths) if name == emitted)
            source = self.root/emitted
            # Read the actual package emission, including sibling-dependent rewrites.
            out = self.root/'emitted'
            command = [graph.base.RUST, 'transpile', self.app, '--output-dir', out, *options]
            folder = graph.Path(subprocess.check_output(command, text=True, timeout=90).strip())
            target = (folder/source.relative_to(self.app)).with_suffix('.odin').read_bytes()
            script = ('import ThorFrontJoin\n'
                      + scalar.reader.definitions(disk[emitted].encode(), target, source)
                      + scalar.reader.call_hints(target, package_lifts=True)
                      + script.removeprefix('import ThorFrontCompose\n') + f"""
def opts : ThorCallInput.Input :=
  ⟨src,filePath,runtimeRoot,callHints (if salt.isEmpty then List.replicate 12 48 else salt)⟩
theorem connected : ThorFrontJoin.joined img "input" flags native {index} opts dst = true := by decide +kernel
example := ThorFrontJoin.sameFile connected
example : ThorFrontJoin.joined img "input" flags native {index} {{opts with src := src ++ [32]}} dst = false := by decide +kernel
example : ThorFrontJoin.joined img "input" flags native {1-index} opts dst = false := by decide +kernel
example : ThorFrontJoin.joined img "input" flags native {index} opts (dst ++ [32]) = false := by decide +kernel
""")
            if re.search(rb'(?m)^__thor_[a-f0-9]{12}_default_', target):
                # Force distinct salts independently of temporary paths. Only
                # the generated default symbols may use the package salt.
                pattern = rb'__thor_[a-f0-9]{12}_default_'
                alternate = re.sub(pattern, b'__thor_000000000000_default_', target)
                drift = alternate.replace(b'f=__thor_000000000000_default_',
                                          b'f=__thor_000000000001_default_', 1)
                self.assertNotEqual(alternate, drift)
                script += f"""
def sibling : ThorCallInput.Input := {{opts with h := {{opts.h with liftSalt := List.replicate 12 48}}}}
example : ThorFrontJoin.joined img "input" flags native {index} sibling {list(alternate)} = true := by decide +kernel
example : ThorFrontJoin.joined img "input" flags native {index} sibling {list(drift)} = false := by decide +kernel
"""
        lean, path = self.proof
        if checks:
            script = 'import ThorFrontTargets\n' + script + checks
        path.write_text(script)
        lean(str(path))
        return first

    def test_records(self):
        self.replay({'input/main.thor': '''package main
Point :: struct {x:int, y:i32}
Alias :: Point
id :: proc(x:$T)->T{return x}
read :: proc(p:Point)->int{return p.x}
probe :: proc(a:Alias, ps:[]Point, fixed:[3]Point,i:int) {
 _=read(id(a))
 _=id(a.y)
 _=id(id(a).x)
 _=id(ps[i].y)
 _=id(fixed)
 _=id(fixed[2])
 _=id(Point{x=i})
}
main :: proc(){}
'''})

    def test_promoted_paths(self):
        src = scalar.program(
            'Leaf :: struct{x:int}',
            'Branch :: struct{using leaf:Leaf}',
            'Tree :: struct{using branch:Branch,other:Leaf}',
            'get :: proc(p:^Tree)->int{return p.x+p.other.x}',
            'probe :: proc()->int{v:=Tree{Branch{Leaf{3}},Leaf{5}};return get(&v)}')

        def wrong_member(paths, rows):
            member = next(f for row in rows for f in row[3] if f[3] == 'branch.leaf.x')
            member[3] = 'other.x'

        def wrong_owner(paths, rows):
            member = next(f for row in rows for f in row[3] if f[3] == 'branch.leaf.x')
            member[4] = member[4].removeprefix('^')

        self.replay({'input/main.thor':src}, changes=[wrong_member, wrong_owner])
        self.run_result_cases(src, 'if probe()!=8 {panic("field path")}')

    def test_promoted_pointer(self):
        src = scalar.program(
            'Inner :: struct{count:int}',
            'Holder :: struct{using p:^Inner}',
            'get :: proc(v:Holder)->int{return v.count+v.p^.count}',
            'probe :: proc()->int{i:=Inner{5};return get(Holder{&i})}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'if probe()!=10 {panic("pointer promotion")}')

    def test_promoted_alias_import(self):
        disk = {'input/main.thor':scalar.program(
            'import "lib"', 'Row :: lib.Outer',
            'read :: proc(v:Row)->int{return v.count}',
            'probe :: proc()->int{return read(Row{lib.Cell(int){8}})}'),
            'input/lib/layout.thor':'''package lib
Cell :: struct($T:typeid) { count:T }
Number :: Cell(int)
''', 'input/lib/export.thor':'package lib\nOuter :: struct{using cell:Number}\n'}
        self.replay(disk)
        self.run_result_cases(disk['input/main.thor'], 'if probe()!=8 {panic("alias origin")}')

    def test_unresolved_promotions(self):
        for decl in [
            'Tree :: struct{left:Leaf}',
            'Tree :: struct{using left:Leaf,using right:Leaf}',
            'Tree :: struct{using self:^Tree,using right:Leaf}',
            'Other :: struct{using left:Leaf,using right:Leaf}\n'
            'Tree :: struct{using other:Other,using direct:Leaf}',
            'Tree :: struct{using self:^Tree}',
            'Tree :: struct{using left:Leaf,left:Leaf}',
            'Wrapper :: struct($T:typeid){using inner:T}\nTree :: Wrapper(Wrapper(Leaf))',
        ]:
            with self.subTest(decl=decl):
                src = scalar.program('Leaf :: struct{x:int}', decl,
                                     'read :: proc(v:Tree)->int{return v.x}')
                self.replay({'input/main.thor':src}, outside=True)

    def test_generic_records(self):
        src = scalar.program(
            'Pair :: struct($A,$B:typeid){left:A,right:B}',
            'get :: proc(p:Pair($T,$U))->T{return p.left}',
            'work :: proc(n:int)->int{return get(Pair(B=bool,A=int){n,true})}')

        def swap(paths, rows):
            actual = next(r for r in rows if r[1])
            a, b = actual[1]
            a[1], b[1] = b[1], a[1]

        def wrong_field(paths, rows):
            member = next(f for row in rows for f in row[3] if f[2] == 'Member')
            member[4] = member[4].replace('B=bool', 'B=int')

        self.replay({'input/main.thor':src}, changes=[swap,wrong_field])
        self.run_result_cases(src,'if work(11)!=11 {panic("parameter order")}')

    def test_nested_record_arguments(self):
        src = scalar.program(
            'Cell :: struct($T:typeid){v:T}',
            'Pair :: struct($A:typeid,$B:typeid){left:A,right:B}',
            'probe :: proc(n:int)->int{return Pair(Cell(int),bool){Cell(int){n},true}.left.v}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'if probe(7)!=7 {panic("nested arguments")}')

    def test_record_rebinding(self):
        src = scalar.program(
            'Cell :: struct($T:typeid){v:T}',
            'wrap :: proc(x:$T)->Cell(T){return Cell(T){v=x}}',
            'read :: proc(n:int)->(int,bool){return wrap(n).v,wrap(true).v}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'v,b:=read(7);if v!=7||!b {panic("specialization")}')

    def test_aggregate_overload(self):
        src = scalar.program(
            'Cell :: struct($T:typeid){v:T}',
            'Number :: Cell(int)',
            'read_num :: proc(x:Number)->int{return x.v}',
            'read_bit :: proc(x:Cell(bool))->int{return 2}',
            'read :: proc{read_bit,read_num}',
            'probe :: proc()->int{return read(Number{3})+read(Cell(bool){false})}')

        def redirect(paths, rows):
            calls = next(row[2] for row in rows if row[2])
            calls[0][2][0][0] = calls[1][2][0][0]

        self.replay({'input/main.thor':src}, changes=[redirect])
        self.run_result_cases(src,'if probe()!=5 {panic("aggregate overload")}')

    def test_nominal_conversion(self):
        src = scalar.program(
            'M :: distinct int', 'N :: distinct int', 'Alias :: M',
            'tag_m :: proc(x:M)->int{return int(x)+1}',
            'tag_n :: proc(x:N)->int{return int(x)+2}',
            'tag :: proc{tag_m,tag_n}',
            'probe :: proc(x:int)->int{return tag(N(x))*10+tag(Alias(x))}')

        def swap_site(paths, rows):
            site = '@0:'+str(src.index('Alias ::'))
            fact = next(f for row in rows for f in row[3] if f[3] == site)
            fact[3] = '@0:'+str(src.index('M ::'))

        self.replay({'input/main.thor':src}, changes=[swap_site])
        self.run_result_cases(src,'if probe(3)!=54 {panic("nominal conversion")}')

    def test_explicit_casts(self):
        src = scalar.program(
            'Small :: i32', 'Other :: Small',
            'wide :: proc(n:int)->int{return 1}',
            'narrow :: proc(n:i32)->int{return 2}',
            'pick :: proc{wide,narrow}',
            'probe :: proc(n:int)->int{return pick(Other(n))+pick(cast(Small)(n+1))*10+pick(int(n))*100}')

        def drift(paths, rows):
            fact = next(f for row in rows for f in row[3] if f[2] == 'Cast')
            fact[4] = 'int'

        self.replay({'input/main.thor':src}, changes=[drift])
        self.run_result_cases(src,'if probe(2)!=122 {panic("cast resolution")}')

    def test_record_conversion(self):
        src = scalar.program(
            'A :: struct{x:int,y:bool}', 'B :: struct{x:int,y:bool}', 'C :: distinct A',
            'read :: proc(a:A)->int{return B(a).x+C(a).x}',
            'probe :: proc()->int{return read(A{4,true})}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'if probe()!=8 {panic("record conversion")}')

    def test_map_and_array(self):
        src = scalar.program(
            'Cell :: struct{x:int}', 'Table :: map[int]Cell',
            'get :: proc(m:Table,n:int)->int{return m[n].x}',
            'probe :: proc(n:int)->int{a:=[2]Cell{Cell{n},Cell{2}};b:=[]int{3,4};return a[0].x+b[1]}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'m:=make(Table);defer delete(m);m[7]=Cell{8};'
                              'if probe(4)!=8||get(m,7)!=8 {panic("indexing records")}')

    def test_reject_bad_aggregate_types(self):
        for statement in [
                '_=Pair(int){n,true}', '_=Pair(int,bool,int){n,true}',
                '_=Pair(A=int,A=bool){n,true}', '_=Pair(int,bool){true,n}',
                '_=Pair(int,bool){left=n,left=n}', '_=Pair(int,bool){missing=n}',
                '_=[2]int{n}', '_=[2]int{true,n}', '_=m[false]', '_=m[1:2]',
                '_=i32(n,n)', '_=i32(..n)', '_=i32(value=n)', '_=i32(p)',
                '_=Wrong(p)', '_=Changed(p)', '_=cast(Changed)p', '_=read(Changed{true})',
                '_=read(Wrong{n})', '_=read(n)', '_=read(m)', '_=f32(n)[0]']:
            with self.subTest(statement=statement):
                src = scalar.program('Pair :: struct($A,$B:typeid){left:A,right:B}',
                    'Row :: struct{x:int}', 'Wrong :: struct{y:int}', 'Changed :: struct{x:bool}',
                    'read :: proc(x:Row)->int{return x.x}',
                    'probe :: proc(n:int,p:Row,m:map[int]bool){'+statement+'}')
                self.replay({'input/main.thor':src}, outside=True)

    def test_member_and_label_shadow(self):
        src = scalar.program(
            'Record :: struct{x:int}',
            'take :: proc(x:int)->int{return x}',
            'probe :: proc(x:Record)->int{return take(x=Record{x=x.x}.x)}')

        def misplaced_link(paths, rows):
            refs = next(row[4] for row in rows if row[2])
            self.assertEqual([src[at:at+1] for at, _ in refs], ['t','R','x'])
            at, target = refs[-1]
            refs[-1] = [at+2, target]

        self.replay({'input/main.thor':src}, changes=[misplaced_link])
        self.run_result_cases(src, 'if probe(Record{7})!=7 {panic("member shadow")}')

    def test_generic_record_alias_chain(self):
        src = scalar.program(
            'import "lib"', 'Q :: lib.Pair', 'Number :: Q(int)', 'IntPair :: Number',
            'first :: proc(v:IntPair)->int{return v.x}',
            'probe :: proc(n:int)->int{return first(Q(int){n})}')

        def stale_owner(paths, rows):
            f = next(f for row in rows for f in row[3] if f[2]=='Member')
            self.assertTrue(f[4].startswith('@1:'))
            f[4] = f[4].replace('@1:', '@0:')

        self.replay({'input/main.thor':src,
                     'input/lib/layout.thor':'package lib\nPair :: struct($T:typeid){x:T}\n'},
                    changes=[stale_owner])
        self.run_result_cases(src, 'if probe(6)!=6 {panic("record alias")}')

    def test_bare_record_constructor(self):
        src = scalar.program(
            'Pair :: struct($T:typeid){x:T}', 'P :: Pair',
            'first :: proc(v:P(int))->int{return v.x}')
        self.replay({'input/main.thor':src}, outside=True)
        # December Odin accepts an alias of the constructor itself. The
        # composed replay still declines this generic declaration form.
        self.run_result_cases(src, 'if first(P(int){4})!=4 {panic("constructor alias")}')
        for value, message in [('P{4}', 'non-specialized polymorphic type'),
                               ('P(f64){4}', 'Cannot assign')]:
            with self.subTest(value=value):
                self.source.write_text(src.replace('main :: proc() {}',
                                                   'main :: proc(){_=first('+value+')}'))
                result = self.invoke('rust', 'check', directory=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stdout + result.stderr)
                self.assertIn('main.thor(5:', result.stdout + result.stderr)

    def test_enum_selection(self):
        src = scalar.program(
            'State :: enum{Off,On}', 'Other :: enum{Off,On}', 'Alias :: State',
            'left :: proc(v:State)->int{return int(v)+1}',
            'right :: proc(v:Other)->int{return int(v)+4}',
            'read :: proc{right,left}',
            'probe :: proc()->int{return read(Alias.On)+read(Other.Off)}')

        def wrong_variant(paths, rows):
            f = next(f for row in rows for f in row[3] if f[2]=='Variant')
            f[3] = 'Off'

        self.replay({'input/main.thor':src}, changes=[wrong_variant])
        self.run_result_cases(src,'if probe()!=6 {panic("enum overload")}')

    def test_component_selection(self):
        src = scalar.program(
            'Vec :: [3]int',
            'both :: proc(v:[2]int)->int{return v.x*10+v.y}',
            'probe :: proc(v:Vec)->int{return both(v.zy)+v.r}')

        def reverse(paths, rows):
            f = next(f for row in rows for f in row[3] if f[2]=='Swizzle' and f[3]=='zy')
            f[3] = 'yz'

        self.replay({'input/main.thor':src}, changes=[reverse])
        self.run_result_cases(src,'if probe(Vec{1,2,3})!=33 {panic("component order")}')

    def test_unknown_projections(self):
        for expr in ['State.Missing', 'State.x', 's.On', 'v.z', 'v.b', 'v.zz',
                     'v.xyzw', 'v.missing', 'v.x.y', 'count(v.xy)', 'count(State.Off)']:
            with self.subTest(expr=expr):
                src = scalar.program('State :: enum{On,Off}', 'count :: proc(x:int)->int{return x}',
                                     'probe :: proc(v:[2]int,s:State){_='+expr+'}')
                self.replay({'input/main.thor':src}, outside=True)

    def test_named_record_pattern(self):
        src = scalar.program(
            'Pair :: struct($A,$B:typeid){a:A,b:B}',
            'read :: proc(v:Pair(B=$Y,A=$X))->X{return v.a}',
            'as_int :: proc(n:int)->int{return n+3}',
            'as_bool :: proc(n:bool)->int{return 1}',
            'classify :: proc{as_bool,as_int}',
            'probe :: proc(n:int)->int{return classify(read(Pair(int,bool){n,true}))}')

        def use_written_order(paths, rows):
            row = next(row for row in rows if row[1])
            self.assertEqual(row[1], [['X','int'], ['Y','bool']])
            row[1] = [['X','bool'], ['Y','int']]

        self.replay({'input/main.thor':src}, changes=[use_written_order])
        self.run_result_cases(src, 'a:=#run probe(13);if a!=16||probe(13)!=16 {panic("named shape")}')

    def test_record_specificity(self):
        src = scalar.program(
            'Cell :: struct($T:typeid){v:T}',
            'plain :: proc(x:Cell(int))->int{return 1}',
            'poly :: proc(x:Cell($T))->int{return 2}',
            'pick :: proc{poly,plain}',
            'probe :: proc()->int{return pick(Cell(int){1})*10+pick(Cell(bool){false})}')

        def also_generic(paths, rows):
            calls = next(row[2] for row in rows if row[2])
            exact, other = (c[2] for c in calls)
            self.assertEqual(len(exact), 1)
            self.assertEqual(exact[0][0], [0,src.index('proc(x:Cell(int)')])
            extra = copy.deepcopy(other[0])
            extra[1] = [['T','int']]
            extra[2] = exact[0][2]
            exact.append(extra)

        self.replay({'input/main.thor':src}, changes=[also_generic])
        self.run_result_cases(src,'if probe()!=12 {panic("concrete record")}')

    def test_map_specificity(self):
        src = scalar.program(
            'plain :: proc(x:map[int]bool)->int{return 1}',
            'poly :: proc(x:map[$K]$V)->int{return 2}',
            'pick :: proc{plain,poly}',
            'probe :: proc(a:map[int]bool,b:map[int]int)->int{return pick(a)*10+pick(b)}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'a:map[int]bool;b:map[int]int;if probe(a,b)!=12 {panic("concrete map")}')

    def test_nested_record_pattern(self):
        src = scalar.program(
            'Pair :: struct($A,$B:typeid){a:A,b:B}', 'Cell :: struct($T:typeid){v:T}',
            'read :: proc(p:Pair(B=bool,A=Cell(T=$V)))->V{return p.a.v}',
            'probe :: proc(n:int)->int{return read(Pair(Cell(int),bool){Cell(int){n},true})}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'if probe(14)!=14 {panic("nested named shape")}')

    def test_record_overload_prefers_written_type(self):
        # If the generic pattern ties after substitution, both variants are
        # lowered with an identical checked signature and Odin rejects the call.
        src = scalar.program(
            'Cell :: struct($T:typeid){item:T}',
            'state:int',
            'concrete :: proc(x:Cell(int))->int{return x.item}',
            'generic :: proc(x:Cell($T))->int{return state}',
            'pick :: proc{generic,concrete}',
            'choose :: fn(x:Cell(int))->int{return pick(x)}')
        self.run_result_cases(src, 'if choose(Cell(int){17})!=17 {panic("wrong pick")}')
        active = src.replace('x:Cell(int))->int{return pick(x)}','x:Cell(bool))->int{return pick(x)}')
        self.source.write_text(active.replace('main :: proc() {}','main :: proc(){_=choose(Cell(bool){true})}'))
        result = self.invoke('rust', 'check', directory=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('outside the function', result.stdout + result.stderr)

    @staticmethod
    def redirect_local(src, use, target, offset=0):
        def change(paths, rows):
            loc = src.index(use) + offset
            new = src.index(target)
            dest = next(b for row in rows for a, b in row[4] if a == loc)
            dest[1] = new
        return change

    def test_control_headers(self):
        src = scalar.program('''pick :: proc(x:int)->int {
    score:int = x
    if x:=x+1; x<2 {
        score+=x
    } else if y:=x+2; y<6 {
        score+=y
    } else { score+=10 }
    return score+x
}''')
        self.replay({'input/main.thor':src}, changes=[
            self.redirect_local(src,'x+1','x:='),
            self.redirect_local(src,'x<2','x:int'),
            self.redirect_local(src,'x+2','x:int'),
            self.redirect_local(src,'x\n}','x:=')])
        self.run_result_cases(src, 'if pick(0)!=1 || pick(2)!=9 || pick(5)!=20 {panic("header")}')

    def test_iteration_scope(self):
        src = scalar.program('''sum_items :: proc(xs:[]int)->int {
    sum: int
    for xs, i in xs { sum+=xs+i }
    for &item in xs { item+=1 }
    return sum+xs[0]
}''')
        self.replay({'input/main.thor':src}, changes=[
            self.redirect_local(src,'xs {','xs,'),
            self.redirect_local(src,'xs+i','xs:'),
            self.redirect_local(src,'xs[0]','xs,'),
            self.redirect_local(src,'item+=','item in'),
            lambda p,rows: rows[0][3].pop(1)])
        self.run_result_cases(src,'xs:=[]int{3,5}; if sum_items(xs)!=13 || xs[1]!=6 {panic("iterator")}')

    def test_loop_headers(self):
        src = scalar.program('''probe :: proc(n:int)->int {
    i:=10
    s:int
    for i:=0; i<n; i+=1 {
        if i==1 do continue
        s+=i
    }
    for j in 0..<n do s+=j
    for k in 1..=3 {if k==2 do break; s+=k}
    return s+i
}''')
        self.replay({'input/main.thor':src}, changes=[
            self.redirect_local(src,'i<n','i:=10'),
            self.redirect_local(src,'i+=1','i:=10'),
            self.redirect_local(src,'i==1','i:=10'),
            self.redirect_local(src,'i\n}','i:=0'),
            lambda p,rows: next(f for f in rows[0][3] if f[3]=='..<').__setitem__(3,'..=')])
        self.run_result_cases(src,'if probe(4)!=22 {panic("loop")}')

    def test_arm_scope(self):
        src = scalar.program('''probe :: proc(n:int)->int {
    x:=10
    switch v:=n+1; v {
    case 0,2: x:=v+5; return x
    case < 0: x:=v-3; return x
    case: return x+v
    }
}''')
        self.replay({'input/main.thor':src}, changes=[
            self.redirect_local(src,'x\n    case <','x:=10'),
            self.redirect_local(src,'x\n    case:','x:=v+5'),
            self.redirect_local(src,'x+v','x:=v-3')])
        self.run_result_cases(src, 'if probe(1)!=7 || probe(-2)!=-4 || probe(2)!=13 {panic("arm")}')

    def test_when_frame(self):
        for flag in ('true','false'):
            src = scalar.program(f'probe :: proc(n:int)->int {{when {flag} {{x:=n+1}}else{{x:=n-1}};return x}}')
            self.replay({'input/main.thor':src}, changes=[
                self.redirect_local(src,'x}', 'x:=n-1' if flag=='true' else 'x:=n+1')])
            self.run_result_cases(src,f'if probe(7)!={8 if flag=="true" else 6} {{panic("when")}}')

    def test_inactive_names(self):
        src = scalar.program("""probe :: proc(n:int)->int {
    when true {x:=n+1} else {x:=n-1; y:=x*2}
    return x
}""")
        self.replay({'input/main.thor':src},changes=[
            self.redirect_local(src,'x*2','x:=n-1'),self.redirect_local(src,'x:=n-1','x:=n-1')])
        self.run_result_cases(src,'if probe(7)!=8 {panic("inactive")}')

    def test_range_conversion(self):
        src = scalar.program("""probe :: proc()->int {
    total:=0
    for v:f64 in 1..=3 {total+=int(v)}
    return total
}""")
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'if probe()!=6 {panic("range")}')

    def test_map_and_defer_scopes(self):
        src = scalar.program('''probe :: proc(items: map[int]i32)->int {
    bias :: 3
    sum,scale:int = bias,2
    defer { scale:=scale+1; sum+=scale }
    for k,v in items { sum+=k+int(v)*scale }
    return sum
}''')
        self.replay({'input/main.thor':src}, changes=[
            self.redirect_local(src,'scale+1','scale:='),
            self.redirect_local(src,'scale }\n    for','scale:int'),
            self.redirect_local(src,'scale }\n    return','scale:=')])
        self.run_result_cases(src, 'm:=make(map[int]i32); defer delete(m); m[4]=5; if probe(m)!=17 {panic("map")}')

    def test_annotation_scopes(self):
        src = scalar.program('Number :: int', '''probe :: proc(xs:[]int)->int {
    total:int
    for v, (i:Number) in xs {total+=v+i}
    for Number:Number in 1..=3 {total+=Number}
    return total
}''')
        self.replay({'input/main.thor':src}, changes=[
            self.redirect_local(src,'Number in','Number:Number'),
            self.redirect_local(src,'Number}', 'Number ::'),
            self.redirect_local(src,'i}', 'v, (i:')])
        self.run_result_cases(src, 'if probe([]int{2,4})!=13 {panic("type scope")}')

    def test_typed_sequences(self):
        src = scalar.program("""probe :: proc(xs:[]int)->int {
    total:=0
    for v, (i:u8) in xs {total+=v+int(i)}
    for j:i16 in 0..<3 {total+=int(j)}
    return total
}""")
        self.replay({'input/main.thor':src})
        self.run_result_cases(src,'if probe([]int{10,20})!=34 {panic("index")}')

    def test_bad_annotation_roles(self):
        for bad in ('for v:int in xs {}','for v,(i:int) in 0..<2 {}',
                    'for v,(i:int) in m {}','for v,(v:int) in xs {}',
                    'for v,(i:f64) in xs {}','for v,(i:int) in xs {i+=1}',
                    'for v:f64 in 1..=n {}'):
            with self.subTest(bad=bad):
                src = scalar.program('probe :: proc(xs:[]int,m:map[int]int,n:int){'+bad+'}')
                self.replay({'input/main.thor':src},outside=True)

    def test_interval_labels(self):
        src = scalar.program('''probe :: proc(n:int)->int {
    delta :: 4
    switch n {
    case 0..<3: return delta+1
    case 3..=5: return delta+2
    case: return n
    }
}''')
        def extra(paths, rows):
            rows[0][4].append([src.index('3..'),[0,src.index('delta ::')]])
        def wrong_operator(paths, rows):
            fact = next(f for f in rows[0][3] if f[3]=='..<')
            fact[3]='..='
        self.replay({'input/main.thor':src}, changes=[extra,wrong_operator])
        self.run_result_cases(src,'if probe(2)!=5 || probe(3)!=6 || probe(5)!=6 || probe(7)!=7 {panic("label")}')

    def test_local_identity(self):
        src = scalar.program('''probe :: proc(n:int)->int {
    n:=n+1
    a,b:=n,n+2
    a,b=b,a
    return a-b
}''')
        def duplicate(paths, rows):
            rows[0][4].append(rows[0][4][0])
        self.replay({'input/main.thor':src}, changes=[
            self.redirect_local(src,'n+1','n:='),
            self.redirect_local(src,'n+2','n:int'),
            self.redirect_local(src,'a-b','b:='),
            lambda p,rows: rows[0][4].pop(0), duplicate])
        self.run_result_cases(src,'if probe(2)!=2 {panic("shadow")}')


    def test_explicit_immutable_group(self):
        src = scalar.program('''probe :: proc(n:int)->int {
    n,b:int > n+1,n+2
    return n+b
}''')
        self.replay({'input/main.thor':src}, changes=[
            self.redirect_local(src,'n+1','n,b:'),
            self.redirect_local(src,'n+2','n,b:'),
            self.redirect_local(src,'n+b','n:int')])
        self.run_result_cases(src,'if probe(2)!=7 {panic("group")}')

    def test_declaration_boundary(self):
        for body in ('_:=n', '_,_:>n,n', 'i16:=n; x:i16=1', 'x,y:int > n,n; y=n'):
            with self.subTest(body=body):
                src = scalar.program('probe :: proc(n:int){'+body+'}')
                self.replay({'input/main.thor':src}, outside=True)

    def test_closed_frames(self):
        for body in ('if n>0 {x:=n}; return x', 'for x in 0..<n {}; return x',
                     'switch n {case 0: x:=n; case: return x};return n',
                     'defer {x:=n};return x', 'x:>n;x+=1;return x',
                     'x:int; x:int; return x', 'x,y:int=n; return x',
                     'for v in n {return v};return n'):
            with self.subTest(body=body):
                src = scalar.program('probe :: proc(n:int)->int{'+body+'}')
                self.replay({'input/main.thor':src}, outside=True)


    def test_packages(self):
        self.replay({'input/main.thor': '''package main
import "lib"
probe :: proc(p:lib.Pair,n:int){_=lib.relay(p).a + n}
main :: proc(){}
''', 'input/lib/impl.thor': '''package lib
Pair :: struct {a:int, b:i32}
relay :: proc(x:$T)->T{return id(x)}
id :: proc(y:$U)->U{return y}
'''})

    def test_operators(self):
        self.replay({'input/main.thor': '''package main
id :: proc(x:$T)->T{return x}
test :: proc(xs:[]int, i:int, b:bool) {
 x:=xs[i]
 _=id((i+2)*x)
 _=id(1+i*2)
 _=id(i==x && !b)
 _=id(xs[-1])
 _=id(xs[i:][:1])
}
main :: proc(){}
'''})

    def test_nominal_identity(self):
        disk = {
            'input/main.thor': '''package main
import a "left"
import b "right"
id :: proc(x:$T)->T{return x}
one :: proc(x:a.Point)->int{return x.x}
two :: proc(x:b.Point)->i32{return x.y}
choose :: proc{one,two}
probe :: proc(p:a.Point,q:b.Point) {
 _=choose(id(p))
 _=choose(id(q))
}
main :: proc(){}
''',
            'input/left/decl.thor': 'package left \nPoint :: struct {x:int, y:i32}\n',
            'input/right/decl.thor': 'package right\nPoint :: struct {x:int, y:i32}\n',
        }

        def swap(paths, rows):
            # Both records start at the same offset and have the same fields.
            a, b = [r for r in rows if r[1]]
            self.assertNotEqual(a[1], b[1])
            self.assertEqual(a[1][0][1].split(':')[-1], b[1][0][1].split(':')[-1])
            a[1], b[1] = b[1], a[1]

        self.replay(disk, changes=[swap, lambda p, r: r.pop(), lambda p, r: r.append(r[-1])])

    def test_alias_import_origin(self):
        self.replay({
            'input/main.thor': '''package main
import "api"
Inner :: struct {x:bool}
id :: proc(x:$T)->T{return x}
probe :: proc(items:[]api.Row,k:int) {
 _=id(api.get(items[k]).child.x)
}
main :: proc(){}
''',
            'input/api/wrap.thor': '''package api
import "types"
Row :: types.Pair
get :: proc(p:Row)->Row{return p}
''',
            'input/api/types/a.thor': 'package types\nPair :: struct {child: Inner}\n',
            'input/api/types/b.thor': 'package types\nInner :: struct {x:i32}\n',
        })

    def test_operator_mutations(self):
        disk = {'input/main.thor': '''package main
id :: proc(x:$T)->T{return x}
check :: proc(n:int, xs:[]int)->bool {
 return id(xs[id(n)] + 2*id(n-1)) > 0 && !false
}
main :: proc(){}
'''}

        def replace(rows, kind, i, new):
            fact = next(f for f in rows[0][3] if f[2] == kind)
            fact[i] = new

        self.replay(disk, changes=[
            lambda p, r: replace(r, 'Binary', 3, '||'),
            lambda p, r: replace(r, 'Index', 1, 1),
            lambda p, r: replace(r, 'Index', 4, 'i32'),
            lambda p, r: r[0][2].pop(1),
        ])

    def test_reentry(self):
        self.replay({'input/main.thor': '''package main
bounce :: proc(n:int, x:$T)->T {
 if n==0 {return x}
 return other(n-1,x)
}
other :: proc(n:int, x:$T)->T {return bounce(n,x)}
probe :: proc(n:int,x:i32){_=bounce(n,n); _=bounce(n,x)}
main :: proc(){}
'''}, changes=[lambda p, r: r.pop(), lambda p, r: r[-1][2].clear()])

    def test_context_override(self):
        self.replay({'input/main.thor': '''package main
identity :: proc(a:$T)->T where T in [int] {return a}
lift :: proc(x:$T,y:int)->int{return identity(y)}
probe :: proc(a:i32,n:int){_=lift(a,n)}
main :: proc(){}
'''}, changes=[lambda p, r: r[-1][1][0].__setitem__(1,'i32')])

    def test_lexical(self):
        text = '''package main
id :: proc(x:$T)->T{return x}
probe :: proc(a:int,b:bool) {
 x:=id(a)
 if b { x:=id(x); _=id(x) } else { x:=id(x); _=id(x) }
 _=id(x)
}
main :: proc(){}
'''

        def shift(paths, rows):
            pos = text.index('_=id(x)') + 5
            link = next(target for site, target in rows[0][4] if site == pos)
            link[1] = text.index('x:=')

        self.replay({'input/main.thor': text}, changes=[shift])

    def test_record_literals(self):
        self.replay({'input/main.thor': '''package main
import "lib"
probe :: proc(i:int) {
 p:=lib.Point{x=i,y=i+1}
 _=lib.score(&p)
 _=lib.score2(lib.Point{i,i})
}
main :: proc(){}
''','input/lib/point.thor': '''package lib
Point :: struct{x:int,y:int}
score :: proc(p:^Point)->int{return p.x+p.y}
score2 :: proc(p:Point)->int{return p.x-p.y}
'''})

    def test_overlay(self):
        path = 'input/lib/models.thor'
        disk = {'input/main.thor': '''package main
import "lib" / id
probe :: proc(p:lib.Point) { _=id(p.value) }
main :: proc(){}
''',path: '''package lib
when #config(WIDE,true) {
 Point :: struct {value:int}
} else {
 Point :: struct {value:i32}
}
id :: proc(x:$T)->T{return x}
'''}
        for enabled in (False, True):
            with self.subTest(wide=enabled):
                self.replay(disk, flags=[('WIDE',enabled)], overlay={path: '\n'+disk[path]})

    def test_emitted_file(self):
        self.replay({
            'input/a.thor': 'package main\ncall :: proc(n:int)->int{return first(n)}\n',
            'input/z.thor': scalar.program(scalar.GUARD,
                'first :: proc(x: int) -> int { return identity(x) }',
                'other :: proc(y: i32) -> i32 { return identity(y) }'),
        }, emitted='input/z.thor')

    def test_grouped(self):
        self.replay({'input/main.thor': '''package main
Pair :: struct{x,y:int}
sum :: proc(x,y:int)->int{return x+y}
probe :: proc(p:Pair){_=sum(y=p.y,x=p.x)}
main :: proc(){}
'''})

    def test_runtime(self):
        disk = {
            'input/main.thor': '''package main
import "lib"
probe :: proc()->int {
 p:=lib.Pair{x=2,y=3}
 return lib.sum(lib.relay(p).x,p.y*2)
}
main :: proc(){}
''',
            'input/lib/a.thor': 'package lib\nrelay :: proc(p:$T)->T{return id(p)}\n',
            'input/lib/b.thor': '''package lib
Pair :: struct{x,y:int}
id :: proc(x:$T)->T{return x}
sum :: proc(x,y:int)->int{return x+y}
''',
        }
        self.replay(disk)
        self.source.write_text(disk['input/main.thor'].replace('main :: proc(){}',
            'main :: proc(){ if probe()!=8 { panic("wrong answer") } }'))
        for mode in ([], ['-disable-assert'], graph.base.UNCHECKED):
            with self.subTest(flags=mode):
                result = self.invoke('rust', flags=mode, directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_conditionals(self):
        disk = {'input/main.thor': '''package main
import "lib"
probe :: proc(p:^lib.Point,q:lib.Point,b:bool) {
 _=lib.id(lib.id(b) ? lib.id(p^) : lib.id(q)).x
 _=(lib.id(q) if lib.id(b) else lib.id(p^)).x
}
main :: proc(){}
''', 'input/lib/defs.thor': '''package lib
Point :: struct{x:int}
id :: proc(x:$T)->T{return x}
'''}

        def swap(paths, rows):
            calls = rows[0][2]
            calls[1], calls[2] = calls[2], calls[1]

        self.replay(disk, changes=[swap])

    def test_bitwise(self):
        self.replay({'input/main.thor': '''package main
probe :: proc(a,b:int) {
 _=a & b | a~b &~ a<<2
 _= ~a
 _=a %% b + b % a
 _=a >> b
}
main :: proc(){}
'''})

    def test_default_and_pack(self):
        self.replay({
            'input/main.thor': '''package main
import "lib"
probe :: proc(n:int, ns:[]int) {
 _=lib.add(lib.head(n,n))
 _=lib.add(lib.head(..ns),n)
}
main :: proc(){}
''',
            'input/lib/helpers.thor': '''package lib
head :: proc(xs:..$T)->T{return xs[0]}
add :: proc(n:int,delta:int=1)->int{return n+delta}
''',
        })

    def test_no_certificate(self):
        for name, source in {
            'unresolved': 'probe :: proc(n:int){_=missing(n)}',
            'missing field': 'P :: struct{x:int}\nprobe :: proc(p:P){_=p.y}',
            'cyclic alias': 'One :: Two\nTwo :: One',
            'constraint': 'id :: proc(x:$T)->T where T in [int] {return x}\n'
                          'probe :: proc(b:bool){_=id(b)}',
            'ambiguous': 'a :: proc(x:int){}\nb :: proc(y:int){}\n'
                         'choose :: proc{a,b}\nprobe :: proc(n:int){choose(n)}',
            'wrong result count': 'pair :: proc(x:int)->(int,int){return x}',
        }.items():
            with self.subTest(case=name):
                self.replay({'input/main.thor': scalar.program(source)}, outside=True)

    def test_selected_body(self):
        disk = {
            'input/main.thor': '''package main
import "lib"
probe :: proc(p:lib.Point)->int{return lib.choose(p)}
main :: proc(){}
''',
            'input/lib/a.thor': '''package lib
Point :: struct{x:int}
choose :: proc{score,other}
other :: proc(n:int)->int{return n}
''',
            'input/lib/z.thor': '''package lib
score :: proc(p:Point)->int{return p.x}
also :: proc(p:Point)->int{return 0}
''',
        }

        def redirect(paths, rows):
            # The other declaration has identical parameter and result types.
            plan = rows[0][2][0][2][0]
            self.assertEqual(plan[0], rows[-2][0])
            plan[0] = rows[-1][0]

        def disable(paths, rows):
            paths[-1][1] = False

        self.replay(disk, changes=[redirect, disable, lambda paths, rows: rows[-2][3].clear()])

    def test_combination_matrix(self):
        # Change the declaration order AND the chosen field type. The argument
        # passed through the pure generic function must drive the next overload.
        client = '''package main
import "lib"
probe :: proc(xs:[]lib.Alias,i:int,b:bool) {
 p := lib.relay(b ? xs[i] : xs[-1])
 _ = lib.choose(p.x)
}
main :: proc(){}
'''
        declarations = '''package lib
Alias :: Point
when #config(WIDE,true) {
 Point :: struct{x:int}
} else {
 Point :: struct{x:i32}
}
'''
        routines = '''package lib
relay :: fn(p:$T)->T {p}
choose :: proc{wide,narrow}
wide :: proc(n:int)->int{return n}
narrow :: proc(n:i32)->i32{return n}
'''
        def erase_purity(paths, rows):
            selector = next(f for f in rows[0][3] if f[2] == 'Selector')
            self.assertTrue(selector[4].startswith('fn@'))
            selector[4] = selector[4].replace('fn@', 'proc@')

        for later in (True, False):
            a, z = (routines, declarations) if later else (declarations, routines)
            for wide in (True, False):
                with self.subTest(declarations_last=later, wide=wide):
                    rows = self.replay({
                        'input/main.thor': client,
                        'input/lib/a.thor': a,
                        'input/lib/z.thor': z,
                    }, flags=[('WIDE', wide)], changes=[erase_purity])
                    self.assertEqual(rows[0][2][-1][-1], 'int' if wide else 'i32')
                    # Exercise both branches, including the signed index, in
                    # the real executable. Keep the checks even in release.
                    run = client.replace('_ = lib.choose(p.x)',
                        'if lib.choose(p.x) != (b ? 12 : 45) {panic("unexpected value")}').replace(
                        'main :: proc(){}',
                        'main :: proc(){ a := [2]lib.Point{{12},{45}}; '
                        'probe(a[:],0,true); probe(a[:],0,false) }')
                    self.source.write_text(run)
                    flag = '-define:WIDE=' + str(wide).lower()
                    for mode in ([], ['-disable-assert'], graph.base.UNCHECKED):
                        with self.subTest(flags=mode):
                            result = self.invoke('rust', flags=[flag, *mode], directory=True)
                            self.assertEqual(result.returncode, 0, result.stderr)

    def test_results(self):
        disk = {'input/main.thor': '''package main
import "lib"
forward :: proc(n:int)->(int,bool){return lib.pair(n)}
probe :: proc(n:int){
 x,y:=forward(n)
 _,b:=lib.pair(y)
 _=x+n
 _=!b
}
main :: proc(){}
''','input/lib/pair.thor': '''package lib
pair :: proc(n:$T)->(first:T,last:bool){return n,true}
'''}

        def change(rows, kind, field, val):
            slot = next(f for row in rows for f in row[3] if f[2] == kind and f[1] == 1)
            slot[field] = val

        self.replay(disk, changes=[
            lambda p, r: change(r, 'Result', 3, 'first'),
            lambda p, r: change(r, 'Returns', 4, 'int'),
            lambda p, r: change(r, 'Result', 1, 0),
        ])

    def test_named_slots(self):
        src = '''package main
pair :: proc(x:int)->(first,last:int){
 first,last=x,x+1
 if x==0 {return 0,0}
 return
}
main :: proc(){}
'''

        def swap(paths, rows):
            links = rows[0][4]
            links[0][1], links[1][1] = links[1][1], links[0][1]

        self.replay({'input/main.thor': src}, changes=[swap])

    def test_arity_mismatch(self):
        for stmt in ['a:=pair(n)', 'a,b,c:=pair(n)', '_=pair(n)+1', 'return pair(n)']:
            with self.subTest(stmt=stmt):
                self.replay({'input/main.thor': scalar.program(
                    'pair :: proc(n:int)->(int,bool){return n,true}',
                    'probe :: proc(n:int){'+stmt+'}')}, outside=True)


    def test_callback(self):
        def redirect(paths, rows):
            # Same signature, different symbol.
            inc = scalar.program(scalar.PLUS, scalar.MINUS).index('minus')
            target = next(t for r in rows for _, t in r[4] if t[1] == 13)
            target[1] = inc

        self.replay({'input/main.thor': scalar.program(scalar.PLUS, scalar.MINUS,
            scalar.APPLY, scalar.RELAY,
            'work :: proc(n:int){cb:=plus;_=relay(n,cb);_=cb(n);_=apply(n,minus)}')},
            changes=[redirect, lambda p, r: r[2][5].clear()])

    def test_cross_file_callback(self):
        self.replay({
            'input/main.thor': '''package main
import "lib"
apply ::proc(x:$T,f:proc(T)->T)->T{return f(x)}
probe ::proc(n:int){cb:=lib.plus;_=apply(n,cb);_=apply(n,lib.plus);_=cb(n)}
main ::proc(){}
''',
            'input/lib/math.thor': 'package lib\n'+scalar.PLUS+'\n',
        })

    def test_pure_callback(self):
        for kind in ('proc', 'fn'):
            with self.subTest(kind=kind):
                self.replay({'input/main.thor':scalar.program(
                    scalar.PLUS.replace('proc',kind), scalar.PURE, scalar.CALL)}, outside=kind!='fn')

    def project_targets(self, src, root, expected, *, hops=(), limit=8, changes=(), lib=None):
        """Use source byte positions. No target or binding is read from the native report."""
        def loc(mark):
            if lib is not None and mark.startswith('lib/'):
                return f'(1,{lib.index(mark[4:])})'
            return f'(0,{src.index(mark)})'

        def key(name):
            return f'⟨(0,{src.index("proc",src.index(name))}),[]⟩'

        def target(name):
            if name.startswith('formal:'):
                return '.formal ' + loc(name[7:])
            if name.startswith('lib/'):
                return f'.fixed (1,{lib.index("proc",lib.index(name[4:]))})'
            return f'.fixed (0,{src.index("proc",src.index(name))})'

        chain = seq('⟨' + loc(site) + ',' + key(child) + '⟩' for site, child in hops)
        checks = f"""
open ThorFrontFlow ThorFrontTargets
def projection := ThorFrontTargets.project img "input" flags native {limit} {key(root)} {chain}
"""
        if expected is None:
            checks += 'example : projection.isNone = true := by decide +kernel\n'
        else:
            for use, names in expected.items():
                wanted = seq(target(name) for name in names)
                # Exact set comparison also rejects unexplained extra candidates.
                checks += f"""
example : (projection.map fun s =>
  let hits := fetch s (.call {loc(use)})
  let wanted : List Origin := {wanted}
  hits.all (wanted.contains ·) && wanted.all (hits.contains ·)) = some true := by decide +kernel
"""
        disk = {'input/main.thor':src}
        if lib is not None:
            disk['input/lib/impl.thor'] = lib
        return self.replay(disk, changes=changes, checks=checks)

    def test_callback_flow(self):
        src = scalar.program(scalar.PLUS, scalar.MINUS,
            'work :: proc(n:int)->(int,int,int){a:=plus;old:=a;a=minus;b:=a;'
            'if n>0 {b=old};return a(n),old(n),b(n)}')

        def redirect(paths, rows):
            rows[2][5][0][2][0][0] = rows[1][0]

        self.project_targets(src, 'work ::', {'a(n)':['minus ::'], 'old(n)':['plus ::'],
                             'b(n)':['plus ::','minus ::']}, changes=[redirect])
        self.run_result_cases(src, 'a,b,c:=work(3);x,y,z:=work(0);'
                              'if a!=2||b!=4||c!=4||x!= -1||y!=1||z!= -1 {panic("targets")}')

    def test_callback_swaps(self):
        src = scalar.program(scalar.PLUS, scalar.MINUS,
            'work :: proc(n:int)->(int,int){a:=plus;b:=minus;a,b=b,a;return a(n),b(n)}')
        self.project_targets(src, 'work ::', {'a(n)':['minus ::'], 'b(n)':['plus ::']})
        self.run_result_cases(src, 'a,b:=work(5);if a!=4||b!=6 {panic("old state")}')

    def test_callback_cycles(self):
        src = scalar.program(scalar.PLUS, scalar.MINUS,
            'twice :: proc(x:int)->int{return x+x}',
            'work :: proc(n:int)->int{a:=plus;b:=minus;c:=twice;i:=0;'
            'for i<n {a,b,c=b,c,a;i=i+1;continue};return a(n)}')
        self.project_targets(src, 'work ::', {'a(n)':['plus ::','minus ::','twice ::']})
        self.project_targets(src, 'work ::', None, limit=2)
        self.run_result_cases(src, 'if work(0)!=1||work(1)!=0||work(2)!=4||work(3)!=4 {panic("rotate")}')

    def test_callback_exits(self):
        src = scalar.program(scalar.PLUS, scalar.MINUS,
            'twice :: proc(x:int)->int{return x+x}',
            'work :: proc(n:int)->int{cb:=plus;for n>0 {if n==1 {cb=twice;return cb(3)};'
            'cb=minus;break};return cb(n)}')
        self.project_targets(src, 'work ::', {'cb(3)':['twice ::'], 'cb(n)':['plus ::','minus ::']})
        self.run_result_cases(src, 'if work(0)!=1||work(1)!=6||work(2)!=1 {panic("exits")}')

    def test_target_files(self):
        src = scalar.program('import "lib"', scalar.MINUS,
            'work :: proc(n:int)->int{a:=lib.plus;if n>0 {a=minus};return a(n)}')
        self.project_targets(src, 'work ::', {'a(n)':['lib/plus ::','minus ::']},
                             lib='package lib\n'+scalar.PLUS+'\n')

    def test_higher_order(self):
        src = scalar.program(scalar.PLUS, scalar.MINUS,
            'apply :: proc(x:int,f:proc(int)->int)->int{return f(x)}',
            'relay :: proc(n:int,g:proc(int,proc(int)->int)->int,h:proc(int)->int)->int{return g(n,h)}',
            'probe :: proc(n:int)->int{cb:=plus;cb=minus;return relay(n,apply,cb)}')
        self.project_targets(src, 'relay ::', {'g(n,h)':['formal:g:proc']})
        self.project_targets(src, 'probe ::', {'g(n,h)':['apply ::']},
                             hops=[('relay(n,','relay ::')])
        self.project_targets(src, 'probe ::', {'f(x)':['minus ::']},
                             hops=[('relay(n,','relay ::'),('g(n,h)','apply ::')])
        self.project_targets(src, 'probe ::', None,
                             hops=[('relay(n,','relay ::'),('g(n,h)','plus ::')])
        self.run_result_cases(src, 'if probe(9)!=8 {panic("higher order")}')

    def test_bad_nested_types(self):
        for ty in ['proc(int,bool)->bool', 'proc(int,int)->int', 'fn(int,int)->bool']:
            with self.subTest(ty=ty):
                src = scalar.program(
                    'p :: proc(x:int,f:proc(int,int)->bool)->int{return x}',
                    'q :: proc(x:int,f:'+ty+')->int{return x}',
                    'probe :: proc(n:int){g:=p;g=q}')
                self.replay({'input/main.thor':src}, outside=True)

    def test_callback_pack(self):
        src = scalar.program(
            'first :: proc(x:int,ns:..int)->int{return x}',
            'visit :: proc(f:proc(int,..int)->int,ns:[]int)->int{return f(1)+f(2,3,4)+f(5,..ns)}',
            'probe :: proc(ns:[]int)->int{return visit(first,ns)}')

        def reorder(paths, rows):
            rows[1][5][1][2][0][2][1].reverse()

        self.replay({'input/main.thor':src}, changes=[reorder])
        self.run_result_cases(src, 'if probe([]int{2,3})!=8 {panic("pack")}')
        for invalid in ['f()', 'f(1,true)', 'f(1,2,..ns)', 'f(1,ns)', 'f(..ns)']:
            with self.subTest(invalid=invalid):
                self.replay({'input/main.thor':src.replace('f(2,3,4)',invalid)}, outside=True)

    def test_symbolic_actual(self):
        src = scalar.program(
            'add :: proc($N:int,x:int=1+N)->int where N>0 {return x}',
            'relay :: proc($M:int)->int{return add(M+1)}',
            'probe :: proc()->int{return relay(3)}')

        def wrong_default(paths, rows):
            next(f for row in rows for f in row[3] if f[2] == 'Default')[4] = 'Integer(4)'

        def redirect(paths, rows):
            link = next(t for row in rows for _, t in row[4] if t == [0,src.index('$M:int')])
            link[1] = src.index('$N:int')

        self.replay({'input/main.thor':src}, changes=[wrong_default,redirect])
        self.run_result_cases(src, 'if probe()!=5 {panic("symbolic default")}')
        for bad in ['return add(M-3)', 'if M>0 {M:=1;return add(M+1)};return 0',
                    'x:=M;return add(x)', 'return add(M/0)']:
            with self.subTest(bad=bad):
                self.replay({'input/main.thor':src.replace('return add(M+1)',bad)}, outside=True)

    def test_nested_query(self):
        src = scalar.program(scalar.IMPORT, scalar.PLUS,
            'positive :: proc(x:int)->bool{return x>0}',
            'test :: proc(x:int,f:proc(int)->int,g:proc(int)->bool,$R:typeid=ti.result_type_of(g(f(x))))'
            '->R{return g(f(x))}',
            'probe :: proc(n:int)->bool{return test(n,plus,positive)}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src, 'if !probe(0)||probe(-1) {panic("result type")}')
        for expr in ['g(g(x))','g(f())','g(f(unknown))','g(f(x,x))']:
            with self.subTest(expr=expr):
                self.replay({'input/main.thor':src.replace('result_type_of(g(f(x)))',
                                                          'result_type_of('+expr+')')},outside=True)

    def test_shadowed_callbacks(self):
        src = scalar.program(scalar.PLUS,scalar.MINUS,
            'work :: proc(n:int)->int{cb:=plus;{cb:=minus;_=cb(0)};return cb(n)}')
        self.project_targets(src, 'work ::', {'cb(0)':['minus ::'], 'cb(n)':['plus ::']})
        self.run_result_cases(src, 'if work(3)!=4 {panic("shadow")}')

    def test_generic_higher_order(self):
        src = scalar.program(scalar.PLUS,
            'apply :: proc(x:int,f:proc(int)->int)->int{return f(x)}',
            'relay :: proc(n:$T,g:proc(T,proc(T)->T)->T,f:proc(T)->T)->T{return g(n,f)}',
            'probe :: proc(n:int)->int{return relay(n,apply,plus)}')
        self.replay({'input/main.thor':src})
        self.run_result_cases(src, 'if probe(3)!=4 {panic("generic layers")}')
        self.replay({'input/main.thor':src.replace('T,proc(T)->T','T,proc(T)->bool')},outside=True)

    def test_callback_default_origin(self):
        src = scalar.program(scalar.PLUS,
            'apply :: proc(x:int,f:=proc(n:int)->int{return n-1})->int{return f(x)}',
            'probe :: proc(n:int)->(int,int){return apply(n),apply(f=plus,x=n)}')
        self.project_targets(src,'probe ::',{'f(x)':['proc(n:int)']},hops=[('apply(n)','apply ::')])
        self.project_targets(src,'probe ::',{'f(x)':['plus ::']},hops=[('apply(f=','apply ::')])
        self.run_result_cases(src,'x,y:=probe(3);if x!=2||y!=4 {panic("default override")}')

    def test_target_boundaries(self):
        src = scalar.program('visit :: proc(n:int){_=n}',
                             'work :: proc(n:int){cb:=visit;defer cb(n)}')
        self.project_targets(src, 'work ::', None)
        src = scalar.program(scalar.PLUS,
            'apply :: proc(x:int,f:proc(int)->int)->int{return f(x)}',
            'work :: proc(n:int)->int{return n;_=apply(n,plus)}')
        self.project_targets(src, 'work ::', None, hops=[('apply(n,','apply ::')])

    def test_named_forwarding(self):
        src = scalar.program(
            'twist :: proc($N:int,$B:bool,x:int=2+N)->int where N>0 && B {return x}',
            'relay :: proc($N:int,$C:bool)->int{return twist(B=!C,N=N+2)}',
            'probe :: proc()->int{return relay(2,false)}')

        def stale(paths, rows):
            callee = next(r for r in rows if ['B','Constant(Boolean(true))'] in r[1])
            next(p for p in callee[1] if p[0]=='N')[1] = 'Constant(Integer(2))'

        self.replay({'input/main.thor':src},changes=[stale])
        self.run_result_cases(src, 'if probe()!=6 {panic("caller and callee names")}')
        self.replay({'input/main.thor':src.replace('relay(2,false)','relay(2,true)')},outside=True)

    def test_callback_interfaces(self):
        src = scalar.program(
            'seed :: proc()->int{return 4}',
            'pair :: proc(x,y:int)->(int,bool){return x-y,x>y}',
            'visit :: proc(x:int){_=x}',
            'work :: proc(s:proc()->int,f:proc(a,b:int)->(n:int,ok:bool),v:proc(int))->(int,bool){'
            'x:=s();v(x);return f(x,1)}',
            'probe :: proc()->(int,bool){return work(seed,pair,visit)}')

        def reverse_args(paths, rows):
            call = next(call for row in rows for call in row[5] if call[0][1] == src.index('f(x,1)'))
            call[2][0][2].reverse()

        def rename_result(paths, rows):
            fact = next(f for row in rows for f in row[3] if f[3] == 'ok')
            fact[3] = 'other'

        self.replay({'input/main.thor': src}, changes=[reverse_args, rename_result])
        self.run_result_cases(src, 'x,ok:=probe();if !ok||x!=3 {panic("callback interface")}')

    def test_callback_writes(self):
        src = scalar.program(scalar.PLUS, scalar.MINUS,
            'work :: proc(n:int)->(int,int){a:=plus;b:=minus;old:=a;'
            'if n>0 {a,b=b,a};return a(n),old(n)}')

        def change_site(paths, rows):
            # Static plan still points at the declaration of the interface.
            rows[2][5][0][2][0][0] = rows[1][0]

        self.replay({'input/main.thor': src}, changes=[change_site])
        self.run_result_cases(src, 'a,b:=work(4);c,d:=work(0);'
                              'if a!=3||b!=5||c!=1||d!=1 {panic("callback write")}')

    def test_callback_generic_pair(self):
        src = scalar.program(
            'choose :: fn(a,b:int)->int{return a-b}',
            'apply :: fn(x:$T,y:T,f:fn(T,T)->T)->T{return f(x,y)}',
            'work :: proc(x:int)->int{return apply(x,x+1,choose)}')
        self.replay({'input/main.thor': src})
        self.run_result_cases(src, 'if work(9)!=-1 {panic("argument order")}')

    def test_bad_callback_interfaces(self):
        for stmt in ['cb:>plus;cb=minus', 'cb:=plus;cb=other', 'cb:=plus;cb=pure_one',
                     'cb:=plus;_=cb()', 'cb:=plus;_=cb(n,n)', 'cb:=plus;_=cb(true)',
                     'cb:=plus;cb=two', 'cb:=plus;cb=one', 'cb:=plus;cb=n']:
            with self.subTest(stmt=stmt):
                self.replay({'input/main.thor': scalar.program(scalar.PLUS, scalar.MINUS,
                    'other :: proc(n:int)->bool{return n>0}',
                    'pure_one :: fn(n:int)->int{return n}',
                    'two :: proc(n:int)->(int,int){return n,n}',
                    'one :: proc(n:bool)->int{return 1}',
                    'work :: proc(n:int){'+stmt+'}')}, outside=True)

    def test_callback_lifted_pair(self):
        src = scalar.program(
            'apply :: proc(x:$T,f:=proc(a,b:T)->(T,bool){return a+b,a==b})->(T,bool){return f(x,x)}',
            'probe :: proc(n:int)->(int,bool){return apply(n)}')
        self.replay({'input/main.thor': src})
        self.run_result_cases(src, 'x,ok:=probe(4);if x!=8||!ok {panic("lifted pair")}')
        self.replay({'input/main.thor': src.replace('a+b', 'x+b')}, outside=True)

    def test_default_values(self):
        src = scalar.program(
            'work :: proc(x:int=(2+3)*4-7/2,y:int=-7%3,b:bool=!(1>2)&&3==3)->(int,int,bool){return x,y,b}',
            'probe :: proc()->(int,int,bool){return work()}',
            'override :: proc()->(int,int,bool){return work(y=5)}')

        def wrong_value(paths, rows):
            defaults = [f for row in rows for f in row[3] if f[2] == 'Default']
            self.assertEqual([f[4] for f in defaults], ['Integer(17)', 'Integer(-1)', 'Boolean(true)'])
            defaults[0][4] = 'Integer(11)'

        def wrong_range(paths, rows):
            fact = next(f for row in rows for f in row[3] if f[2] == 'Default')
            fact[1] -= 1

        self.replay({'input/main.thor': src}, changes=[wrong_value, wrong_range])
        self.run_result_cases(src, 'x,y,b:=probe();_,z,_:=override();'
                              'if x!=17||y!= -1||!b||z!=5 {panic("wrong defaults")}')

    def test_value_constraints(self):
        src = scalar.program(
            'scale :: proc($N:int,$B:bool,x:int=1+2*N)->int where (N+1)%2==0 && (B || N==1) {return x+N}',
            'probe :: proc()->int{return scale(B=true,N=1+2)+scale(1,false)}')

        def wrong_specialization(paths, rows):
            actual = next(row for row in rows if ['N', 'Constant(Integer(3))'] in row[1])
            actual[1][1][1] = 'Constant(Integer(5))'

        def wrong_instance(paths, rows):
            actual = next(row for row in rows if ['N', 'Constant(Integer(1))'] in row[1])
            fact = next(f for f in actual[3] if f[2] == 'Default')
            fact[4] = 'Integer(7)'

        self.replay({'input/main.thor': src}, changes=[wrong_specialization, wrong_instance])
        self.run_result_cases(src, 'if probe()!=14 {panic("value-dependent default")}')

    def test_type_and_value(self):
        src = scalar.program(
            'keep :: proc(x:$T,$N:int)->T where T in [int,i32] && N>0 && N<=4 {return x}',
            'probe :: proc(n:int)->int{return keep(n,4)}')
        self.replay({'input/main.thor': src})
        self.run_result_cases(src, 'if probe(5)!=5 {panic("type and value")}')
        for bad in ['keep(n,0)', 'keep(n,5)', 'keep(n,n)', 'keep(n,true)']:
            with self.subTest(bad=bad):
                self.replay({'input/main.thor': src.replace('keep(n,4)',bad)}, outside=True)

    def test_constant_boundaries(self):
        for expr in ['1/0', '1%0', '9223372036854775807+1', 'true+1', 'false', 'x+1', 'missing']:
            with self.subTest(expr=expr):
                self.replay({'input/main.thor': scalar.program(
                    'p :: proc(x:int,n:int='+expr+')->int{return n}')}, outside=True)
        for expr in ['N<0', 'N!=2', '!(N>=2)', 'N==2 && B', 'N==1 || B', 'N+1', 'missing!=1']:
            with self.subTest(expr=expr):
                self.replay({'input/main.thor': scalar.program(
                    'check :: proc($N:int,$B:bool)->int where '+expr+' {return N}',
                    'probe :: proc()->int{return check(2,false)}')}, outside=True)

    def test_multi_operand_query(self):
        src = scalar.program(scalar.IMPORT,
            'select_one :: proc(x:int,b:bool)->int{return x}',
            'apply :: proc(x:int,b:bool,f:proc(int,bool)->int,$R:typeid=ti.result_type_of(f(x,b)))'
            '->R{return f(x,b)}',
            'work :: proc(n:int)->int{return apply(n,true,select_one)}')
        self.replay({'input/main.thor': src})
        self.run_result_cases(src, 'if work(4)!=4 {panic("dependent result")}')
        for args in ['b,x', 'x', 'x,b,x', 'x,missing']:
            with self.subTest(args=args):
                bad = src.replace('result_type_of(f(x,b))', 'result_type_of(f('+args+'))')
                self.replay({'input/main.thor': bad}, outside=True)

    def test_reassigned_loop(self):
        src = scalar.program(scalar.PLUS, scalar.MINUS,
            'loop :: proc(n:int)->int{cb:=plus;i:=0;for i<n {cb=minus;i=i+1};return cb(n)}')
        self.replay({'input/main.thor': src})
        self.run_result_cases(src, 'if loop(0)!=1||loop(6)!=5 {panic("loop assignment")}')

    def test_reassigned_dependent_default(self):
        # The production frontend evaluates both spellings. Odin 8169255b9
        # rejects the first when compiling the unchanged emitted declaration.
        src = scalar.program(
            'up :: proc(x,y:int)->(int,bool){return x+y,x>y}',
            'down :: proc(x,y:int)->(int,bool){return x-y,x>y}',
            'route :: proc($N:int,f:proc(int,int)->(int,bool),x:int=(N+1)*3)->(int,bool) '
            'where N>=1 && N<5 {return f(x,N)}',
            'probe :: proc(flag:bool)->(int,bool){cb:=up;if flag {cb=down};return route(2,cb)}')

        def wrong_source(paths, rows):
            site = src.index('$N:int')
            link = next(t for row in rows for _, t in row[4] if t == [0, site])
            link[1] += 1

        for spelling in ['(N+1)*3', '(1+N)*3']:
            with self.subTest(default=spelling):
                source = src.replace('(N+1)*3', spelling)
                self.replay({'input/main.thor': source}, changes=[wrong_source])
        self.run_result_cases(src.replace('(N+1)*3', '(1+N)*3'),
                              'a,b:=probe(false);c,d:=probe(true);'
                              'if a!=11||c!=7||!b||!d {panic("combined callback result")}')

    def test_independent_callback_variables(self):
        src = scalar.program(
            'pair :: proc(x:int,y:bool)->(int,bool){return x,y}',
            'apply :: proc(x:$T,y:$U,f:proc(T,U)->(T,U))->(T,U){return f(x,y)}',
            'work :: proc(x:int,b:bool)->(int,bool){return apply(x,b,pair)}')
        self.replay({'input/main.thor': src})
        self.run_result_cases(src, 'x,b:=work(5,true);if x!=5||!b {panic("independent types")}')
        # Same arity, callable kind and first input as the valid callback.
        for replacement in ['proc(x:int,y:int)->(int,bool){return x,true}',
                            'proc(x:int,y:bool)->(int,int){return x,x}']:
            with self.subTest(replacement=replacement):
                bad = src.replace('proc(x:int,y:bool)->(int,bool){return x,y}', replacement)
                self.replay({'input/main.thor': bad}, outside=True)
        alias = scalar.program(
            'pair :: proc(x:int,y:bool)->(int,bool){return x,y}',
            'other :: proc(x:int,y:bool)->(int,int){return x,x}',
            'bad :: proc(){cb:=pair;cb=other}')
        self.replay({'input/main.thor': alias}, outside=True)

    def test_lifted_capture(self):
        src = scalar.program(scalar.INLINE, scalar.PLUS,
            'work :: proc(n:int,m:i32){_=apply(n);_=apply(m);_=apply(n,plus)}')

        def capture(paths, rows):
            link = next(t for r in rows for pos,t in r[4] if pos == src.index('return a')+7)
            link[1] = src.index('x: $T')

        self.replay({'input/main.thor': src}, changes=[capture])
        self.replay({'input/main.thor': src.replace('return a','return x')}, outside=True)

    def test_dependent(self):
        src = scalar.program(scalar.IMPORT, scalar.PLUS, scalar.DEP,
            'work :: proc(n:int){_=apply(n,plus);_=apply(n,plus,int)}')
        self.replay({'input/main.thor':src})


    def test_type_predicates(self):
        for predicate, ok in [
            ('(T in [int, i32] && U not_in [int]) || T == U', True),
            ('T == int || U == int && T == bool', True),
            ('(T == int || U == int) && T == bool', False),
            ('T not_in [] && U != T', True),
            ('T in [] || U == T', False),
            ('!(T == int)', False),
            ('Missing not_in []', False),
            ('T not_in [Missing]', False),
            ('T == U || U in [bool]', True),
            ('T in [int] && U in [int]', False),
        ]:
            with self.subTest(predicate=predicate):
                self.replay({'input/main.thor': scalar.program(
                    f'pick :: proc(x:$T,y:$U)->T where {predicate} {{return x}}',
                    'probe :: proc(n:int,b:bool){_=pick(n,b)}')}, outside=not ok)

    def test_constraint_nominal(self):
        for rhs in ('lib.Item','Alias','Item'):
            with self.subTest(rhs=rhs):
                self.replay({
                    'input/main.thor': scalar.program('import "lib"', 'Item :: struct{x:int}',
                        'Alias :: lib.Item', f'pick :: proc(x:$T)->T where T in [{rhs}] {{return x}}',
                        'probe :: proc(x:lib.Item){_=pick(x)}'),
                    'input/lib/item.thor': 'package lib\nItem :: struct{x:int}\n',
                }, outside=rhs=='Item')

    def test_default_substitutions(self):
        src = scalar.program(scalar.IMPORT, scalar.PLUS,
            'apply :: proc(x:$T,f:proc(T)->T,$R:typeid=ti.result_type_of(f(x)))->R{return f(x)}',
            'work :: proc(n:int){_=apply(n,plus)}')

        def change(paths, rows):
            call = rows[1][2][0]
            self.assertEqual(call[2][0][1], [['R','int'], ['T','int']])
            call[2][0][1][0][1] = 'bool'

        self.replay({'input/main.thor': src}, changes=[change])
        for old, new in [('f(x)', 'unknown(x)'), ('f(x)', 'f(y)'), ('n,plus)', 'n,plus,bool)')]:
            with self.subTest(new=new):
                self.replay({'input/main.thor': src.replace(old,new,1)}, outside=True)

    def test_paired_results(self):
        self.replay({
            'input/a.thor': 'package main\ncaller :: proc(x:int,y:i32)->(int,i32){return pair(x,y)}\n',
            'input/z.thor': scalar.program(scalar.GUARD,scalar.PAIR),
        }, emitted='input/z.thor')

    def test_paired_callbacks(self):
        self.replay({
            'input/a.thor': 'package main\ncaller :: proc(x:int)->int{return work(x)}\n',
            'input/z.thor': scalar.program(scalar.PLUS,scalar.APPLY,scalar.CALL),
        }, emitted='input/z.thor')


    def test_lifted_body(self):
        src = scalar.program(
            'id :: proc(x:$T)->T{return x}',
            'apply ::proc(x:$T,f:=proc(a:T)->T{y:=id(a);return y+y})->T{return f(x)}',
            'probe ::proc(n:int,m:i32){_=apply(n);_=apply(m)}')

        def lost_call(paths, rows):
            rows[2][2].clear()

        self.replay({'input/main.thor': src}, changes=[lost_call])
        self.replay({'input/main.thor': src.replace('id(a)', 'id(x)')}, outside=True)

    def test_paired_lifted(self):
        self.replay({
            'input/a.thor': 'package main\ncaller :: proc(x:int)->int{return work(x)}\n',
            'input/z.thor': scalar.program(scalar.INLINE,
                'work :: proc(a: int) -> int { return apply(a) }',
                'narrow :: proc(a: i32) -> i32 { return apply(a) }'),
        }, emitted='input/z.thor')

    def test_combined_runtime(self):
        src = scalar.program(scalar.IMPORT, scalar.PLUS, scalar.DEP,
            'id :: proc(x:$T)->T where T in [int,i32] && T != bool {return x}',
            'lift ::proc(x:$T,f:=proc(a:T)->T{y:=id(a);return y+y})->T{return f(x)}',
            'pair ::proc(n:int)->(first,last:int){first=lift(n);last=apply(n,plus);return}',
            'probe ::proc(n:int)->int{a,b:=pair(n);return a+b}')
        self.replay({'input/main.thor': src})
        self.source.write_text(src.replace('main :: proc() {}',
            'main :: proc(){if probe(3)!=10 {panic("wrong result")}}'))
        for mode in ([], ['-disable-assert'], graph.base.UNCHECKED):
            with self.subTest(mode=mode):
                result = self.invoke('rust', flags=mode, directory=True)
                self.assertEqual(result.returncode, 0, result.stdout+result.stderr)


    def test_paired_query(self):
        def change(paths, rows):
            via = next(row[5][0] for row in rows if row[5])
            self.assertEqual(via[2][0][1], [['R', 'int']])
            via[2][0][1].clear()

        self.replay({
            'input/a.thor': 'package main\ncaller :: proc(x:int)->int{return work(x)}\n',
            'input/z.thor': scalar.program(scalar.IMPORT, scalar.PLUS, scalar.DEP, scalar.CALL),
        }, changes=[change], emitted='input/z.thor')


    def test_native_rejections(self):
        cases = [
            ('cannot capture enclosing parameter', [scalar.INLINE.replace('return a', 'return x')],
             '_=apply(2)'),
            ('Pure fn callback contract does not match', [scalar.PURE, scalar.PLUS, scalar.CALL],
             '_=work(5)'),
            ('Assignment count mismatch', ['pair ::proc(n:int)->(int,bool){return n,true}'],
             'a:=pair(4);_=a'),
            ("'where' clause evaluated to false", [
                'pick ::proc(x:$T,y:$U)->T where (T == int || U == int) && T == bool {return x}'],
             '_=pick(4,true)'),
            ("must match the callback's return count", [scalar.IMPORT, scalar.DEP, scalar.PLUS],
             '_=apply(4,plus,bool)'),
        ]
        for reason, declarations, call in cases:
            with self.subTest(reason=reason):
                source = scalar.program(*declarations).replace('main :: proc() {}',
                    'main :: proc(){'+call+'}')
                self.replay({'input/main.thor': source}, outside=True)
                result = self.invoke('rust', 'check', directory=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stdout + result.stderr)


    def run_result_cases(self, source, check):
        self.source.write_text(source.replace('main :: proc() {}', 'main :: proc(){' + check + '}'))
        for mode in ([], ['-disable-assert'], graph.base.UNCHECKED):
            with self.subTest(mode=mode):
                result = self.invoke('rust', flags=mode, directory=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mixed_result_lists(self):
        src = scalar.program('import "lib"', '''
forward :: proc(x:int)->(int,bool,int,int,bool) {
 return (lib.pair(x)),x+3,lib.pair(x+5)
}
named :: proc(n:int)->(a:int,b:bool,c:int,d:int,e:bool) {
 a,b,c,d,e=lib.pair(n),n+3,(lib.pair(n+5))
 return
}
probe :: proc(n:int)->int {
 first,_,middle,_,ok:=forward(n)
 _,b,_,last,_:=named(n)
 if !b || ok {return 0}
 return first*100+middle*10+last
}''')
        disk = {'input/main.thor': src,
                'input/lib/defs.thor': 'package lib\npair ::proc(x:int)->(item:int,ok:bool){return x,x<5}\n'}

        def flip(paths, rows):
            # Both calls have the same interface but different source sites.
            calls = rows[0][2]
            calls[0], calls[1] = calls[1], calls[0]

        self.replay(disk, changes=[flip])
        self.run_result_cases(src, 'if probe(2)!=257 {panic("wrong slots")}')

    def test_mixed_callback_slots(self):
        src = scalar.program(scalar.PLUS, scalar.MINUS, '''
pair :: proc(x:int)->(int,int){return x,x+1}
work :: proc(x:int)->int {
 up,a,_,down:=plus,pair(x),minus
 return up(a)*10+down(a)
}''')

        def redirect(paths, rows):
            first, second = rows[3][5]
            second[2][0][0] = first[2][0][0]

        self.replay({'input/main.thor': src}, changes=[redirect])
        self.run_result_cases(src, 'if work(5)!=64 {panic("wrong callbacks")}')

    def test_mixed_return_failures(self):
        for stmt in ['a,b:=pair(n),n', '_,_,_,_:=n,pair(n)', '_,_,_=pair(n),empty()',
                     'return n,pair(n)', 'return pair(n),true', 'return (pair(n))+1,n,n']:
            with self.subTest(stmt=stmt):
                self.replay({'input/main.thor': scalar.program(
                    'empty :: proc(){}', 'pair :: proc(x:int)->(int,bool){return x,true}',
                    'probe :: proc(n:int)->(int,bool,int){' + stmt + '}')}, outside=True)

    def test_mixed_result_type_query(self):
        # A positional lookup by initializer number loses the final callback
        # because pair contributes two values. Check the public compiler path.
        src = scalar.program(scalar.IMPORT, scalar.PLUS, scalar.MINUS,
            'pair :: proc(x:int)->(int,bool){return x,true}')
        self.run_result_cases(src, '''
 up,a,b,down:=plus,pair(5),minus
 answer: ti.result_type_of(down(a)) = up(a)*10+down(a)
 if !b || answer!=64 {panic("wrong result")}
''')

    def test_mixed_result_specializations(self):
        src = scalar.program('id :: proc(x:$U)->U{return x}', '''
split :: proc(x:$T)->(v:T,ok:bool){return x,true}
check :: proc(n:$T)->T {
 _,ok,x,other,good:=split(n),n,(split(n))
 _=id(ok && good)
 _=id(other)
 return id(x)
}
work :: proc(a:int,b:i32){_=check(a);_=check(b)}
''')
        self.replay({'input/main.thor': src})

    def test_implicit_result_count(self):
        pair = 'pair :: fn(n:int)->(int,int){return n,n+1}'
        for suffix in ['', '\n']:
            for results, ok in [('(int,int)', True), ('int', False), ('(int,bool)', False)]:
                with self.subTest(results=results, suffix=suffix):
                    src = scalar.program(pair,
                        'forward :: fn(n:int)->' + results + '{pair(n)' + suffix + '}')
                    self.replay({'input/main.thor': src}, outside=not ok)
                    if ok:
                        self.run_result_cases(src, 'a,b:=forward(3);if a!=3||b!=4{panic("wrong slots")}')
