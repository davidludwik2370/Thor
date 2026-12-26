"""Join the actual loader, parser and resolver to a single source image."""
from contextlib import ExitStack
from copy import deepcopy
import json
import subprocess
import unittest

from tests import test_translation_composed as composed, test_translation_frames as frames
from tests.test_translation_parser import packet_literal
from tools.check_vet_source import kernel

seq = frames.seq

SHORT = '''package main
I :: int
twice :: proc(n: I) -> I { return n + n }
apply :: proc(f: proc(I) -> I, x: I) -> I { return f(x) }
main :: proc() {
    v := apply(twice, 3)
    if v != 6 { panic("wrong") }
}
'''

HIDDEN = '''package main
i :: proc(x:int) -> int {return x}
take :: proc(f:proc(int)->int, v:int) -> int { return f(v) }
main :: proc(){ _=take(i,2) }
'''

SPLIT = {'input/main.thor': '''package main
twice :: proc(x:int) -> int { return incr(incr(x)) }
main :: proc() { n := twice(1); _ = n }
''', 'input/support.thor': '''package main
incr :: fn(x:int) -> int { x+1 }
'''}


def literal(value):
    if value is None:
        return 'none'
    raw, packet, rows = value
    # The Rust reader also exposes a derived byte-only separator role.
    # Verify it against the raw separator list before projecting the wire.
    packet = deepcopy(packet)
    seps = {i: [lo, hi] for i, lo, hi in packet['declaration_separators']}
    # The project command exports nodes after the feature pass. Recover
    # the raw wrapper only after checking both the tag and the derived role.
    wrappers = {}
    for f in packet['features']:
        if f['kind'] in ('Run', 'Runtime', 'Interpolation'):
            tag = (f['kind'], f['start'], f['end'])
            if tag in wrappers:
                raise ValueError('duplicate feature overlay')
            wrappers[tag] = f
    for n in packet['nodes']:
        if n['kind'] in ('Run', 'Runtime'):
            tag = (n['kind'], n['start'], n['end'])
            args = n['lists'].get('args', [])
            if (tag not in wrappers or len(args) != 1 or
                    n['roles'].pop('expr', None) != args[0]):
                raise ValueError('incorrect staging overlay')
            del wrappers[tag]
            n['kind'] = 'Call'
        if n['kind'] == 'Interpolation':
            tag = (n['kind'], n['start'], n['end'])
            event = wrappers.pop(tag, None)
            if (event is None or n.get('parts') != event['parts'] or
                    n.get('manual_lifetime') != event['manual_lifetime']):
                raise ValueError('incorrect interpolation overlay')
            n['kind'] = 'Call'
        if n['kind'] == 'Declaration':
            wanted = seps.get(n['lists']['names'][0][0])
            if n['roles'].pop('separator', None) != wanted:
                raise ValueError('incorrect separator overlay')
    if wrappers:
        raise ValueError('missing staging overlay')
    shapes = seq(f'({json.dumps(k)},{scopes},{frames.edges(roles, groups, str)})'
                 for k, scopes, roles, groups in rows)
    return f'some ⟨{list(raw.encode())},{packet_literal(packet)},{shapes}⟩'


def trace(rows):
    def target(v):
        return 'none' if v is None else f'some ({v[0]},{v[1]},{v[2]})'
    return seq(f'(({f},{i}),{target(t)})' for (f, i), t in rows)


class Unified(unittest.TestCase):
    setUp = frames.Frames.setUp
    invoke = frames.Frames.invoke

    @classmethod
    def setUpClass(cls):
        frames.Frames.setUpClass.__func__(cls)
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.audit = stack.enter_context(kernel(frames.prior.modules('ThorParsedTargets')))

    @staticmethod
    def with_runtime(disk, paths):
        name = 'runtime/intrinsics/intrinsics.thor'
        if any(path == name for path,_ in paths):
            return {**disk, name: (composed.graph.base.ROOT/name).read_text()}, '[("thor","runtime")]'
        return disk, '[]'

    def read(self, disk, overlay, flags):
        for name, src in disk.items():
            path = self.root/name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(src.encode())
        request = self.root/'project.json'
        request.write_text(json.dumps([
            str(self.root), str(self.app), str(self.root/'cache'),
            ['-target:darwin_arm64', *[f'-define:{k}={str(b).lower()}' for k,b in flags]],
            {str(self.root/k): v for k,v in overlay.items()},
        ]))
        raw = subprocess.check_output([self.observer, '--unified', request], timeout=90)
        runs = json.loads(raw)
        self.assertEqual(len(runs), 2)
        self.assertEqual(runs[0], runs[1])
        paths, (first, second), (packets, answers) = runs[0]
        self.assertEqual(first, second)
        self.assertEqual(len(paths), len(packets))
        disk, _ = self.with_runtime(disk, paths)
        sites = []
        for file, ((name, active), data) in enumerate(zip(paths, packets)):
            self.assertEqual(active, data is not None)
            if active:
                text, packet, observed = data
                self.assertEqual(text, {**disk, **overlay}[name])
                self.assertFalse(packet['diagnostics'])
                self.assertEqual(len(packet['nodes']), len(observed))
                sites.extend([file, i] for i,r in enumerate(observed)
                             if r[0] in {'Ident','Selector','PolyType'})
        self.assertEqual([k for k,_ in answers], sites + sites[::-1] + sites[::2])
        return paths, first, packets, answers

    def check(self, disk, *, overlay=None, flags=(), mutations=False, reject=None, checks=''):
        if isinstance(disk, str):
            disk = {'input/main.thor':disk}
        overlay = overlay or {}
        paths, rows, packets, answers = self.read(disk, overlay, flags)
        disk, collections = self.with_runtime(disk, paths)
        settings = seq(f'({json.dumps(k)},{str(v).lower()})' for k,v in flags)
        code = ['import ThorParsedTargets','open ThorFrontDiscovery ThorFrontUnified',
                'open ThorFrontCompose ThorFrontProject',
                'set_option maxRecDepth 32000','set_option maxHeartbeats 65000000',
                f'def src : Image := ⟨{composed.graph.entries(disk)},'
                f'{composed.graph.entries(overlay)},{collections},"darwin","arm64",false⟩',
                f'def flags : ThorFrontFiles.Flags := {settings}',
                f'def report : Report := {composed.report((paths, rows))}',
                f'def filesRead : List (Option Export) := {seq(map(literal, packets))}',
                f'def actual : Answers := {trace(answers)}',
                'def native : Run := ⟨report,report,⟨filesRead,actual⟩⟩',
                'def ok := ThorFrontUnified.accepts src "input" flags',
                'example : ok native native = true := by decide +kernel',
                # Derive the graph and recover its B2 bodies before reading the native answer.
                # The limit is for the callback summary, independent of the reported row count.
                'def rebuilt := ThorParsedTargets.report src "input" flags 128 128',
                '#guard rebuilt == some native']
        if mutations or checks:
            code += ['def derived := ThorFrontCanonical.derive src "input" flags',
                     'example : derived 0 = none := by decide +kernel',
                     'example : derived report.rows.length = none := by decide +kernel',
                     'example : derived (report.rows.length+1) = some native := by decide +kernel',
                     'example : derived (report.rows.length+30) = some native := by decide +kernel']
        if mutations:
            code += ['def altered (d : Evidence) : Run := {native with data := d}',
                     'def changed (t : Answers) := altered ⟨filesRead,t⟩',
                     'def different (fs : List (Option Export)) := altered ⟨fs,actual⟩',
                     'def reject (r : Run) := !ok native r && !ok r native',
                     '#guard reject (changed actual.tail)',
                     '#guard reject (changed actual.reverse)',
                     '#guard reject (changed (actual ++ actual))',
                     '#guard reject (different filesRead.tail)',
                     '#guard reject (different filesRead.reverse)',
                     '#guard reject {native with again := {report with rows := report.rows.tail}}',
                     '#guard reject {native with first := {report with rows := report.rows.reverse}}']
            for index in [0, len(answers)//2, len(answers)-1]:
                wrong = deepcopy(answers)
                wrong[index][1] = None if wrong[index][1] else [0,1,2]
                code.append(f'#guard reject (changed {trace(wrong)})')
            shifted = deepcopy(answers)
            at = next(i for i,(_,v) in enumerate(shifted) if v)
            shifted[at][1][2] += 1
            code.append(f'#guard reject (changed {trace(shifted)})')
            for fn in ['fun f => {f with bytes := 32::f.bytes}',
                       'fun f => {f with shapes := f.shapes.reverse}',
                       'fun f => {f with packet := {f.packet with separators := []}}',
                       'fun f => {f with packet := {f.packet with edits := []}}']:
                code.append(f'#guard reject (different (filesRead.map (Option.map ({fn}))))')
            bad = deepcopy(rows)
            refs = next(row[4] for row in bad if row[4])
            refs[0][1][0] = 1 - refs[0][1][0]
            code += [f'def wrong : Report := {composed.report((paths,bad))}',
                     'example : ok native {native with again := wrong} = false := by decide +kernel']
        if reject is not None:
            self.assertNotEqual(reject, answers)
            code.append('example : ok native {native with data := ⟨filesRead,'
                        +trace(reject)+'⟩} = false := by decide +kernel')
        code.append(checks)
        run, script = self.audit
        script.write_text('\n'.join(code)+'\n', encoding='utf8')
        run(str(script))
        return answers

    def test_corrupt_staging_overlay(self):
        text = 'package main\nmain :: proc() { x := #run (1+2) }\n'
        _, _, packets, _ = self.read({'input/main.thor':text}, {}, ())
        for field in ('kind', 'operand', 'count', 'missing'):
            data = deepcopy(packets[0])
            n = next(n for n in data[1]['nodes'] if n['kind'] == 'Run')
            if field == 'kind':
                n['kind'] = 'Runtime'
            elif field == 'operand':
                n['roles']['expr'] = n['roles']['callee']
            elif field == 'count':
                n['lists']['args'] *= 2
            else:
                n['kind'] = 'Call'
            with self.assertRaisesRegex(ValueError, 'staging overlay'):
                literal(data)

    def test_indexed_destinations(self):
        for store in ('a[1]=7', 'a[1],a[2] = a[2],a[1]', 'a[1]+=7'):
            with self.subTest(store=store):
                self.check('package main\nf :: proc() -> int { a := [3]int{1,2,3}; '
                           + store + '; return a[1] }\nmain :: proc(){x := f()}\n')

    def test_staged_expression_sites(self):
        for expr in ('#run twice(3)', '#runtime twice(3)', '#run (2+3)',
                     '#run []int{1,2}', '#run twice(#run twice(2))'):
            with self.subTest(expr=expr):
                self.check(f'package main\ntwice :: fn(x:int) -> int {{ x * 2 }}\n'
                           f'main :: proc(){{x := {expr}}}\n')

    def test_repeated_project_and_mutations(self):
        self.check(SPLIT, mutations=True)

    def test_anonymous_parameter(self):
        answers = self.check(HIDDEN)
        self.assertIn([[0,25],None], answers)
        self.assertNotIn([[0,25],[0,1,2]], answers)

    def test_conditional_declarations(self):
        text = '''package main
when #config(WIDE,true) {
    f :: proc(a: int)->int { return a+1 }
} else {
    f :: proc(a: int)->int { return a+2 }
}
main :: proc(){ _=f(3) }
'''
        first = self.check(text)
        self.check(text, flags=[('WIDE',False)], reject=first)

    def test_nested_scope_and_initializer(self):
        self.check('''package main
f :: proc(n: int) -> int {
    total := n
    {
        n := n + 1
        total += n
    }
    return total + n
}
main :: proc(){}
''')

    def test_multiple_slots_and_generic(self):
        self.check('''package main
inc :: fn(x:$T, y:T = 1) -> T { x+y }
pair :: proc(n:int)->(a,b:int){a=n;b=n+1;return}
main :: proc() { a,b := pair(1); _ = inc(a,b) }
''')

    def test_selective_import_and_shadow(self):
        disk = {'input/lib/ops.thor': 'package lib\nstep :: fn(x:int)->int { x+1 }\n',
                'input/main.thor': '''package main
import "lib" / step
test :: proc(step:int) -> int { return lib.step(step) }
main :: proc() { x := step(2); _ = test(x) }
'''}
        self.check(disk)

    def test_overlay_same_width(self):
        name = 'input/main.thor'
        text = '''package main
a :: fn(x:int)->int {x+1}
b :: fn(x:int)->int {x+2}
main :: proc(){ t :> a(2); _=t }
'''
        before = self.check(text)
        self.check(text, overlay={name:text.replace('a(2)', 'b(2)')}, reject=before)

    def test_range_and_early_returns(self):
        self.check('''package main
f :: proc(n:int) -> int {
    y := 0
    for i in 0..<n { y += i }
    if y > 0 { return y }
    return n
}
main :: proc(){}
''')

    def test_aggregate_places(self):
        self.check('''package main
Point :: struct { x,y: int }
project :: proc(p:Point, rows:[]int) -> int {return p.x+rows[0]}
main :: proc(){}
''')

    def test_inactive_file(self):
        self.check({'input/main.thor':'package main\nf :: fn(n:int)->int { n+1 }\n',
                    'input/f_linux.thor':'package main\nf :: fn(n:int)->int { n-1 }\n'})

    def test_mixed_source_modes(self):
        self.check({'input/main.thor': 'package main\nmain :: proc() { x := twice(2) }\n',
                    'input/lib.odin': 'package main\ntwice :: proc(x: int)->int { return x+x }\n'})

    def test_header_offsets(self):
        # Active tag lines precede a real file-level doc comment.
        # Include an overlay that changes the byte positions only.
        text = ('#+build darwin\n// main\npackage main\n'
                'probe :: fn(n:int)->int { n+1 }\nmain :: proc(){}\n')
        self.check(text)
        self.check(text,overlay={'input/main.thor':text.replace('darwin\n','darwin\r\n')})

    def test_adjacent_comment_groups(self):
        self.check('''// detached

// attached
package main
// unrelated

// line one
  // line two
f :: fn(x:int)->int { x }
main :: proc(){}
''')

    def test_private_file_tag(self):
        self.check({'input/main.thor': 'package main\nmain :: proc() { _=go(2) }\n',
                    'input/lib.thor': '#+build darwin\r\n#+private file\r\npackage main\n'
                        'local :: fn(x:int)->int{x+1}\n',
                    'input/ops.thor': 'package main\ngo :: fn(x:int)->int{x+1}\n'})

    def test_active_local_when(self):
        source = '''package main
probe :: proc(n:int)->int {
    when true { x:=n+1 } else { x:=n-1; y:=x*2 }
    return x
}
main :: proc() {}
'''
        first = self.check(source)
        self.check(source.replace('true ', 'false'),reject=first)

    def test_switch_and_arm_slots(self):
        self.check('''package main
probe :: proc(n:int)->int {
    x:=10
    switch v:=n+1; v {
    case 0,2: x:=v+5; return x
    case < 0: x:=v-3; return x
    case 3..<8: return v
    case: return x+v
    }
}
main :: proc() {}
''')

    def test_loop_rebinding(self):
        self.check('''package main
probe :: proc(xs:[]int)->int {
    total:=0
    for v, (i:u8) in xs {total+=v+int(i)}
    for j:i16 in 0..<3 {total+=int(j)}
    for &v in xs { v+=1 }
    return total
}
main :: proc() {}
''')

    def test_loop_headers(self):
        self.check('''package main
probe :: proc(n:int)->int {
    i:=10
    s:int
    for i:=0; i<n; i+=1 {
        if i==1 do continue
        s+=i
    }
    for j in 0..<n do s+=j
    return s+i
}
main :: proc() {}
''')

    def test_frame_order(self):
        self.check('''package main
probe :: proc(items: map[int]i32)->int {
    bias :: 3
    sum,scale:int = bias,2
    defer { scale:=scale+1; sum+=scale }
    for k,v in items { sum+=k+int(v)*scale }
    return sum
}
main :: proc() {}
''')

    def test_variadic_argument(self):
        self.check('''package main
first :: proc(x:int,ns:..int)->int{return x}
visit :: proc(f:proc(int,..int)->int,ns:[]int)->int{return f(1)+f(2,3,4)+f(5,..ns)}
probe :: proc(ns:[]int)->int{return visit(first,ns)}
main :: proc() {}
''')

    def test_lifted_callback(self):
        self.check('''package main
id :: proc(x:$T)->T{return x}
apply ::proc(x:$T,f:=proc(a:T)->T{y:=id(a);return y+y})->T{return f(x)}
probe ::proc(n:int,m:i32){_=apply(n);_=apply(m)}
main :: proc() {}
''')

    def test_dependent_default(self):
        self.check('''package main
import ti "thor:intrinsics"
plus :: proc(x: int) -> int { return x + 1 }
apply :: proc(x:$T,f:proc(T)->T,$R:typeid=ti.result_type_of(f(x)))->R{return f(x)}
work :: proc(n:int){_=apply(n,plus)}
main :: proc() {}
''')

    def test_aggregate_overload(self):
        self.check('''package main
Cell :: struct($T:typeid){v:T}
Number :: Cell(int)
read_num :: proc(x:Number)->int{return x.v}
read_bit :: proc(x:Cell(bool))->int{return 2}
read :: proc{read_bit,read_num}
probe :: proc()->int{return read(Number{3})+read(Cell(bool){false})}
main :: proc() {}
''')

    def test_shared_slot_identity(self):
        text = '''package main
pair :: proc(n:int)->(a,b:int){a=n;b=n+1;return}
probe :: proc(n:int)->int {x,y:=pair(n);return y-x}
main :: proc(){}
'''
        # Change both the typed report and every lookup of this use,
        # preserving the file, declaration, spelling widths and type.
        disk = {'input/main.thor': text}
        paths, rows, packets, answers = self.read(disk, {}, ())
        nodes = packets[0][1]['nodes']
        def ident(site):
            return next(i for i,node in enumerate(nodes)
                        if node['kind']=='Ident' and node['start']==site)
        start = text.index("x,y")
        use = text.index("y-x")
        x, y, read = ident(start), ident(start+2), ident(use)
        lookup = {(f,n): t for (f,n), t in answers}
        self.assertEqual(lookup[0,x][:2], lookup[0,y][:2])
        self.assertEqual(lookup[0,read], lookup[0,y])
        swapped = [[site, lookup[0,x] if site == [0,read] else t] for site,t in answers]
        links = [ref for r in rows for ref in r[4] if ref[0] == use]
        self.assertEqual(links, [[use,[0,start+2]]])
        links[0][1][1] = start
        code = [
            f'def confused : Report := {composed.report((paths,rows))}',
            f'def stale : Run := ⟨confused,confused,⟨filesRead,{trace(swapped)}⟩⟩',
            'example : ok stale stale = false := by decide +kernel',
            'example : ok {native with first := confused} native = false := by decide +kernel',
            'example : ok native {native with data := stale.data} = false := by decide +kernel']
        self.check(disk,checks='\n'.join(code))


    def test_history(self):
        self.check('package main\nf :: fn(x:int)->int { x }\n',checks="""
open ThorFrontHistory
def original : Input := ⟨src,"input",flags⟩
def changed : Input := {original with flags := [("OTHER",true)]}
def q : Query := .symbol (0,2)
def val : Result := .symbol (some (0,1,2))
def prior := run original (ThorFrontCache.empty false)
  [.read q,.worker true true,.track true,.cut q (.symbol none) [7],.read q]
#guard ThorFrontCache.lookup prior.2 q == some val
#guard ThorFrontCache.lookup (step original prior.2 (.refresh original)).2 q == some val
#guard ThorFrontCache.lookup (step original prior.2 (.refresh changed)).2 q == none
#guard ThorFrontCache.lookup (step original prior.2 .reset).2 q == none
#guard ThorFrontCache.lookup (step original prior.2 (.worker false true)).2 q == none
def discarded := run original prior.2 [.refresh changed,.cut q val [2],.refresh original]
#guard ThorFrontCache.lookup discarded.2 q == none
#guard ThorFrontCache.lookup (step original discarded.2 (.read q)).2 q == some val
#guard ThorFrontCache.lookup (step original discarded.2 (.read (.symbol (0,900)))).2
  (.symbol (0,900)) == some (.symbol none)
""")


    def test_blank_versus_type(self):
        for name in ['I', 'Δ', '数字']:
            source = SHORT.replace('I', name)
            self.source.write_bytes(source.encode())
            raw = subprocess.check_output([self.parser,self.source], timeout=30)
            nodes = json.loads(raw)['nodes']
            start = source.encode().index(f'proc({name})'.encode()) + 5
            self.assertEqual([(n['name'], n['end'] - start) for n in nodes
                              if n['start'] == start and n['kind'] == 'Ident'],
                             [('_',0),(name,len(name.encode()))])
            for flags in ([], ['-disable-assert'], frames.base.UNCHECKED):
                result = self.invoke('rust',flags=flags,directory=True)
                self.assertEqual(result.returncode,0,result.stderr)


if __name__ == '__main__':
    unittest.main()
