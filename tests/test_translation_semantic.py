"""8.12d. Derive decisions from bytes and compare independently observed facts."""
from contextlib import ExitStack
from itertools import product
import json
from pathlib import Path
import unittest

from tests import test_rust_compiler as base
from tests import test_translation_frames as frames, test_translation_syntax as syntax
from tests import test_translation_composed as composed, test_translation_unified as unified
from tools.check_vet_source import kernel
from tests.test_translation_scalar import pair


GUARDED = '''package main
@(contract={.take(data) if ok})
sink :: proc(data: []int, yes: bool) -> (ok: bool) {
    if yes { delete(data); return true }
    return false
}
main :: proc() {
    x := make([]int, 2)
    if !sink(x,true) { delete(x) }
}
'''
PROMOTE = '''package main
P :: struct { item: int }
fetch :: proc(using p: P) -> int { return item }
other :: proc() { P := 0; _ = P }
main :: proc() { _ = fetch(P{2}) }
'''
PURE = '''package main
f :: fn(b: bool) -> int {
    x := make([]int, 2)
    %s
}
main :: proc() {}
'''
LOCKED = '''package main
main :: proc() {
    // λ
    a, b :> 1,2
    b = 3
}
'''
RECORD = 'A :: struct { _: u8, data: string, _: u16, views: [2][]int, buf: [dynamic]u32, last: u8 }'
ABI = '''package main
%s
main :: proc() {
    if size_of(A) != 112 || align_of(A) != 8 || offset_of(A, data) != 8 ||
       offset_of(A, views) != 32 || offset_of(A, buf) != 64 || offset_of(A, last) != 104 ||
       size_of(map[int]int) != 32 || size_of(rune) != 4 || align_of(u128) != 16 {
        panic("layout")
    }
}
''' % RECORD


def problem(text, error, mark, width, origin=None):
    raw = text.encode()
    start = raw.index(mark.encode())
    source = raw.index(origin.encode()) if origin else start
    return f'{error}@{start}-{start+width}/{source}'


def scalar_review(pkg='main'):
    return pair([('X', '0', '+'), ('x', '9', '-'), ('type_of', '2', '*')],
                'export', 'contract', pkg)[0]


def changed_review(text, extra):
    return text.replace('    x :>', '    ' + extra + '\n    x :>')


class Semantic(unittest.TestCase):
    setUp = frames.Frames.setUp
    invoke = frames.Frames.invoke
    read = unified.Unified.read
    with_runtime = staticmethod(unified.Unified.with_runtime)

    @classmethod
    def setUpClass(cls):
        frames.Frames.setUpClass.__func__(cls)
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.audit = stack.enter_context(kernel(frames.prior.modules('ThorSemanticBoundary')))
        cls.prelude = Path(__file__).with_name('translation_semantic.lean').read_text()

    def replay(self, lines, expected, prelude=None):
        run, script = self.audit
        script.write_text((self.prelude if prelude is None else prelude) +
                          '\n' + '\n'.join(lines) + '\n', encoding='utf8')
        results = run(str(script)).splitlines()
        self.assertEqual(results, expected)

    def decisions(self, sel, cases):
        lines = [f'#eval verdict {list(text.encode())} "{sel}"' for text, _ in cases]
        self.replay(lines, [json.dumps(want) for _, want in cases])

    def matrix(self, sel, cases, error):
        self.decisions(sel, cases)
        for text, expected in cases:
            with self.subTest(source=text):
                self.source.write_bytes(text.encode())
                result = self.invoke('rust', 'build')
                if expected == '37':
                    self.assertEqual(result.returncode, 0, result.stderr)
                    continue
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stderr)
                offset = int(expected.split('@')[1].split('-')[0])
                before = text.encode()[:offset]
                line = before.count(b'\n') + 1
                col = offset - before.rfind(b'\n')
                self.assertIn(f'main.thor({line}:{col})', result.stderr.splitlines()[0])

    def test_binding_and_guard_syntax(self):
        items = []
        for text in (PROMOTE, GUARDED, GUARDED.replace('if ok','if !ok'),
                     GUARDED.replace('take','consume'), LOCKED, ABI):
            self.source.write_bytes(text.encode())
            packet, table = frames.Frames.read(self, self.source)
            self.assertFalse(packet['diagnostics'])
            items.append((text.encode(), packet, False, table))
        self.replay([], ['true']*len(items), syntax.script_for(items))

    def test_frozen_group_slot_shadow_and_byte_spans(self):
        shadow = LOCKED.replace('b = 3','{ b := 2; b = 3 }')
        inner = LOCKED.replace('b = 3','{ b :> 2; b = 3 }')
        self.decisions('writes', [
            (LOCKED, problem(LOCKED, 'permission/frozen','b =',1,'b :>')),
            (shadow,'37'), (inner,problem(inner,'permission/frozen','b =',1,'b :> 2')),
            (LOCKED.replace(':>',':='),'37'),
            (LOCKED.replace('main ::','import "core:fmt"\nmain ::'),'unsupported'),
            (LOCKED.replace('b = 3','when true { b = 3 }'),'unsupported')])

    def test_cleanup_product(self):
        cases = []
        for alias, left, right in product([False,True], range(3), range(3)):
            use = 'y' if alias else 'x'
            actions = ['',f'delete({use}); ',f'defer delete({use}); ']
            body = ('y := x; ' if alias else '') + (
                f'if b {{ {actions[left]}return 1 }}; {actions[right]}return 2')
            text = PURE % body
            mark = 'return 1' if not left else 'return 2'
            expected = '37' if left and right else problem(text, 'ownership/outstanding','x :=',1,mark)
            cases.append((text,expected))
        self.matrix('pure', cases, "named allocation 'x'")

    def test_views_defer_and_early_exits(self):
        stale = PURE % 'y := x[:]; delete(x); return y[0]'
        inner = PURE % 'if b { defer delete(x) }; return x[0]'
        scoped = PURE.replace('x :=','x ~:>') % 'if b { return x[1] } else { return 1 }'
        self.decisions('pure', [
            (stale,problem(stale,'ownership/expired','y[0]',4)),
            (inner,problem(inner,'ownership/expired','x[0]',4)),
            (PURE % 'if b { delete(x); return 1 }; delete(x); return 2','37'),
            (PURE % 'defer delete(x); return x[1]','37'),
            (PURE % 'defer delete(x); y := x[1:2]; return y[0]','37'),
            (PURE % 'if b { panic("stop") }; delete(x); return 2','37'),
            (scoped,'37'),
            (PURE % 'if b { delete(x); return 1 }','unsupported'),
            (PURE % 'for b { delete(x) }; return 1','unsupported'),
            (PURE % 'defer delete(x); return x[2]','unsupported'),
            (PURE.replace('fn(', 'proc(') % 'return 1','unsupported')])

    def test_owned_returns_and_borrowed_results(self):
        give = PURE.replace('-> int','-> []int')
        borrowed = give % 'y := x[1:2]; return y'
        self.decisions('pure', [
            (give % 'return x','37'), (give % 'y := x; return y','37'),
            (borrowed,problem(borrowed,'ownership/owned','return y',8)),
            (give % 'y := x[2:1]; return y','unsupported')])

    def test_transfer_product(self):
        cases = []
        for mode,positive,negate,value in product(
                ('take','consume'), (True,False), (True,False), ('true','false')):
            text = GUARDED.replace('.take', '.' + mode)
            if not positive:
                text = text.replace('if ok', 'if !ok')
                text = text.replace('return true }', 'return false }').replace('return false\n','return true\n')
            cond = ('!' if negate else '') + f'sink(x,{value})'
            text = text.replace('!sink(x,true)', cond)
            expected = '37' if positive == negate else problem(text, 'caller/owned','x) }',1,'delete(x)')
            cases.append((text,expected))
        self.matrix('transfer', cases, 'requires a live owner')

    def test_transfer_conditions_and_mismatch_locations(self):
        cases = [(GUARDED,'37'), (GUARDED.replace('.take','.consume'),'37'),
                 (GUARDED.replace('delete(data)','defer delete(data)'),'37')]
        for text in (GUARDED.replace('if ok','if !ok'), GUARDED.replace('delete(data); ',''),
                     GUARDED.replace('return false','delete(data); return false'),
                     GUARDED.replace('delete(data);','delete(data); delete(data);')):
            width = len(text.splitlines()[1][2:-1])
            cases.append((text,problem(text,'contract/contract','contract',width)))
        bad = GUARDED.replace('!sink','sink')
        cases += [(bad,problem(bad,'caller/owned','x) }',1,'delete(x)')),
                  (GUARDED.replace('if ok','if stale'),'unsupported'),
                  (GUARDED.replace('if ok','if ok, .take(data) if ok'),'unsupported'),
                  (GUARDED.replace('.take(data)', '.take(missing)'),'unsupported')]
        self.decisions('transfer',cases)

    def test_retained_input_is_discharged_on_every_normal_exit(self):
        cases = []
        for use in ('','_ = x[0]'):
            text = GUARDED.replace('delete(x)',use)
            cases.append((text,problem(text,'caller/outstanding','sink(x',12)))
        stale = GUARDED.replace('!sink','sink').replace('delete(x)','_ = x[0]')
        early = GUARDED.replace('    if !sink','    delete(x)\n    if !sink')
        cases += [(stale,problem(stale,'caller/expired','x[0]',1)),
                  (early,problem(early,'caller/expired','x,true',1,'sink(x')),
                  (GUARDED.replace('    if !sink','    y := x\n    if !sink').replace('delete(x)','delete(y)'),'37'),
                  (GUARDED.replace('!sink(x,true) {','sink(x,true) {} else {'),'37')]
        self.decisions('transfer',cases)

    def test_automatic_checks_and_unobserved_implementations(self):
        unused = GUARDED.split('main ::')[0]+'main :: proc() {}\n'
        cases = [
            (GUARDED, 'accepted'), (unused, 'accepted'),
            (unused.replace('delete(data); ',''),'contract'),
            (GUARDED.replace('delete(x)',''), 'caller'),
            (GUARDED.replace('!sink','sink'),'caller'),
            (GUARDED.replace('    if !sink','    z := make([]int,1)\n    if !sink'),'accepted'),
            (GUARDED.replace('if !sink(x,true) { delete(x) }','y := sink'), 'unsupported'),
            (GUARDED.replace('if !sink(x,true) { delete(x) }','if true { sink(x,true) }'), 'unsupported'),
            (LOCKED, 'permission'),
            (PURE % 'defer delete(x); return x[0]', 'accepted'),
            (PURE % 'return 1', 'ownership'),
            (PURE.replace('fn(', '#force_inline fn(') % 'return 1', 'ownership'),
            (PURE.replace('main ::','g :: fn() -> int { z := make([]int,1); return 1 }\nmain ::')
             % 'defer delete(x); return x[0]', 'ownership'),
            (PURE % 'for b { delete(x) }; return 1', 'unsupported')]
        self.replay([f'#eval scanPhase {list(text.encode())}' for text,_ in cases],
                    [json.dumps(want) for _,want in cases])

    def test_review_rechecks_scalar_mutations(self):
        # Keep the result and arithmetic identical. An intervening write
        # or acquisition must invalidate the no-effects projection.
        cases = []
        for pkg in ('main', 'calc'):
            text = scalar_review(pkg)
            # The general effect parser can check an allocation-only
            # body. A mix with arithmetic is outside its grammar. The
            # native compiler must diagnose the allocation in either.
            owned = text.split('    X :>')[0] + '    unused := make([]int, 3)\n    return 1\n' + text[text.index('}'):]
            cases += [(text, 'accepted'), (owned, 'ownership'),
                      (owned.replace('unused :=', 'unused ~:='), 'accepted'),
                      (changed_review(text, 'X = 7'), 'permission'),
                      (changed_review(text, 'unused := make([]int, 3)'), 'unsupported'),
                      (changed_review(text, 'unused := make([]int, 3); X = 7'), 'permission')]
        cases += [(scalar_review().replace('main :: proc() {}', 'main :: proc() { a :> 1; a = 0 }'),
                   'permission')]
        self.replay([f'#eval scanPhase {list(text.encode())}' for text,_ in cases],
                    [json.dumps(want) for _,want in cases])

    def test_named_output_order_and_widths(self):
        source = """package main
pair :: proc(x:i32,y:int)->(first:i32,second:int){first=x;second=y;return}
main :: proc() {}
"""
        lines = []
        for text in (source, source.replace('first','temp').replace('second','first').replace('temp','second'),
                     source.replace('i32','int')):
            disk = {'input/main.thor':text}
            image = f'⟨{composed.graph.entries(disk)},[],[],"darwin","arm64",false⟩'
            lines.append(f'#eval namedPair {image}')
        self.replay(lines,['some true','some false','some false'])

    def test_external_loans_and_jobs(self):
        self.replay([f'#eval framesAgree {list(GUARDED.encode())}'], ['some true'])

    def test_layout_and_target(self):
        lines = []
        for i,(decl, expected) in enumerate([
                (RECORD, '(112,8,[0,8,24,32,64,104])'),
                ('A :: struct { a: bool, b: u128, c: rune }','(48,16,[0,16,32])'),
                ('A :: struct { a: cstring, b: map[int]int, c: rawptr }','(48,8,[0,8,40])'),
                ('A :: struct { a: [3]int, b: b16, c: typeid }','(40,8,[0,24,32])')]):
            disk = {'input/main.thor': 'package main\n'+decl+'\nmain :: proc() {}\n'}
            lines += [f'def img{i} : ThorFrontDiscovery.Image := ⟨{composed.graph.entries(disk)},'
                      '[],[],"darwin","arm64",false⟩',
                      f'#eval footprint img{i} 12 == some {expected}',
                      f'#eval footprint {{img{i} with arch := "amd64"}} 12 == some {expected}',
                      f'#eval (footprint {{img{i} with arch := "unknown"}} 12).isNone',
                      f'#eval (footprint img{i} 1).isNone']
        self.replay(lines,['true']*16)

    def project(self, disk, flags=(), overlay=None):
        if isinstance(disk, str):
            disk = {'input/main.thor':disk}
        overlay = overlay or {}
        paths, rows, packets, answers = self.read(disk, overlay, flags)
        disk, collections = self.with_runtime(disk, paths)
        settings = frames.seq(f'({json.dumps(k)},{str(v).lower()})' for k,v in flags)
        lines = ['open ThorFrontDiscovery ThorFrontUnified ThorFrontCompose ThorFrontProject',
                 f'def src : Image := ⟨{composed.graph.entries(disk)},'
                 f'{composed.graph.entries(overlay)},{collections},"darwin","arm64",false⟩',
                 f'def flags : ThorFrontFiles.Flags := {settings}',
                 f'def report : Report := {composed.report((paths,rows))}',
                 f'def exports : List (Option Export) := {frames.seq(map(unified.literal,packets))}',
                 f'def actual : Answers := {unified.trace(answers)}',
                 'def native : Run := ⟨report,report,⟨exports,actual⟩⟩',
                 '''def checkAll : Bool := Id.run do
  let some (w,ns,fs,table) := ThorSemanticBoundary.derive true src "input" flags 80 32 12 | return false
  let run := ThorFrontCanonical.canonical w ns (ThorSemanticScope.project fs)
  let wrong := {native with data := {native.data with trace := actual.tail}}
  return run == native && table.map Prod.fst == ns.map Prod.fst &&
    !table.isEmpty && !(ThorFrontUnified.accepts src "input" flags native wrong) &&
    (ThorSemanticBoundary.derive false src "input" flags 0 32 12).isNone
#eval checkAll''']
        self.replay(lines,['true'])

    def test_multi_file_overlay(self):
        path = 'input/support.thor'
        self.project(unified.SPLIT,overlay={path:unified.SPLIT[path].replace('x+1','x+2')})

    def test_inactive_filename_and_cross_package_shadow(self):
        self.project({
            'input/lib/ops.thor': 'package lib\nstep :: fn(x:int)->int { x+1 }\n',
            'input/lib/ops_linux.thor': 'package lib\nstep :: fn(x:int)->int { x-1 }\n',
            'input/main.thor': '''package main
import "lib" / step
test :: proc(step:int) -> int { return lib.step(step) }
main :: proc() { x := step(2); _ = test(x) }
'''})

    def test_dependent_result_default(self):
        self.project('''package main
import ti "thor:intrinsics"
plus :: proc(x: int) -> int { return x + 1 }
apply :: proc(x:$T,f:proc(T)->T,$R:typeid=ti.result_type_of(f(x)))->R{return f(x)}
work :: proc(n:int){_=apply(n,plus)}
main :: proc() {}
''')

    def test_lifted_generic_callback(self):
        self.project('''package main
id :: proc(x:$T)->T{return x}
apply ::proc(x:$T,f:=proc(a:T)->T{y:=id(a);return y+y})->T{return f(x)}
probe ::proc(n:int,m:i32){_=apply(n);_=apply(m)}
main :: proc() {}
''')

    def test_multiple_result_slots(self):
        self.project('''package main
inc :: fn(x:$T, y:T = 1) -> T { x+y }
pair :: proc(n:int)->(a,b:int){a=n;b=n+1;return}
main :: proc() { a,b := pair(1); _ = inc(a,b) }
''')

    def test_aggregate_overload(self):
        self.project('''package main
Cell :: struct($T:typeid){v:T}
Number :: Cell(int)
read_num :: proc(x:Number)->int{return x.v}
read_bit :: proc(x:Cell(bool))->int{return 2}
read :: proc{read_bit,read_num}
probe :: proc()->int{return read(Number{3})+read(Cell(bool){false})}
main :: proc() {}
''')

    def test_conditional_declarations(self):
        for flag in [True,False]:
            self.project('''package main
when #config(WIDE,true) {
    f :: proc(a: int)->int { return a+1 }
} else {
    f :: proc(a: int)->int { return a+2 }
}
main :: proc(){ _=f(3) }
''', flags=[('WIDE',flag)])


class Ordinary(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def test_layout_promotion_and_guard_execution(self):
        for text in [ABI, PROMOTE.replace('_ = fetch(P{2})','if fetch(P{2}) != 2 { panic("promotion") }'),
                     GUARDED, GUARDED.replace('sink(x,true)','sink(x,false)'),
                     PURE.replace('x :=','x ~:>') % 'if b { return x[1] } else { return 1 }']:
            self.source.write_text(text)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(source=text, flags=flags):
                    result = self.invoke('rust','run',flags=flags)
                    self.assertEqual(result.returncode,0,result.stderr)

    def test_scalar_mandatory_reviews_across_profiles(self):
        for pkg in ('main', 'calc'):
            original = scalar_review(pkg)
            mode = [] if pkg == 'main' else ['-build-mode:obj', '-no-entry-point', '-use-single-module']
            for opts in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(pkg=pkg, flags=opts):
                    self.source.write_text(original)
                    result = self.invoke('rust', 'build', flags=mode + opts)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    for extra, diagnostic in [('X = 7', "Cannot write immutable storage 'X'"),
                                              ('unused := make([]int, 3)', "named allocation 'unused'")]:
                        self.source.write_text(changed_review(original, extra))
                        result = self.invoke('rust', 'build', flags=mode + opts)
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn(diagnostic, result.stderr)
                        loc = 4 if pkg == 'main' else 5
                        self.assertIn(f'main.thor({loc}:5)', result.stderr.splitlines()[0])
                    # Return to the same source and cache after both rejections.
                    self.source.write_text(original)
                    result = self.invoke('rust', 'build', flags=mode + opts)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    if pkg == 'main':
                        called = original.replace('proc() {}', 'proc() { if export(4) != 10 { panic("scalar") } }')
                        self.source.write_text(called)
                        result = self.invoke('rust', 'run', flags=opts)
                        self.assertEqual(result.returncode, 0, result.stderr)

    def test_mandatory_diagnostic_sites_across_profiles(self):
        for text, location, message in [
                (LOCKED,'5:5',"Cannot write immutable storage 'b'"),
                (PURE % 'return 1','3:5',"named allocation 'x'"),
                (PURE % 'y := x[:]; delete(x); return y[0]','4:34','storage was released'),
                (GUARDED.replace('delete(data); ',''),'2:3','does not match'),
                (GUARDED.replace('!sink','sink'),'9:30','requires a live owner'),
                (GUARDED.replace('delete(x)','_ = x[0]'),'9:9','Ownership is conditional'),
                (GUARDED.replace('    if !sink','    delete(x)\n    if !sink'),'10:14','requires a live owner')]:
            self.source.write_text(text)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(source=text, flags=flags):
                    result = self.invoke('rust','build',flags=flags)
                    self.assertNotEqual(result.returncode,0)
                    self.assertIn('main.thor('+location+')',result.stderr.splitlines()[0])
                    self.assertIn(message,result.stderr)
