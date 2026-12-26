"""Core 8.1e. Compare the declaration printer, result layout and observable effects."""
import json
import os
import subprocess
import re
import unittest

from tests import test_rust_compiler as base, test_tls as tls, test_translation_frontend as front
from tools.check_vet_proof import audit_script
from tools.check_vet_source import kernel


MODES = ([], ['-disable-assert'], base.UNCHECKED)


def paired_cases():
    for sep in ('=', '>'):
        for ty in ('', ' int '):
            for names, expressions in (('x', 'mark(1)'), ('x, _, y', 'mark(1), mark(2), mark(3)'),
                                       ('_, y', 'pair()'), ('x, y, _', 'pair(), mark(3)')):
                yield (f'{names} :{ty}{sep} {expressions};', f'{names} :{ty}= {expressions};')
    yield 'a, b: [3]int;', 'a, b: [3]int;'
    yield 'x :> (1 > 0);', 'x := (1 > 0);'
    yield 'x /* ~ */ :> "π :> ~";', 'x /* ~ */ := "π :> ~";'
    yield 'x :> pair_value(/* > */ 1);', 'x := pair_value(/* > */ 1);'


def examples():
    text = (base.ROOT/'tests/translation_local_emission.lean').read_text(encoding='utf8')
    cases = ['open LocalEmissionTests']
    for decl, target in paired_cases():
        cases.append(f'example : rendered {json.dumps(decl, ensure_ascii=False)} = '
                     f'some {json.dumps(target, ensure_ascii=False)} := by decide +kernel')
    return text + '\n'.join(cases) + '\n'


class Kernel(unittest.TestCase):
    def test_large_audit_checks_both_final_batches(self):
        # Exercise the code generator with more entries than the release floor,
        # then place each missing name in a short final batch.
        models = ('ThorLower',)
        claims = ['ThorLower.preserves'] * 2880
        definitions = ['ThorLower.spec'] * 2400
        with kernel(models) as (lean, script):
            for last, symbol, error in [
                    ('preserves', 'spec', None),
                    ('absent', 'spec', 'missing theorem ThorLower.absent'),
                    ('preserves', 'absent', 'missing model declaration ThorLower.absent')]:
                with self.subTest(last=last, symbol=symbol):
                    code = audit_script(models, claims + ['ThorLower.' + last],
                                        definitions + ['ThorLower.' + symbol])
                    script.write_text(code, encoding='utf8')
                    if error:
                        with self.assertRaisesRegex(RuntimeError, error):
                            lean(str(script))
                    else:
                        lean(str(script))

    def test_emission(self):
        with kernel(front.modules('ThorLocalEmission')) as (lean, script):
            script.write_text(examples(), encoding='utf8')
            lean(str(script))


def program(body, extra=''):
    return '''package main
import "core:fmt"
import "core:mem"
trace: int
mark :: proc(i: int) -> int { trace = trace*10 + i; return trace }
pair :: proc() -> (int, int) { return mark(1), mark(2) }
pair_value :: proc(i:int) -> int { return mark(i) }
''' + extra + '\nmain :: proc() {\n' + body + '\n}\n'


ALLOC = '''pick :: proc(a:mem.Allocator) -> mem.Allocator { _ = mark(2); return a }
both :: proc(allocator := context.allocator) -> ([]int, []int) {
    return make([]int, 1, allocator), make([]int, 2, allocator)
}
'''
TRACKER = '''tracker: mem.Tracking_Allocator
backing := context.allocator
mem.tracking_allocator_init(&tracker, backing, backing)
defer mem.tracking_allocator_destroy(&tracker)
alloc := mem.tracking_allocator(&tracker)
'''
SUMMARY = '''
if tracker.current_memory_allocated != 0 { panic("outstanding storage") }
fmt.println(trace, tracker.total_allocation_count)
'''


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def modes(self, source, expected, inspect=None):
        self.source.write_text(source, encoding='utf8')
        for flags in MODES:
            with self.subTest(flags=flags):
                run = self.invoke('rust', directory=True, flags=['-thread-count:1', *flags])
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertEqual(run.stdout.strip(), expected)
                if inspect:
                    generated = next((self.root/'rust').rglob('main.odin')).read_text(encoding='utf8')
                    inspect(generated)

    def rejects(self, source, why):
        self.source.write_text(source, encoding='utf8')
        for flags in MODES:
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'build', directory=True, flags=flags)
                self.assertNotEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertIn(why, run.stderr)
                self.assertIn(str(self.source), run.stderr)

    def test_printed_bytes(self):
        statements = ['{\n' + code + '\n}' for code, _ in paired_cases()]

        def inspect(generated):
            for _, expected in paired_cases():
                self.assertIn('{\n' + expected + '\n}', generated)

        self.modes(program('\n'.join(statements) + '\nfmt.println("ok")'), 'ok', inspect)

    def test_shadow_types_optional_and_effect_order(self):
        self.modes(program('''x := true
{
 x, y :> mark(1), x
 if !y || type_of(y) != bool || type_of(x) != int { panic("outer name") }
 a, _, b: i32 > 1, 2, 3
 if type_of(a) != i32 || type_of(b) != i32 { panic("annotation") }
 z, w: [3]int
 m := make(map[int]int)
 defer delete(m)
 m[5] = 17
 number, found :> m[5]
 _, absent :> m[6]
 if !found || absent || number != 17 { panic("optional result") }
 before, after, _, last :> trace, mark(2), mark(3), trace
 fmt.println(x, y, a+b, z[2], w[0], before, after, last, trace)
}
fmt.println(x)'''), '1 true 4 0 0 1 12 123 123\ntrue')

    def test_mixed_allocator_capture(self):
        def inspect(generated):
            line = next(line for line in generated.splitlines() if 'a, b' in line and 'both(' in line)
            self.assertEqual(line.count('pick(alloc)'), 1)
            ids = re.findall(r'capture_allocator\(\w+_scope_allocator_(\d+),', line)
            cleanup = re.findall(r'cleanup\(&([ab]), \w+_scope_allocator_(\d+)\^\)', line)
            self.assertEqual([x for x, _ in cleanup], ['a', 'b'])
            self.assertEqual(len(set(ids)), 2)
            self.assertCountEqual(ids, [i for _, i in cleanup])

        for decl, expected in (
            ('a~, b~, _ := both(pick(alloc)), mark(3)', '23 2'),
            ('_, a~, b ~:> mark(1), (both(pick(alloc)))', '12 2'),
            ('_, a~, b~, _ := mark(1), both(allocator=pick(alloc)), mark(3)', '123 2'),
        ):
            with self.subTest(decl=decl):
                self.modes(program(TRACKER + '{\n' + decl + '''
 if len(a) != 1 || len(b) != 2 || tracker.current_memory_allocated == 0 { panic("owners") }
}
''' + SUMMARY, ALLOC), expected, inspect)

    def test_two_packs_and_a_later_allocator(self):
        self.modes(program(TRACKER + '''{
 a~, b~, _, c~, d~ :> both(pick(alloc)), mark(3), both(allocator=pick(alloc))
 if len(a)+len(b)+len(c)+len(d) != 6 { panic("owner positions") }
}
{
 _, _, e ~:= pair(), make([]int, 2, allocator=pick(alloc))
 if len(e) != 2 { panic("final owner") }
}
''' + SUMMARY, ALLOC), '232122 5')

        # Two distinct allocators make cross-wiring the two captures visible.
        # In a mixed list the optional status does not shift the next pair.
        self.modes(program(TRACKER + '''
other: mem.Tracking_Allocator
mem.tracking_allocator_init(&other, backing, backing)
defer mem.tracking_allocator_destroy(&other)
second := mem.tracking_allocator(&other)
{
 a~, b~, v, c~, d~ :> both(pick(alloc)), optional(), both(pick(second))
 if len(a)+len(b)+len(c)+len(d) != 6 || v != 23 { panic("slot") }
}
if other.current_memory_allocated != 0 || other.total_allocation_count != 2 { panic("wrong allocator") }
''' + SUMMARY, ALLOC + '''
optional :: proc() -> (int,bool) #optional_ok { return mark(3), true }
'''), '232 2')

    def test_mixed_blank_and_single_owner(self):
        self.modes(program(TRACKER + '''{
 _, _, a ~:= mark(1), tagged(pick(alloc))
 if len(a) != 1 { panic("owner after blank") }
}
''' + SUMMARY, ALLOC + '''
tagged :: proc(allocator := context.allocator) -> (int, []int) { return 1, make([]int,1,allocator) }
'''), '12 1')

    def test_scoped_borrow_after_pack_is_rejected(self):
        self.rejects(program('''data := make([]int, 1)
defer delete(data)
_, _, copy ~:= pair(), data
_ = copy'''), 'requires independent owned storage')

    def test_mixed_read_only_aliases(self):
        for decl in ('_, _, alias := pair(), view', '_, _, alias : []int = slices(), view',
                     'alias: []int\n_, _, alias = pair(), view'):
            with self.subTest(decl=decl):
                self.rejects(program('''items := [1]int{4}
view :> items[:]
''' + decl + '\n_ = alias', '''
slices :: proc() -> ([]int, []int) { return nil, nil }
'''), 'read-only slice')
        self.modes(program('''items := [1]int{4}
view :> items[:]
_, _, _, alias := pair(), view, items[:]
alias[0] += 2
fmt.println(view[0], trace)'''), '6 12')

    def test_mixed_conversion_and_early_exit(self):
        self.modes(program(TRACKER + '''{
 a~, b~, count := both(pick(alloc)), int(3)
 if len(a)+len(b) != count { panic("conversion") }
}
ok := run_once()
if ok { panic("early exit") }
''' + SUMMARY, ALLOC + '''
stop :: proc() -> (int,bool) { return mark(4),false }
run_once :: proc() -> bool {
 a, b, c :> mark(3), stop() or_return, mark(5)
 return a+b+c == 0
}
'''), '234 2')

    def test_static_reentry_and_fresh_iteration(self):
        self.modes(program('''for i in 0..<3 {
    current :> mark(1)
    previous := calls()
    fmt.println(current, previous)
}''', '''
calls :: proc() -> int {
    @(static) count: int
    @(static) increment :> 2
    count += increment
    return count
}
'''), '1 2\n11 4\n111 6')

    def test_deferred_final_address_and_normal_exit_order(self):
        self.modes(program(TRACKER + '''
context.allocator = alloc
for i in 0..<3 {
    defer { if tracker.current_memory_allocated != 0 { panic("release order") } }
    buffer ~:= make([dynamic]int, 0, 1)
    defer { if buffer[63] != i { panic("stale address") } }
    for j in 0..<64 { append(&buffer, i) }
    if i == 0 { continue }
    if i == 1 { break }
}
fmt.println(tracker.current_memory_allocated)'''), '0')

    def test_mixed_wrong_arity_has_actionable_diagnostic(self):
        self.rejects(program('''a~, b~, c, d := both(), 1
fmt.println(a, b, c, d)''', ALLOC), 'Split the multi-result call into a separate declaration')

    def test_odin_reference(self):
        # The hand-written counterpart has no Thor storage markers.
        body = '''x := true
{
    x, y :> mark(1), x
    _, middle, last :> pair(), mark(3)
    i, j: i16 > 4, 5
    a, b: int
    fmt.println(x, y, middle, last, trace, i+j, a, b)
}
fmt.println(x)'''
        source = program(body)
        ordinary = program(body.replace(':>', ':=').replace('i16 >', 'i16 ='))
        ref = self.root/'ordinary.odin'
        ref.write_text(ordinary)
        expected = '1 true 112 1123 1123 9 0 0\ntrue'
        for flags in MODES:
            with self.subTest(flags=flags):
                run = subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'run', str(ref),
                                      '-file', '-thread-count:1', *flags], cwd=self.root,
                                     capture_output=True, text=True, timeout=60)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), expected)
        self.modes(source, expected)


class Editor(unittest.TestCase):
    setUpClass = classmethod(tls.TLSTests.setUpClass.__func__)
    open = tls.TLSTests.open
    position = staticmethod(tls.TLSTests.position)
    hover = tls.TLSTests.hover

    def test_mixed_owner_diagnostic_and_unsaved_repair(self):
        source = program('''data := make([]int, 1)
defer delete(data)
/* π */ _, _, copy ~:= pair(), data
_ = copy''')
        client, path = self.open(source)
        uri = path.as_uri()
        errors = client.diagnostic(uri, contains='requires independent owned storage')
        site = self.position(source, 'data\n_ = copy', 0)
        self.assertTrue(any(e['range']['start'] == site for e in errors), errors)
        fixed = source.replace('pair(), data', 'pair(), make([]int, 3)')
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                              'contentChanges': [{'text': fixed}]})
        client.diagnostic(uri, empty=True)
        result = json.dumps(self.hover(client, path, fixed, 'copy ~'))
        self.assertIn('scoped owner', result)
        self.assertIn('[]int', result)
        self.assertEqual(path.read_text(), source)

