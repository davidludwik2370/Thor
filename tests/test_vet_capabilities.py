"""Check the minimum described in the vet guide. Only vet the negative controls."""
import json
import re
import unittest
from itertools import product

from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base


GUIDE = base.ROOT / 'docs/vet-capabilities.md'
EXAMPLE = re.compile(r'^<!-- contract: ([\w-]+) -->\n```thor\n(.*?)^```$', re.M | re.S)


def example(name):
    return next(body for label, body in EXAMPLE.findall(GUIDE.read_text(encoding='utf-8'))
                if label == name)


class CapabilityFloor(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    reviewed_sdk = verdict.ProjectMemoryVerdictTests.reviewed_sdk

    def packet(self, program, flags=()):
        self.source.write_text(program, encoding='utf-8')
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors', *flags], directory=True)
        self.assertIn(run.returncode, (0, 3), run.stderr)
        packet = json.loads(run.stderr)
        self.assertEqual(packet['error_count'], 0, packet)
        m = packet['memory_safety']
        self.assertEqual(run.returncode, 3 if m['verdict'] == 'unsafe' else 0)
        return packet

    def clean(self, program):
        packet = self.packet(program)
        m = packet['memory_safety']
        self.assertEqual(m['verdict'], 'safe', m['undetermined'])
        self.assertEqual(m['undetermined_count'], 0)
        self.assertEqual(m['cleanup_budget_stops'], 0)
        self.assertEqual(m['leaks'], {'definite': 0, 'unverified': 0})
        self.assertFalse([e for e in packet['errors'] if e['code'].startswith('thor/lifetime')])

    def test_guide(self):
        text = GUIDE.read_text(encoding='utf-8')
        cases = EXAMPLE.findall(text)
        self.assertEqual(len(cases), text.count('```thor'))
        self.assertCountEqual([name for name, _ in cases],
                              ['record', 'view', 'growth', 'table', 'allocations', 'file',
                               'generic', 'scalar', 'words', 'map-loop', 'stable-loop', 'recursive-view',
                               'conditional-transfer', 'view-sources', 'loop-ownership'])
        for name, program in cases:
            with self.subTest(example=name):
                if name in ('file', 'words'):
                    self.reviewed_sdk()
                self.clean(program)

    def test_flat_views_and_direct_reads(self):
        source = example('view')
        original = 'view := tail(xs)\n    _ = view[0]'
        self.assertIn(original, source)
        for element in ['int', 'rune', 'bool', 'u8', 'f64']:
            program = source.replace('[]u8', '[]' + element)
            with self.subTest(element=element, form='helper'):
                self.clean(program)
            with self.subTest(element=element, form='direct'):
                self.clean(program.replace(original, '_ = xs[1]'))
            with self.subTest(element=element, form='inline'):
                self.clean(program.replace('tail(xs)', 'xs[1:]'))
            with self.subTest(element=element, form='temporary'):
                self.clean(program.replace(original, '_ = xs[1:][0]'))

    def test_record_borrow_is_independent_of_cleanup_spelling(self):
        program = example('record')
        self.assertIn('xs ~:= make([]int, 3)', program)
        self.assertIn('box := Box', program)
        for scoped, immutable, named in product([False, True], repeat=3):
            case = program
            if not scoped:
                case = case.replace('xs ~:= make([]int, 3)', 'xs := make([]int, 3)\n    defer delete(xs)')
            if immutable:
                case = case.replace('box := Box', 'box :> Box')
            if not named:
                case = case.replace('items=xs', 'xs')
            with self.subTest(scoped=scoped, immutable=immutable, named=named):
                self.clean(case)

    def test_growth_requires_a_valid_read_order(self):
        program = example('growth')
        read = 'saved := view[0]'
        grow = 'append(&xs, 3)'
        self.assertIn(read + '\n    ' + grow, program)
        stale = program.replace(read + '\n    ' + grow, grow + '\n    ' + read)
        m = self.packet(stale)['memory_safety']
        self.assertIn(m['verdict'], ('unsafe', 'undetermined'), m)
        events = m['undetermined'] + m['trace']
        self.assertTrue(any(e.get('pos') and grow in stale.splitlines()[e['pos']['line'] - 1]
                            for e in events), events)

    def test_borrow_and_cleanup_are_independent(self):
        start = 'package main\nmain :: proc() {\n    xs := make([]int, 3)\n    view := xs[:]\n'
        use = '    _ = view[0]\n'
        release = '    delete(xs)\n'
        end = '}\n'
        self.clean(start + use + release + end)
        bad = start + release + use + end
        m = self.packet(bad)['memory_safety']
        self.assertEqual(m['verdict'], 'unsafe', m)
        last = m['trace'][-1]['pos']
        self.assertEqual(bad[last['offset']:last['end_offset']], 'view[0]')
        missing = self.packet(start + use + end)['memory_safety']
        self.assertEqual(missing['verdict'], 'safe', missing)
        self.assertGreater(sum(missing['leaks'].values()), 0)

    def test_a_configuration_gap_is_not_a_proof(self):
        m = self.packet(example('record'), ['-no-bounds-check'])['memory_safety']
        self.assertEqual(m['verdict'], 'undetermined')
        self.assertTrue(any('-no-bounds-check' in e['message'] for e in m['undetermined']), m)

    def test_all_ordinary_buffer_transitions(self):
        # Cross every kernel input with two storage representations. Use an
        # independent source-level oracle. Inspect only the project verdict
        # here, since a guaranteed bounds trap can still get a lint.
        for element, action, valid, live in product(
                ('int', 'u8'), ('access', 'project', 'release'), (True, False), (True, False)):
            whole = action == 'release' and valid
            view = 'xs[:]' if whole else 'xs[1:]'
            lines = ['package main', 'main :: proc() {',
                     f'xs := make([]{element}, 3) or_panic', f'v := {view}']
            if not live:
                lines.append('delete(xs)')
            site = len(lines) + 1
            if action == 'release':
                lines.append('delete(v)')
                expected = 'unsafe' if not live else 'safe' if whole else 'undetermined'
            else:
                if action == 'access':
                    lines.append('_ = v[0]' if valid else '_ = v[2]')
                else:
                    lines.append('_ = v[:2]' if valid else '_ = v[:3]')
                if live:
                    lines.append('delete(xs)')
                if live or not valid:  # a checked trap precedes any dereference
                    expected = 'safe'
                else:
                    expected = 'unsafe' if action == 'access' else 'undetermined'
            with self.subTest(element=element, action=action, valid=valid, live=live):
                m = self.packet('\n'.join(lines + ['}', '']))['memory_safety']
                self.assertEqual(m['verdict'], expected, m)
                if expected == 'unsafe':
                    self.assertEqual(m['trace'][-1]['pos']['line'], site)
                elif expected == 'undetermined':
                    self.assertTrue(any(e['pos']['line'] == site for e in m['undetermined']), m)

    def test_scalar_aliases_and_snapshot_arrays(self):
        for ty, value in [('int', '7'), ('bool', 'true'), ('f64', '1.25')]:
            with self.subTest(element=ty):
                head = (f'package main\nItem :: {ty}\nmain :: proc() {{\n'
                        f'p := new(Item) or_panic\nq := p\nq^ = {value}\n')
                self.clean(head + '_ = p^\nfree(q)\n}\n')
                for op in ['_ = q^', f'q^ = {value}', 'free(q)']:
                    with self.subTest(operation=op):
                        m = self.packet(head + 'free(p)\n' + op + '\n}\n')['memory_safety']
                        self.assertEqual(m['verdict'], 'unsafe', m)
                        self.assertIn('scalar', m['trace'][-1]['message'].lower())
        self.clean('package main\nmain :: proc() { p:=new(int); if p!=nil { p^=7; free(p) } }')
        for ty in ('byte', 'u8', 'f32', 'bool'):
            with self.subTest(array=ty):
                self.clean('package main\nmain :: proc() { a:[4]' + ty
                           + '; b:=a; v:=b[:]; _=v[1] }')

    def test_record_field_order_and_shallow_aliases(self):
        for init in ('Box{a, b}', 'Box{second=b, first=a}'):
            head = ('package main\nBox :: struct { first, second: []int }\n'
                    'read :: proc(x: Box) -> int { return x.second[0] }\n'
                    'main :: proc() {\na:=make([]int,2)\nb:=make([]int,2)\n'
                    f'original := {init}\ncopy := original\n')
            with self.subTest(init=init):
                self.clean(head + '_ = read(copy)\ndelete(a)\ndelete(b)\n}\n')
                self.clean(head + 'delete(a)\n_ = copy.second[0]\ndelete(b)\n}\n')
                for call in ('copy.second[0]', 'read(copy)'):
                    with self.subTest(read=call):
                        m = self.packet(head + f'delete(b)\n_ = {call}\ndelete(a)\n}}\n')['memory_safety']
                        self.assertEqual(m['verdict'], 'unsafe', m)
                        self.assertIn('allocation 2', m['trace'][-1]['message'].lower())

    def test_specialization_is_local_to_the_call(self):
        for kind in ('proc', 'fn'):
            with self.subTest(kind=kind):
                self.clean(f'''package main
Byte :: u8
first :: {kind}(xs: []$T) -> T {{ return xs[0] }}
main :: proc() {{
    xs ~:= make([]Byte, 2)
    ys ~:= make([]bool, 1)
    if len(xs)>0 {{ _=first(xs) }}
    if len(ys)>0 {{ _=first(ys) }}
}}''')
                self.clean(f'''package main
total :: {kind}(a: []$T) -> T {{ t: T; for x in a {{ t+=x }}; return t }}
main :: proc() {{ xs: [4]int; _ = total(xs[:]) }}''')
                program = f'''package main
first :: {kind}(xs: []$T) -> T {{ return xs[0] }}
main :: proc() {{
    a ~:= make([]int, 2)
    _ = first(a)
    b := make([]u8, 2)
    v := b[:]
    delete(b)
    _ = first(v)
}}'''
                m = self.packet(program)['memory_safety']
                self.assertIn(m['verdict'], ('unsafe', 'undetermined'), m)

    def test_independent_owners_and_iteration(self):
        for suffix in ('', ' or_panic'):
            with self.subTest(failure=suffix):
                self.clean('package main\nmain :: proc() { for i in 0..<1000 { '
                           'xs ~:= make([]int,2)' + suffix + '; if len(xs)!=2 {return}; xs[1]=i } }')
                self.clean('package main\nmain :: proc() {\n' + ''.join(
                    f'a{i} ~:= make([]int,2){suffix}\n_ = len(a{i})\n' for i in range(12)) + '}')
        self.clean('package main\nmain :: proc() { b:[dynamic; 8]int; append(&b,1); '
                   'v:=b[:]; append(&b,3); _=v[0] }')
        head = '''package main
main :: proc() {
    rows := make([][]int, 2)
    defer delete(rows)
    for &row in rows { row = make([]int, 3) }
    for row in rows { delete(row) }
'''
        self.clean(head + '}')
        m = self.packet(head + '    _ = rows[0][0]\n}')['memory_safety']
        self.assertEqual(m['verdict'], 'unsafe', m)

    def test_reviewed_text_and_byte_views(self):
        self.reviewed_sdk()
        for source in ('text := "a b"', 'text :> "a b"', 'text :: "a b"',
                       'text ~:= f"a {2}"', 'text := os.args[0]'):
            with self.subTest(source=source):
                self.clean('package main\nimport "core:os"\nimport "core:strings"\n'
                           'main :: proc() {\n' + source + '''
    words := strings.fields(text)
    defer delete(words)
    if len(words)>0 { _=len(words[0]) }
    for word in words { _=len(word) }
}''')
        for split in ('split(text," ")', 'split_lines(text)', 'split_n(text," ",2)'):
            with self.subTest(split=split):
                body = ('package main\nimport "core:strings"\nmain :: proc() { '
                        'text:="a b"; words:=strings.' + split + '; ')
                self.clean(body + 'defer delete(words); if len(words)>0 { _=len(words[0]) } }')
                m = self.packet(body + 'delete(words); _=len(words[0]) }')['memory_safety']
                self.assertIn(m['verdict'], ('unsafe', 'undetermined'), m)
        m = self.packet('package main\nmain :: proc() { words:=make([]string,2); '
                        'words[0]="abc"; view:=words[:]; delete(words); _=len(view[0]) }')['memory_safety']
        self.assertEqual(m['verdict'], 'unsafe', m)
        m = self.packet('package main\nmain :: proc() { text:=f"a {1}"; xs ~:= make([]string,2); '
                        'xs[0]=text; delete(text); _=len(xs[0]) }')['memory_safety']
        self.assertIn(m['verdict'], ('unsafe', 'undetermined'), m)
        self.clean('package main\nimport "core:os"\nmain :: proc() { for a in os.args { _=len(a) } }')
        self.clean('package main\nmain :: proc() { for s in ([]string{"a","b"}) { _=len(s) } }')
        self.clean('package main\nmain :: proc() { s ~:= make([]string,2); _=s[0] }')
        m = self.packet('''package main
import "core:strings"
main :: proc() {
    text := f"a {2}"
    words ~:= strings.fields(text)
    delete(text)
    if len(words)>0 { _=len(words[0]) }
}''')['memory_safety']
        self.assertIn(m['verdict'], ('unsafe', 'undetermined'), m)
        file = example('file').replace('defer delete(data)', 'delete(data)')
        after_release = self.packet(file)['memory_safety']
        self.assertIn(after_release['verdict'], ('unsafe', 'undetermined'), after_release)

    def test_nested_slices_keep_the_original_identity(self):
        # Two distinct generations, an offset view, a copy and another slice.
        # Changing either identity must change which release ends the borrow.
        for owner, released, op in product(('a', 'b'), ('a', 'b'), ('_ = v[0]', 'v[0] = 3')):
            with self.subTest(owner=owner, released=released, operation=op):
                other = 'a' if released == 'b' else 'b'
                program = f'''package main
main :: proc() {{
    a := make([]u8, 4) or_panic
    b := make([]u8, 4) or_panic
    x := {owner}[1:]
    y := x
    v := y[1:]
    delete({released})
    {op}
    delete({other})
}}'''
                if owner != released:
                    self.clean(program)
                    continue
                m = self.packet(program)['memory_safety']
                self.assertEqual(m['verdict'], 'unsafe', m)
                self.assertEqual(m['trace'][-1]['pos']['line'], 9)

    def test_branch_updates_a_copy_and_only_that_copy(self):
        head = '''package main
main :: proc() {
    a := make([]int, 3)
    b := make([]int, 3)
    xs := a[:]
    if len(b)>0 { xs=b[:] }
'''
        self.clean(head + '    _=xs[0]; delete(a); delete(b)\n}')
        m = self.packet(head + '    delete(b); _=xs[0]; delete(a)\n}')['memory_safety']
        self.assertEqual(m['verdict'], 'unsafe', m)
        self.assertIn('allocation 2', m['trace'][-1]['message'])

    def test_map_summary_requires_stable_iteration_and_no_slot_borrow(self):
        for suffix in ('for key,v in m { m[key+1]=v }',
                       'p:=&m[7]; if p!=nil { m[1001]=3; _=p^ }'):
            with self.subTest(operation=suffix):
                program = ('package main\nmain :: proc() { m:=make(map[int]int); defer delete(m); '
                           'for i in 0..<1000 { m[i]=i }; ' + suffix + ' }')
                m = self.packet(program)['memory_safety']
                self.assertIn(m['verdict'], ('undetermined', 'unsafe'), m)
