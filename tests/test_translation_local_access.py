"""Core 8.1d. Exercise the source, permission rules and shipping diagnostics."""
import json
import unittest

from tests import test_rust_compiler as base, test_tls as tls, test_translation_frontend as front
from tools.check_vet_source import kernel


# Both readers receive the same declaration and target. The expected
# answer is independent of either reader. All targets below are int places.
def projection_cases():
    for op in (':>', ':='):
        mutable = op == ':='
        for source, target, writable in (
            ('rows', 'v[0].count', mutable),
            ('rows', 'v[0].items[0]', mutable),
            ('rows', 'v[0].next^.count', True),
            ('w', 'v[0]', mutable),
            ('p', 'v^.count', True),
            ('d', 'v[0].count', True),
            ('rs[0]', 'v.count', mutable),
            ('rs[0]', 'v.items[0]', False),
            ('xs[0]', 'v', mutable),
        ):
            for use in ('write', 'address'):
                yield f'v {op} {source};', target, use, writable


def kernel_examples():
    fixture = (base.ROOT / 'tests/translation_local_access.lean').read_text(encoding='utf8')
    checks = ['open LocalAccessTests']
    for decl, target, use, writable in projection_cases():
        checks.append(f'example : exprAccess {json.dumps(decl)} {json.dumps(target)} .{use} = '
                      f'some {json.dumps(writable)} := by decide +kernel')
    return fixture + '\n'.join(checks) + '\n'


class Kernel(unittest.TestCase):
    def test_access(self):
        with kernel(front.modules('ThorLocalAccess')) as (lean, script):
            script.write_text(kernel_examples(), encoding='utf8')
            lean(str(script))


PRELUDE = '''package main
Row :: struct {count: int, items: []int}
Choice :: union {int, bool}
'''
START = '''source :> Row{1, []int{7}}
b := source
c := Row{2, []int{8}}
'''
MODES = ([], ['-disable-assert'], base.UNCHECKED)


def program(body, helpers=''):
    return PRELUDE + helpers + '\nmain :: proc() {\n' + body + '\n}\n'


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def run_modes(self, code):
        self.source.write_text(code)
        for flags in MODES:
            with self.subTest(flags=flags):
                run = self.invoke('rust', flags=flags, directory=True)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def denied(self, code, message='read-only slice', *, all_modes=False, site=None):
        self.source.write_text(code)
        for flags in MODES if all_modes else ([],):
            with self.subTest(code=code, flags=flags):
                build = self.invoke('rust', 'build', flags=[*flags, '-json-errors'], directory=True)
                self.assertNotEqual(build.returncode, 0, build.stdout + build.stderr)
                matches = [e for e in json.loads(build.stderr)['errors']
                           if message in str(e['msgs']).lower()]
                self.assertTrue(matches, build.stderr)
                if site:
                    line = code[:code.rindex(site)].count('\n') + 1
                    self.assertTrue(any(e['pos']['file'] == str(self.source)
                                        and e['pos']['line'] == line for e in matches), matches)

    def test_discard_uses_positions_and_evaluates_once(self):
        self.run_modes(program('''data := [2]int{1,2}
view :> data[:]
calls := 0
_, a := observe(view, &calls), 1
b, _ := 2, observe(view, &calls)
_, c, _ := view, 3, view
_, d := pair(view)
_, e: []int = view, data[:]
f, _ := 4, view[:]
e[0] = 5
if a+b+c+d+f != 14 || calls != 2 || view[0] != 5 { panic("discard or backing") }''',
            '''observe :: proc(x: []int, n: ^int) -> []int { n^ += 1; return x }
pair :: proc(x: []int) -> ([]int, int) { return x, 4 }
'''))

    def test_blank_never_hides_named_alias_or_initializer_write(self):
        for decl in ('x, _ := view, 2', '_, x := 2, view', '_, x := view, view',
                     '_, x: []int = view, view', '_, x := change(view), 1'):
            self.denied(program('view :> []int{1}\n' + decl + '\n_ = x',
                                'change :: proc(x: []int) -> int { x[0] = 2; return 0 }\n'),
                        all_modes=True, site=decl)

    def test_projection_matrix(self):
        # Only check these programs. Their zero-initialized pointers and
        # dynamic arrays deliberately do not carry runtime backing.
        inputs = '''package main
Row :: struct {count: int, items: []int, next: ^Row}
main :: proc() {
    rows: [3]Row
    rs :> rows[:]
    w := []int{1}
    xs :> w
    p: ^Row
    d: [dynamic]Row
'''
        for decl, target, use, writable in projection_cases():
            with self.subTest(decl=decl, target=target, use=use):
                operation = target + ' = 3' if use == 'write' else '_ = &' + target
                self.source.write_text(inputs + decl + '\n' + operation + '\n}\n')
                check = self.invoke('rust', 'check', directory=True)
                self.assertEqual(check.returncode, 0 if writable else 1, check.stdout + check.stderr)
                if not writable:
                    self.assertRegex(check.stderr, 'immutable|read-only slice')
                    self.assertIn(operation, check.stderr)

    def test_direct_and_projected_writes(self):
        for mark in (':>', ': Row >'):
            for op in ('a = b', '(b).count = 0', 'b.count += 3', 'a.items = nil',
                       '_ = &b.count', 'a, b = b, a'):
                self.denied(program(f'a, b {mark} Row{{}}, Row{{}}\n{op}'), 'immutable', site=op)
        for op in ('v[0].items[0] = 9', '_ = &v[0].items[0]', '_ = raw_data(v[0].items)',
                   'for &x in v[0].items { x += 1 }', 'change(v[0].items)'):
            self.denied(program('v :> [1]Row{{1, []int{4}}}\n' + op,
                                'change :: proc(#mut x: []int) { x[0] += 1 }\n'), site=op)

    def test_distinct_headers_with_identical_names(self):
        for side in (True, False):
            for shadow in (True, False):
                arms = ['b.items = make([]int,1)', 'b.items = make([]int,2)']
                arms[int(side)] = ('b := c; ' if shadow else 'c := b; ') + arms[int(side)]
                if not shadow:
                    arms[int(side)] = arms[int(side)].replace('b.items', 'c.items')
                code = program(START + f'flag := true\nif flag {{ {arms[0]} }} else {{ {arms[1]} }}'
                               '\nb.items[0] = 9')
                self.denied(code, all_modes=True, site='b.items[0]')

    def test_nested_array_freezes_reach_the_actual_record(self):
        for init, path in (('[1]Row{{1, []int{4}}}', '[0]'),
                           ('[1]Row{Row{items=[]int{4}}}', '.x'),
                           ('[2][1]Row{}', '[1][0]'),
                           ('Outer{}', '.rows[0]'),
                           ('Distinct{}', '[0]')):
            for copy in (False, True):
                helpers = 'Outer :: struct {rows: [2]Row}\nDistinct :: distinct [2]Row\n'
                dest = 'r' if copy else 'v' + path
                body = f'v :> {init}\n'
                if copy:
                    body += 'r := v' + path + '\nr.count = 3\n'
                body += dest + '.items[0] = 9'
                self.denied(program(body, helpers), site=dest + '.items[0]', all_modes=True)

    def test_components_share_no_definite_replacement(self):
        for left, right in (('x', 'y'), ('g', 'r'), ('x', '[1]'), ('[0]', 'y')):
            def component(name):
                return 'a' + ('' if name.startswith('[') else '.') + name
            write = component(right) + '.items[0] = 1'
            body = ('x :> Row{1, []int{1}}\na := [2]Row{x,x}\n'
                    + component(left) + '.items = []int{2}\n' + write)
            self.denied(program(body), site=write, all_modes=True)

    def test_array_inline_copy_keeps_original_alias_writable(self):
        self.run_modes(program('''data := [1]int{3}
orig := [2]Row{{1, data[:]}, {2, data[:]}}
view :> orig
local := view
local[0].count = 8
orig[0].items[0] = 6
r := view.y
r.items = []int{2}
r.items[0] = 7
if view[0].count != 1 || view[1].items[0] != 6 || r.items[0] != 7 {
    panic("inline and shared fields")
}
'''))

    def test_type_switch_keeps_other_case_and_post_switch_restrictions(self):
        for write in ('b.items[0] = 9', '_ = &b.items[0]'):
            for location in ('inside', 'after'):
                other = write if location == 'inside' else '_ = k'
                after = write if location == 'after' else ''
                code = program(START + 'd := Choice(true)\n'
                               'switch k in d {\ncase int: b.items = []int{3}\n'
                               f'case bool: {other}\n}}\n{after}')
                self.denied(code, all_modes=True, site=write)

    def test_definite_replacement_in_both_arms(self):
        self.run_modes(program(START + '''flag := b.count == 1
if flag { (b.items) = make([]int, 2) } else { b.items = make([]int, 1) }
defer delete(b.items)
b.items[0] = 12
if source.items[0] != 7 || b.items[0] != 12 { panic("replacement") }
'''))

    def test_parallel_values_follow_the_original_owner(self):
        for swap in ('b, c = c, b', 'c, b = b, c'):
            with self.subTest(swap=swap):
                self.run_modes(program(START + swap + '''
b.items[0] = 3
c.count = 4
if c.items[0] != 7 || source.count != 1 || b.items[0] != 3 { panic("swap") }'''))
                self.denied(program(START + swap + '\nc.items[0] = 3'),
                            all_modes=True, site='c.items[0]')

    def test_replacement_keeps_prior_copies_separate(self):
        for update in ('b = c', 'b.items = c.items', '(b).items = c.items', '(b.items) = c.items'):
            with self.subTest(update=update):
                code = START + 'prior := b\n' + update + '\n'
                self.run_modes(program(code + '''b.items[0] = 5
if prior.items[0] != 7 || c.items[0] != 5 { panic("old reference") }'''))
                self.denied(program(code + 'prior.items[0] = 9'), site='prior.items[0]')

    def test_backedges_and_deferred_writes_are_not_strong_replacements(self):
        for body in ('for i in 0..<2 { c.items[0] += i; c = b }',
                     'i := 0; for i < 2 { c.items[0] += i; c = b; i += 1 }',
                     'defer b.items = make([]int, 2)\nb.items[0] = 9'):
            self.denied(program(START + body), all_modes=True)

    def test_native_reference_boundaries(self):
        self.run_modes(program('''data := [2]int{3, 4}
row := Row{1, data[:]}
p :> &row
p.count = 4
p^.items[0] = 8
items :> [1]^Row{&row}
items[0]^.count = 5
d := make([dynamic]int,1)
defer delete(d)
other :> d
other[0] = 3
m := make(map[int]int,8)
defer delete(m)
m[0] = 6
view :> m
copy := view
copy[0] = 7
if data[0] != 8 || row.count != 5 || d[0] != 3 || m[0] != 7 { panic("native paths") }
'''))
        for code in ('m :> make(map[int]int)\nm[0] = 1', 'x := 0\np :> &x\np = nil',
                     'd :> make([dynamic]int,1)\nd = nil'):
            self.denied(program(code), 'immutable')


class Editor(unittest.TestCase):
    setUpClass = classmethod(tls.TLSTests.setUpClass.__func__)
    open = tls.TLSTests.open
    position = staticmethod(tls.TLSTests.position)

    def test_branch_diagnostic_and_unsaved_blank_recovery(self):
        code = program(START + '''flag := false
if flag { b.items = make([]int,1) } else { b := c; b.items = make([]int,2) }
/* 🌿 */ b.items[0] = 9''')
        client, path = self.open(code)
        errors = client.diagnostic(path.as_uri(), contains='read-only slice')
        at = self.position(code, 'b.items[0] = 9', 0)
        self.assertTrue(any(e['range']['start'] == at and 'read-only slice' in e['message']
                            for e in errors), errors)
        safe = code.replace('b.items[0] = 9', '_, n := b.items, 3; _ = n')
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': path.as_uri(), 'version': 2},
                                               'contentChanges': [{'text': safe}]})
        client.diagnostic(path.as_uri(), empty=True)
        self.assertEqual(path.read_text(), code)
