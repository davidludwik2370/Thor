"""Core 8.1c. Check source-derived local types, sites and scope boundaries."""
import itertools
import json
import unittest

from tests import test_rust_compiler as base, test_translation_frontend as front
from tools.check_vet_source import kernel

# Probe both operand orders. No expected type is supplied to an initializer.
KINDS = [('1', 'int'), ('2.5', 'f64'), ('3i', 'complex128'), ('4j', 'quaternion256')]
NUMBERS = [(f'{x} + {y}', KINDS[max(i, j)][1])
           for (i, (x, _)), (j, (y, _)) in itertools.product(enumerate(KINDS), repeat=2)]
NUMBERS += [('1.0i', 'complex128'), ('3k', 'quaternion256'), ('1 + 2.5 * 3', 'f64'),
            ('1 + i16(2)', 'i16'), ('1 << byte(2)', 'int'), ('1.0 >> byte(1)', 'f64'),
            ('1 / 2.0', 'f64'), ('0h3c00', 'f64'), ('(2 + 1i) * 2', 'complex128')]


class Typing(unittest.TestCase):
    def test_kernel(self):
        cases = ['open LocalTypingTests ThorLocalTyping']
        for expr, typ in NUMBERS:
            code = json.dumps(f'v := {expr};')
            cases.append(f'example : slots {code} = some [(("v",0),atom "{typ}")] := by decide +kernel')
        with kernel(front.modules('ThorLocalTyping')) as (lean, script):
            fixture = (base.ROOT/'tests/translation_local_typing.lean').read_text(encoding='utf8')
            script.write_text(fixture + '\n'.join(cases) + '\n', encoding='utf8')
            lean(str(script))


class Native(unittest.TestCase):
    setUpClass = classmethod(front.Frontend.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    observe = front.Frontend.observe

    def run_modes(self, source):
        self.source.write_bytes(source.encode())
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', flags=flags, directory=True)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def test_numeric_defaults(self):
        # Also test native forms beyond the closed 8.1b expression grammar.
        cases = NUMBERS + [('1 + \'a\'', 'rune'), ('3 if true else 1.0', 'f64'),
                           ('4.0 if false else 1', 'f64'), ('1 << u8(2)', 'int')]
        body = '\n'.join(f'    v{i} := {expr}\n'
                         f'    if type_of(v{i}) != {ty} {{ panic("type {i}") }}'
                         for i, (expr, ty) in enumerate(cases))
        source = f'package main\nmain :: proc() {{\n{body}\n}}\n'
        refs = self.observe(source)
        for i, (expr, typ) in enumerate(cases):
            with self.subTest(expr=expr):
                site = source.index(f'v{i} :=')
                links = [(s[0], t) for _, name, s, t in refs if name == f'v{i}']
                self.assertEqual(links, [(site, typ)] * 2)
        self.run_modes(source)

    def test_shadowed_group(self):
        for op in (':=', ':>'):
            source = f'''package main
main :: proc() {{
    x := true
    {{ /* π */
        x, y {op} 2, x
        if x != 2 || !y {{ panic("group") }}
    }}
    if !x {{ panic("outer") }}
}}
'''
            for sep in ('\n', '\r\n'):
                with self.subTest(op=op, separator=sep):
                    program = source.replace('\n', sep)
                    refs = self.observe(program)
                    raw = program.encode()
                    outer, inner = raw.index(b'x :='), raw.index(b'x, y')
                    xs = [(s[0], t) for _, name, s, t in refs if name == 'x']
                    self.assertEqual(xs, [(outer, 'bool'), (inner, 'int'), (outer, 'bool'),
                                          (inner, 'int'), (outer, 'bool')])
            self.run_modes(source)

    def test_results_and_annotations(self):
        self.run_modes('''package main
pair :: proc() -> (string, bool) { return "a", true }
main :: proc() {
    a, b: i16
    a, b = 3, 5
    c, d: i16 > a, b
    if type_of(c) != i16 || d != 5 { panic("explicit") }
    p := pair
    _, ok, z := p(), c
    if !ok || z != a || type_of(z) != i16 { panic("call") }
    table: map[int]string
    v, found :> table[1]
    one, two := table[1], 2
    if found || one != v || type_of(two) != int { panic("lookup") }
    _, x, _ := 1, true, 3
    if !x { panic("discard") }
    { i16: i16 = 7
      if i16 != 7 { panic("type shadow") } }
}
''')

    def test_rejection_boundary(self):
        for code, reason in (
            ('a,b:=1,a', 'Undeclared name'),
            ('a,a:=1,2', 'Redeclaration'),
            ('a:=1; a,b:=2,3', 'Redeclaration'),
            ('_,_:=1,2', 'No new declarations'),
            ('_,_:>1,2', 'No new declarations'),
            ('_:int', 'No new declarations'),
            ('a,_: int = 1,true', 'Cannot convert'),
            ('a,_:=1,nil', 'untyped nil'),
            ('a,b:int=1', 'count mismatch'),
            ('a:i16=1; b:int=a', 'Cannot assign'),
            ('i16:=3; b:i16=4', 'not a type'),
            ('{a:=1}; b:=a', 'Undeclared name'),
        ):
            with self.subTest(code=code):
                self.source.write_text('package main\nmain :: proc(){' + code + '}\n')
                run = self.invoke('rust', 'check', directory=True)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn(reason, run.stdout + run.stderr)
