"""Exercise the public replay path, including whole-unit, type-correct corruptions."""
from dataclasses import replace
from pathlib import Path
import shutil
import unittest

from tests import test_rust_compiler as base
from tools import verify_translation as verify
from tools.translation_sites import Mismatch, Outside, PREFIX

FIXTURES = Path(__file__).parent / 'fixtures/translation'


class Passes(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def compile(self, name):
        self.source.write_bytes((FIXTURES / (name + '.thor')).read_bytes())
        return verify.extract(base.RUST.resolve(), self.source)

    def validate(self, name, expected, rules, changes):
        unit = self.compile(name)
        pairs = unit.read()
        self.assertTrue(set(rules.split()) <= {p.rule for p in pairs})
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(name=name, flags=flags):
                r = self.invoke('rust', flags=flags)
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertEqual(r.stdout.strip(), expected)
        private = PREFIX.search(unit.odin)
        for old, new in changes:
            with self.subTest(name=name, rule=old):
                old, new = [x.replace('`', private[0] if private else '') for x in (old, new)]
                bad = unit.odin.replace(old, new, 1)
                self.assertNotEqual(bad, unit.odin)
                with self.assertRaises(Mismatch):
                    replace(unit, odin=bad).read()

    def test_expression_grammar(self):
        self.validate(
            'expressions',
            '0\n1\n2\n1 0\n2 1\n3 2\n[1, 2, 3] true false 1 3 true 8 7 V{x = 5, y = 8} ababab [1, 2, 3, 4]',
            'expr-array expr-membership expr-extrema expr-power expr-ternary expr-struct expr-repeat expr-concat loop-typed',
            [
                ('{1, 2, 3}', '{1, 3, 2}'),
                ('value=(i), values=(a)', 'value=(i), values=(s)'),
                ('element==value', 'element!=value'),
                ('max_slice(s)', 'min_slice(s)'),
                ('min_array(a)', 'max_array(a)'),
                ('power((', 'power((0)+('),
                ('((i > 0) ? (7) : (9))', '((i > 0) ? (9) : (7))'),
                ('((b).x)', '((b).y)'),
                ('<<1', '<<0'),
                ('>>1', '>>2'),
                ('{3, 4}', '{4, 3}'),
                ('(i16, 3)', '(i16, 2)'),
                ('checked_loop_index(', 'checked_loop_index(1+'),
                ('validate_loop_index(', 'skip_loop_index('),
            ],
        )

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_compiler_to_kernel(self):
        pairs = []
        for case in sorted(FIXTURES.glob('*.thor')):
            unit = self.compile(case.stem)
            sites = unit.read()
            extents = {s.extent for s in sites}
            self.assertEqual(len(extents), len(sites))
            for site in sites:
                a, b = site.extent
                self.assertTrue(0 <= a <= b <= len(unit.raw))
                if site.parent is not None:
                    self.assertIn(site.parent, extents)
                    self.assertTrue(site.parent[0] <= a and b <= site.parent[1])
            pairs.extend(sites)
        # The machine-readable catalog must never claim actual replay
        # for a rule which disappeared from this suite.
        from tools.check_semantics import read

        promised = {
            r['id']
            for r in read()
            for e in r.get('lean', [])
            if e.get('validation', {}).get('test') == self.id()
        }
        witnessed = {p.rule for p in pairs}
        self.assertTrue(promised)
        self.assertEqual(promised - witnessed, set())
        verify.replay(pairs)

    def test_set_literal_observations(self):
        self.validate(
            'sets', '1\n2\n1\n2 true true', 'collection-set eval-defer',
            [('item(2)', 'item(1)'), ('[3]', '[2]'), ('from_values', 'clone'),
             ('element_witness', 'count'), ('value=1', 'value=9'), ('!', ''),
             ('count(xs)', 'count(other)'), ('destroy(xs)', 'destroy(other)')],
        )

    def test_return_on_empty_extrema(self):
        self.validate(
            'optional_forward', '8\n7\n7\n2 true 0 false', 'optional-return expr-extrema eval-defer',
            [('min_slice', 'max_slice'), ('or_return', ''), ('or_return', 'or_else 0'),
             ('defer', ''), ('return n, true', 'return n, false')],
        )

    def test_control_grammar(self):
        self.validate(
            'control',
            '3 4 5 8 0 [4, 9]',
            'switch-skip switch-result optional-list optional-panic collection-build eval-defer',
            [
                ('case 2: case', 'case 2: return; case'),
                ('defer answer', 'answer'),
                ('if v>1', 'if v>=1'),
                ('default_value((type_of(', 'invalid_value((type_of('),
                ('v*v', 'v+v'),
                ('v0=7,v1=8', 'v0=8,v1=7'),
                ('if !', 'if '),
                (':= maybe()', ':= maybe_other()'),
                ('case : return 8', 'case : return 9'),
                ('defer delete(sq)', 'delete(sq)'),
                ('finish_slice', 'finish_array'),
            ],
        )

    def test_implicit_grammar(self):
        self.validate(
            'implicit',
            '3',
            'fn-tail',
            [
                ('return n+1', 'n+1'),
                ('int,true,true,false', 'int,false,true,false'),
                ('type_of(n)', 'type_of(x)'),
                ('Mode==3', 'Mode==0'),
            ],
        )

    def test_storage_grammar(self):
        self.validate(
            'storage',
            '[3, 0]\nitem 3',
            'fn-result format-life scope-owner',
            [
                ('defer `pure.scratch_destroy', '`pure.scratch_destroy'),
                ('`pure.promote(', '`pure.clone('),
                ('pure.clone(xs)', 'xs'),
                ('context.temp_allocator=context.allocator', 'context.temp_allocator=`pure_63_allocator'),
                ('`pure_63_result_0,`pure_63_allocator', '`pure_63_result_0,context.allocator'),
                ('`scoped.cleanup(&b', '`scoped.cleanup(&a'),
                ('`scope_allocator_59^', '`scope_allocator_47^'),
                ('defer `temporaries.destroy', '`temporaries.destroy'),
                ('`temporaries.capture', '`temporaries.borrow'),
                ('"item "', '"wrong "'),
                ('`format.buffer_owned_text', '`format.buffer_text'),
            ],
        )

    def test_resolution_grammar(self):
        self.validate(
            'resolution',
            '35',
            'names-import binding-slice binding-immutable names-scope call-query call-type',
            [
                ('`arg_1,`Result', '`arg_0,`Result'),
                ('type_of((ys[0]))', 'type_of((xs[0]))'),
                ('ys[0], up,', 'ys[0], down,'),
                ('proc{up,down}', 'proc{down,down}'),
                ('Num :: int', 'Num :: u32'),
                ('copy(b,a)', 'copy(a,b)'),
                ('static, rodata', 'static'),
                ('`import_0.print(first)', '`import_0.println(first)'),
                ('`import_0.println }', '`import_0.print }'),
                ('runtime/intrinsics"', 'runtime/other"'),
            ],
        )
        self.validate(
            'callback',
            '4',
            'fn-callback',
            [
                ('`pure.checked_callback(op)', 'op'),
                ('`pure.checked_callback(op)(n)', '`pure.checked_callback(op)(0)'),
                ('type_of(op)', 'type_of(n)'),
                ('op:proc(x:int)', 'op:proc(x:uint)'),
            ],
        )

    def test_dependent_type_witness_is_unevaluated(self):
        self.source.write_text(
            """package main
import ti "thor:intrinsics"
import "core:fmt"
T :: f64
calls: int
next :: proc()->int {calls+=1;return 3}
Box :: struct { T: int }
triple :: proc(v:int)->int {return v*3}
field :: proc(x:$T, f:$F, $R:typeid=ti.result_type_of(f(T{}.T))) -> R {
    return f(x.T)
}
invoke :: proc(x:$T, f:$F, $R:typeid=ti.result_type_of(f(T{}))) -> R {
    return f(x)
}
main :: proc(){
    v:=invoke(next(),triple)
    fmt.println(v,calls,field(Box{4},triple))
}
"""
        )
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            r = self.invoke('rust', flags=flags)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertEqual(r.stdout.strip(), '9 1 12')

    def test_phase_grammar(self):
        self.validate(
            'phase',
            '14 10 12',
            'phase-switch phase-run phase-policy',
            [
                ('(14)', '(15)'),
                ('(10)', '(5)'),
                ('c := twice(6)', 'c := 12'),
                ('((40 when', '((41 when'),
                ('case 1:', 'case 2:'),
                ('procedure_of(twice(5))', 'procedure_of(twice(6))'),
                ('(2) == (1)', '(2) != (1)'),
            ],
        )
        self.validate(
            'materialize',
            '[[17], [8]]',
            'phase-run',
            [
                ('(7)\n', '(8)\n'),
                ('allocate_slice(`Result,2', 'allocate_slice(`Result,1'),
                (
                    '`materialized_236_1[1]=`materialized_236_3',
                    '`materialized_236_1[1]=`materialized_236_2',
                ),
                ('`materialized_236_3[0]', '`materialized_236_2[0]'),
                ('return `materialized_236_1', 'return nil'),
                ('procedure_of(rows_for(7))', 'procedure_of(rows_for(2))'),
            ],
        )

    def test_policy_reuse(self):
        original = (FIXTURES / 'phase.thor').read_text()
        cache = self.root / 'shared'
        old = None
        for mode, factor in [
            ('normal', 2),
            ('required', 2),
            ('aggressive', 2),
            ('override', 2),
            ('normal', 3),
            ('normal', 2),
        ]:
            with self.subTest(mode=mode, factor=factor):
                self.source.write_text(original.replace('n*2', 'n*' + str(factor)))
                unit = verify.extract(base.RUST.resolve(), self.source, mode=mode, cache=cache)
                warm = verify.extract(base.RUST.resolve(), self.source, mode=mode, cache=cache)
                self.assertEqual(unit.odin, warm.odin)
                self.assertEqual(unit.read(), warm.read())
                self.assertEqual('b := twice(5)' in unit.odin, mode == 'required')
                self.assertEqual('c := twice(6)' in unit.odin, mode != 'override')
                if old is not None and old.odin != unit.odin:
                    with self.assertRaises(Mismatch):
                        replace(unit, odin=old.odin).read()
                old = unit
                r = self.invoke('rust', flags=['--comptime=' + mode])
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertEqual(r.stdout.strip(), f'{7*factor} {5*factor} {6*factor}')

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_kernel_refuses_mispaired_sites(self):
        cases = [
            ('ThorExpr', '.ternary 1 2 3', '.branch 1 3 2'),
            ('ThorExpr', '.args (.extreme true true) [1]', '.call [1] (.extreme true false)'),
            ('ThorControl', '.deferred 7 [1,2]', '.run [1,2] 7'),
            ('ThorStorage', '.owner 1 3', '.register 3 1 2'),
            (
                'ThorResolve',
                '.app 1 (.base 1) false [(.mk 4 (.base 1) (.base 2) false)]',
                '.specialized 1 4 1 1',
            ),
            (
                'ThorResolve',
                '.app 1 (.base 1) true [(.mk 4 (.base 1) (.base 1) false)]',
                '.specialized 1 4 1 1',
            ),
            (
                'ThorPhase',
                '.scalar (.mk .normal .optional true true true false) (.literal 3) 2 0',
                '.literal 6',
            ),
            ('ThorPhase', '.nested 7 [0,1]', '.blocks [7,7]'),
        ]
        with verify.kernel(verify.MODELS) as (lean, script):
            # Every entry must be well typed. Check the actual negative
            # decision, so syntax or elaboration failures cannot count.
            statements = []
            for model, src, dst in cases:
                target = f'({dst})'
                if model == 'ThorResolve':
                    target = 'some ' + target
                statements.append(f'example : {model}.lower ({src}) ≠ {target} := by decide +kernel')
            script.write_text('import ThorPhase\n' + '\n'.join(statements) + '\n')
            lean(str(script))

    def test_composed_sites(self):
        # Native named results are snapshotted before the outermost defer.
        self.validate(
            'exits',
            '352 132 2',
            'fn-tail expr-ternary eval-defer expr-membership',
            [
                ('continue outer', 'break outer'),
                ('break outer', 'break'),
                ('j==1 &&', 'j==1 ||'),
                ('defer total += 1000', 'total += 1000'),
                ('total += 100\n', 'total += 10\n'),
                ('return ((n>0)', 'return ((n<0)'),
            ],
        )
        self.validate(
            'tail_switch',
            '1',
            'fn-tail switch-compare',
            [
                ('return `switch_', '`switch_'),
                (' < (10)', ' <= (10)'),
                ('return 1', 'return 0'),
                ('defer `pure.scratch_destroy', '`pure.scratch_destroy'),
            ],
        )
        self.validate(
            'default',
            '3 7',
            'call-default expr-ternary',
            [
                ('x<y', 'x>y'),
                ('less=`default_', 'less=`other_'),
                ('7,3,bigger', '7,3'),
                ('less(a,b)', 'less(b,a)'),
            ],
        )

    def test_replay_boundary(self):
        unit = self.compile('resolution')
        reader = verify.Reader(unit.raw, unit.packet, unit.odin, unit.path)
        # Equal counts alone must not let an operation replace another.
        call = next(b for b, (name, _) in reader.rules.items() if name == 'specialize')
        self.assertIn(call, reader.rules)
        sites = reader.read()
        app = next(s for s in sites if s.rule == 'call-query')
        self.assertEqual(app.extent, call)
        self.assertEqual(next(s for s in sites if s.extent == app.parent).rule, 'binding-immutable')
        with self.assertRaises(Mismatch):
            reader.active_site = call
            reader.certify(app)
        # Failing closed on unmodeled inputs is distinct from accepting a
        # syntactically correct but different transformation.
        with self.assertRaises(Outside):
            replace(unit, raw=unit.raw.replace('#mut', '#abc')).read()
        bad = replace(unit, odin=unit.odin + '\nextra :: proc(){}\n')
        with self.assertRaises(Mismatch):
            bad.read()

    def test_integer_widths_and_empty_extrema(self):
        statements = []
        expected = []
        for signed in (False, True):
            for width in (8, 16, 32, 64, 128):
                ty = ('i' if signed else 'u') + str(width)
                mask = 1 << width
                x = mask // (2 if signed else 1) - 6
                exponent = 3
                bits = pow(x, exponent, mask)
                value = bits - mask if signed and bits >= mask // 2 else bits
                statements.extend([
                    f'x{ty}: {ty} = {x}',
                    f'y{ty}: {ty} = {exponent}',
                    f'p{ty} := x{ty} ** y{ty}',
                    f'fmt.println(p{ty})',
                ])
                expected.append(str(value))
        statements.extend(['view: []int', 'v, ok := min(..view)', 'fmt.println(v,ok)',
                           'z := [1]int{0}', 's := z[:]', 'a, found := max(..s)',
                           'fmt.println(a,found,max(**z))'])
        expected.extend(['0 false', '0 true 0'])
        self.source.write_text('package main\nimport "core:fmt"\nmain :: proc(){\n' +
                               '\n'.join(statements) + '\n}\n')
        pairs = verify.extract(base.RUST.resolve(), self.source).read()
        self.assertEqual([s.rule for s in pairs], ['expr-power'] * 10 + ['expr-extrema'] * 3)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            r = self.invoke('rust', flags=flags)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertEqual(r.stdout.splitlines(), expected)
