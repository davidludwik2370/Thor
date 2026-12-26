"""Core 8.3. Exercise ordered expressions from local source to observable effects."""
import os
import struct
import subprocess
import unittest

from tests import test_rust_compiler as base, test_translation_local_native as native
from tests import test_translation_local_history as history
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel


def integer_types():
    for width in (8, 16, 32, 64, 128):
        for signed in (True, False):
            stem = ('i' if signed else 'u') + str(width)
            for suffix in ('', 'be', 'le') if width > 8 else ('',):
                yield stem + suffix, width, signed


def proof_cases():
    """Python supplies the boundary and representation oracles for Lean."""
    yield 'open ExprTests'
    for word in (32, 64):
        types = [('int', word, True), ('uint', word, False), ('uintptr', word, False),
                 ('byte', 8, False), ('rune', 32, True), *integer_types()]
        for name, width, signed in types:
            ty = f'(atom "{name}")'
            lo = -(1 << (width - 1)) if signed else 0
            hi = lo + (1 << width) - 1
            for value in (lo - 1, lo, hi, hi + 1):
                a = f'ThorExpressionSlots.convert true .w{word} {ty} (n ({value}) intLiteral)'
                answer = f'some (n ({value}) {ty})' if lo <= value <= hi else 'none'
                yield f'example : {a} = {answer} := by decide +kernel'
                if not lo <= value <= hi:
                    bits = (value - lo) % (1 << width) + lo
                    yield (f'example : ((width .w{word} {ty}).map (fun m => '
                           f'ThorScalarOps.store m.machine ({value}))) = some ({bits}) := by decide +kernel')
    for width, code, p in [(16, 'e', 11), (32, 'f', 24), (64, 'd', 53)]:
        for sign, num, exponent in [(False, 0, 0), (True, 0, 0), (True, 3, -1),
                                    (False, 2**p+1, 0), (False, 2**p+3, 0),
                                    (False, 1, {16: -24, 32: -149, 64: -1074}[width]),
                                    (False, 1, -25), (False, 1, 16)]:
            try:
                raw = struct.pack('>' + code, (-1 if sign else 1) * float(num) * (2.0**exponent))
            except OverflowError:
                raw = struct.pack('>' + code, float('inf'))
            bits = int.from_bytes(raw, 'big')
            op = f'.rounded (atom "f{width}") {str(sign).lower()} {num} ({exponent})'
            yield f'example : result ({op}) [] = some [[{bits}]] := by decide +kernel'
        yield (f'example : result (.fpow (atom "f{width}")) [[5],[2]] = '
               f'some [[{width + 12}]] := by decide +kernel')
    for left, right in [(-7, -3), (-7, 3), (7, -3), (7, 3), (0, 1), (127, 7), (-128, 2)]:
        quotient = int(left/right)
        cases = dict(add=left+right, sub=left-right, mul=left*right, div=quotient,
                     rem=left-quotient*right, mod=left % right, band=left & right,
                     bor=left | right, xor=left ^ right, clear=left & ~right)
        for kind, want in cases.items():
            signed = (want + 128) % 256 - 128
            yield (f'example : result (.binary i8 i8 .{kind}) [[{left}],[{right}]] = '
                   f'some [[{signed}]] := by decide +kernel')
    for v in (-7, 7):
        for count in (0, 1, 7, 8, 255):
            for op, result in [('left', v << count), ('right', v >> count)]:
                yield (f'example : result (.binary i8 u8 .{op}) [[{v}],[{count}]] = '
                       f'some [[{(result + 128) % 256 - 128}]] := by decide +kernel')


HEADER = ('calculate :: proc(n: int) -> int { return n+1 }\n'
          'maybe :: proc(n: int) -> (int, bool) { return n, n == 7 }\n')
BEFORE = ' storage := []int{3,7,12,17}\n items := storage[1:3]\n '
START = 'package main\n' + HEADER + 'main :: proc() {\n' + BEFORE


def expressions():
    yield 'x :> calculate(items[-1]) + items[0]', [('x', 20)]
    yield 'x := calculate(items[-1]) ** 2', [('x', 169)]
    yield 'x := -(items[0] ** 2) + 1', [('x', -48)]
    yield 'x :> (items[0] &~ 3) | 1', [('x', 5)]
    yield 'x :> (items[0] << 2) >> 1', [('x', 14)]
    yield 'x := items[0] in 7..=7', [('x', 1)]
    yield 'x := items[1] not_in items[0]..<12', [('x', 1)]
    yield 'x := items[0] < 9 ? items[1] : items[4]', [('x', 12)]
    yield 'x := 42 if items[0] != 0 else items[3]', [('x', 42)]
    yield 'x :> items[0] == 7 && calculate(items[1]) == 13', [('x', 1)]
    yield 'x :> items[0] == 7 || items[4] == 0', [('x', 1)]
    yield 'x := !(items[0] < 0) && items[-1] > 10', [('x', 1)]
    yield 'x := maybe(items[0]) or_else items[1]', [('x', 7)]
    yield 'x := maybe(items[1]) or_else calculate(items[0])', [('x', 8)]
    yield 'x, _, y := items[-1]+1, items[0], items[1]%5', [('x', 13), ('y', 2)]


class Native(unittest.TestCase):
    setUpClass = classmethod(native.Native.setUpClass.__func__)
    setUp = native.Native.setUp
    invoke = native.Native.invoke
    observe = native.Native.observe
    profile = history.Native.profile
    delivered = history.Native.delivered

    def packets(self):
        extra = (f'[("calculate",(unit,{START.index("calculate")}),.function [int] [int]),'
                 f'("items",localSymbol unit {START.index("items")} slice),'
                 f'("maybe",(unit,{START.index("maybe")}),.function [int] [int,boolean])]')
        yield 'open LocalNativeTests ThorLocalNative ExprDecls ThorLocalTyping'
        for decl, expected in expressions():
            check, actual, _ = self.observe(decl, HEADER, BEFORE, extra, '[]', '')
            expr = 'replayExpr ' + check.removeprefix('check ')
            yield f'-- {decl}'
            yield f'example : {expr} {actual} {native.tuples(expected)} = true := by decide +kernel'
            if decl == 'x := calculate(items[-1]) ** 2':
                source = START + decl
                site = f'({source.index("calculate(items")},{source.index("calculate ::")})'
                self.assertIn(site, actual)
                bad = actual.replace(site, '(0,0)', 1)
                yield f'example : {expr} {bad} {native.tuples(expected)} = false := by decide +kernel'

    def test_kernel_and_native_packets(self):
        main = base.ROOT/'tests/translation_expressions.lean'
        cases = [main.read_text(encoding='utf8'), *proof_cases(), *self.packets()]
        with kernel(tuple(modules('ThorExpressionSlots'))) as (lean, script):
            for module in ('translation_local_native', 'translation_composition_local'):
                lean('-R', 'tests', '-o', str(script.with_name(module+'.olean')),
                     'tests/'+module+'.lean')
            script.write_text('\n'.join(cases)+'\n', encoding='utf8')
            lean(str(script))


    def check_modes(self, program, expected):
        self.source.write_text(program, encoding='utf8')
        for flags in MODES:
            with self.subTest(flags=flags):
                text, _ = self.profile('run', flags)
                self.assertEqual(text.strip(), expected)
                cold, _ = self.delivered([*flags, '--no-cache'])
                warm, _ = self.delivered(flags)
                self.assertEqual(warm, cold)

    def test_operands_in_declarations(self):
        for decl, expected in expressions():
            with self.subTest(decl=decl):
                guards = []
                for name, n in expected:
                    val = ('true' if n else 'false') if any(op in decl for op in ('&&', '||', ' in ', ' not_in ')) else str(n)
                    guards.append(f'{name} != {val}')
                test = ' || '.join(guards)
                source = START + decl + '\n if ' + test + ' { panic("result") }\n}\n'
                self.source.write_text(source, encoding='utf8')
                for flags in MODES:
                    self.profile('run', flags)

    def test_implicit_and_explicit_conversion(self):
        self.check_modes(CONVERSION, '-128 36 -128 2 -1 -1 -4 1\n255 255 32767 -32768 9223372036854775807')

    def test_widths_all_native(self):
        # Run the same arithmetic through ordinary Odin as an independent
        # comparison, using multiplication instead of Thor's power operator.
        lines = ['package main', 'import "core:fmt"', 'main :: proc() {']
        expected = []
        for name, width, signed in integer_types():
            top = (1 << (width - int(signed))) - 1
            lo = -(1 << (width-1)) if signed else 0
            lines.append(f'{{ a:{name}={top}; b:{name}=1; fmt.println(a+b, a ** 2) }}')
            expected.append(f'{lo} 1')
        lines.append('}')
        source = '\n'.join(lines)
        oracle = self.root/'widths.odin'
        oracle.write_text(source.replace('a ** 2', 'a*a'), encoding='utf8')
        for flags in MODES:
            odin = subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'run', str(oracle),
                                   '-file', '-thread-count:1', *flags], cwd=self.root,
                                  capture_output=True, text=True, timeout=60)
            self.assertEqual(odin.returncode, 0, odin.stderr)
            self.assertEqual(odin.stdout.strip(), '\n'.join(expected))
        self.check_modes(source, '\n'.join(expected))

    def test_lazy_and_eager_order(self):
        self.check_modes(ORDER, '512 232\ntrue false 7 12\n42 17 4 56\ntrue 123')

    def test_generated_short_circuit_table(self):
        code = [ORDER.split('main ::')[0], 'main :: proc() {']
        # Repeat all truth assignments under both nesting shapes. Each
        # event changes the trace, even when the result is unchanged.
        for a in (False, True):
            for b in (False, True):
                for c in (False, True):
                    for i in ('&&', '||'):
                        for j in ('&&', '||'):
                            for left in (False, True):
                                events = []

                                def mark(k, v):
                                    events.append(str(k))
                                    return v

                                def apply(op, v, rest):
                                    if op == '&&':
                                        return v and rest()
                                    return v or rest()

                                x, y, z = [f'flag({k},{str(v).lower()})'
                                           for k, v in enumerate((a, b, c), 1)]
                                if left:
                                    expr = f'({x} {i} {y}) {j} {z}'
                                    value = apply(i, mark(1, a), lambda: mark(2, b))
                                    value = apply(j, value, lambda: mark(3, c))
                                else:
                                    expr = f'{x} {i} ({y} {j} {z})'
                                    value = apply(i, mark(1, a),
                                                  lambda: apply(j, mark(2, b), lambda: mark(3, c)))
                                code.append('{ order = 0')
                                code.append(f'answer :> {expr}')
                                code.append(f'if answer != {str(value).lower()} || order != '
                                            + ''.join(events) + ' { panic("trace") } }')
        code.extend(['fmt.println("ok")', '}'])
        self.check_modes('\n'.join(code), 'ok')

    def test_native_float_and_nominal(self):
        self.check_modes(FLOAT, '0.125 0.125 0.125 2048 16777216 36')

    def test_ordered_recovery_and_early_exit(self):
        self.check_modes(RECOVERY, '3 4 1\n7 8 123\n4 1\n8 13\nfalse 1\ntrue 14')

    def test_packed_results_and_constants(self):
        self.check_modes(AGGREGATES, 'abab ababab 5 1 4 3 9 true 0 false')

    def test_bad_literals_and_mixed_types(self):
        for expr, match in [('x: u8 = 256', '256'), ('x: u8 = 2 ** 8', '256'),
                            ('x: u8 = -1', '-1'), ('x: i8 = -129', '-129'),
                            ('x := a ** 128', '128'),
                            ('x := "abc" * -1', 'nonnegative'),
                            ('x := "ab" * (1<<30)', '16 MiB'),
                            ('x := a + u8(1)', 'mismatch'),
                            ('x := (a > 0) && a', 'bool')]:
            text = 'package main\nmain :: proc(){\n a:i8 = 2\n _ = a\n ' + expr + '\n _ = x\n}\n'
            self.source.write_text(text, encoding='utf8')
            for flags in MODES:
                with self.subTest(expr=expr, flags=flags):
                    proc = self.invoke('rust', 'build', flags=flags, directory=True)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn(match.lower(), proc.stderr.lower())
                    self.assertIn('main.thor(5:', proc.stderr)


CONVERSION = '''package main
import "core:fmt"
main :: proc() {
    a:i8 = 2
    b:u8 = 250
    x:i8 = -7
    y:i8 = -3
    z:i8 = 3
    c:u8 = 8
    fmt.println(a ** 7, b ** 2, i8(128+int(b)-250), x/y, x%y, x%%y, x>>u8(1), x&~i8(-2))
    mask:u8 = 2 ** 8 - 1
    other:u8 = 0xff
    first, last : i16 > 32_767, -32_768
    u := u64(1)
    fmt.println(mask, other, first, last, (u<<63)-1)
    if x >> c != -1 || x << c != 0 || x %% z != 2 { panic("width") }
}
'''

ORDER = '''package main
import "core:fmt"
order: int
mark :: proc(x:int) -> int { order = 10*order+x; return x }
flag :: proc(x:int, b:bool) -> bool { _ = mark(x); return b }
main :: proc() {
    value :> mark(2) ** mark(3) ** mark(2)
    fmt.println(value, order)
    order = 0
    l := flag(1,true) || flag(9,false)
    r := flag(2,false) && flag(8,true)
    x := 7 if l else mark(9)
    fmt.println(l,r,x,order)
    order = 0
    y := flag(4,false) ? mark(1) : 42
    first := order
    order = 0
    z := mark(5) + mark(6)*2
    fmt.println(y,z,first,order)
    order = 0
    within := mark(1) in mark(2)..=mark(3)
    fmt.println(!within,order)
}
'''

RECOVERY = '''package main
import "core:fmt"
order: int
mark :: proc(x:int) -> int { order = 10*order+x; return x }
pair :: proc(ok:bool) -> (int,int,bool) { _ = mark(1); return 3,4,ok }
early :: proc(ok:bool) -> bool {
    a,b := pair(ok) or_return
    _ = mark(b)
    return a == 3
}
main :: proc() {
    a,b :> pair(true) or_else (mark(2)+5,mark(3)+5)
    fmt.println(a,b,order)
    order = 0
    c,d :> pair(false) or_else (mark(2)+5,mark(3)+5)
    fmt.println(c,d,order)
    order = 0
    _,e := pair(true) or_else (_,mark(3)+5)
    fmt.println(e,order)
    order = 0
    _,f := pair(false) or_else (_,mark(3)+5)
    fmt.println(f,order)
    order = 0
    p := early(false)
    fmt.println(p,order)
    order = 0
    q := early(true)
    fmt.println(q,order)
}
'''

AGGREGATES = '''package main
import "core:fmt"
A :: [1,4]
B :: [3,9,5]
C :: A ++ B
main :: proc() {
    storage := C
    a := storage[:]
    empty := []int{}
    high, ok := max(..a)
    low, exists := min(..empty)
    fmt.println("ab"*2,3*"ab",len(C),C[0],C[1],C[2],high,ok,low,exists)
}
'''

FLOAT = '''package main
import "core:fmt"
Count :: distinct u8
main :: proc() {
    h:f16 = 2
    s:f32 = 2
    d:f64 = -3
    v:Count = 250
    a := 2049
    b := 16777217
    fmt.println(h ** -3, s ** -3, 2 ** d, int(f16(a)), int(f32(b)), v ** 2)
}
'''
