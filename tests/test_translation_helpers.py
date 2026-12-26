"""8.10. Cross-check helper effects, storage and arithmetic in all three build modes."""
import itertools
import unittest
from fractions import Fraction

from tests import test_rust_compiler as base, test_translation_places as places
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel


MIXED = '''package main
import "core:fmt"
import "thor:basic"
twice :: fn(x:int)->int { 2*x }
total :: fn(x:int)->int { x+x }
mark :: proc(s:^int,x:int) -> int {s^=s^*10+x; return x}
main :: proc() {
    events := 0
    text := f"{mark(&events,1):'.'^{mark(&events,4)}d}{mark(&events,2)}"
    defer delete(text)
    fmt.println(events, text)
    events = 0
    items := map[int]int{mark(&events,i)%2=mark(&events,i+3) for i in 1..=3 if mark(&events,i)!=2}
    defer delete(items)
    fmt.println(events, items[1], len(items))
    rows := [][]int{{1,2}, {}, {3}}
    ys := [..row for row in rows if len(row)>0]
    defer delete(ys)
    doubled := basic.pmap(ys, twice, workers=7)
    defer delete(doubled)
    z := #run basic.pmap([]int{1,2,3}, total, workers=2)
    defer delete(z)
    fmt.println(doubled,z)
    n := Integer(-1000000000000000000001)
    defer delete(n)
    x := n %% 7
    defer delete(x)
    q := Rational(5,2)
    defer delete(q)
    formatted := f"{n:0{34},d} {x} {q:.0f} {Rational(7,2):.0f}"
    defer delete(formatted)
    fmt.println(formatted)
}
'''
EXPECTED = '''142 .1..2
1142336 6 1
[2, 4, 6] [2, 4, 6]
-00001,000,000,000,000,000,000,001 0 2 4'''

ALLOCATOR = '''package main
import "core:mem"
import "core:fmt"
State :: struct { backing: mem.Allocator, attempts: int, stop: int, quiet: bool }
allocate :: proc(data: rawptr, mode: mem.Allocator_Mode, size,alignment:int,
                 old_memory:rawptr,old_size:int,loc:=#caller_location)->([]byte,mem.Allocator_Error) {
    s := (^State)(data)
    if mode==.Alloc || mode==.Alloc_Non_Zeroed {
        s.attempts += 1
        if s.attempts == s.stop {
            if s.quiet { return nil,nil }
            return nil,.Out_Of_Memory
        }
    }
    return s.backing.procedure(s.backing.data,mode,size,alignment,old_memory,old_size,loc)
}
'''

WORKERS = ALLOCATOR.replace('State ::', 'import native "thor:parallel/native"\nState ::') + '''Job :: struct {value:int, visits:^int}
twice :: proc(job:Job) -> int {
    job.visits^ += 1
    return job.value*2
}
touch :: proc(job:Job) {job.visits^ += 1}
main :: proc() {
    for quiet in ([]bool{false,true}) {
        for checked in ([]bool{false,true}) {
            for failed in 0..=2 {
                s := State{backing=context.allocator, stop=(0 if failed==0 else failed+1), quiet=quiet}
                a := mem.Allocator{procedure=allocate,data=&s}
                v : [3]int
                jobs := []Job{{3,&v[0]}, {1,&v[1]}, {4,&v[2]}}
                result : []int
                if checked {
                    result = native.map_values_checked(jobs,twice,int,2,a,context.allocator,#location(),false)
                } else {
                    result = native.map_values(jobs,twice,int,2,a,context.allocator,#location(),false)
                }
                defer delete(result,allocator=a)
                if failed>0 && s.attempts<s.stop {panic("missed refusal")}
                fmt.println(result,v)
                s.attempts=0
                s.stop=failed
                if checked {
                    native.map_actions_checked(jobs,touch,2,a,context.allocator,#location(),false)
                } else {
                    native.map_actions(jobs,touch,2,a,context.allocator,#location(),false)
                }
                if failed>0 && s.attempts<s.stop {panic("missed refusal")}
                fmt.println(v)
            }
        }
    }
}
'''
NUMBERS = '''package main
import "core:fmt"
show :: proc(a,b:int) {
    n := Integer(a)
    defer delete(n)
    d := Integer(b)
    defer delete(d)
    q := n / d
    r := n % d
    s := n %% d
    shifted := n >> 3
    bits := n &~ d
    defer delete(q)
    defer delete(r)
    defer delete(s)
    defer delete(shifted)
    defer delete(bits)
    t := f"{q} {r} {s} {shifted} {bits}"
    defer delete(t)
    fmt.println(t)
}
main :: proc() {
    values := []int{-31,-6,0,6,31}
    divisors := []int{-5,-3,3,5}
    for x in values {
        for y in divisors {show(x,y)}
    }
}
'''


def signed_results():
    for a, b in itertools.product((-31, -6, 0, 6, 31), (-5, -3, 3, 5)):
        q = int(Fraction(a, b))
        yield f'{q} {a-q*b} {a % b} {a >> 3} {a & ~b}'


VISITS = ('[6, 2, 8] [1, 1, 1]\n[2, 2, 2]\n'*12).strip()

PUBLIC = ALLOCATOR.replace('State ::', 'import "thor:basic"\nState ::') + '''double :: proc(x:int) -> int { return 2*x }
main :: proc() {
    s := State{backing=context.allocator, stop=2, quiet=true}
    a := mem.Allocator{procedure=allocate,data=&s}
    xs := basic.pmap([]int{3, 1, 4}, double, workers=2, allocator=a)
    defer delete(xs,allocator=a)
    fmt.println(xs)
}
'''

BAD = [
    ('format', 'format.format(7,width=-1)', 'format width must be nonnegative'),
    ('format', "format.format(7,fill=rune(0xd800))", 'format fill must be a Unicode scalar'),
    ('format', "format.format(7,width=max(int),fill='界')", 'format width overflow'),
    ('big', 'big.format_radix(big.Integer{},1,false)', 'invalid format radix'),
    ('big', "big.format_decimal(big.Integer{},'f',max(int))", 'format precision overflow'),
]

REFUSAL = """
main :: proc() {
    s := State{backing=context.allocator,stop=1,quiet=true}
    a := mem.Allocator{procedure=allocate,data=&s}
    BODY
    fmt.println(len(xs))
    delete(xs,allocator=a)
}
"""


def errors():
    for pkg, expr, why in BAD:
        yield f'''package main
import "core:fmt"
import "thor:{pkg}"
main :: proc() {{
    text := {expr}
    defer delete(text)
    fmt.println(text)
}}
''', why
    yield PUBLIC.replace('stop=2', 'stop=1'), 'pmap: could not allocate the output slice'
    for pkg, body, why in [
        ('format', 'xs := format.format(7,width=65536,allocator=a)', 'format allocation failed'),
        ('sets', 'values := set[int]{1,2}\n    defer delete(values)\n    xs := sets.to_slice(values,a)',
         'set-to-slice allocation failed'),
        ('big', 'xs := big.format_radix(big.Integer{},10,false,a)', 'format allocation failed'),
        ('big', 'v := Integer(42)\n    defer delete(v)\n    xs := big.format_radix(v,10,false,a)',
         'format allocation failed'),
    ]:
        code = ALLOCATOR.replace('State ::', f'import "thor:{pkg}"\nState ::') + REFUSAL.replace('BODY', body)
        yield code, why
        yield code.replace('quiet=true', 'quiet=false'), why
    # The standalone checked path owns a final copy after the temporary
    # worker arenas are destroyed. Refusing that copy must stop publication.
    code = WORKERS.replace('in 0..=2', 'in 3..=3').replace('in ([]bool{false,true})', 'in ([]bool{true})')
    yield code, 'Pure result allocation failed'


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = places.Native.setUp
    invoke = places.Native.invoke
    profile = places.Native.profile
    delivered = places.Native.delivered
    programs = places.Native.programs

    def test_mixed_effects_order_and_rounding(self):
        self.programs(MIXED, EXPECTED)
        self.programs(NUMBERS, "\n".join(signed_results()))

    def test_public_silent_refusal(self):
        for stop in (2, 3):
            with self.subTest(stop=stop):
                self.programs(PUBLIC.replace('stop=2', f'stop={stop}'), '[6, 2, 8]')

    def test_every_lane_visits_once_after_fallback(self):
        self.programs(WORKERS, VISITS)

    def test_errors_survive_disabled_assertions(self):
        for case, (code, why) in enumerate(errors()):
            self.source.write_text(code, encoding='utf8')
            for flags in MODES:
                with self.subTest(case=case, flags=flags):
                    p = self.invoke('rust', 'run', flags=flags, directory=True)
                    self.assertNotEqual(p.returncode, 0, p.stdout)
                    self.assertIn(why, p.stdout+p.stderr)


def cases():
    """Independent expected values. Lean reduces the generated instruction side."""
    def eq(expr, answer):
        return f'example : {expr} = {answer} := by decide +kernel'

    def flag(x):
        return 'true' if x else 'false'

    def rat(x):
        return f'(rational ({x.numerator}) {x.denominator})'

    for a, b in itertools.product([-31, -6, 0, 6, 31], [-5, -3, 0, 3, 5]):
        expect = dict(add=a+b, sub=a-b, mul=a*b, div=None, mod=None, rem=None)
        if b:
            trunc = int(Fraction(a, b))
            expect.update(div=trunc, mod=a % b, rem=a-trunc*b)
        for op, result in expect.items():
            yield eq(f'intResult .{op} ({a}) ({b})', 'none' if result is None else f'some ({result})')
        for op, result in [('and', a & b), ('or', a | b), ('xor', a ^ b), ('clear', a & ~b)]:
            yield eq(f'(ThorHelperInteger.logical .{op} 10 ({a}) ({b})) % 1024', result % 1024)
        x, y = Fraction(a, 7), Fraction(b, 3)
        quot = int(x/y) if y else None
        for op, result in [('add', x+y), ('sub', x-y), ('mul', x*y), ('div', x/y if y else None),
                           ('rem', x-y*quot if y else None), ('mod', x % y if y else None)]:
            yield eq(f'ratioResult .{op} {rat(x)} {rat(y)}', 'none' if result is None else f'some {rat(result)}')

    for a, k in itertools.product([-13, -2, 0, 7], [0, 1, 2, 5, 9]):
        for op, result in [('pow', a**k), ('shl', a << k), ('shr', a >> k)]:
            yield eq(f'intResult .{op} ({a}) {k}', f'some ({result})')
    for n, d in itertools.product(range(15), range(1, 7)):
        yield eq(f'ThorHelperRatio.round {n} {d}', round(Fraction(n, d)))

    for length, align, group, zero, precision in itertools.product(
            (1, 3, 4, 6, 7, 10), ('left', 'center', 'right'), (0, 1), (0, 1), (0, 1)):
        digits = '1234567890'[:length]
        body = (format(int(digits), ',') if group else digits) + '.0'
        pad = max(0, 12-len(body)-1)
        flags = (f"{{align:=.{align},fill:='界',grouping:={flag(group)},"
                 f"numericZero:={flag(zero)},integerPrecision:={flag(precision)}}}")
        if zero and align == 'right' and not precision:
            expected = '-' + '0'*pad + body
        else:
            left = dict(left=0, right=pad, center=pad//2)[align]
            expected = '界'*left + '-' + body + '界'*(pad-left)
        yield eq(f'write {flags} 12 ⟨[\'-\'],"{digits}".toList,".0".toList⟩',
                 f'"{expected}".toList')

    for n, size, actual, err in itertools.product((0, 2, 3), (0, 4, 8), range(4), (0, 1)):
        yield eq(f'supplied 16 {size} {n} ⟨{actual},{flag(err)}⟩',
                 flag(not err and actual == n and n*size <= 16))
    for n, req, nested, space in itertools.product((0, 1, 3, 8), (-1, 0, 2, 9), (0, 1), (0, 1)):
        w = max(0, min(n, 1 if nested else req or 2))
        record = (f'{{request with count:={n},requested:=({req}),nested:={flag(nested)},'
                  f'result:=none,work:=⟨16,⟨{w if space else 0},false⟩⟩}}')
        answer = 'none' if req < 0 else f'some {w if space else min(n, 1)}'
        yield eq(f'dispatch {record}', answer)


class Kernel(unittest.TestCase):
    def test_cumulative_helpers(self):
        main = base.ROOT/'tests/translation_helpers.lean'
        with kernel(tuple(modules('ThorHelperProgram'))) as (lean, script):
            script.write_text('\n'.join([main.read_text(encoding='utf8'), *cases()])+'\n',
                              encoding='utf8')
            lean(str(script))
