"""Core 8.4. Ordered places, frozen bounds and visible prefixes of assignment."""
import itertools
import os
import subprocess
import unittest

from tests import test_rust_compiler as base, test_translation_local_history as history
from tests.test_translation_expressions import integer_types
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel


def cases():
    """Generate independent bounds, representation and final-store oracles."""
    yield 'open PlaceTests\nopen ThorLocalTyping (atom)'
    for n in range(4):
        ends = [None, *range(-n-1, n+2)]
        for signed, low, high in itertools.product((True, False), ends, ends):
            l = 0 if low is None else low
            h = n if high is None else high
            if signed:
                l += n if l < 0 else 0
                h += n if h < 0 else 0
            answer = f'some ({l},{h-l})' if 0 <= l <= h <= n else 'none'
            args = ' '.join('none' if x is None else f'(some ({x}))' for x in (low, high))
            yield (f'example : projection {str(signed).lower()} {n} {args} = {answer} '
                   ':= by decide +kernel')
    for word in (32, 64):
        types = [('int', word, True), ('uint', word, False), ('uintptr', word, False),
                 ('byte', 8, False), ('rune', 32, True), *integer_types()]
        for name, width, signed in types:
            lo = -(1 << (width-1)) if signed else 0
            hi = lo + (1 << width) - 1
            args = f'{{word := .w{word}}} (atom "{name}")'
            for value in sorted({lo-1, lo, -4, -3, -1, 0, 2, 3, hi, hi+1}):
                if lo <= value <= hi:
                    answer = f'some ({value})'
                    fault = 'none' if -3 <= value < 3 else 'some (p 11,.bounds)'
                else:
                    answer, fault = 'none', 'some (p 11,.malformed)'
                yield (f'example : keyAt {args} ({value}) = {answer} ∧ '
                       f'look {args} ({value}) = {fault} := by decide +kernel')
    for i, j in itertools.product(range(-3, 3), repeat=2):
        a = [2, 3, 5]
        a[i], a[j] = a[j]+10, a[i]+20
        yield f'example : matrix ({i}) ({j}) {a} = true := by decide +kernel'


class Kernel(unittest.TestCase):
    def test_cumulative_places(self):
        main = base.ROOT/'tests/translation_places.lean'
        with kernel(tuple(modules('ThorPlaceComposition'))) as (lean, script):
            script.write_text('\n'.join([main.read_text(encoding='utf8'), *cases()])+'\n',
                              encoding='utf8')
            lean(str(script))


HEADER = '''package main
import "core:fmt"
log: int
mark :: proc(i, x: int) -> int { log = log*10 + i; return x }
change :: proc(x: ^int) -> int { x^ = 4; return 2 }
rebind :: proc(s: ^[]int, b: []int) -> int { s^ = b; return 0 }
pair :: proc() -> (int, int, int) { log = log*10+3; return 42, 0, 43 }
main :: proc() {
    a := [3]int{2,3,5}
    b := [2]int{7,8}
    s := a[:]
    _ = b
'''

ORDINARY = HEADER + '''
    s[mark(1,0)], s[mark(2,0)] = mark(3,42), mark(4,43)
    fmt.println(log, a)
    log = 0
    s[mark(1,0)], s[mark(2,1)] = s[mark(3,1)], s[mark(4,0)]
    fmt.println(log, a)
    log = 0
    s[mark(1,0)] *= change(&s[0])
    fmt.println(log, a)
    log = 0
    s[mark(1,1)], _, s[mark(2,2)] = pair()
    fmt.println(log, a)
    a, a[0] = [3]int{4,6,8}, a[1]
    fmt.println(a)
    a[0], a = a[1], [3]int{4,6,8}
    fmt.println(a)
    s, s[0] = b[:], 9
    fmt.println(a,b,s)
}
'''
ORDINARY_OUT = '''1234 [43, 3, 5]
1234 [3, 43, 5]
1 [8, 43, 5]
123 [8, 42, 43]
[42, 6, 8]
[4, 6, 8]
[9, 6, 8] [7, 8] [7, 8]'''

CAPTURE = HEADER.replace('main :: proc()', '''
low :: proc(s: ^[]int, b: []int) -> int { s^ = b; return mark(1,-2) }
high :: proc(d: ^int) -> int { d^ = 71; return mark(2,3) }
main :: proc()''') + '''
    v := s[low(&s,b[:]):high(&a[2])]
    result :> v[mark(3,-1)]
    fmt.println(log, result, s, v)
    log = 0
    s = a[:]
    s[mark(1,0)] **= change(&a[0])
    fmt.println(log, a)
    s[rebind(&s,b[:])] = 9
    fmt.println(a, b, s)
    log = 0
    s = a[:]
    s[mark(1,-1)], s[mark(2,0)] = **[2]int{mark(3,12),mark(4,13)}
    fmt.println(log, a)
    t := s[-3:-1][1:]
    t[-1] += 99
    fmt.println(a, len(s[3:]), len(s[:-3]))
}
'''
CAPTURE_OUT = '''123 71 [7, 8] [3, 71]
1 [16, 3, 71]
[9, 3, 71] [7, 8] [7, 8]
1234 [13, 3, 12]
[13, 102, 12] 0 0'''

BYPASS = '''package main
import "core:fmt"
Side :: enum { Left, Right }
Point :: struct { x, y: int }
main :: proc() {
    points := [2]Point{{1,2},{3,4}}
    q := &points[1]
    points[-1].x, q^.x, q^.y = q^.y, points[0].x, points[-1].x
    text := "xé"
    fmt.println(q^.x, q^.y, len(text), int(text[-1]), int(text[1:-1][0]))
    m := make(map[int]int)
    defer delete(m)
    m[-1], m[1] = 51, 52
    sides := [Side]int{.Left=12,.Right=14}
    a := [2]int{90,91}
    middle := ([^]int)(&a[1])
    fmt.println(m[-1], m[1], sides[.Right], middle[-1])
}
'''
BYPASS_OUT = '''1 3 3 169 195
51 52 14 90'''


def swaps():
    """Every pair of valid signed indices. Include aliasing via opposite signs."""
    lines = [HEADER]
    rows = []
    for i, j in itertools.product(range(-3, 3), repeat=2):
        lines.append(f'''    a = [3]int{{2,3,5}}
    log = 0
    s[mark(1,{i})], s[mark(2,{j})] = mark(3,s[{j}]+10), mark(4,s[{i}]+20)
    fmt.println(log, a)''')
        data = [2, 3, 5]
        data[i], data[j] = data[j]+10, data[i]+20
        rows.append('1234 ' + str(data))
    return '\n'.join(lines)+'\n}\n', '\n'.join(rows)


EARLY = HEADER.replace('main :: proc()', '''
fetch :: proc(ok: bool) -> (int, int, bool) {
    log = 10*log+3
    return 14,15,ok
}
save :: proc(s: []int, ok: bool) -> bool {
    s[mark(1,-1)], s[mark(2,0)] = fetch(ok) or_return
    log = 10*log+4
    return true
}
main :: proc()''') + '''
    x := save(s, false)
    fmt.println(x, log, a)
    log = 0
    y := save(s, true)
    fmt.println(y, log, a)
    log = 0
    s[mark(1,-1)], s[mark(2,0)] = fetch(false) or_else (mark(4,44),mark(5,55))
    fmt.println(log, a)
}
'''
EARLY_OUT = '''false 123 [2, 3, 5]
true 1234 [15, 3, 14]
12345 [55, 3, 44]'''


def keys():
    lines = [HEADER]
    rows = []
    for name, _, signed in integer_types():
        index = -1 if signed else 1
        lines.extend([f'    k_{name} := {name}({index})',
                      f'    fmt.println(s[k_{name}], len(s[:k_{name}]), len(s[k_{name}:]))'])
        rows.append('5 2 1' if signed else '3 1 2')
    return '\n'.join(lines)+'\n}\n', '\n'.join(rows)


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    profile = history.Native.profile
    delivered = history.Native.delivered

    def programs(self, src, expected, odin=False):
        self.source.write_text(src, encoding='utf8')
        for flags in MODES:
            with self.subTest(flags=flags):
                text, _ = self.profile('run', flags)
                self.assertEqual(text.strip(), expected)
                cold, _ = self.delivered([*flags, '--no-cache'])
                warm, _ = self.delivered(flags)
                self.assertEqual(warm, cold)
                if odin:
                    unit = self.root/'ordinary.odin'
                    unit.write_bytes(self.source.read_bytes())
                    proc = subprocess.run(
                        [os.environ.get('THOR_ODIN', 'odin'), 'run', str(unit), '-file',
                         '-thread-count:1', *flags], cwd=self.root, text=True,
                        capture_output=True, timeout=90)
                    self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                    self.assertEqual(proc.stdout.strip(), expected)

    def test_ordinary_odin_order_and_aliases(self):
        self.programs(ORDINARY, ORDINARY_OUT, odin=True)

    def test_bounds_rebinding_and_expansion(self):
        self.programs(CAPTURE, CAPTURE_OUT)

    def test_bytes_fields_and_native_keys(self):
        self.programs(BYPASS, BYPASS_OUT)

    def test_signed_overlap_matrix(self):
        self.programs(*swaps())

    def test_recovery_and_no_commit_on_early_return(self):
        self.programs(EARLY, EARLY_OUT)

    def test_signed_unsigned_and_endian_operands(self):
        self.programs(*keys())

    def test_unchanged_source_diagnostics(self):
        for body, line, reason in [
            ('frozen :> a[:]\n    frozen[-1]=99', 2, 'read-only slice'),
            ('view :> [3]int{2,3,5}\n    view[mark(1,-1)] = 99', 2, 'immutable storage'),
            ('s[0], s[-1] = 10', 1, 'Assignment count mismatch'),
        ]:
            self.source.write_text(HEADER+'    '+body+'\n}\n', encoding='utf8')
            location = f'main.thor({HEADER.count(chr(10))+line}:5)'
            for flags in MODES:
                with self.subTest(flags=flags, body=body):
                    r = self.invoke('rust', 'build', flags=flags, directory=True)
                    self.assertEqual(r.returncode, 1, r.stderr)
                    self.assertIn(reason, r.stderr)
                    self.assertIn(location, r.stderr)
                    self.assertIn(body.splitlines()[-1].strip(), r.stderr)
