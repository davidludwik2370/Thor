"""Sequence access regressions. Observe results outside assertion-elision semantics."""
import unittest

from tests import test_rust_compiler as base

MODES = ((), ('-disable-assert',), base.UNCHECKED)

KEYS = r'''package main
import "core:fmt"
keys :: proc(calls: ^int) -> [2]int {
    calls^ += 1
    return {0, 1}
}
main :: proc() {
    calls := 0
    i := -1
    data := [3]int{3, 4, 5}
    data[keys(&calls)[i]] = 42
    data[(keys(&calls)[i])] += 1
    ptr := &data[keys(&calls)[i]]
    ptr^ += 2
    left := data[:keys(&calls)[i]]
    right := data[keys(&calls)[i]:]
    both := data[keys(&calls)[i]:keys(&calls)[i]+1]
    data["\x00"[i]] = 7
    fmt.println(calls, data, left, right, both)
}
'''

REBIND = '''package main
import "core:fmt"
base :: proc(a: []int, trace: ^int) -> []int {
    trace^ = trace^ * 10 + 1
    return a
}
pick :: proc(a: ^[]int, b: []int, trace: ^int, n: uint) -> uint {
    trace^ = trace^ * 10 + int(n) + 1
    a^ = b
    return n
}
main :: proc() {
    backing := [3]int{5,6,7}
    a := backing[:]
    b := []int{9,10,11}
    order := 0
    first := a[pick(&a,b,&order,1):]
    a = backing[:]
    second := a[:(pick(&a,b,&order,2))]
    a = backing[:]
    both := base(a,&order)[pick(&a,b,&order,1):pick(&a,b,&order,2)]
    a = backing[:]
    v := a[uint(0)+pick(&a,b,&order,1)]
    a = backing[:]
    a[pick(&a,b,&order,1)] = 42
    fmt.println(first, second, both, v, backing, a, order)
}
'''

class IndexGeneral(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)

    def check(self, source, output):
        self.source.write_text(source)
        for flags in MODES:
            with self.subTest(flags=flags):
                run = self.invoke('rust', directory=True, flags=flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), output)

    def test_key_is_a_value(self):
        self.check(KEYS, '7 [7, 45, 5] [7] [45, 5] [45]')

    def test_unsigned_snapshots(self):
        self.check(REBIND, '[42, 7] [5, 42] [42] 6 [5, 42, 7] [9, 10, 11] 2312322')

    def test_temporary_is_not_a_place(self):
        for statement in ('keys(&calls)[i] = 3', 'ptr := &keys(&calls)[i]', 's := keys(&calls)[i:]'):
            with self.subTest(statement=statement):
                self.source.write_text(KEYS.split('    data :=')[0] + '    ' + statement + '\n}\n')
                run = self.invoke('rust', directory=True, command='check')
                self.assertNotEqual(run.returncode, 0)
                self.assertRegex(run.stderr, 'temporary array|value is not addressable')

    def test_composed_views(self):
        # Independent reference: valid half-open bounds and signed indexing
        # on nonempty contiguous ranges, with a second subview in between.
        data = [2, 7, 11, 13]
        lines, expected = [], []
        for start in (None, 0, -4, 1, -2):
            for stop in (None, 4, -1, 2):
                xs = data[start:stop]
                if not xs:
                    continue
                for key in (-len(xs), -1, 0, len(xs)-1):
                    def bound(n):
                        return '' if n is None else f'key({n})'
                    lines.append(f'    fmt.println(xs[{bound(start)}:{bound(stop)}][0:][key({key})])')
                    expected.append(str(xs[key]))
        self.check('''package main
import "core:fmt"
key :: proc(x: int) -> int { return x }
main :: proc() {
    xs := [4]int{2, 7, 11, 13}
''' + '\n'.join(lines) + '\n}\n', '\n'.join(expected))

    def test_alias_and_generic(self):
        self.check('''package main
import "core:fmt"
last :: proc(a: $T, i: int) -> int { return int(a[i]) }
main :: proc() {
    xs := [3]int{11, 12, 13}
    i := -1
    a := xs[-3:]
    b := a[1:]
    p := &b[i]
    b[i], a[i] = a[0], b[0]
    text := "aé"
    d := make([dynamic]int, 3)
    defer delete(d)
    d[i] = 8
    fmt.println(p^, xs[i], last(d,i), last(text,i), last(xs,i), last(b,i))
}
''', '12 12 8 169 12 12')

    def test_storage_classes(self):
        self.check('''package main
import "core:fmt"
Side :: enum {Left, Right}
main :: proc() {
    i := -1
    a: [dynamic; 7]int
    append(&a, 13, 21)
    right := a[i:]
    a[i] += 1
    s := "éaé"
    key := Side.Right
    counts: [Side]int
    counts[key] = 34
    scores := make(map[int]int)
    defer delete(scores)
    scores[i] = 55
    words := [3]int{9, 8, 7}
    middle := cast([^]int)&words[1]
    fmt.println(len(a), cap(a), right[0], s[i], len(s[-2:]), counts[.Right], scores[-1], middle[i])
}
''', '2 7 22 169 2 34 55 9')

    def test_wide_unsigned_limits(self):
        for expr in ('xs[n]', 'len(xs[:n])', 'len(xs[n:])'):
            with self.subTest(expr=expr):
                self.source.write_text('''package main
import "core:fmt"
get :: proc(xs: []int, n: u128) -> int { return EXPR }
main :: proc() { fmt.println(get([]int{5,6}, (1<<100)+1)) }
'''.replace('EXPR', expr))
                # Never execute an invalid unchecked access.
                run = self.invoke('rust', flags=['-disable-assert'], directory=True)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn('sequence bound is out of range', run.stderr)


    def test_closure_frames_and_pinned_addresses(self):
        self.check('''package main
import "core:fmt"
swap :: proc(a: ^[]int, b: []int) -> int { a^ = b; return 0 }
work :: proc(xs, ys: []int) -> int { t := xs; return t[swap(&t, ys)] }
identity :: proc(x: int) -> int { return x }
move :: proc(xs: []int, i, j: int) {
    xs[xs[i]], xs[j] = xs[identity(j)], xs[xs[i]]
}
main :: proc() {
    a := [4]int{3, 1, 0, 2}
    b := [2]int{9, 10}
    n := work(a[:], b[:])
    move(a[:], 0, 1)
    view := a[:]
    k := -1
    {
        k := 2
        view[k] = view[view[k]]
    }
    x := identity(view[identity(view[k])])
    fmt.println(n, a, b, x)
}
''', '3 [3, 2, 3, 1] [9, 10] 2')

    def test_nested_order_and_overlap(self):
        self.check('''package main
import "core:fmt"
key :: proc(id, value: int, log: ^int) -> int {
    log^ = log^ * 10 + id
    return value
}
main :: proc() {
    a := [4]int{1, 3, 0, 2}
    log := 0
    x := a[:]
    i := 0
    x[x[key(1, i, &log)]], x[key(2, 1, &log)] = x[key(3, -2, &log)], x[x[key(4, 1, &log)]]
    fmt.println(log, a)
}
''', '1234 [1, 2, 0, 2]')

    def test_nested_warm_edits(self):
        # Same path and length, different slots, then back to the first
        # spelling. Invalidating one helper must not reuse the old capture.
        template = '''package main
import "core:fmt"
get :: proc(xs: []int, i, j: int) -> int { return xs[xs[KEY]] }
main :: proc() { fmt.println(get([]int{2, 0, 1}, 0, 1)) }
'''
        seen = {}
        for key, expected in [('i', '1'), ('j', '2'), ('i', '1')]:
            self.source.write_text(template.replace('KEY', key))
            result = self.invoke('rust', directory=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), expected)
            out = (self.root / 'rust/input/main.odin').read_bytes()
            if key in seen:
                self.assertEqual(seen[key], out)
            seen[key] = out
        self.assertNotEqual(seen['i'], seen['j'])

    def test_capture_variants(self):
        self.check('''package main
import "core:fmt"
main :: proc() {
    xs := []int{11,22,33}
    k := -1
    fmt.println(xs[k:][k])
    fmt.println(f"{xs[k:][0]} {xs[k:][k]} {xs[k]}")
}
''', '33\n33 33 33')
        target = (self.root / 'rust/input/main.odin').read_text()
        for variant in ('', '_query', '_temporary', '_query_temporary'):
            self.assertRegex(target, r'access_\d+_\d+' + variant + ' :: proc ')

    def test_bounded_nested_stores(self):
        source = '''package main
import "core:fmt"
pick :: proc(x: int) -> int { return x }
work :: proc(a, b: []int, i, j: int) {
    s := a
    x := i
    s[b[x]], b[j] = b[s[pick(j)]], pick(s[b[x]])
}
main :: proc() {
    for alias in 0..<2 {
        for i in -4..<4 {
            for j in -4..<4 {
                a := [4]int{2, -1, -3, 0}
                b := [4]int{-2, 0, 1, 3}
                t := b[:]
                if alias == 1 { t = a[:] }
                work(a[:], t, i, j)
                fmt.println(a, b)
            }
        }
    }
}
'''
        expected = []
        for alias in (False, True):
            for i in range(-4, 4):
                for j in range(-4, 4):
                    a, b = [2, -1, -3, 0], [-2, 0, 1, 3]
                    t = a if alias else b
                    # Capture both places and both RHSs before either store.
                    dest = t[i]
                    first, second = t[a[j]], a[t[i]]
                    a[dest] = first
                    t[j] = second
                    expected.append(f'{a} {b}')
        self.check(source, '\n'.join(expected))
