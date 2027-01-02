"""Sequence expressions, places and effects checked against a separate Python model."""
import subprocess
import unittest

from tests import test_index_order as order, test_rust_compiler as native
from verification.practical import composition_run


# Python indexes below are always in range. The stop cases are separate
# because Python clips slice endpoints and Thor checks them.
INPUTS = (-2, -1, 0, 1)
GRID = order.PRELUDE + '''
exercise :: proc(i, j: int) {
    a := [4]int{11,13,17,19}
    keys := [4]int{-1,1,0,-3}
    fmt.println("nested", a[keys[visit(1,i)+visit(2,j)]])
    a[keys[visit(3,i+j)]] += a[visit(4,j)]
    fmt.println(a)
    a[visit(5,i)], a[visit(6,j)] = a[visit(7,j)], a[visit(8,i)]
    fmt.println(a)
    a[visit(9,i+j)], a[visit(10,j)] = visit(11,31), visit(12,37)
    fmt.println(a)
    a[i+j] -= a[i]
    a[-1] *= 2
    fmt.println(a)
    start := i+2
    finish := j+3
    fmt.println("bounds", len(a[:finish]), len(a[start:]), len(a[start:start]))
    view := a[visit(13,start):visit(14,4)]
    view[visit(15,-1)] += visit(16,1)
    fmt.println("last", a[start:finish+4-finish][-1], a)
    a[visit(17,-4):visit(18,-1)][visit(19,-1)] = visit(20,41)
    fmt.println("shared", view[0], a)
}
main :: proc() {
    for i in -2..<2 {
        for j in -2..<2 do exercise(i,j)
    }
}
'''


def predictions():
    lines = []

    def visit(tag, value):
        lines.append(f'visit {tag} {value}')
        return value

    keys = [-1, 1, 0, -3]
    for i in INPUTS:
        for j in INPUTS:
            a = [11, 13, 17, 19]
            value = a[keys[visit(1, i)+visit(2, j)]]
            lines.append(f'nested {value}')
            a[keys[visit(3, i+j)]] += a[visit(4, j)]
            lines.append(str(a))
            # Save the places before either RHS, including aliases.
            left, right = visit(5, i), visit(6, j)
            a[left], a[right] = a[visit(7, j)], a[visit(8, i)]
            lines.append(str(a))
            left, right = visit(9, i+j), visit(10, j)
            a[left], a[right] = visit(11, 31), visit(12, 37)
            lines.append(str(a))
            a[i+j] -= a[i]
            a[-1] *= 2
            lines.append(str(a))
            start, finish = i+2, j+3
            lines.append(f'bounds {len(a[:finish])} {len(a[start:])} 0')
            # Keep the backing slots, since slicing a Python list copies it.
            slots = range(len(a))[visit(13, start):visit(14, 4)]
            a[slots[visit(15, -1)]] += visit(16, 1)
            lines.append(f'last {a[-1]} {a}')
            dest = range(len(a))[visit(17, -4):visit(18, -1)][visit(19, -1)]
            a[dest] = visit(20, 41)
            lines.append(f'shared {a[slots[0]]} {a}')
    return lines


WRITES = order.PRELUDE + '''
change :: proc(a: ^[3]int) -> int {
    fmt.println("change")
    a^[0] = 30
    return 2
}
main :: proc() {
    a := [3]int{1,2,3}
    a[visit(1,0)], a[visit(2,-3)] = visit(3,10), visit(4,20)
    fmt.println(a)
    a[visit(5,0)] += change(&a)
    fmt.println(a)
    keys := [2]int{1,0}
    fmt.println("closed", a[keys[-1]+keys[0]], a[keys[-1]:keys[0]])
    keys[visit(6,0)], a[keys[visit(7,0)]] = visit(8,2), visit(9,44)
    fmt.println(keys, a)
    m := [2][2]int{{1,2},{3,4}}
    m[visit(10,-1)][visit(11,0)] += m[visit(12,0)][visit(13,-1)]
    fmt.println(m[1])
    a[visit(14,0):visit(15,3)][visit(16,-1)] += visit(17,3)
    fmt.println(a)
}
'''
EXPECTED = [
    'visit 1 0', 'visit 2 -3', 'visit 3 10', 'visit 4 20', '[20, 2, 3]',
    'visit 5 0', 'change', '[32, 2, 3]', 'closed 2 [32]',
    'visit 6 0', 'visit 7 0', 'visit 8 2', 'visit 9 44', '[2, 0] [32, 44, 3]',
    'visit 10 -1', 'visit 11 0', 'visit 12 0', 'visit 13 -1', '[5, 4]',
    'visit 14 0', 'visit 15 3', 'visit 16 -1', 'visit 17 3', '[32, 44, 6]',
]


STOPS = order.PRELUDE + '''import "core:os"
main :: proc() {
    a := [3]int{11,13,17}
    switch os.args[1] {
    case "length":
        a[visit(1,3)] += visit(2,1)
    case "second":
        a[visit(1,0)], a[visit(2,-4)] = visit(3,4), visit(4,5)
    case "right":
        a[visit(1,0)], a[visit(2,1)] = a[visit(3,3)], visit(4,5)
    case "inner":
        a[a[visit(1,-4)]+visit(2,0)] = visit(3,1)
    case "outer":
        a[a[visit(1,-3)]+visit(2,0)] = visit(3,1)
    case "empty":
        a[visit(1,3):visit(2,3)][visit(3,-1)] = visit(4,1)
    case "reverse":
        a[visit(1,2):visit(2,1)][visit(3,0)] = visit(4,1)
    case "past":
        a[visit(1,1):visit(2,4)][visit(3,0)] = visit(4,1)
    case "before":
        a[visit(1,-4):visit(2,3)][visit(3,0)] = visit(4,1)
    }
    fmt.println("unexpected continuation")
}
'''
STOP_CASES = {
    'length': ['visit 1 3'],
    'second': ['visit 1 0', 'visit 2 -4'],
    'right': ['visit 1 0', 'visit 2 1', 'visit 3 3'],
    'inner': ['visit 1 -4'],
    'outer': ['visit 1 -3', 'visit 2 0'],
    'empty': ['visit 1 3', 'visit 2 3', 'visit 3 -1'],
    'reverse': ['visit 1 2', 'visit 2 1'],
    'past': ['visit 1 1', 'visit 2 4'],
    'before': ['visit 1 -4', 'visit 2 3'],
}


class CombinedIndexing(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    observe = order.EvaluationOrder.observe

    def test_computed_places_and_borrowed_spans(self):
        self.observe(GRID, predictions())

    def test_place_snapshot_aliases_and_compound_read_timing(self):
        self.observe(WRITES, EXPECTED)

    def test_native_results_at_the_reader_boundary(self):
        # A stop in the independent reader must remain separate from
        # compiler rejection. Observe both switch forms and the five
        # shapes still outside the 4.5 audit, with visible call counts.
        source = order.PRELUDE + '''
tail_item :: proc(a: [$N]$T) -> T { return a[N-1] }
item :: proc(a: [$N]$T, i:int) -> T { return a[i] }
main :: proc() {
    a := [11,13,17]
    i,j := 0,1
    switch a[visit(1,i)] {
    case 11: fmt.println("first")
    case: fmt.println("unexpected")
    }
    switch a[visit(2,i+j)] {
    case 13: fmt.println("second")
    case: fmt.println("unexpected")
    }
    switch a[visit(3,i+j)] {
    case < 13: fmt.println("unexpected")
    case: fmt.println("comparison")
    }
    k: uint = 1
    if a[k] == 13 do fmt.println("unsigned")
    fmt.println(tail_item(a), item(a,j), item(a,-1))
}
'''
        self.observe(source, ['visit 1 0', 'first', 'visit 2 1', 'second',
                              'visit 3 1', 'comparison', 'unsigned', '17 13 17'])

    def test_first_trap_cancels_remaining_operands(self):
        self.source.write_text(STOPS)
        for profile, flags in (('checked', []), ('no-assert', ['-disable-assert']),
                               ('optimized', ['-o:speed', '-disable-assert'])):
            exe = self.root / (profile + composition_run.EXE_SUFFIX)
            build = self.invoke('rust', command='build', directory=True,
                                flags=[*flags, '-thread-count:1', '-out:'+str(exe)])
            self.assertEqual(build.returncode, 0, build.stderr)
            for name, expected in STOP_CASES.items():
                with self.subTest(profile=profile, path=name):
                    run = subprocess.run([exe, name], cwd=self.root, text=True, capture_output=True, timeout=20)
                    self.assertEqual(run.stdout.splitlines(), expected, run.stderr[:400])
                    self.assertNotEqual(run.returncode, 0)
                    if name in ('length', 'right'):
                        self.assertIn('3 is out of range 0..<3', run.stderr)
                    elif name == 'reverse':
                        self.assertIn('slice', run.stderr.lower())
                    else:
                        self.assertIn(order.BOUNDS, run.stderr)
