"""Independent event predictions for evaluation of Thor sequence reads.

The reference calculations never consume generated Odin or reader evidence.
Every stdout line is observed, so a dropped or doubled call fails even when
the final value happens to be unchanged.
"""
import subprocess
import unittest

from tests import test_rust_compiler as native
from verification.practical import composition_run


PRELUDE = '''package main
import "core:fmt"

visit :: proc(site, value: int) -> int {
    fmt.println("visit", site, value)
    return value
}
receiver :: proc(data: []int) -> []int {
    fmt.println("base")
    return data
}
'''

DATA = (11, 13, 17, 19, 23)
GRID = (DATA, (29, 31, 37, 41, 43))
INPUTS = (-1, 0, 1)


def observations():
    """Pair each source expression with its specified computation."""
    return (
        ('a[visit(1,i)+visit(2,j)]',
         lambda v,i,j: DATA[v(1,i)+v(2,j)]),
        ('a[visit(2,j)+visit(1,i)]',
         lambda v,i,j: DATA[v(2,j)+v(1,i)]),
        ('a[visit(1,i)-visit(1,i)]',
         lambda v,i,j: DATA[v(1,i)-v(1,i)]),
        ('a[visit(1,i)*0+visit(2,j)]',
         lambda v,i,j: DATA[v(1,i)*0+v(2,j)]),
        ('a[visit(3,visit(1,i)+visit(2,j))-visit(4,i)]',
         lambda v,i,j: DATA[v(3,v(1,i)+v(2,j))-v(4,i)]),
        ('a[-(visit(1,i)+visit(2,j))*visit(3,i)]',
         lambda v,i,j: DATA[-(v(1,i)+v(2,j))*v(3,i)]),
        ('a[visit(1,i)+visit(2,j)*visit(3,i)]',
         lambda v,i,j: DATA[v(1,i)+v(2,j)*v(3,i)]),
        ('grid[visit(1,i)][visit(2,j)]',
         lambda v,i,j: GRID[v(1,i)][v(2,j)]),
        ('grid[visit(1,i)][visit(2,j)+visit(3,i)]',
         lambda v,i,j: GRID[v(1,i)][v(2,j)+v(3,i)]),
        ('a[keys[visit(1,i)]+visit(2,j)]',
         lambda v,i,j: DATA[(-1,0,1)[v(1,i)]+v(2,j)]),
        ('a[visit(1,i)] < a[visit(2,j)]',
         lambda v,i,j: DATA[v(1,i)] < DATA[v(2,j)]),
        ('a[visit(1,i)] == 11 && a[visit(2,j)] == 13',
         lambda v,i,j: DATA[v(1,i)] == 11 and DATA[v(2,j)] == 13),
        ('a[visit(1,i)] == 11 || a[visit(2,j)] == 13',
         lambda v,i,j: DATA[v(1,i)] == 11 or DATA[v(2,j)] == 13),
        ('(a[visit(1,i)] == 11 || a[visit(2,j)] == 13) && a[visit(3,i+j)] > 13',
         lambda v,i,j: (DATA[v(1,i)] == 11 or DATA[v(2,j)] == 13) and DATA[v(3,i+j)] > 13),
        ('a[visit(1,i)] == 11 || a[visit(2,j)] == 13 && a[visit(3,i+j)] > 13',
         lambda v,i,j: DATA[v(1,i)] == 11 or DATA[v(2,j)] == 13 and DATA[v(3,i+j)] > 13),
    )


def grid_program():
    cases = observations()
    exprs = '\n'.join(f'    fmt.println("result", {index}, {expr})'
                      for index, (expr, _) in enumerate(cases))
    return PRELUDE+'''sample :: proc(i,j: int) {
    a := [5]int{11,13,17,19,23}
    keys := [3]int{-1,0,1}
    grid := [2][5]int{a, {29,31,37,41,43}}
''' + exprs + '''
    _ = receiver(a[:])[visit(4,i)+visit(5,j)]
    fmt.println("size", size_of(receiver(a[:])[visit(6,j)]))
}
main :: proc() {
    for i in -1..=1 {
        for j in -1..=1 {sample(i,j)}
    }
}
'''


def predicted():
    lines = []

    def visit(site, value):
        lines.append(f'visit {site} {value}')
        return value

    for i in INPUTS:
        for j in INPUTS:
            for index, (_, evaluate) in enumerate(observations()):
                value = evaluate(visit, i, j)
                lines.append(f'result {index} {str(value).lower()}')
            lines.append('base')
            visit(4, i)
            visit(5, j)
            lines.append('size 8')
    return lines


STATE = PRELUDE+'''
move :: proc(i: ^int) -> int {
    fmt.println("move", i^)
    i^ += 1
    return 0
}
swap_view :: proc(xs: ^[]int, other: []int) -> int {
    fmt.println("swap")
    xs^ = other
    return -1
}
early :: proc(a: []int, i: int) -> int {
    if a[visit(6,i)] == 11 do return 41
    return a[visit(7,-1)]
}
project :: proc(grid: [2][3]int) -> int {
    return grid[visit(8,-1)][visit(9,1)]
}
main :: proc() {
    a := [3]int{11,13,17}
    other := [2]int{29,31}
    i := 0
    first := a[i+move(&i)]
    fmt.println("first", first, i)
    i = 0
    second := a[move(&i)+i]
    fmt.println("second", second, i)
    i = 0
    third := a[move(&i)+move(&i)+i]
    fmt.println("third", third, i)
    view := a[:]
    v := receiver(view)[swap_view(&view, other[:])]
    fmt.println("views", v, view[0])
    for j:=0; j<len(a) && a[visit(5,j)]>0; j+=1 {continue}
    fmt.println("early", early(a[:],0))
    fmt.println("late", early(a[:],1))
    fmt.println("value base", project([2][3]int{a,{29,31,37}}))
}
'''
STATE_EXPECTED = [
    'move 0', 'first 11 1', 'move 0', 'second 13 1',
    'move 0', 'move 1', 'third 17 2', 'base', 'swap', 'views 17 29',
    'visit 5 0', 'visit 5 1', 'visit 5 2',
    'visit 6 0', 'early 41', 'visit 6 1', 'visit 7 -1', 'late 17',
    'visit 8 -1', 'visit 9 1', 'value base 31',
]



# Use a single checked binary for each profile. Out-of-range paths are
# never requested with bounds checks disabled. Every site before the stop
# emits one line, so a different failure cannot stand in for the right one.
STOPS = PRELUDE+'''import "core:os"
fail :: proc(site:int) -> int {
    fmt.println("stop", site)
    panic("bound evaluation stopped")
}
bad_row :: proc(grid: [2][3]int) -> int {
    return grid[visit(1,-3)][visit(2,0)]
}
main :: proc() {
    a := [3]int{11,13,17}
    grid := [2][3]int{a, {29,31,37}}
    mode := os.args[1]
    switch mode {
    case "row":
        _ = grid[visit(1,-3)][visit(2,0)]
    case "value-row":
        _ = bad_row(grid)
    case "column":
        _ = grid[visit(1,-1)][visit(2,-4)]
    case "receiver":
        _ = receiver(a[:])[visit(1,-3)+visit(2,-1)]
    case "left":
        _ = a[fail(1)+visit(2,0)]
    case "argument":
        _ = a[visit(1,0)+visit(3,fail(2))+visit(4,0)]
    case "compare":
        if a[visit(1,-4)] == a[visit(2,0)] do return
    case "guard":
        if a[visit(1,0)] == 11 && a[visit(2,-4)] > 0 || a[visit(3,1)] > 0 do return
    case "skip":
        if a[visit(1,0)] != 11 && a[fail(2)] > 0 do return
        if a[visit(3,-1)] == 17 || a[fail(4)] > 0 {
            fmt.println("done")
            return
        }
    }
    fmt.println("unexpected continuation")
}
'''
BOUNDS = 'normalized sequence bound is out of range'
FAILED = 'bound evaluation stopped'
STOP_CASES = {
    'row': (['visit 1 -3'], BOUNDS),
    'value-row': (['visit 1 -3'], BOUNDS),
    'column': (['visit 1 -1', 'visit 2 -4'], BOUNDS),
    'receiver': (['base', 'visit 1 -3', 'visit 2 -1'], BOUNDS),
    'left': (['stop 1'], FAILED),
    'argument': (['visit 1 0', 'stop 2'], FAILED),
    'compare': (['visit 1 -4'], BOUNDS),
    'guard': (['visit 1 0', 'visit 2 -4'], BOUNDS),
    'skip': (['visit 1 0', 'visit 3 -1', 'done'], None),
}


class EvaluationOrder(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def observe(self, text, expected):
        for profile in composition_run.PROFILES:
            with self.subTest(profile=profile):
                composition_run.run_one(text, profile, expected, None, native.RUST)

    def test_order_grid(self):
        source, expected = grid_program(), predicted()
        self.observe(source, expected)

    def test_successive_reads_see_prior_mutation_and_skips(self):
        self.observe(STATE, STATE_EXPECTED)

    def test_effect_prefix_at_first_stop(self):
        self.source.write_text(STOPS)
        for profile, flags in (('checked', []), ('no-assert', ['-disable-assert']),
                               ('optimized', ['-o:speed', '-disable-assert'])):
            exe = self.root / (profile + composition_run.EXE_SUFFIX)
            build = self.invoke('rust', command='build', directory=True,
                                flags=[*flags, '-thread-count:1', '-out:'+str(exe)])
            self.assertEqual(build.returncode, 0, build.stderr)
            for name, (expected, reason) in STOP_CASES.items():
                with self.subTest(profile=profile, path=name):
                    run = subprocess.run([exe, name], cwd=self.root, text=True, capture_output=True, timeout=20)
                    self.assertEqual(run.stdout.splitlines(), expected, run.stderr[:400])
                    if reason is None:
                        self.assertEqual(run.returncode, 0, run.stderr)
                        self.assertEqual(run.stderr, '')
                    else:
                        self.assertNotEqual(run.returncode, 0)
                        self.assertIn(reason, run.stderr)
