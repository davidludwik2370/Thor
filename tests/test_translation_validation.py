"""Validate the observable traces of real lowered programs in every mode."""
import itertools
import shutil
import unittest

from tests import test_rust_compiler as base
from tools import check_vet_source as proof


# Five independent choices per program. The model has no dependency on
# generated Odin names, pretty-printing or the compiler's control-flow graph.
GATES = (
    ('(A && B) || C', '(.either (.both (.atom 1) (.atom 2)) (.atom 3))'),
    ('(A || B) && C', '(.both (.either (.atom 1) (.atom 2)) (.atom 3))'),
    ('A && (B || C)', '(.both (.atom 1) (.either (.atom 2) (.atom 3)))'),
    ('A || (B && C)', '(.either (.atom 1) (.both (.atom 2) (.atom 3)))'),
)
CHOICES = list(itertools.product((False, True), repeat=5))


def program():
    parts = ['''package main
import "core:fmt"
mark :: proc(site: int) -> int { fmt.print(site, ",", sep=""); return site }
probe :: proc(site: int, flag: bool) -> bool { _ = mark(site); return flag }
subject :: proc(flag: bool) -> int {
    _ = mark(4)
    if flag { return 0 }
    return 1
}
attempt :: proc(flag: bool) -> (int, bool) { return mark(5), flag }
''']
    calls = []
    for i, (gate, _) in enumerate(GATES):
        for n, var in enumerate('ABC', 1):
            gate = gate.replace(var, f'probe({n}, {var.lower()})')
        parts.append(f'''choose_{i} :: proc(a,b,c,d,e: bool) -> int {{
    defer _ = mark(9)
    if {gate} {{
        defer _ = mark(8)
        z := switch subject(d) {{ case < 1: mark(6); case: mark(10) }}
        if z == 6 {{ return z }}
    }} else {{
        _ = mark(11)
    }}
    defer _ = mark(12)
    return attempt(e) or_else mark(7)
}}
''')
        for j, flags in enumerate(CHOICES):
            args = ','.join(str(f).lower() for f in flags)
            calls.append(f'    r_{i}_{j} := choose_{i}({args})\n    fmt.printfln("|%d", r_{i}_{j})')
    return ''.join(parts)+'main :: proc() {\n'+'\n'.join(calls)+'\n}\n'


def reference(i, flags):
    # Independent of both the compiler and Lean, also runs without Lean.
    trace = []

    def take(n):
        trace.append(n)
        return flags[n-1]

    guards = (lambda: (take(1) and take(2)) or take(3),
              lambda: (take(1) or take(2)) and take(3),
              lambda: take(1) and (take(2) or take(3)),
              lambda: take(1) or (take(2) and take(3)))
    if guards[i]():
        early = take(4)
        trace.extend([6 if early else 10, 8])
        if early:
            return trace+[9], 6
    else:
        trace.append(11)
    if take(5):
        return trace+[12, 9], 5
    return trace+[7, 12, 9], 7


def kernel_check(rows):
    # Generate proof obligations from parsed native observations, never
    # splice unvalidated output into the theorem.
    declarations = ['import ThorLower', 'open ThorLower']
    for n, (events, result) in enumerate(rows):
        i, j = divmod(n, len(CHOICES))
        env = str([False, *CHOICES[j]]).lower()
        declarations.append(
            f'example : spec (fun i => {env}[i]?.getD false) (examplePlan {GATES[i][1]}) = '
            f'({events}, some {result}) := by rw [← preserves]; decide +kernel')
    with proof.kernel(('ThorLower',)) as (lean, script):
        script.write_text('\n'.join(declarations)+'\n', encoding='utf-8')
        lean(str(script))


class Translation(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def test_all_paths(self):
        self.source.write_text(program(), encoding='ascii')
        expected = [reference(i, flags) for i in range(len(GATES)) for flags in CHOICES]
        observations = []
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            run = self.invoke('rust', flags=flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            rows = []
            for line in run.stdout.splitlines():
                trace, result = line.split(',|')
                rows.append(([int(x) for x in trace.split(',')], int(result)))
            self.assertEqual(rows, expected, flags)
            observations.append(rows)
        # Identical traces need one replay for all three configurations.
        if shutil.which('lean'):
            kernel_check(observations[0])
