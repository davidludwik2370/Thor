"""The examples compare the local compiler against the Lean calibration bytes."""
import json
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest
from verification import native_pair

HERE = Path(__file__).resolve().parent
THOR = HERE.parents[1] / "thor"
FIXTURES = HERE / 'fixtures'
PROFILES = ((), ('-disable-assert',),
            ('-disable-assert', '-no-bounds-check', '-no-type-assert', '-o:speed'))


def diagnostic_span(text, error):
    # Thor indexes UTF-8 bytes. A multibyte character may precede the span.
    pos = error['pos']
    return text.encode('utf8')[pos['offset']:pos['end_offset']].decode('utf8')


class Pilot(unittest.TestCase):
    def run_command(self, *args, overlay=None):
        # The reference compiler on macOS has intermittently crashed in
        # parallel LLVM type generation. Keep separate pilots concurrent.
        # Never retry an observation or change Thor's own invocation.
        if args[:2] in (('odin', 'run'), ('odin', 'build')) and platform.system() == 'Darwin':
            end = args.index('--') if '--' in args else len(args)
            if not any(str(arg).startswith('-thread-count:') for arg in args[:end]):
                args = (*args[:end], '-thread-count:1', *args[end:])
        return subprocess.run(args, cwd=self.directory, text=True, capture_output=True,
                              env=dict(os.environ, **overlay) if overlay else None, timeout=90)

    def setUp(self):
        work = tempfile.TemporaryDirectory(prefix="phase3-pilot-")
        self.addCleanup(work.cleanup)
        self.directory = Path(work.name)

    def test_returned_address_tracks_nested_field_after_replacement(self):
        source = (FIXTURES / 'inline-field-address/main.thor').read_text()
        file = self.directory / 'main.thor'
        file.write_text(source)
        # Odin uses the equivalent fixed-array index on the same two-element field.
        other = self.directory / 'reference'
        other.mkdir()
        (other / 'main.odin').write_text(source.replace('right[-1]', 'right[1]'))
        expected = '8\n4 7 42 0\n'
        for flags in PROFILES:
            with self.subTest(flags=flags):
                direct = self.run_command('odin', 'run', other, *flags)
                self.assertEqual(direct.returncode, 0, direct.stderr)
                self.assertEqual(direct.stdout, expected)
                for action in ('build', 'run', 'vet'):
                    options = [f for f in flags if action != 'vet' or not f.startswith('-o:')]
                    result = self.run_command(THOR, action, *options)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    if action == 'run':
                        self.assertEqual(result.stdout, direct.stdout)
                    if action == 'vet':
                        self.assertIn('Memory safety:', result.stderr)

        # Remove the unrelated write so only the mutable borrow can fail.
        bad = ''.join(line for line in source.splitlines(True) if 'box = Box{' not in line)
        file.write_text(bad.replace('box := Box{}', 'box :> Box{}'))
        for flags in PROFILES:
            with self.subTest(immutable=True, flags=flags):
                rejected = self.run_command(THOR, 'build', *flags)
                self.assertNotEqual(rejected.returncode, 0)
                self.assertIn("Cannot take a mutable address of immutable storage 'box'", rejected.stderr)
                self.assertIn("last(&box)", rejected.stderr)

    def test_nested_slice_keeps_its_elements_when_the_outer_array_grows(self):
        source = """package main
import "core:fmt"
Pair :: struct { x, y: int }
Row :: struct { flag: bool, data: []Pair }

main :: proc() {
    pair := [2]Pair{{1,2},{3,4}}
    rows := make([dynamic]Row, 2, 2)
    defer delete(rows)
    rows[1].data = pair[:]
    before := rows[1]
    y := &rows[1].data[-1].y
    reserve(&rows, 4)
    y^ = 11
    before.data[0].x = 9
    fmt.println(rows[1].data[0].x, rows[1].data[-1].y, pair[1].y)
    rows[1] = Row{}
    fmt.println(len(rows[1].data), before.data[-1].y, y^)
}
"""
        self.check_native_pair(source, source.replace('[-1]', '[1]'), '9 11 11\n0 11 11\n')

    def test_reassigned_callback_uses_type_defaults_and_selected_captures(self):
        source = """package main
import "core:fmt"

Printer :: proc(y: int, extra := 7, text := #caller_expression(y))
make_printer :: proc($N: int) -> Printer {
    report :: proc(x, d: int, spelling: string) {
        fmt.println(N, x + d, spelling)
    }
    return report
}
main :: proc() {
    f := make_printer(8)
    old := f
    f = make_printer(9)
    old(y=1+1)
    f(y=1+1)
    f(y=1+1, extra=3)
}
"""
        self.check_native_pair(source, source, '8 9 1 + 1\n9 9 1 + 1\n9 5 1 + 1\n')

    def check_native_pair(self, source, odin, expected):
        (self.directory / 'main.thor').write_text(source)
        other = self.directory / 'reference'
        other.mkdir()
        (other / 'main.odin').write_text(odin)
        for flags in PROFILES:
            with self.subTest(flags=flags), native_pair.environments(self.directory, 'build-run') as pair:
                direct = self.run_command('odin', 'run', other, *flags)
                self.assertEqual(direct.returncode, 0, direct.stderr)
                self.assertEqual(direct.stdout, expected)
                for action, overlay in (('build',pair[0]), ('run',pair[1]), ('vet',None)):
                    args = [f for f in flags if action != 'vet' or not f.startswith('-o:')]
                    res = self.run_command(THOR, action, *args, overlay=overlay)
                    self.assertEqual(res.returncode, 0, res.stderr)
                    if action == 'run':
                        self.assertEqual(res.stdout, direct.stdout)
                    if action == 'vet':
                        self.assertRegex(res.stderr, r'Memory safety: (safe|undetermined)\b')

    def check_rejected_pair(self, source, diagnostic):
        (self.directory / 'main.thor').write_text(source)
        other = self.directory / 'reference'
        other.mkdir(exist_ok=True)
        (other / 'main.odin').write_text(source)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                direct = self.run_command('odin', 'build', other, *flags)
                self.assertNotEqual(direct.returncode, 0, direct.stderr)
                self.assertIn(diagnostic, direct.stderr)
                for action in ('build', 'run', 'vet'):
                    args = [f for f in flags if action != 'vet' or not f.startswith('-o:')]
                    res = self.run_command(THOR, action, *args)
                    self.assertNotEqual(res.returncode, 0, res.stderr)
                    self.assertIn(diagnostic, res.stderr)

    def test_local_when_visibility(self):
        # Native local declaration collection and statement checking
        # can bind the same spelling to two different declarations.
        source = """package main
import "core:fmt"
x :: 1
main :: proc() {
    {
        when x == 1 {
            x :: 7
            fmt.println(99)
        } else {
            fmt.println(77)
        }
        when x == 7 { fmt.println(x) }
    }
    {
        when x == 7 { fmt.println(x+1) }
        x :: 7
    }
}
"""
        self.check_native_pair(source, source, "77\n7\n8\n")

    def test_local_when_variable_is_not_constant(self):
        self.check_rejected_pair("""package main
x :: 1
main :: proc() {
    x := 7
    when x == 1 { _ = x }
}
""", "Non-constant boolean 'when' condition")

    def test_name_visibility_at_original_cursor(self):
        source = """package main
import "core:fmt"
x :: 1
main :: proc() {
    {
        defer fmt.println(x)
        x, y := x+1, x
        x += 3
        fmt.println(x, y)
    }
    {
        y := x
        x :: 7
        fmt.println(y, x)
    }
}
"""
        self.check_native_pair(source, source, "5 1\n1\n7 7\n")

    def test_name_visibility_redeclaration(self):
        self.check_rejected_pair("""package main
main :: proc() {
    x := 2
    y, x := x, 3
    _ = y+x
}
""", "Redeclaration of 'x'")

    def test_name_visibility_alias_cycle(self):
        self.check_rejected_pair("""package main
x :: 1
main :: proc() {
    y := x
    x :: x+1
    _ = y
}
""", "Illegal declaration cycle")

    def test_infer_callback_type_from_reordered_arguments(self):
        source = """package main
import "core:fmt"
Id :: distinct int
Alias :: Id
Other :: distinct int
step :: proc(x: Alias) -> Id { return x+1 }
twice :: proc(f: proc($T)->T, x: T) -> T { return f(f(x)) }
classify :: proc{concrete, generic}
generic :: proc(x: $A) -> int { return 10 }
concrete :: proc(x: Id) -> int { return 20 }
main :: proc() {
    out := twice(x=Id(7), f=step)
    fmt.println(out, classify(out), classify(Other(9)))
}
"""
        self.check_native_pair(source, source, '9 20 10\n')
        mismatch = source.replace('-> Id { return x+1 }', '-> Other { return Other(x+1) }')
        self.check_rejected_pair(mismatch, 'Cannot determine polymorphic type')

    def test_candidate_argument_conversions(self):
        source = """package main
import "core:fmt"
narrow :: proc(#any_int v: u8) -> int { return int(v) }
wide :: proc(v: int) -> int { return -v }
choose :: proc{narrow, wide}
other :: proc{wide, narrow}
combine :: proc(n: int, row: ..f64, scale: int = 1) -> int {
    return n + int(row[0] + row[1]) * scale
}
pair :: proc() -> (int, f64) { return 2, 3.5 }
main :: proc() {
    n := i32(259)
    fmt.println(choose(4), other(4), choose(v=n), other(n))
    fmt.println(combine(pair(), 4, scale=2))
    fmt.println(#run choose(4), #run other(u8(3)))
}
"""
        self.check_native_pair(source, source.replace('#run ', ''), '-4 -4 3 3\n16\n-4 3\n')

    def test_overload_identity_default_preference_and_tie(self):
        source = """package main
import "core:fmt"
by_int :: proc(x: int) -> int { return 1 }
by_i64 :: proc(x: i64) -> int { return 2 }
by_float :: proc(x: f64) -> int { return 4 }
with_default :: proc(x: int, extra := 0) -> int { return 8 }
wide :: proc(x: $A) -> int { return 16 }
number :: proc{by_i64, by_int, by_float}
slot :: proc{with_default, by_int}
fallback :: proc{wide, by_int}
main :: proc() {
    fmt.println(number(4), number(i64(4)), number(4.0))
    fmt.println(slot(7), slot(7, 1), fallback(int(7)), fallback(true))
}
"""
        self.check_native_pair(source, source, '1 2 4\n1 8 1 16\n')
        tied = """package main
left :: proc(x:int,y: f32)->int{return 1}
right :: proc(x: f32,y:int)->int{return 2}
choose :: proc{left,right}
main :: proc(){_=choose(1,1)}
"""
        self.check_rejected_pair(tied, 'Ambiguous procedure group call')

    def test_staging_keeps_the_original_library_binding(self):
        # Both files bind st, with different meanings. A constant alias
        # keeps the meaning of its initializer through another alias.
        (self.directory / "main.thor").write_text("""package main
import st "core:fmt"
again :: (dup)
count :: proc() -> int {
    a := again("abc")
    defer delete(a)
    return len(a)
}
n :: #run count()
main :: proc() { st.println(n) }
""")
        qualified = """package main
import st "core:strings"
dup :: st.clone
"""
        selected = """package main
import _ "core:strings" / clone
dup :: clone
"""
        local = """package main
import st "core:strings"
import "core:fmt"
dup :: proc(s: string) -> string { fmt.println(s); return st.clone(s) }
"""
        for case, source in (("qualified", qualified), ("selected", selected), ("local", local)):
            (self.directory / "lib.thor").write_text(source)
            for flags in PROFILES:
                for action in ("build", "run", "vet"):
                    with self.subTest(case=case, flags=flags, action=action):
                        args = [f for f in flags if action != "vet" or not f.startswith("-o:")]
                        result = self.run_command(THOR, action, *args)
                        if case == "local":
                            self.assertNotEqual(result.returncode, 0, result.stderr)
                            self.assertIn("lib.thor(4:", result.stderr)
                            self.assertIn("fmt.println", result.stderr)
                            self.assertIn("I/O", result.stderr)
                        else:
                            self.assertEqual(result.returncode, 0, result.stderr)
                            if action == "run":
                                self.assertEqual(result.stdout, "3\n")

    def test_required_result_consumed_by_an_enclosing_call(self):
        source = """package main
import "core:fmt"
row :: fn() -> []int { a := make([]int, 1); a[0] = 5; return a }
head :: proc(xs: []int) -> int { return xs[0] }
v :: EXPRESSION
main :: proc() { fmt.println(v) }
"""
        for expr in ("#run head(row())", "#run head(#run row())", "#run row()"):
            (self.directory / "main.thor").write_text(source.replace("EXPRESSION", expr))
            for action in ("build", "run", "vet"):
                with self.subTest(expr=expr, action=action):
                    result = self.run_command(THOR, action, "--comptime=required")
                    if expr == "#run row()":
                        self.assertNotEqual(result.returncode, 0, result.stderr)
                        self.assertIn("runtime binding", result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if action == "run":
                            self.assertEqual(result.stdout, "5\n")

    def test_reached_host_guards_across_files(self):
        (self.directory / "lib.thor").write_text("""package main
select_value :: proc(n: int) -> int { return n }
matches :: proc(n: int) -> bool { return n == 7 }
""")
        source = """package main
import "core:fmt"
when #run matches(7) {
    option :: #run select_value(3)
} else {
    option :: #run unused()
}
answer :: #switch #run select_value(option) {
    case 1: -1
    case 3, #run unused(): 12
    case: -2
}
main :: proc() { fmt.println(answer) }
"""
        for hit in (True, False):
            text = source if hit else source.replace("case 3,", "case 4,")
            (self.directory / "main.thor").write_text(text)
            for action in ("build", "run", "vet"):
                with self.subTest(hit=hit, action=action):
                    result = self.run_command(THOR, action, "--comptime=required")
                    if hit:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if action == "run":
                            self.assertEqual(result.stdout, "12\n")
                    else:
                        self.assertNotEqual(result.returncode, 0, result.stderr)
                        self.assertIn("main.thor(10:13)", result.stderr)
                        self.assertIn("#run unused()", result.stderr)

    def test_contract_binding_survives_other_attributes(self):
        good = """package main
@(private, contract={.read(len), .read(cap), .read(número)})
first :: proc(len, cap, número: []int) -> int {
    return len[0] + cap[0] + número[0]
}
main :: proc() {
    data := [1]int{5}
    _ = first(data[:], data[:], data[:])
}
"""
        unused = good.split('    data :=')[0] + '}\n'
        writes = unused.replace('    return', '    len[0] = 3\n    return')
        for label, source in [('called', good), ('unused', unused), ('invalid', writes)]:
            (self.directory / 'main.thor').write_text(source)
            for action in ('build', 'run', 'vet'):
                with self.subTest(label=label, action=action):
                    result = self.run_command(THOR, action, '-json-errors')
                    if label == 'invalid':
                        self.assertEqual(result.returncode, 1, result.stderr)
                        errors = json.loads(result.stderr)['errors']
                        self.assertEqual(len(errors), 1)
                        error = errors[0]
                        self.assertIn("'len' is written", error['msgs'][0])
                        self.assertEqual(error['pos']['line'], 2)
                        self.assertEqual(error['related'][0]['pos']['line'], 4)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)

    def test_active_diagnostic_roots_are_shared(self):
        missing = """package main
main :: proc() {
    /* 🌱 */ values := [1, 2, 3]
    _ = values[first:last]
}
"""
        policy = missing.replace('}\n', """    @(unused, vet_ignore={.unused}) held := 3
    _ = held
}
""")
        staged = """package main
f :: proc(k: int) -> int {
    if k == 0 do panic("no value")
    return k
}
answer :: #run f(0)
main :: proc() {}
"""
        inactive = staged.replace('answer :: #run f(0)', 'when false { answer :: #run f(0) }')
        for label, source, locations, notes in (
            ('peers', missing, [(4, 16), (4, 22)], []),
            ('policy', policy, [(6, 9)], [5]),
            ('required', staged, [(6, 11)], [3]),
            ('inactive', inactive, [], []),
        ):
            path = self.directory / 'main.thor'
            path.write_text(source)
            for action in ('build', 'run', 'vet'):
                with self.subTest(label=label, action=action):
                    result = self.run_command(THOR, action, '-json-errors')
                    self.assertEqual(result.returncode, int(bool(locations)), result.stderr)
                    if not locations:
                        continue
                    errors = json.loads(result.stderr)['errors']
                    self.assertEqual([(e['pos']['line'], e['pos']['column']) for e in errors],
                                     locations)
                    for e in errors:
                        self.assertEqual(Path(e['pos']['file']).resolve(), path.resolve())
                    self.assertEqual([n['pos']['line'] for e in errors
                                      for n in e.get('related', [])], notes)
                    if label == 'peers':
                        self.assertEqual([diagnostic_span(source, e) for e in errors],
                                         ['first', 'last'])
                    elif label == 'policy':
                        self.assertEqual(diagnostic_span(source, errors[0]), 'held')
                    else:
                        self.assertIn('panic: no value', errors[0]['msgs'][0])

    def test_static_value_layout_boundary(self):
        scalars = """package main
import "core:fmt"
mixed :: proc() -> complex64 { return complex(1.0, 2.0) }
little :: proc() -> i32le { return i32le(4) }
main :: proc() {
    z := #run mixed()
    i := #run little()
    fmt.println(int(real(z)), int(imag(z)), int(i))
}
"""
        nested = """package main
Vec :: DEPTHint
create :: proc() -> Vec { return Vec{} }
main :: proc() { a := #run create(); _ = a }
"""
        tree = """package main
Node :: struct {xs: []Node}
create :: proc() -> Node { return Node{} }
main :: proc() {
    a := #run create()
    _ = a
}
"""
        for label, source, accepted in (
                ("scalars", scalars, True),
                ("level24", nested.replace("DEPTH", "[1]" * 24), True),
                ("level25", nested.replace("DEPTH", "[1]" * 25), False),
                ("recursive", tree, False)):
            (self.directory / "main.thor").write_text(source)
            for action in ("build", "run", "vet"):
                with self.subTest(label=label, action=action):
                    result = self.run_command(THOR, action, "--comptime=required")
                    if accepted:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if label == "scalars" and action == "run":
                            self.assertEqual(result.stdout.strip(), "1 2 4")
                    else:
                        self.assertNotEqual(result.returncode, 0, result.stderr)
                        self.assertIn("main.thor(3:21)", result.stderr)
                        self.assertIn("deeper than 24 levels", result.stderr)

    def test_rest_arguments_use_the_same_selected_header(self):
        (self.directory / "main.thor").write_text("""package main
import "core:fmt"
sum :: proc(nums: ..int) -> int {
    total := 0
    for n in nums { total += n }
    return total
}
product :: proc(a, b: int) -> int { return a*b }
choose :: proc{sum,product}
zero :: #run sum()
one :: #run sum(2)
many :: #run sum(2,4,8)
named :: #run sum(nums=[]int{3,4})
spread :: #run sum(..[]int{3,4})
main :: proc() {
    fixed := #run choose(2,4)
    fmt.println(zero,one,many,named,spread,fixed)
}
""")
        for action in ("build", "run", "vet"):
            with self.subTest(action=action):
                result = self.run_command(THOR, action, "--comptime=required")
                self.assertEqual(result.returncode, 0, result.stderr)
                if action == "run":
                    self.assertEqual(result.stdout.strip(), "0 2 14 7 7 8")

    def test_guard_cannot_supply_its_own_cross_file_operand(self):
        (self.directory / "main.thor").write_text("""package main
import "core:fmt"
when #run pick(n) { VALUE :: 11 } else { VALUE :: -1 }
main :: proc() { fmt.println(VALUE) }
""")
        source = """package main
pick :: proc(k: int) -> bool {
    if k == 0 do return true
    return pick(k - 1)
}
when flag { n :: count } else { n :: 1 }
flag :: true
count :: 3
"""
        for cycle in (False, True):
            body = source.replace("flag :: true", "flag :: VALUE == 11") if cycle else source
            (self.directory / "lib.thor").write_text(body)
            for action in ("build", "run", "vet"):
                with self.subTest(cycle=cycle, action=action):
                    result = self.run_command(THOR, action, "--comptime=required")
                    if cycle:
                        self.assertNotEqual(result.returncode, 0, result.stderr)
                        self.assertIn("main.thor(3:6)", result.stderr)
                        self.assertIn("Cyclic #run or automatic fn constant dependency", result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if action == "run":
                            self.assertEqual(result.stdout, "11\n")

    def test_readonly_callback_inference_and_rebinding(self):
        source = """package main
import "core:fmt"
Reader :: proc(#ro xs: []int) -> int
first :: proc(xs: []int) -> int { return xs[0] }
call :: proc(f: Reader, xs: []int) -> int { return f(xs) }
main :: proc() {
    data :> []int{42}
    cb :> first
    fmt.println(call(first, data), call(cb, data))
}
"""
        odin = source.replace('#ro ', '').replace(' :> ', ' := ')
        self.check_native_pair(source, odin, '42 42\n')
        file = self.directory / 'main.thor'
        for name, variant in (
            ('mutable', source.replace('cb :> first', 'cb := first')),
            ('requires_write', source.replace('first :: proc(xs', 'first :: proc(#mut xs')),
            ('writer', source.replace('return xs[0]', 'xs[0] += 1; return xs[0]')),
            ('forwarded_write', source.replace('first :: proc',
                'bump :: proc(xs: []int) { xs[0] += 1 }\nfirst :: proc').replace(
                'return xs[0]', 'bump(xs); return xs[0]')),
        ):
            file.write_text(variant)
            for flags in PROFILES:
                for action in ('build', 'run', 'vet'):
                    with self.subTest(case=name, action=action, flags=flags):
                        args = [f for f in flags if action != 'vet' or not f.startswith('-o:')]
                        res = self.run_command(THOR, action, *args)
                        self.assertNotEqual(res.returncode, 0, res.stderr)
                        self.assertIn('#ro callback parameter', res.stderr)

    def test_run_callback_through_nested_calls(self):
        source = """package main
import "core:fmt"
Step :: fn(x: int) -> int
two :: fn(x: int) -> int { x * 2 }
plus :: fn(x: int) -> int { x + 1 }
inside :: fn(f: Step, x: int) -> int { f(x) }
outside :: fn(f: Step, x: int) -> int { inside(f, inside(plus, x)) }
answer :: #run outside(two, 6)
main :: proc() { fmt.println(answer, outside(plus, 6)) }
"""
        odin = """package main
import "core:fmt"
Step :: proc(x: int) -> int
two :: proc(x: int) -> int { return x * 2 }
plus :: proc(x: int) -> int { return x + 1 }
inside :: proc(f: Step, x: int) -> int { return f(x) }
outside :: proc(f: Step, x: int) -> int { return inside(f, inside(plus, x)) }
main :: proc() { fmt.println(outside(two, 6), outside(plus, 6)) }
"""
        self.check_native_pair(source, odin, '14 8\n')
        self.check_callback_barrier(source.replace('x * 2', '#runtime (x * 2)'), '14 8\n')

    def check_callback_barrier(self, blocked_source, expected):
        (self.directory / 'main.thor').write_text(blocked_source)
        for flags in PROFILES:
            for action in ('build', 'run', 'vet'):
                with self.subTest(through_callback=True, flags=flags, action=action):
                    args = [f for f in flags if action != 'vet' or not f.startswith('-o:')]
                    blocked = self.run_command(THOR, action, *args)
                    self.assertNotEqual(blocked.returncode, 0, blocked.stderr)
                    self.assertIn('#runtime', blocked.stderr)
                    resumed = self.run_command(THOR, action, '--comptime=override', *args)
                    self.assertEqual(resumed.returncode, 0, resumed.stderr)
                    if action == 'run':
                        self.assertEqual(resumed.stdout, expected)

    def test_run_argument_types_through_records(self):
        source = """package main
import "core:fmt"
Square :: fn(int) -> int
Box :: struct { action: Square }
square :: fn(x: int) -> int { x*x }
apply :: fn(x: int, box: Box) -> int { box.action(x) }
answer :: #run apply(8, Box{square})
main :: proc() { fmt.println(answer) }
"""
        odin = source.replace('fn(', 'proc(').replace('{ x*x }', '{ return x*x }').replace(
            '{ box.action(x) }', '{ return box.action(x) }').replace(
            'answer :: #run apply(8, Box{square})\n', '').replace(
            'fmt.println(answer)', 'fmt.println(apply(8, Box{square}))')
        self.check_native_pair(source, odin, '64\n')
        self.check_callback_barrier(source.replace('{ x*x }', '{ return #runtime (x*x) }'), '64\n')
        file = self.directory / 'main.thor'
        for field, reason in (('^int', 'pointer'), ('[dynamic]int', 'dynamic')):
            # A known constant and an ignored field cannot waive public input rules.
            file.write_text(f"""package main
Box :: struct {{ value: {field} }}
ignore :: proc(x: Box) -> int {{ return 2 }}
answer :: #run ignore(Box{{}})
main :: proc() {{ _ = answer }}
""")
            for flags in PROFILES:
                for action in ('build', 'run', 'vet'):
                    with self.subTest(field=field, flags=flags, action=action):
                        args = [f for f in flags if action != 'vet' or not f.startswith('-o:')]
                        res = self.run_command(THOR, action, *args)
                        self.assertNotEqual(res.returncode, 0, res.stderr)
                        self.assertIn(reason, res.stderr.lower())

    def test_query_uses_expanded_types_and_preserves_explicit_result(self):
        source = """package main
import "core:fmt"
import ti "thor:intrinsics"

Job :: struct { left, right: int }
Pair :: struct { a, b: int }
calculate :: proc(x, y: int) -> (sum, product: int) {
    fmt.println("called")
    return x+y, x*y
}
first :: proc(jobs: []$J, callback: $F,
    $R: typeid = ti.result_type_of(callback(**J{})),
) -> R {
    return compress_values(callback(**jobs[0]))
}
main :: proc() {
    jobs := []Job{{2,3}}
    result := first(callback=calculate, jobs=jobs)
    fmt.println(result.sum, result.product)
    other := first(jobs, calculate, Pair)
    fmt.println(other.a, other.b)
}
"""
        odin = source.replace('import ti "thor:intrinsics"',
                              'Result :: struct { sum, product: int }').replace(
            '$R: typeid = ti.result_type_of(callback(**J{}))', '$R: typeid').replace(
            'callback=calculate, jobs=jobs', 'jobs, calculate, Result')
        self.check_native_pair(source, odin, 'called\n5 6\ncalled\n5 6\n')

    def test_only_omitted_type_requires_well_typed_query(self):
        # The body never invokes the callback. Only its default depends on it.
        source = """package main
import "core:fmt"
import ti "thor:intrinsics"

Job :: struct { left: int, right: bool }
Pair :: struct { a, b: int }
calculate :: proc(x, y: int) -> (sum, product: int) {
    fmt.println("called")
    return x+y, x*y
}
first :: proc(jobs: []$J, callback: $F,
    $R: typeid = ti.result_type_of(callback(**J{})),
) -> R {
    return R{}
}
main :: proc() {
    jobs := []Job{{2,true}}
    result := first(callback=calculate, jobs=jobs)
    fmt.println(result.sum, result.product)
}
"""
        file = self.directory / 'main.thor'
        for explicit in (False, True):
            file.write_text(source.replace(
                'callback=calculate, jobs=jobs', 'jobs, calculate, Pair').replace(
                'result.sum, result.product', 'result.a, result.b') if explicit else source)
            for flags in PROFILES:
                for action in ('build', 'run', 'vet'):
                    with self.subTest(action=action, flags=flags, explicit=explicit):
                        args = [f for f in flags if action != 'vet' or not f.startswith('-o:')]
                        res = self.run_command(THOR, action, *args)
                        if explicit:
                            self.assertEqual(res.returncode, 0, res.stderr)
                            if action == 'run':
                                self.assertEqual(res.stdout, '0 0\n')
                        else:
                            self.assertNotEqual(res.returncode, 0, res.stderr)
                            self.assertIn('bool', res.stderr)
                            self.assertIn('int', res.stderr)
                            self.assertIn('first(callback=calculate, jobs=jobs)', res.stderr)

    def test_argument_spelling_precedes_expansion_and_specialization(self):
        source = """package main
import "core:fmt"
pair :: proc() -> (int, int) { return 1, 2 }
show :: proc(a, b, c: int, first :> #caller_expression(a),
             second :> #caller_expression(b), third :> #caller_expression(c)) {
    fmt.printf("%d %d %d [%s] [%s] [%s]\\n", a, b, c, first, second, third)
}
pick :: proc($N: int, x: int, nText :> #caller_expression(N),
             xText :> #caller_expression(x), whole :> #caller_expression) {
    fmt.printf("%d %d [%s] [%s] [%s]\\n", N, x, nText, xText, whole)
}
display :: proc(x: int, s: string) { fmt.println(x, s) }
main :: proc() {
    show(pair(), 8)
    pick(x=4+5, N=1+2)
    cb: proc(y: int, t := #caller_expression(y)) = display
    cb(y=2+3)
}
"""
        expected = ("1 2 8 [pair()] [8] []\n"
                    "3 9 [1 + 2] [4 + 5] [pick(x = 4 + 5, N = 1 + 2)]\n"
                    "5 2 + 3\n")
        (self.directory / "main.thor").write_text(source)
        for flags in PROFILES:
            for action in ("build", "run", "vet"):
                with self.subTest(action=action, flags=flags):
                    options = [f for f in flags if action != "vet" or not f.startswith("-o:")]
                    result = self.run_command(THOR, action, *options)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    if action == "run":
                        self.assertEqual(result.stdout, expected)

    def test_correction_batch_has_no_stale_verdict_and_is_stable(self):
        before = (FIXTURES / 'corrections/before.thor').read_bytes()
        after = (FIXTURES / 'corrections/after.thor').read_bytes()
        file = self.directory / 'main.thor'
        for flags in PROFILES:
            with self.subTest(flags=flags):
                file.write_bytes(before)
                # Analysis accepts the check flags. Optimization is build/run only.
                vet_flags = tuple(f for f in flags if not f.startswith('-o:'))
                for action in ('build', 'run', 'vet'):
                    plain = self.run_command(THOR, action, *(vet_flags if action == "vet" else flags))
                    self.assertEqual(plain.returncode, 0, plain.stderr)
                    if action == 'run':
                        self.assertEqual(plain.stdout, '42\n')
                    if action == 'vet':
                        self.assertIn('Memory safety:', plain.stderr)
                    self.assertEqual(file.read_bytes(), before)

                for first in (True, False):
                    applied = self.run_command(THOR, 'vet', '--apply', *vet_flags)
                    self.assertEqual(applied.returncode, 0, applied.stderr)
                    self.assertEqual('Applied 5 corrections.' in applied.stdout, first)
                    self.assertNotIn('Memory safety:', applied.stdout + applied.stderr)
                    self.assertEqual(file.read_bytes(), after)
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual((result.returncode, result.stdout), (0, '42\n'), result.stderr)
                self.assertEqual(file.read_bytes(), after)

    def test_correction_request_distinguishes_prompt_and_data(self):
        before = (FIXTURES / 'corrections/before.thor').read_bytes()
        after = (FIXTURES / 'corrections/after.thor').read_bytes()
        path = self.directory / 'main.thor'
        for args, reply, expected in [
            (['run', '--', '--apply'], '', before),
            (['vet', '--cache-dir', '--apply'], '', before),
            (['vet', '--ask'], 'no\n', before),
            (['vet', '--ask'], 'yesterday\n', before),
            (['vet', '--ask'], '  Yes \n', after),
        ]:
            with self.subTest(args=args, reply=reply):
                path.write_bytes(before)
                result = subprocess.run([THOR, *args], input=reply, text=True, capture_output=True,
                                        cwd=self.directory, timeout=90)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(path.read_bytes(), expected)

    def test_imported_resource_bytes_and_existence_change_without_source_edits(self):
        root = self.directory
        package = root / 'sub'
        package.mkdir()
        (root / 'main.thor').write_text(
            'package main\nimport "core:fmt"\nimport "sub"\n'
            'main :: proc() { fmt.println(sub.DATA, sub.HERE) }\n')
        (package / 'lib.thor').write_text(
            'package sub\nDATA :: #load("payload.txt", string)\nHERE :: #exists("feature.txt")\n')
        # Same leaf name in the entry directory is a deliberate decoy.
        (root / 'payload.txt').write_text('entry')
        (root / 'feature.txt').write_text('entry')
        image = root / (root.name + ('.exe' if platform.system() == 'Windows' else ''))
        for flags in PROFILES:
            for text, present in [('first', False), ('other', True), ('first', False)]:
                with self.subTest(flags=flags, text=text, present=present):
                    (package / 'payload.txt').write_text(text)
                    marker = package / 'feature.txt'
                    if present:
                        marker.write_bytes(b'')
                    else:
                        marker.unlink(missing_ok=True)
                    expected = f'{text} {str(present).lower()}\n'
                    build = self.run_command(THOR, 'build', *flags)
                    self.assertEqual(build.returncode, 0, build.stderr)
                    launched = self.run_command(image)
                    invoked = self.run_command(THOR, 'run', *flags)
                    for result in (launched, invoked):
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(result.stdout, expected)
                    vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                    self.assertEqual(vet.returncode, 0, vet.stderr)
                    self.assertEqual(json.loads(vet.stderr)['error_count'], 0)

    def test_native_repairs_preserve_locations_and_execution(self):
        source = self.directory / 'main.thor'
        program = ('package main\nimport "core:fmt"\n'
                   'tick :: proc(x: int) -> int { fmt.println(x); return x }\n'
                   'main :: proc() {\n'
                   '    if true { /* π */ first := tick(1) }\n'
                   '    if true do second := tick(2)\n}\n')
        path = str(source.resolve())
        for profile in PROFILES:
            for action in ('build', 'run', 'vet'):
                options = tuple(f for f in profile if action != 'vet' or not f.startswith('-o:'))
                for mode in ('ordinary', 'promote', 'error'):
                    with self.subTest(profile=profile, action=action, mode=mode):
                        raw = (program.replace('tick(2)', 'tick(missing)')
                               if mode == 'error' else program).encode()
                        source.write_bytes(raw)
                        strict = ('-warnings-as-errors',) if mode == 'promote' else ()
                        result = self.run_command(THOR, action, '--diagnostic-format=json',
                                                  *options, *strict)
                        after = source.read_bytes()
                        self.assertEqual(after, raw)
                        self.assertEqual(result.returncode, int(mode != 'ordinary'), result.stderr)
                        stdout = '1\n2\n' if action == 'run' and mode == 'ordinary' else ''
                        self.assertEqual(result.stdout, stdout)
                        packet = json.loads(result.stderr)
                        expected = [('error' if strict else 'warning', name,
                                     f"'{name}' declared but not used") for name in ('first', 'second')]
                        if mode == 'error':
                            expected.append(('error', 'missing', 'Undeclared name: missing'))
                        self.assertEqual(packet['error_count'], sum(t == 'error' for t, _, _ in expected))
                        self.assertEqual(len(packet['errors']), len(expected))
                        for row, (kind, name, message) in zip(packet['errors'], expected):
                            pos = row['pos']
                            start = raw.index(name.encode())
                            self.assertEqual((row['type'], row['msgs'][0]), (kind, message))
                            self.assertEqual((pos['file'], pos['offset'], pos['end_offset']),
                                             (path, start, start + len(name)))
                            self.assertEqual((pos['line'], pos['end_line']),
                                             (5, 5) if name == 'first' else (6, 6))

    def test_warning_priority_and_vet_exit(self):
        # Distinguish a duplicate source warning from Odin, a vet finding
        # promoted by build, and an incomplete project-level verdict.
        source = self.directory / 'main.thor'
        raw = ('package main\nimport "core:fmt"\nmain :: proc() {\n'
               '    if true { /* π */ first := 1 }\n'
               '    if true do second := 2\n    fmt.println("ok")\n}\n').encode()
        source.write_bytes(raw)
        path = str(source.resolve())
        cases = [
            ('vet', (), 0, 'warning', 'thor/unused'),
            ('build', ('--vet=unused',), 1, 'error', 'thor/unused'),
            ('run', ('--vet=unused',), 0, 'warning', 'thor/unused'),
            ('build', ('-ignore-warnings',), 0, None, None),
            ('run', ('-ignore-warnings',), 0, None, None),
            ('vet', ('-ignore-warnings',), 0, None, None),
            ('vet', ('-warnings-as-errors',), 1, 'error', None),
            ('vet', ('--unverified=error', '-no-bounds-check'), 0, 'warning', 'thor/unused'),
        ]
        for profile in PROFILES:
            for action, extra, exit_code, level, code in cases:
                with self.subTest(action=action, profile=profile, options=extra):
                    flags = [f for f in profile if action != 'vet' or not f.startswith('-o:')]
                    flags.extend(f for f in extra if f not in flags)
                    if action == 'vet' and '--unverified=error' not in flags:
                        flags.append('--unverified')
                    result = self.run_command(THOR, action, *flags, '--diagnostic-format', 'json')
                    after = source.read_bytes()
                    self.assertEqual(after, raw)
                    self.assertEqual(result.returncode, exit_code, result.stderr)
                    self.assertEqual(result.stdout, 'ok\n' if action == 'run' else '')
                    packet = json.loads(result.stderr)
                    self.assertEqual(packet['error_count'], 2 if level == 'error' else 0)
                    self.assertEqual(len(packet['errors']), 2 if level else 0, packet)
                    for row, name in zip(packet['errors'], ('first', 'second')):
                        self.assertEqual((row['type'], row.get('code')), (level, code))
                        self.assertEqual(row['msgs'], [f"'{name}' declared but not used"])
                        pos = row['pos']
                        self.assertEqual((pos['file'], pos['offset']), (path, raw.index(name.encode())))
                    if action == 'vet' and not exit_code:
                        report = packet['memory_safety']
                        reasons = report['undetermined']
                        if '-no-bounds-check' in flags:
                            self.assertEqual(report['verdict'], 'undetermined')
                            self.assertIn('-no-bounds-check', reasons[0]['message'])
                        elif '-disable-assert' in flags:
                            self.assertEqual(report['verdict'], 'undetermined')
                            self.assertEqual(reasons[0]['operation'], 'import "core:fmt"')
                            self.assertIn('no reviewed profile', reasons[0]['message'])
                        else:
                            self.assertEqual((report['verdict'], reasons), ('safe', []))
                    else:
                        self.assertNotIn('memory_safety', packet)

    def test_failed_import_prefers_current_directory_and_original_span(self):
        root = self.directory.resolve()
        sub = root / 'sub'
        sub.mkdir()
        main, child = root / 'main.thor', sub / 'lib.thor'
        main.write_text('package main\n// π\nimport "sub"\nimport side "sibling" / spare\n'
                        'main :: proc() { sub.go(); spare() }\n')
        child.write_text('package sub\nimport "other"\ngo :: proc() { other.go() }\n')

        def missing(source, clause, where):
            raw = source.read_bytes()
            start = raw.index(clause)
            for command in ('build', 'run', 'vet', 'check', 'transpile'):
                with self.subTest(source=source.name, command=command, path=where):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    data = json.loads(result.stderr)
                    self.assertEqual(data['error_count'], 1, data)
                    issue, = data['errors']
                    pos = issue['pos']
                    self.assertEqual(Path(pos['file']).resolve(), source)
                    self.assertEqual((pos['offset'], pos['end_offset']), (start, start + len(clause)))
                    self.assertEqual(issue['stage'], 'thor')
                    self.assertIn(f'imported package does not exist: {where}', issue['msgs'])

        # Check before descent. Repairing only the sibling must expose
        # the nested error, even on a repeated build in this directory.
        missing(main, b'import side "sibling"', root / 'sibling')
        sibling = root / 'sibling'
        sibling.mkdir()
        (sibling / 'lib.thor').write_text('package sibling\nspare :: proc() {}\n')
        missing(child, b'import "other"', sub / 'other')
        other = sub / 'other'
        other.mkdir()
        (other / 'lib.thor').write_text('package other\ngo :: proc() {}\n')
        for command in ('build', 'run', 'vet'):
            with self.subTest(restored=command):
                result = self.run_command(THOR, command, '--diagnostic-format=json')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertNotIn('missing-package', result.stderr)
                self.assertNotIn('imported package does not exist', result.stderr)

    def test_standalone_controls(self):
        from . import standalone
        for name in ['quad.thor','two files']:
            with self.subTest(fixture=name):
                errors = standalone.exercise(FIXTURES/name)
                self.assertEqual(errors,[])

    def test_separator_diagnostics_keep_the_real_token_and_block_end(self):
        path = self.directory / 'main.thor'
        for body, token, reason in (
                ('x y', 'y', "expected ';'"),
                ('x /* é */ two', 'two', "expected ';'"),
                ('if true { x y }', 'y', "expected ';'"),
                ('x := 1 23', '23', "expected ';'"),
                ('p(a /* α */ second)', 'second', "expected ','"),
                ('p(1, x 42)', '42', "expected ','")):
            text = 'package main\nmain :: proc(){ ' + body + ' }\n'
            path.write_text(text)
            for command in ('check', 'build', 'vet'):
                with self.subTest(body=body, command=command):
                    result = self.run_command(THOR, command, '-json-errors')
                    self.assertNotEqual(result.returncode, 0)
                    errors = json.loads(result.stderr)['errors']
                    self.assertEqual(len(errors), 1, errors)
                    error = errors[0]
                    self.assertIn(reason, error['msgs'][0])
                    self.assertEqual(diagnostic_span(text, error), token)
                    self.assertEqual(error['pos']['offset'], text.encode().rindex(token.encode()))
        path.write_text('package main\nmain :: proc(){ x y; x z }\n')
        result = self.run_command(THOR, 'check', '-json-errors')
        errors = json.loads(result.stderr)['errors']
        self.assertEqual([diagnostic_span(path.read_text(), e) for e in errors], ['y', 'z'])
        path.write_text('package main\np :: proc(a,b:int) {}\n'
                        'main :: proc(){ p(1,2); p(1 + 2, 3)\np(3,4) }\n')
        result = self.run_command(THOR, 'check')
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_standalone_initializers_and_policy_are_independent(self):
        from . import standalone
        path = self.directory / 'main.thor'
        path.write_text('''package main
calls: int
next :: proc() -> int { calls += 1; return calls }
main :: proc() {
    if true { unused := next() }
    if false { skipped := next() } else { other :> next() }
    for _ in 0..<2 do item := next()
    if calls != 4 { panic("wrong number of initializations") }
}
''')
        for flags in PROFILES:
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'transpile', *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                package = Path(result.stdout.strip())
                cwd = self.directory.resolve()
                manifest = standalone.output_manifest(cwd, package)
                data = json.loads(manifest.read_bytes())
                self.assertFalse(data['odin_environment'])
                actual = data['odin_flags']
                self.assertCountEqual([x for x in actual if not x.startswith('-collection:')], flags)
                data['odin_flags'] = [x for x in actual if x.startswith('-collection:')]
                settings = standalone.collection_flags(cwd, manifest, data)
                native = self.run_command('odin', 'run', package, *settings, *flags)
                self.assertEqual(native.returncode, 0, native.stderr)
        for flag in ('-warnings-as-errors', '-vet-unused-variables', '--raw-diagnostics'):
            with self.subTest(flag=flag):
                result = self.run_command(THOR, 'check', flag)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('not used', result.stderr)
        checked = self.run_command(THOR, 'check')
        self.assertEqual(checked.returncode, 0, checked.stderr)
        self.assertIn("'unused' declared but not used", checked.stderr)

    def test_standalone_numeric_sdk_aliases_and_native_build(self):
        from . import standalone_sdk
        path = self.directory / 'main.thor'
        path.write_text('''package main
import "core:fmt"
import m "core:math"
import t "core:time"
convert :: fn(d: t.Duration) -> f64 { m.floor(t.duration_minutes(d)) }
main :: proc() { d := 90*t.Second; fmt.println(convert(d) == 1) }
''')
        for command in ('transpile', 'run', 'transpile'):
            result = self.run_command(THOR, command)
            self.assertEqual(result.returncode, 0, result.stderr)
            if command == 'run':
                self.assertEqual(result.stdout, 'true\n')
            else:
                package = Path(result.stdout.strip())
                missing = standalone_sdk.compare(self.directory.resolve(), package, 'true\n')
                self.assertIsNone(missing)
        original = path.read_text()
        path.write_text(original.replace('{ m.floor', '{ t.sleep(d); return m.floor'))
        for command in ('transpile', 'check'):
            result = self.run_command(THOR, command)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("cannot call 't.sleep'", result.stderr)

    def test_standalone_imported_native_unused_initializer(self):
        from . import standalone
        dep = self.directory / 'library'
        dep.mkdir()
        (dep / 'work.odin').write_text('''package library
calls: int
next :: proc() -> int { calls += 1; return calls }
work :: proc() { if true { unused := next() }; if true do another := next() }
''')
        (self.directory / 'main.thor').write_text('''package main
import "library"
main :: proc() { library.work(); if library.calls != 2 { panic("wrong count") } }
''')
        result = self.run_command(THOR, 'transpile')
        self.assertEqual(result.returncode, 0, result.stderr)
        package = Path(result.stdout.strip())
        settings = standalone.collection_args(self.directory.resolve(), package)
        for flags in PROFILES:
            native = self.run_command('odin', 'run', package, *settings, *flags)
            self.assertEqual(native.returncode, 0, native.stderr)
        checked = self.run_command(THOR, 'check')
        self.assertEqual(checked.returncode, 0, checked.stderr)
        self.assertIn("'unused' declared but not used", checked.stderr)
        self.assertIn("work.odin", checked.stderr)

    def test_preserve_lines_with_caller_location_in_sibling(self):
        path = self.directory / 'main.thor'
        before = ('package main\r\nimport "core:math"\r\nimport "core:fmt"\r\n'
                  'main :: proc() { fmt.println(place()) }\r\n').encode()
        path.write_bytes(before)
        (self.directory / 'place.thor').write_text(
            'package main\nplace :: proc(loc := #caller_location) -> int { return int(loc.line) }\n')
        expected = before.replace(b'import "core:math"', b'')
        for _ in range(2):
            applied = self.run_command(THOR, 'vet', '--apply')
            self.assertEqual(applied.returncode, 0, applied.stderr)
            self.assertEqual(path.read_bytes(), expected)
            run = self.run_command(THOR, 'run')
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout, '4\n')

    def test_inline_import_removal_preserves_comments_and_caller_column(self):
        path = self.directory / 'main.thor'
        unused = 'import "core:math";'
        before = ('package main\nimport "core:fmt"\n' + unused +
                  ' /* é */ main :: proc() { fmt.println(place()) }\n'
                  'place :: fn(loc :> #caller_location) -> int { return int(loc.column) }\n')
        path.write_text(before)
        prior = self.run_command(THOR, 'run')
        self.assertEqual(prior.returncode, 0, prior.stderr)
        self.assertGreater(int(prior.stdout), len(unused))
        edit = self.run_command(THOR, 'vet', '--apply')
        self.assertEqual(edit.returncode, 0, edit.stderr)
        self.assertEqual(path.read_text(), before.replace(unused, ' ' * len(unused)))
        after = self.run_command(THOR, 'run')
        self.assertEqual(after.returncode, 0, after.stderr)
        self.assertEqual(after.stdout, prior.stdout)

    def test_collection_root_and_real_escape_named_sibling_do_not_collide(self):
        from hashlib import sha256
        root = 'lib=a'
        sibling = '__thor_dir_' + sha256(root.encode()).hexdigest()
        flags = []
        for key, parent, value in [('first', root, 1), ('second', sibling, 2)]:
            lib = self.directory / parent / 'nested' / 'lib'
            lib.mkdir(parents=True)
            (lib / 'def.odin').write_text(f'package {key}\nnumber :: {value}\n')
            flags.append(f'-collection:{key}={parent}')
        (self.directory / 'main.thor').write_text(
            'package main\nimport a "first:nested/lib"\nimport b "second:nested/lib"\n'
            'main :: proc() { if a.number != 1 || b.number != 2 { panic("wrong package") } }\n')
        for mode in ((), ('--no-cache',), ()):
            result = self.run_command(THOR, 'run', *flags, *mode)
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_unedited_packages_with_collections(self):
        from . import standalone
        for name in ['basic','parallel','imports','no_alloc','big_numbers','switch_comparisons']:
            with self.subTest(example=name):
                errors = standalone.exercise(THOR.parent / 'examples' / name, collections=True)
                self.assertEqual(errors,[])

    def test_same_absolute_entry_resolves_collections_from_each_caller(self):
        # The entry and argument vector stay fixed while the caller changes.
        source = self.directory.resolve() / 'entry.thor'
        source.write_text('package main\nimport "core:fmt"\nimport "dep:lib"\n'
                          'main :: proc() { fmt.println(lib.value()) }\n')
        callers = []
        for name, n in [('first dir', 17), ('second dir', 29)]:
            cwd = self.directory / name
            lib = cwd / 'deps' / 'lib'
            lib.mkdir(parents=True)
            (lib / 'lib.thor').write_text(
                f'package lib\nvalue :: proc() -> int {{ return {n} }}\n')
            callers.append((cwd, f'{n}\n'))

        for flags in PROFILES:
            for cwd, expected in [*callers, callers[0]]:
                for action in ('build', 'run', 'vet'):
                    with self.subTest(caller=cwd.name, flags=flags, action=action):
                        extra = [flag for flag in flags
                                 if action != 'vet' or not flag.startswith('-o:')]
                        if action == 'build':
                            extra.append('-out:built')
                        result = subprocess.run(
                            [THOR, action, source, '-collection:dep=deps', *extra],
                            cwd=cwd, text=True, capture_output=True, timeout=90)
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if action == 'build':
                            result = subprocess.run([cwd / 'built'], cwd=cwd, text=True,
                                                    capture_output=True, timeout=30)
                            self.assertEqual(result.returncode, 0, result.stderr)
                        if action == 'vet':
                            self.assertIn('Memory safety:', result.stderr)
                        else:
                            self.assertEqual(result.stdout, expected)

    def test_generated_collections_do_not_replace_user_roots(self):
        from . import standalone
        source = self.directory / 'entry.thor'
        source.write_text('package main\nimport "thor:basic"\n'
                          'main :: proc() { basic.print("ok") }\n')
        base = ['__thor_project', '__thor_runtime']
        for suffixes, free in [(['', '_'], '__'), (['', '__'], '_')]:
            with self.subTest(occupied=suffixes):
                user = {stem+suffix: self.directory.resolve() / (stem+suffix+' dir')
                        for stem in base for suffix in suffixes}
                for folder in user.values():
                    folder.mkdir(exist_ok=True)
                args = [f'-collection:{k}={v}' for k, v in user.items()]
                result = self.run_command(THOR, 'transpile', source, *args)
                self.assertEqual(result.returncode, 0, result.stderr)
                entry = Path(result.stdout.strip())
                manifest = standalone.output_manifest(self.directory.resolve(), entry)
                flags = json.loads(manifest.read_bytes())['odin_flags']
                roots = {}
                for flag in flags:
                    self.assertTrue(flag.startswith('-collection:'))
                    name, path = flag.removeprefix('-collection:').split('=', 1)
                    self.assertNotIn(name, roots)
                    roots[name] = Path(path)
                self.assertEqual(set(roots), set(user) | {'thor'} | {stem+free for stem in base})
                for name, path in user.items():
                    self.assertEqual(roots[name], path)
                self.assertEqual(roots[base[0]+free], manifest.parent)
                self.assertEqual(roots[base[1]+free], roots['thor'])
                self.assertTrue(roots['thor'].is_dir())
                before = entry.read_bytes()
                direct = self.run_command('odin', 'check', entry, '-file', *flags)
                self.assertEqual(direct.returncode, 0, direct.stderr)
                self.assertEqual(entry.read_bytes(), before)

    def test_collection_overrides_with_reserved_names(self):
        from . import import_paths
        for flags in PROFILES:
            for key in ('library', 'thor'):
                with self.subTest(key=key, flags=flags):
                    failures = import_paths.probe(key, 'last', flags, modes=((),))
                    self.assertEqual(failures, [])

    def test_import_path_mismatch_is_specific(self):
        from . import import_paths
        for key in ('library', 'thor'):
            with self.subTest(key=key):
                failures = import_paths.probe(key, 'last=a')
                self.assertEqual(failures, [])

    def test_same_scalar_source_as_the_reference(self):
        from . import standalone
        # Lean reads these same bytes. Keep the generated package
        # unchanged for the standalone check, then use a separate copy
        # for behavioral calls that empty main would never make.
        source = (FIXTURES/'arithmetic.thor').read_bytes()
        (self.directory/'main.thor').write_bytes(source)
        for verb in ('build','run','vet'):
            result = self.run_command(THOR, verb)
            self.assertEqual(result.returncode, 0, result.stderr)
            if verb == 'vet':
                self.assertIn('Memory safety: safe', result.stderr + result.stdout)
        output = self.run_command(THOR, 'transpile')
        self.assertEqual(output.returncode, 0, output.stderr)
        package = Path(output.stdout.strip())
        cwd = self.directory.resolve()
        files = standalone.observe_all(cwd, package, True, True)
        paths = standalone.collection_args(cwd, package)
        check = self.run_command('odin', 'check', package, *paths)
        self.assertEqual(check.returncode, 0, check.stderr)
        self.assertEqual(standalone.observe_all(cwd, package, True, True), files)
        harness = self.directory/'arithmetic'
        harness.mkdir()
        for file in package.glob('*.odin'):
            (harness/file.name).write_bytes(file.read_bytes())
        (harness/'values_test.odin').write_text("""package main
import "core:testing"
@(test)
expect_values :: proc(t: ^testing.T) {
    v := sample(5)
    if v != -2 { panic("incorrect operand order") }
    m := sample(-9223372036854775808)
    if m != 8 { panic("incorrect word arithmetic") }
}
""")
        for flags in PROFILES:
            with self.subTest(profile=flags):
                result = self.run_command('odin', 'test', harness, *paths, *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn('Finished 1 test', result.stdout + result.stderr)
        self.assertEqual(standalone.observe_all(cwd, package, True, True), files)

    def check_ordinary(self, fixture, expected, verdicts):
        source = FIXTURES / fixture
        if source.is_file():
            shutil.copyfile(source, self.directory / source.name)
        else:
            shutil.copytree(source, self.directory, dirs_exist_ok=True)
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        for flags in PROFILES:
            with self.subTest(flags=flags), native_pair.environments(self.directory, 'build-run') as pair:
                build = self.run_command(THOR, 'build', *flags, overlay=pair[0])
                self.assertEqual(build.returncode, 0, build.stderr)
                launched = self.run_command(image)
                invoked = self.run_command(THOR, 'run', *flags, overlay=pair[1])
                for response in (launched, invoked):
                    self.assertEqual(response.returncode, 0, response.stderr)
                    self.assertEqual(response.stdout, expected)
        vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        self.assertEqual(vet.returncode, 0, vet.stderr)
        self.assertIn(json.loads(vet.stderr)['memory_safety']['verdict'], verdicts)
        output = self.run_command(THOR, 'transpile')
        self.assertEqual(output.returncode, 0, output.stderr)
        return Path(output.stdout.strip())

    def check_package(self, fixture, expected, verdicts=('safe',)):
        from . import standalone
        package = self.check_ordinary(fixture, expected, verdicts)
        cwd = self.directory.resolve()
        before = standalone.observe_all(cwd, package, True, True)
        mappings = standalone.collection_args(cwd, package)
        native = self.run_command('odin', 'run', package, *mappings)
        self.assertEqual(native.returncode, 0, native.stderr)
        self.assertEqual(native.stdout, expected)
        after = standalone.observe_all(cwd, package, True, True)
        self.assertEqual(after, before)

    def test_retained_specialization(self):
        self.check_package('retained-arm', '4\n4\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        original = path.read_text(encoding='utf8')
        changed = original.replace('5 { return N }', '5 { return "wrong" }')
        self.assertNotEqual(changed, original)
        # Only the first arm runs. The other instantiation must still be
        # checked and must not pick up a cached result for N=4.
        path.write_text(changed, encoding='utf8')
        for action in ('check', 'build', 'run', 'vet'):
            with self.subTest(action=action):
                bad = self.run_command(THOR, action)
                self.assertNotEqual(bad.returncode, 0)
                self.assertIn('main.thor(6:26)', bad.stderr)
                self.assertIn('main.thor(11:34)', bad.stderr)
                self.assertIn('emit($N=5)', bad.stderr)
                self.assertNotIn('emit($N=4)', bad.stderr)
                self.assertEqual(bad.stdout, '')
        # Now the bad alternative is removed before runtime type checking.
        removed = changed.replace('emit(4) if first else emit(5)', 'emit(4) when true else emit(5)')
        path.write_text(removed, encoding='utf8')
        pruned = self.run_command(THOR, 'run')
        self.assertEqual(pruned.returncode, 0, pruned.stderr)
        self.assertEqual(pruned.stdout, '4\n4\n')
        path.write_text(original.replace('choose(true)', 'choose(false)'), encoding='utf8')
        restored = self.run_command(THOR, 'run')
        self.assertEqual(restored.returncode, 0, restored.stderr)
        self.assertEqual(restored.stdout, '5\n5\n')

    def test_staged_package(self):
        # The decision contract permits abstention even for a proved-safe input.
        self.check_package('staging', '6\n9\n10\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        for old, new, line, col, reason in (
                ('is_zero(1)', 'is_zero(0)', 16, 26, 'compile-time known'),
                ('false &&', 'true &&', 18, 29, 'compile-time known'),
                ('for false', 'for true', 19, 33, 'compile-time known'),
                ('x + #run inc(1)', 'x + #runtime inc(1)', 26, 16, '#runtime')):
            with self.subTest(edit=new):
                self.assertEqual(source.count(old), 1)
                path.write_text(source.replace(old, new))
                for action in ('build', 'vet'):
                    response = self.run_command(THOR, action)
                    self.assertEqual(response.returncode, 1, response.stderr)
                    self.assertIn(f'main.thor({line}:{col})', response.stderr)
                    self.assertIn(reason, response.stderr)
        for old, new, flags, value in (
                ('x + #run inc(1)', 'x + #runtime inc(1)', ['--comptime=override'], 6),
                ('x + #run inc(1)', 'x + #run inc(6)', [], 11),
                ('for false', 'for is_zero(1)', ['--comptime=required'], 6),
                ('for false', 'for is_zero(1)', ['-debug'], 6),
                ('', '', [], 6)):
            with self.subTest(edit=new, flags=flags):
                path.write_text(source.replace(old, new))
                invoked = self.run_command(THOR, 'run', *flags)
                self.assertEqual(invoked.returncode, 0, invoked.stderr)
                self.assertEqual(invoked.stdout, f'{value}\n9\n10\n')

    def test_owned_returns(self):
        self.check_package('owners', '4\n8\n')
        path = self.directory / 'main.thor'
        src = path.read_text()
        for body, out in (
                ('alias := row; return alias', '4\n8\n'),
                ('defer delete(row); return make([]int, 1)', '0\n0\n'),
                ('alias := row; delete(alias); return make([]int, 1)', '0\n0\n'),
                ('if x > 6 { return row }; delete(row); return make([]int, 1)', '0\n8\n')):
            path.write_text(src.replace('return row', body))
            for flags in PROFILES:
                with self.subTest(body=body, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, out)

    def check_owner_cause(self, text, phrase, spans, commands=('build',)):
        path = self.directory / 'main.thor'
        path.write_text(text)
        for command in commands:
            with self.subTest(command=command):
                response = self.run_command(THOR, command, '--diagnostic-format=json')
                self.assertEqual(response.returncode, 1, response.stderr)
                self.assertEqual(response.stdout, '')
                messages = json.loads(response.stderr)['errors']
                first = messages[0]
                self.assertIn(phrase, first['msgs'][0])
                positions = [m['pos'] for m in [first, *first.get('related', [])]]
                self.assertEqual([(p['offset'], p['end_offset']) for p in positions], spans)
                for p in positions:
                    self.assertEqual(Path(p['file']).resolve(), path.resolve())

    def test_uncalled_row_contracts(self):
        self.check_package('row_contracts', '', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        src = path.read_text()
        loop = 'for row in rows { delete(row) }'
        for before, after, spans in (
                ('dst^ = data', '', [(15, 80)]),
                (' == 1', ' == 0', [(215, 268)]),
                ('return false', 'return true', [(152, 176)]),
                (loop, '', [(385, 397), (419, 423)])):
            with self.subTest(before=before):
                self.check_owner_cause(src.replace(before, after), 'contract:', spans,
                                       ('check', 'build', 'run', 'vet'))
        for variant in (src.replace('delete(row)', 'defer delete(row)'),
                        src.replace('.drain(rows)', '.consume(rows)').replace(loop, loop + '; delete(rows)')):
            path.write_text(variant)
            for flags in PROFILES:
                with self.subTest(profile=flags, variant=variant):
                    checked = self.run_command(THOR, 'build', *flags)
                    self.assertEqual(checked.returncode, 0, checked.stderr)

    def test_row_results_and_deferred_cleanup(self):
        self.check_package('row_results', '17\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        for keep, expected in [('true', '17\n'), ('false', '')]:
            variant = source.replace('data, true', 'data, ' + keep)
            path.write_text(variant)
            for flags in PROFILES:
                with self.subTest(keep=keep, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, expected)

    def test_destination_reordered_actuals(self):
        base = (FIXTURES / 'row_results/main.thor').read_text(encoding='utf8')
        with tempfile.TemporaryDirectory(prefix='transfer-args-') as tmp:
            main = Path(tmp).resolve() / 'main.thor'
            for flag, expected in [('true', '17\n'), ('false', '')]:
                with self.subTest(keep=flag):
                    source = base.replace('put(&saved, data, true)',
                                          f'put(keep={flag}, data=data, dst=&saved)')
                    self.assertNotEqual(source, base)
                    main.write_text(source, encoding='utf8')
                    self.check_package(main, expected, ('safe', 'undetermined'))

    def test_owning_row_reservation(self):
        # Force capacity changes after populated prefixes. Compare
        # row order and contents. Every successful insertion is cleaned
        # through the list, every refusal through its original owner.
        source = (FIXTURES / 'row_contracts/main.thor').read_text(encoding='utf8')
        source = source.replace('main :: proc() {}', """main :: proc() {
    list: [dynamic][]int
    defer delete(list)
    for i in 0..<21 {
        next := make([]int, 2)
        next[0] = i
        next[1] = i*i
        if !push(&list, next) {
            delete(next)
            panic("append failed")
        }
    }
    for row, i in list {
        if row[0] != i || row[1] != i*i { panic("order changed") }
        delete(row)
    }
    fmt.println(len(list))
}""").replace('package main', 'package main\nimport "core:fmt"')
        with tempfile.TemporaryDirectory(prefix='owning-rows-') as tmp:
            main = Path(tmp).resolve() / 'main.thor'
            for call in ('push(&list, next)', 'push(data=next, list=&list)'):
                with self.subTest(call=call):
                    variant = source.replace('push(&list, next)', call)
                    self.assertIn(call, variant)
                    main.write_text(variant, encoding='utf8')
                    self.check_package(main, '21\n', ('safe', 'undetermined'))

    def test_row_receiver_replay(self):
        # Mirror the source programs from P3GeneralRowRepeatedCalls. Keep the
        # first call and switch only the receiver of the second call.
        base = (FIXTURES / 'row_results/main.thor').read_text(encoding='utf8')
        separate = base.replace('if !push(&list, other) { delete(other) }', """second: [dynamic][]int
    defer delete(second)
    if !push(&second, other) { delete(other) }
    for part in second { delete(part) }""")
        source = (FIXTURES / 'contract_rows/main.thor').read_text(encoding='utf8')
        swapped = source.replace('list: ^[dynamic][]int, data: []int',
                                 'data: []int, list: ^[dynamic][]int')
        swapped = swapped.replace('push(&list, next)', 'push(next, &list)')
        calls = ''.join(
            f'    added{i} := make([]int, 1)\n'
            f'    if !push(&list, added{i}) {{ delete(added{i}) }}\n'
            for i in range(8))
        many = source.replace('    for entry in list', calls + '    for entry in list')
        self.assertNotEqual(base, separate)
        self.assertNotEqual(source, swapped)
        self.assertEqual(many.count('if !push('), 9)
        with tempfile.TemporaryDirectory(prefix='row-receiver-') as tmp:
            main = Path(tmp).resolve() / 'main.thor'
            for name, text in [('separate', separate), ('swapped', swapped), ('growth', many)]:
                with self.subTest(program=name):
                    main.write_text(text, encoding='utf8')
                    self.check_package(main, '17\n', ('safe', 'undetermined'))

    def test_row_reuse_after_pop(self):
        # Popping shortens the list. The overwritten spare slot can
        # retain bytes from the live, separately held former last row.
        source = """package main
import "core:fmt"
main :: proc() {
    rows: [dynamic][]int
    defer delete(rows)
    for i in 0..<9 {
        v := make([]int, 1)
        v[0] = i
        count := append(&rows, v)
        if count != 1 { panic("append failed") }
    }
    prior := pop(&rows)
    defer delete(prior)
    replacement := make([]int, 1)
    replacement[0] = 77
    count := append(&rows, replacement)
    if count != 1 { panic("replacement failed") }
    replacement[0] += 1
    fmt.println(prior[0], rows[8][0], rows[7][0], len(rows), cap(rows))
    for x in rows { delete(x) }
}
"""
        with tempfile.TemporaryDirectory(prefix='spare-row-') as tmp:
            main = Path(tmp).resolve() / 'main.thor'
            main.write_text(source, encoding='utf8')
            self.check_package(main, '8 78 7 9 16\n', ('safe', 'undetermined'))

    def test_row_products_across_edits(self):
        # Run the published executable independently. The run command
        # can build a different file and has its own cache history.
        path = self.directory / 'main.thor'
        exe = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        original = (FIXTURES / 'row_results/main.thor').read_text()
        for keep in [True, False, True]:
            text = original if keep else original.replace('data, true', 'data, false')
            path.write_text(text)
            out = '17\n' if keep else ''
            check = self.run_command(THOR, 'vet', '--unverified', '--diagnostic-format=json')
            self.assertEqual(check.returncode, 0, check.stderr)
            self.assertEqual(json.loads(check.stderr)['memory_safety']['verdict'], 'safe')
            build = self.run_command(THOR, 'build')
            self.assertEqual(build.returncode, 0, build.stderr)
            direct = self.run_command(exe, 'test input')
            invoked = self.run_command(THOR, 'run', '--no-cache', '--', 'test input')
            for result in [direct, invoked]:
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, out)
            self.assertEqual(path.read_text(), text)
            if not keep:
                # The bad procedure must fail before starting main.
                # The selected call would return before the missing assignment.
                self.check_owner_cause(text.replace('dst^ = data', ''), 'contract:',
                                       [(34, 99)], ('build', 'vet', 'run'))

    def test_row_alias_boundary(self):
        # A row remains usable until the row collection is drained.
        source = (FIXTURES / 'contract_rows/main.thor').read_text()
        path = self.directory / 'main.thor'
        valid = source.replace('    clear_rows(rows)',
                               '    alias := rows[1]\n    alias[0] = 23; fmt.println(alias[0])\n    clear_rows(rows)')
        path.write_text(valid)
        for flags in PROFILES:
            result = self.run_command(THOR, 'run', *flags)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, '17\n23\n')
        verdict = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        self.assertEqual(verdict.returncode, 0, verdict.stderr)
        self.assertEqual(json.loads(verdict.stderr)['memory_safety']['verdict'], 'safe')
        invalid = valid.replace('    delete(rows)', '    fmt.println(alias[0])\n    delete(rows)')
        offset = invalid.rindex('alias[0]')
        self.check_owner_cause(invalid, "live owner", [(offset, offset+5)], ('build', 'vet'))

    def test_contract_destinations_and_rows(self):
        self.check_package('contract_rows', '17\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        # An implied writable destination is equivalent to one explicit write.
        for variant in (source.replace('.write(dst), ', ''),
                        source.replace('put(&saved, data, true)', 'put(&saved, data, false)')):
            path.write_text(variant)
            for flags in PROFILES:
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, '17\n' if '.write(dst)' not in variant else '')
        for before, after, spans in (
                ('.write(dst)', '.read(dst)', [(75, 97)]),
                ('.write(dst)', '.write(dst), .write(dst)', [(57, 68)]),
                ('.owns(dst, data) if ok', '.owns(dst, data) if !ok', [(76, 99)]),
                ('dst^ = data', '', [(34, 99)]),
                (' == 1', ' == 0', [(234, 287)]),
                ('for row in rows { delete(row) }', '', [(404, 416), (438, 442)]),
                ('delete(rows)', 'delete(rows[0]); delete(rows)', [(972, 976)]),
                ('delete(saved)', 'delete(data)', [(650, 654), (579, 602)])):
            with self.subTest(after=after):
                self.check_owner_cause(source.replace(before, after), 'contract:', spans, ('build', 'vet'))

    def test_contract_relay(self):
        self.check_package('contract_relay', '42\n', ('safe', 'undetermined'))
        text = (self.directory / 'main.thor').read_text()
        for before, after, spans in (
                ('drop(moved)', '', [(815, 824)]),
                ('drop(moved)', 'drop(moved)\n    fmt.println(part[0])', [(857, 861), (815, 824)]),
                ('drop(moved)', 'drop(moved[:])', [(829, 843)]),
                ('pass(row)', 'pass(row[:])', [(815, 827)]),
                ('return send(y)', 'return send(y[:])', [(582, 592)])):
            with self.subTest(after=after):
                self.check_owner_cause(text.replace(before, after), 'contract:', spans, ('build', 'vet'))

    def test_contract_relay_guard(self):
        self.check_package('contract_relay_guard', '3\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        text = path.read_text()
        self.check_owner_cause(text.replace('if !ok', 'if ok'), 'contract:',
                               [(338, 339), (307, 321)], ('check', 'build', 'run', 'vet'))
        path.write_text(text.replace('pass(false, a)', 'pass(true, a)'))
        for flags in PROFILES:
            result = self.run_command(THOR, 'run', *flags)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, '3\n')

    def test_contract_relay_choice(self):
        self.check_package('contract_relay_choice', '0\n1\n', ('safe', 'undetermined'))
        text = (self.directory / 'main.thor').read_text()
        later = text.replace('    fmt.println(part[0])\n    step(b)',
                             '    step(b)\n    fmt.println(part[0])')
        self.check_owner_cause(later, 'contract:', [(461, 465)], ('build', 'vet'))
        # relay(b,a,true) selects a. The exclusive use of b is therefore
        # independent. The false and unresolved guards must still reject.
        self.check_owner_cause(later.replace('len(a) > len(b)', 'false'), 'contract:',
                               [(451,455)], ('build','vet'))
        path = self.directory / 'main.thor'
        path.write_text(later.replace('len(a) > len(b)', 'true'))
        for flags in PROFILES:
            run = self.run_command(THOR, 'run', *flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout, '0\n1\n')
        vet = self.run_command(THOR,'vet','--diagnostic-format=json')
        self.assertEqual(vet.returncode, 0, vet.stderr)
        self.assertEqual(json.loads(vet.stderr)['memory_safety']['verdict'], 'safe')

    def test_contract_surface_read(self):
        self.check_package('contract-surface-read', '17\n', ('safe', 'undetermined'))

    def test_contract_surface_write(self):
        self.check_package('contract-surface-write', '6\n', ('safe', 'undetermined'))

    def test_contract_surface_view(self):
        self.check_package('contract-surface-view', '13\n', ('safe', 'undetermined'))

    def test_contract_mixed_before(self):
        self.check_package('contract-mixed-before', '12\n39\n', ('safe', 'undetermined'))

    def test_contract_mixed_row_meaning(self):
        # Independent runtime check. The two Thor annotations carry
        # static information only. All operations remain unchanged.
        for case in ('table', 'list', 'growth', 'projected'):
            text = (FIXTURES / f'contract-mixed-{case}' / 'main.thor').read_text()
            odin = ''.join(line.replace('#ro ', '') for line in text.splitlines(True)
                           if not line.startswith('@(contract='))
            self.assertNotIn('@(contract=', odin)
            (self.directory / 'main.odin').write_text(odin)
            for flags in PROFILES:
                with self.subTest(case=case, flags=flags):
                    run = self.run_command('odin', 'run', 'main.odin', '-file', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, '12\n39\n')

    def test_contract_mixed_row_calls(self):
        for case in ('table', 'list', 'growth', 'projected'):
            with self.subTest(case=case):
                self.check_package('contract-mixed-' + case, '12\n39\n')

    def test_contract_mixed_nested(self):
        self.check_package('contract-mixed-nested', '12\n39\n', ('safe', 'undetermined'))

    def test_contract_mixed_returned(self):
        self.check_package('contract-mixed-returned', '12\n39\n', ('safe', 'undetermined'))

    def test_contract_mixed_owned(self):
        self.check_package('contract-mixed-owned', '12\n', ('safe', 'undetermined'))

    def test_contract_mixed_alternatives(self):
        self.check_package('contract-mixed-alternatives', '31\n47\n', ('safe', 'undetermined'))

    def test_contract_mixed_guards(self):
        self.check_package('contract-mixed-guards', '16\n', ('safe', 'undetermined'))

    def test_contract_mixed_cross(self):
        self.check_package('contract-mixed-cross', '', ('safe', 'undetermined'))

    def test_contract_product_relay(self):
        self.check_package('contract-product-relay', '31\n47\n', ('safe', 'undetermined'))

    def test_contract_product_twice(self):
        self.check_package('contract-product-twice', '31\n47\n59\n', ('safe', 'undetermined'))

    def test_contract_product_order(self):
        self.check_package('contract-product-order', '3\n2\n', ('safe', 'undetermined'))

    def test_contract_product_handoff_ordinary_meaning(self):
        # The contract is static. Check the same return and cleanup
        # with just the declaration annotation removed.
        text = (FIXTURES / 'contract-product-handoff' / 'main.thor').read_text()
        odin = ''.join(line for line in text.splitlines(True) if not line.startswith('@(contract='))
        self.assertEqual(text.count('@(contract='), 1)
        (self.directory / 'main.odin').write_text(odin)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                run = self.run_command('odin', 'run', 'main.odin', '-file', *flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout, '31\n47\n')

    def test_contract_product_handoff(self):
        self.check_package('contract-product-handoff', '31\n47\n')

    RESULT_SLOTS = (
        ('group', '2\n31\n47\n', 'defer fmt.println(len(saved))'),
        ('bare', '2\n31\n47\n', 'defer fmt.println(len(saved))'),
        ('nested', '17\n31\n47\n', 'result.marker'),
        ('branch', '23\n31\n47\n', 'make([]int, 2)'),
        ('explicit', '4\n2\n31\n47\n', 'defer fmt.println(len(part))'),
        ('swap', '0\n3\n2\n', 'r'),
        ('partial', '0\n1\n3\n2\n', 'r'),
        ('reset', '2\n31\n47\n', 'defer fmt.println(len(saved))'),
        ('shadow', '1\n2\n31\n47\n', 'defer fmt.println(len(saved))'),
        ('replace', '31\n47\n', 'b.inner.data'),
        ('pass', '31\n47\n', 'part, saved = xs[1:], make([]int, 2)'),
    )

    def test_contract_product_named_comparison(self):
        for name, expected, _ in self.RESULT_SLOTS:
            source = (FIXTURES / f'contract-product-{name}' / 'main.thor').read_text()
            lines = source.splitlines(True)
            annotations = [line for line in lines if line.startswith('@(contract=')]
            self.assertEqual(len(annotations), 2 if name == 'group' else 1)
            body = ''.join(line for line in lines if not line.startswith('@(contract='))
            for executable, ext in ((THOR, 'thor'), ('odin', 'odin')):
                directory = self.directory / f'{name}_{ext}'
                directory.mkdir()
                (directory / f'main.{ext}').write_text(body)
                for flags in PROFILES:
                    with self.subTest(case=name, language=ext, flags=flags):
                        result = self.run_command(executable, 'run', directory, *flags)
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(result.stdout, expected)

    def test_contract_product_named_slots(self):
        for name, expected, _ in self.RESULT_SLOTS:
            with self.subTest(case=name):
                self.check_package('contract-product-' + name, expected)

    def test_contract_product_returns(self):
        self.check_package('contract-product-returns', '31\n47\n', ('safe', 'undetermined'))

    def test_contract_product_fields(self):
        self.check_package('contract-product-fields', '31\n47\n', ('safe', 'undetermined'))

    def test_contract_product_paths(self):
        self.check_package('contract-product-paths', '31\n', ('safe', 'undetermined'))

    def test_contract_mixed_pair(self):
        self.check_package('contract-mixed-pair', '39\n12\n', ('safe', 'undetermined'))

    def test_contract_surface_capped(self):
        self.check_package('contract-surface-capped', '31\n31\n31\n',
                           ('safe', 'undetermined'))

    def test_contract_surface_capped_pair(self):
        self.check_package('contract-surface-capped-pair', '17\n17\n',
                           ('safe', 'undetermined'))

    def test_contract_surface_capped_mutation(self):
        before = (FIXTURES / 'contract-surface-locked-argument' / 'main.thor').read_text()
        text = before.replace('.read(xs)', '.write(xs)')
        self.assertNotEqual(text, before)
        altered = text.replace('return alias[0]', 'alias[0] = 4\n    return alias[0]')
        self.assertNotEqual(altered, text)
        (self.directory / 'main.thor').write_text(altered)
        for action in ('check', 'build', 'vet'):
            with self.subTest(action=action):
                response = self.run_command(THOR, action, '--diagnostic-format=json')
                self.assertEqual(response.returncode, 1, response.stderr)
                first = json.loads(response.stderr)['errors'][0]
                self.assertIn('read-only', first['msgs'][0])
                self.assertEqual(diagnostic_span(altered, first), 'alias[0]')

    def test_contract_surface_capped_relay_mutation(self):
        text = (FIXTURES / 'contract-surface-capped' / 'main.thor').read_text()
        altered = text.replace('return alias[0]', 'alias[0] = 4\n    return alias[0]')
        self.assertNotEqual(altered, text)
        (self.directory / 'main.thor').write_text(altered)
        for action in ('check', 'build', 'vet'):
            with self.subTest(action=action):
                response = self.run_command(THOR, action, '--diagnostic-format=json')
                self.assertEqual(response.returncode, 1, response.stderr)
                first = json.loads(response.stderr)['errors'][0]
                self.assertIn("Parameter 'src' is written", first['msgs'][0])
                self.assertEqual(diagnostic_span(altered, first), '.read(src)')
                self.assertEqual(diagnostic_span(altered, first['related'][0]), 'src')

    def test_contract_surface_locked_argument(self):
        self.check_package('contract-surface-locked-argument', '23\n', ('safe', 'undetermined'))

    def test_contract_surface_locked_pair(self):
        self.check_package('contract-surface-locked-pair', 'true\nfalse\nfalse\n',
                           ('safe', 'undetermined'))

    def test_contract_surface_whole(self):
        self.check_package('contract-surface-whole', '23\n', ('safe', 'undetermined'))

    def test_contract_surface_full(self):
        self.check_package('contract-surface-full', '23\n', ('safe', 'undetermined'))

    def test_contract_surface_alias(self):
        self.check_package('contract-surface-alias', '32\n', ('safe', 'undetermined'))

    def test_contract_surface_exclusive(self):
        self.check_package('contract-surface-exclusive', '5\n5\n', ('safe', 'undetermined'))

    def test_contract_exclusive_last_use(self):
        original = (FIXTURES / 'contract-surface-exclusive' / 'main.thor').read_text()
        view = 'fmt.println(at(b))'
        for earlier in (view, 'fmt.println(a[0])', 'fmt.println(at(a))'):
            text = original.replace(view, earlier + '\n    ' + view)
            self.assertNotEqual(text, original)
            (self.directory / 'main.thor').write_text(text)
            for flags in PROFILES:
                for action in ('check', 'build', 'run', 'vet'):
                    args = flags if action in ('build', 'run') else tuple(
                        f for f in flags if not f.startswith('-o:'))
                    with self.subTest(earlier=earlier, action=action, flags=args):
                        response = self.run_command(THOR, action, '--diagnostic-format=json', *args)
                        if earlier == view:
                            self.assertEqual(response.returncode, 0, response.stderr)
                            if action == 'run':
                                self.assertEqual(response.stdout, '5\n5\n5\n')
                            continue
                        self.assertEqual(response.returncode, 1, response.stderr)
                        first = json.loads(response.stderr)['errors'][0]
                        self.assertIn('overlapping exclusive access', first['msgs'][0])
                        self.assertEqual(diagnostic_span(text, first), 'b')
                        self.assertEqual(first['pos']['offset'], text.rindex('b))'))

    def test_contract_surface_moved(self):
        self.check_package('contract-surface-moved', '3\n', ('safe', 'undetermined'))

    def test_contract_surface_owned(self):
        self.check_package('contract-surface-owned', '4\n', ('safe', 'undetermined'))

    def test_contract_surface_direct(self):
        self.check_package('contract-surface-direct', '', ('safe', 'undetermined'))

    def test_contract_surface_ret(self):
        self.check_package('contract-surface-ret', '4\n', ('safe', 'undetermined'))

    def test_contract_surface_deferred(self):
        self.check_package('contract-surface-deferred', '2\n', ('safe', 'undetermined'))

    def test_contract_surface_conditional(self):
        self.check_package('contract-surface-conditional', 'true\n', ('safe', 'undetermined'))

    def test_contract_surface_negative(self):
        self.check_package('contract-surface-negative', 'true\n', ('safe', 'undetermined'))

    def test_contract_surface_two(self):
        self.check_package('contract-surface-two', 'false true\n', ('safe', 'undetermined'))

    def test_contract_surface_unused(self):
        self.check_package('contract-surface-unused', '9\n', ('safe', 'undetermined'))

    def test_contract_surface_noalloc(self):
        self.check_package('contract-surface-noalloc', '0\n', ('safe', 'undetermined'))

    def test_contract_surface_cross(self):
        self.check_package('contract-surface-cross', '10\n', ('safe', 'undetermined'))

    def test_contract_surface_nested(self):
        self.check_package('contract-surface-nested', '17\n', ('safe', 'undetermined'))

    def test_contract_surface_both(self):
        self.check_package('contract-surface-both', '45\n', ('safe', 'undetermined'))

    def test_contract_surface_protect(self):
        self.check_package('contract-surface-protect', '0\n', ('safe', 'undetermined'))

    def test_contract_surface_inner(self):
        self.check_package('contract-surface-inner', '3\n1\n', ('safe', 'undetermined'))

    def test_contract_surface_relay(self):
        self.check_package('contract-surface-relay', '3\n', ('safe', 'undetermined'))

    def test_contract_surface_discard(self):
        self.check_package('contract-surface-discard', '2\n', ('safe', 'undetermined'))

    def test_contract_projection_diagnostics(self):
        # Match the 30 mutations in P3GeneralContractLimits.lean.
        # Each one must fail on the relevant source token, including
        # unreachable declarations and calls with a different guard.
        for case, before, after, focus in (
                ('write', '.write(xs)', '.read(xs)', '.read(xs)'),
                ('unused', 'return xs[0]', 'xs[0] = 2; return xs[0]', '.read(xs)'),
                ('noalloc', 'return xs[0]', 'delete(xs); return 0', '.read(xs)'),
                ('write', '.write(xs)', '.write(other)', '.write(other)'),
                ('write', '.read(xs)', '.read(xs), .consume(xs)', '.consume(xs)'),
                ('write', '.read(xs)', '.read(xs), .read(xs)', '.read(xs)'),
                ('moved', 'fmt.println(b[0])', 'fmt.println(a[0])', 'a'),
                ('moved', 'move(a)', 'move(a[:])', 'move(a[:])'),
                ('moved', 'dispose(b)', 'dispose(b); dispose(b)', 'b'),
                ('moved', 'a := make', 'a ~:= make', 'a'),
                ('view', 'fmt.println(b[1])', 'delete(a); fmt.println(b[1])', 'b'),
                ('alias', 'put(c, 32)', 'delete(a); put(c, 32)', 'c'),
                ('exclusive', 'fmt.println(at(b))', 'fmt.println(a[0]); fmt.println(at(b))', 'b'),
                ('both', '.read(xs)', '.exclusive(xs)', 'shift(a, a)'),
                ('view', '.return_view(xs)', '.return_owned', '.return_owned'),
                ('view', 'return xs[1:]', 'return make([]int,1)', '.return_view(xs)'),
                ('owned', 'return xs', 'return xs[:]', '.take(xs)'),
                ('owned', 'defer delete(b)', '', 'move(a)'),
                ('moved', 'return xs', 'defer delete(xs); return xs', '{ defer delete(xs); return xs }'),
                ('moved', '.take(xs)', '.consume(xs)', '.consume(xs)'),
                ('deferred', 'defer delete(xs)', '', '.consume(xs)'),
                ('owned', 'move(a)', 'move(a[1:])', 'move(a[1:])'),
                ('conditional', 'delete(xs); return true', 'return true', 'contract={.consume(xs) if ok}'),
                ('conditional', 'if !ok', 'if ok', 'a'),
                ('negative', 'if !kept', 'if kept', 'contract={.take(xs) if kept}'),
                ('conditional', 'if ok}', 'if seen}', '.consume(xs) if seen'),
                ('two', 'if !x', 'if !y', 'a'),
                ('two', 'if !y', 'if !x', 'b'),
                ('discard', 'if ok { return }', 'if !ok { return }', 'a'),
                ('conditional', 'if !ok { delete(a) }', 'delete(a)', 'a'),
        ):
            source = (FIXTURES / ('contract-surface-' + case) / 'main.thor').read_text()
            self.assertEqual(source.count(before), 1, (case, before))
            changed = source.replace(before, after)
            (self.directory / 'main.thor').write_text(changed)
            for command in ('check', 'build', 'vet'):
                with self.subTest(case=case, after=after, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stdout, '')
                    first = json.loads(result.stderr)['errors'][0]
                    self.assertIn('contract:', first['msgs'][0])
                    self.assertEqual(diagnostic_span(changed, first), focus)

    def test_spread_constant_diagnostics(self):
        # Exact source ranges for the same rejected programs as spreadUnresolved.
        for case, before, after, focus in (
                ('simple', 'flat :: [i for i in 1..=3]', 'n := 3; flat :: [i for i in 1..=n]', '1..=n'),
                ('ordinary', 'b :: 6', 'b :: k+1', 'k'),
                ('late', 'last :: 3', 'last :: len(flat)', '1..=last'),
                ('simple', '1..=3', '1..=true', '[i for i in 1..=true]'),
                ('shadow', 'limit :: 3', 'limit :: limit', '0..<limit'),
                ('simple', 'flat :: [i', 'j := 2; flat :: [j', 'j'),
        ):
            source = (FIXTURES / ('spread-visit-' + case) / 'main.thor').read_text()
            self.assertEqual(source.count(before), 1, (case, before))
            changed = source.replace(before, after)
            (self.directory / 'main.thor').write_text(changed)
            for command in ('check', 'build', 'vet'):
                with self.subTest(case=case, after=after, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stdout, '')
                    first = json.loads(result.stderr)['errors'][0]
                    self.assertEqual(diagnostic_span(changed, first), focus)

    def test_spread_constant_global(self):
        self.check_package('spread-visit-global', '1\n6\n', ('safe', 'undetermined'))

    def test_spread_constant_filterhost(self):
        self.check_package('spread-visit-filterhost', '2\n4\n', ('safe', 'undetermined'))

    def test_spread_constant_inner(self):
        self.check_package('spread-visit-inner', '3\n6\n', ('safe', 'undetermined'))

    def test_spread_constant_ignored(self):
        self.check_package('spread-visit-ignored', '0\n', ('safe', 'undetermined'))

    def test_spread_constant_simple(self):
        self.check_package('spread-visit-simple', '3\n', ('safe', 'undetermined'))

    def test_spread_constant_bycall(self):
        self.check_package('spread-visit-bycall', '4 9\n', ('safe', 'undetermined'))

    def test_spread_constant_chainhost(self):
        self.check_package('spread-visit-chainhost', '3\n', ('safe', 'undetermined'))

    def test_spread_constant_late(self):
        self.check_package('spread-visit-late', '6\n', ('safe', 'undetermined'))

    def test_spread_constant_before(self):
        self.check_package('spread-visit-before', '3\n', ('safe', 'undetermined'))

    def test_spread_constant_shadow(self):
        self.check_package('spread-visit-shadow', '3\n', ('safe', 'undetermined'))

    def test_spread_constant_callforward(self):
        self.check_package('spread-visit-callforward', '1\n', ('safe', 'undetermined'))

    def test_spread_constant_ordinary(self):
        self.check_package('spread-visit-ordinary', '7\n', ('safe', 'undetermined'))

    def test_block_visibility_before(self):
        self.check_package('block-visibility-before', '5\n3\n', ('safe', 'undetermined'))

    def test_block_visibility_block(self):
        self.check_package('block-visibility-block', '8\n2\n', ('safe', 'undetermined'))

    def test_block_visibility_loop(self):
        self.check_package('block-visibility-loop', '7\n8\n3\n', ('safe', 'undetermined'))

    def test_block_visibility_branch(self):
        self.check_package('block-visibility-branch', '9\n2\n', ('safe', 'undetermined'))

    def test_block_visibility_switch(self):
        self.check_package('block-visibility-switch', '2\n3\n', ('safe', 'undetermined'))

    def test_block_visibility_capture(self):
        self.check_package('block-visibility-capture', '7\n3\n', ('safe', 'undetermined'))

    def test_block_visibility_record(self):
        self.check_package('block-visibility-record', 'Pair{x = 1, y = 2}\nPair{y = 5, x = 6}\n', ('safe', 'undetermined'))

    def test_block_visibility_inner(self):
        self.check_package('block-visibility-inner', '2\n6\n', ('safe', 'undetermined'))

    def test_row_caller_retained_outer(self):
        # A correct drain leaves the outer allocation live. Omitting
        # its release in main is a separate cleanup issue.
        text = (FIXTURES / 'row-caller-plain' / 'main.thor').read_text()
        self.assertEqual(text.count('    delete(xs)'), 1)
        for retained in (False, True):
            with self.subTest(retained=retained):
                changed = text.replace('    delete(xs)', '') if retained else text
                (self.directory / 'main.thor').write_text(changed)
                checked = self.run_command(THOR, 'check')
                self.assertEqual(checked.returncode, 0, checked.stderr)
                vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                self.assertEqual(vet.returncode, 0, vet.stderr)
                report = json.loads(vet.stderr)
                self.assertEqual(report['error_count'], 0)
                self.assertNotEqual(report['memory_safety']['verdict'], 'unsafe')
                leaks = [item for item in report['errors']
                         if item.get('code', '').startswith('thor/leak')]
                self.assertEqual(bool(leaks), retained, report)

    def test_row_caller_diagnostics(self):
        # The model distinguishes contradictions from unhandled forms.
        # These are the actual compiler spans, including its uncertainty.
        for case, before, after, focus, line in (
                ('plain', 'for row in rows { delete(row) }', '', '.drain(rows)', 3),
                ('plain', '    clear(xs)', '    clear(xs)\n    clear(xs)', 'clear(xs)', 11),
                ('plain', 'clear(xs)', 'delete(xs)\n    clear(xs)', 'delete(xs)', 10),
                ('plain', 'delete(row) }', 'delete(row) }\n    delete(rows)', '.drain(rows)', 3),
                ('guarded', 'for v in rows { delete(v) }', '', 'row', 9),
                ('plain', '.drain(rows)', '.consume(rows)', '.consume(rows)', 3),
                ('pair', 'dispose(xs, ys)', 'dispose(xs, xs)', 'dispose(xs, xs)', 13),
                ('plain', 'fmt.println(len(xs))', 'for x in xs { delete(x) }', 'xs', 11),
                ('plain', 'for i in 0..<len(xs) { xs[i] = make([]int, 1) }', '', 'clear(xs)', 10),
                ('plain', 'int, 2', 'int, 0', 'make([][]int, 0)', 8),
                ('plain', 'fmt.println(len(xs))', 'p := xs[0]; fmt.println(p[0])', 'xs', 11),
                ('plain', 'fmt.println(len(xs))', 'i := 1; fmt.println(xs[i][0])', 'xs', 11),
                ('plain', 'fmt.println(len(xs))', 'other := xs; p := other[0]; fmt.println(p[0])', 'other', 11),
                ('plain', 'fmt.println(len(xs))', 'fmt.println(xs[missing][0])', 'missing', 11),
                ('plain', 'for row in rows', 'fmt.println(rows[1][0]); for row in rows', 'rows', 5),
                ('plain', 'for i in', 'fmt.println(xs[0][0]); for i in', 'xs', 9),
                ('outer', '    clear(xs)', '    clear(xs)\n    delete(xs)', 'xs', 13),
                ('plain', '    for row in rows { delete(row) }', '    for row in rows { delete(row) }\n    for v in rows { delete(v) }', 'rows', 6),
                ('plain', '.drain(rows)', '.drain(other)', '.drain(other)', 3),
                ('plain', 'clear(xs)', 'clear(xs[:])', 'xs', 10),
                ('plain', 'for row in rows { delete(row) }', 'for row in rows { delete(row); break }', 'break', 5),
                ('consume', '    delete(rows)', '', '.consume(rows)', 3),
                ('consume', '    for row in rows { delete(row) }\n    delete(rows)', '    delete(rows)\n    for row in rows { delete(row) }', 'delete(rows)', 5),
        ):
            source = (FIXTURES / ('row-caller-' + case) / 'main.thor').read_text()
            self.assertEqual(source.count(before), 1, (case, before))
            changed = source.replace(before, after)
            (self.directory / 'main.thor').write_text(changed)
            for command in ('check', 'build', 'vet'):
                with self.subTest(case=case, after=after, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stdout, '')
                    first = json.loads(result.stderr)['errors'][0]
                    self.assertEqual((diagnostic_span(changed, first), first['pos']['line']), (focus, line))
                    if before == 'fmt.println(len(xs))' and '[' in after and focus != 'missing':
                        # Point at the access, including when an alias is first
                        # declared on the same line. The index is well formed.
                        self.assertEqual(first['pos']['offset'], changed.encode().rindex((focus+'[').encode()))
                        self.assertIn('drained', first['msgs'][0])
                    elif before == 'for row in rows':
                        self.assertIn('parameter', first['msgs'][0])
                    elif before == 'for i in':
                        self.assertIn('initialized rows', first['msgs'][0])
                    elif focus == 'missing':
                        self.assertNotIn('drained', first['msgs'][0])

    def test_row_caller_plain(self):
        self.check_package('row-caller-plain', '2\n', ('safe', 'undetermined'))

    def test_row_caller_one(self):
        self.check_package('row-caller-one', '1\n', ('safe', 'undetermined'))

    def test_row_caller_wide(self):
        self.check_package('row-caller-wide', '5\n', ('safe', 'undetermined'))

    def test_row_caller_defer(self):
        self.check_package('row-caller-defer', '2\n', ('safe', 'undetermined'))

    def test_row_caller_outer(self):
        self.check_package('row-caller-outer', '2\n', ('safe', 'undetermined'))

    def test_row_caller_early(self):
        self.check_package('row-caller-early', '2\n', ('safe', 'undetermined'))

    def test_row_caller_late(self):
        self.check_package('row-caller-late', '2\n', ('safe', 'undetermined'))

    def test_row_caller_consume(self):
        self.check_package('row-caller-consume', '2\n', ('safe', 'undetermined'))

    def test_row_caller_consume_later(self):
        self.check_package('row-caller-consume_later', '2\n', ('safe', 'undetermined'))

    def test_row_caller_pair(self):
        self.check_package('row-caller-pair', '3\n', ('safe', 'undetermined'))

    def test_row_caller_twofiles(self):
        self.check_package('row-caller-twofiles', '2\n', ('safe', 'undetermined'))

    def test_row_caller_twice(self):
        self.check_package('row-caller-twice', '3\n2\n', ('safe', 'undetermined'))

    def test_row_caller_branch(self):
        self.check_package('row-caller-branch', '2\n', ('safe', 'undetermined'))

    def test_row_caller_noprint(self):
        self.check_package('row-caller-noprint', '', ('safe', 'undetermined'))

    def test_row_caller_back(self):
        self.check_package('row-caller-back', '3\n', ('safe', 'undetermined'))

    def test_row_caller_combo(self):
        self.check_package('row-caller-combo', '2\n', ('safe', 'undetermined'))

    def test_row_caller_retry(self):
        self.check_package('row-caller-retry', '2\n', ('safe', 'undetermined'))

    def test_row_caller_guarded(self):
        self.check_package('row-caller-guarded', '2\n', ('safe', 'undetermined'))

    def test_spread_visit_diagnostics(self):
        # Exact source ranges for the same rejected programs as spreadStatic.
        for case, before, after, focus in (
                ('flat', '..row', '..len(row)', 'len(row)'),
                ('map', '..m', '..m[1]', 'm[1]'),
                ('map', 'map[int]int{..m for _ in 0..<3}', '[..m for _ in 0..<3]', 'm'),
                ('set', 'set[int]{..tags for _ in 1..=2}', '[..tags for _ in 1..=2]', 'tags'),
                ('set', 'set[int]{..tags', 'map[int]int{..tags', 'tags'),
                ('unique', 'set[int]{..row', 'map[int]int{..row', 'row'),
                ('flat', 'len(row)>0', 'len(row)', 'len(row)'),
                ('locked', 'fmt.println(flat)', 'rows[0][0] = 3; fmt.println(flat)', 'rows[0][0]'),
                ('flat', '..row', '..nonexistent', 'nonexistent'),
        ):
            source = (FIXTURES / ('spread-visit-' + case) / 'main.thor').read_text()
            self.assertEqual(source.count(before), 1, (case, before))
            changed = source.replace(before, after)
            (self.directory / 'main.thor').write_text(changed)
            for command in ('check', 'build', 'vet'):
                with self.subTest(case=case, after=after, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stdout, '')
                    first = json.loads(result.stderr)['errors'][0]
                    self.assertEqual(diagnostic_span(changed, first), focus)

    def test_spread_visit_flat(self):
        self.check_package('spread-visit-flat', '[1, 2, 2, 3]\n', ('safe', 'undetermined'))

    def test_spread_visit_unique(self):
        self.check_package('spread-visit-unique', '3\n', ('safe', 'undetermined'))

    def test_spread_visit_locked(self):
        self.check_package('spread-visit-locked', '[1, 2, 2, 3]\n', ('safe', 'undetermined'))

    def test_spread_visit_dynamic(self):
        self.check_package('spread-visit-dynamic', '4\n2\n', ('safe', 'undetermined'))

    def test_spread_visit_empty(self):
        self.check_package('spread-visit-empty', '0\n', ('safe', 'undetermined'))

    def test_spread_visit_once(self):
        self.check_package('spread-visit-once', '0\n10\n1\n2\n12\n[1, 2, 2, 3]\n', ('safe', 'undetermined'))

    def test_spread_visit_snapshot(self):
        self.check_package('spread-visit-snapshot', '[1, 3, 2, 3, 3, 3]\n3\n', ('safe', 'undetermined'))

    def test_spread_visit_filtered(self):
        self.check_package('spread-visit-filtered', '[2, 3, 1, 2]\n', ('safe', 'undetermined'))

    def test_spread_visit_set(self):
        self.check_package('spread-visit-set', '2\ntrue\n', ('safe', 'undetermined'))

    def test_spread_visit_map(self):
        self.check_package('spread-visit-map', '20\n2\n', ('safe', 'undetermined'))

    def test_spread_visit_merge(self):
        self.check_package('spread-visit-merge', '10\n3\n', ('safe', 'undetermined'))

    def test_spread_visit_growing(self):
        self.check_package('spread-visit-growing', '[3, 4, 3, 4]\n', ('safe', 'undetermined'))

    def test_spread_visit_reserve(self):
        self.check_package('spread-visit-reserve', '[0, 5, 0, 5]\n', ('safe', 'undetermined'))

    def test_spread_visit_fixed(self):
        self.check_package('spread-visit-fixed', '[2, 5, 2, 5]\n', ('safe', 'undetermined'))

    def test_spread_visit_index(self):
        self.check_package('spread-visit-index', '[2, 3]\n', ('safe', 'undetermined'))

    def test_spread_visit_base(self):
        self.check_package('spread-visit-base', '[2, 3]\n', ('safe', 'undetermined'))

    def test_spread_visit_local(self):
        self.check_package('spread-visit-local', '[3, 3]\n', ('safe', 'undetermined'))

    def test_spread_visit_host(self):
        self.check_package('spread-visit-host', '1\n6\n', ('safe', 'undetermined'))

    def test_gather_repeated_key_storage(self):
        # Native key equality follows bytes. Compare backing identities
        # separately so that equal text cannot hide a changed representative.
        with tempfile.TemporaryDirectory(prefix='gather-keys-') as src:
            main = Path(src).resolve() / 'main.thor'
            main.write_text("""package main
import "core:fmt"
import "core:strings"
main :: proc() {
    a := strings.clone("same")
    b := strings.clone("same")
    defer delete(a)
    defer delete(b)
    keys := [a,b]
    m := map[string]int{key=i for key,i in keys}
    defer delete(m)
    s := set[string]{key for key in keys}
    defer delete(s)
    for k,v in m {
        fmt.println(raw_data(k)==raw_data(a),raw_data(k)==raw_data(b),v)
    }
    for k in s {
        fmt.println(raw_data(k)==raw_data(a),raw_data(k)==raw_data(b))
    }
}
""", encoding='utf8')
            self.check_package(main, 'true false 1\ntrue false\n', ('safe', 'undetermined'))

    def test_gather_merge_retains_values(self):
        with tempfile.TemporaryDirectory(prefix='gather-values-') as src:
            main = Path(src).resolve() / 'main.thor'
            main.write_text("""package main
import "core:fmt"
import "core:strings"
main :: proc() {
    a := strings.clone("first")
    b := strings.clone("last")
    defer delete(a)
    defer delete(b)
    first: map[int]string
    second: map[int]string
    first[1]=a
    second[1]=b
    second[2]=a
    defer delete(first)
    defer delete(second)
    parts := [first,second]
    merged := map[int]string{..part for part in parts}
    defer delete(merged)
    fmt.println(merged[1],merged[2],raw_data(merged[1])==raw_data(b))
    fmt.println(first[1],raw_data(merged[2])==raw_data(a))
}
""", encoding='utf8')
            self.check_package(main, 'last first true\nfirst true\n', ('safe', 'undetermined'))

    def test_gather_bundled(self):
        source = HERE.parents[1] / 'examples/comprehensions/demo.thor'
        expected = 'Thor collection comprehensions\nAll comprehension examples passed.\n'
        self.check_package(source, expected, ('safe', 'undetermined'))

    def test_spread_visit_alias(self):
        self.check_package('spread-visit-alias', '[2, 3, 2, 3]\n', ('safe', 'undetermined'))

    def test_spread_visit_mutate(self):
        self.check_package('spread-visit-mutate', '[1, 3, 2, 3]\n', ('safe', 'undetermined'))

    def test_spread_visit_guard(self):
        self.check_package('spread-visit-guard', '0\n', ('safe', 'undetermined'))

    def test_spread_visit_repeat(self):
        self.check_package('spread-visit-repeat', '0\n2\n4\n', ('safe', 'undetermined'))

    def test_spread_visit_chain(self):
        self.check_package('spread-visit-chain', '2\n', ('safe', 'undetermined'))

    def test_nested_slice_diagnostics(self):
        # Exact source ranges for the same rejected programs as nestedStatic.
        for case, before, after, focus in (
                ('locked', 'fmt.println(rows[-1][-1])', 'rows[0] = rows[2]; fmt.println(rows[0][0])', 'rows[0]'),
                ('locked', 'fmt.println(rows[-1][-1])', 'rows[0][0] = 5; fmt.println(rows[0][0])', 'rows[0][0]'),
                ('literal', 'fmt.println(len(rows))', 'locked :> rows; locked[0][0] = 5; fmt.println(len(rows))', 'locked[0][0]'),
                ('literal', 'rows := [][]int{{1, 2}, {}, {2, 3}}', 'rows := [][]int{{true}, {}, {2, 3}}', 'true'),
                ('replace', 'rows[0] = rows[1]', 'rows[0] = rows[1][0]', 'rows[1][0]'),
                ('replace', 'rows[0] = rows[1]', 'rows[0] = rows', 'rows'),
                ('triple', 'grid[-1][0][0] += 2', 'grid[-1] = grid[0][1]', 'grid[0][1]'),
                ('empty', 'fmt.println(len(rows))', 'fmt.println(rows[false])', 'false'),
                ('alloc', 'rows[0] = make([]int, 3)', 'rows[0] = make([]bool, 3)', 'make([]bool, 3)'),
                ('write', 'rows := [][]int{{1, 2}, {3, 4}}', 'rows :> [][]int{{1, 2}, {3, 4}}', 'rows'),
                ('byref', 'rows := make([][]int, 2)', 'rows :> make([][]int, 2)', 'rows'),
                ('scoped', 'rows ~:= make([][]int, 2)', 'rows ~:= make([][]int, true)', 'true'),
        ):
            source = (FIXTURES / ('nested-slice-' + case) / 'main.thor').read_text()
            self.assertEqual(source.count(before), 1, (case, before))
            changed = source.replace(before, after)
            (self.directory / 'main.thor').write_text(changed)
            for command in ('check', 'build', 'vet'):
                with self.subTest(case=case, after=after, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stdout, '')
                    first = json.loads(result.stderr)['errors'][0]
                    self.assertEqual(diagnostic_span(changed, first), focus)

    def test_nested_slice_literal(self):
        self.check_package('nested-slice-literal', '3\n2\n0\n', ('safe', 'undetermined'))

    def test_nested_slice_negative(self):
        self.check_package('nested-slice-negative', '2\n1\n', ('safe', 'undetermined'))

    def test_nested_slice_alias(self):
        self.check_package('nested-slice-alias', '9\n', ('safe', 'undetermined'))

    def test_nested_slice_replace(self):
        self.check_package('nested-slice-replace', '9\n3\n', ('safe', 'undetermined'))

    def test_nested_slice_cut(self):
        self.check_package('nested-slice-cut', '6\n', ('safe', 'undetermined'))

    def test_nested_slice_locked(self):
        self.check_package('nested-slice-locked', '3\n', ('safe', 'undetermined'))

    def test_nested_slice_triple(self):
        self.check_package('nested-slice-triple', '2\n9\n', ('safe', 'undetermined'))

    def test_nested_slice_empty(self):
        self.check_package('nested-slice-empty', '0\n', ('safe', 'undetermined'))

    def test_nested_slice_annotated(self):
        self.check_package('nested-slice-annotated', '9\n', ('safe', 'undetermined'))

    def test_nested_slice_capture(self):
        self.check_package('nested-slice-capture', '4\n3\n2\n1\n0\n3\n', ('safe', 'undetermined'))

    def test_nested_slice_place(self):
        self.check_package('nested-slice-place', '0\n1\n3\n', ('safe', 'undetermined'))

    def test_nested_slice_loop(self):
        self.check_package('nested-slice-loop', '0 2\n1 0\n2 2\n', ('safe', 'undetermined'))

    def test_nested_slice_mutate(self):
        self.check_package('nested-slice-mutate', '1\n1\n', ('safe', 'undetermined'))

    def test_nested_slice_nested(self):
        self.check_package('nested-slice-nested', '1\n2\n2\n3\n', ('safe', 'undetermined'))

    def test_nested_slice_read(self):
        self.check_package('nested-slice-read', '2\n', ('safe', 'undetermined'))

    def test_nested_slice_write(self):
        self.check_package('nested-slice-write', '4\n', ('safe', 'undetermined'))

    def test_nested_slice_alloc(self):
        self.check_package('nested-slice-alloc', '0\n5\n', ('safe', 'undetermined'))

    def test_nested_slice_scoped(self):
        self.check_package('nested-slice-scoped', '2\n0\n', ('safe', 'undetermined'))

    def test_nested_slice_drain(self):
        self.check_package('nested-slice-drain', '1\n2\n', ('safe', 'undetermined'))

    def test_nested_slice_detached(self):
        self.check_package('nested-slice-detached', '9\n', ('safe', 'undetermined'))

    def test_nested_slice_moved(self):
        self.check_package('nested-slice-moved', '2\n', ('safe', 'undetermined'))

    def test_nested_slice_defer(self):
        self.check_package('nested-slice-defer', '4\n', ('safe', 'undetermined'))

    def test_nested_slice_byref(self):
        self.check_package('nested-slice-byref', '1\n1\n', ('safe', 'undetermined'))

    def test_nested_slice_views(self):
        self.check_package('nested-slice-views', '5\n', ('safe', 'undetermined'))

    def test_nested_slice_collect(self):
        self.check_package('nested-slice-collect', '[2, 0, 2]\n', ('safe', 'undetermined'))

    def test_nested_slice_runname(self):
        self.check_package('nested-slice-runname', '17\n', ('safe', 'undetermined'))

    def test_contract_chain(self):
        self.check_package('contracts', '42\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        for text in (source.replace('release(moved)', 'defer delete(moved)'),
                     source.replace('release(moved)', 'delete(moved)'),
                     source.replace('part :>', 'part :='),
                     source.replace('fill(row)', 'fill(row[:])')):
            path.write_text(text)
            for flags in PROFILES:
                with self.subTest(text=text, flags=flags):
                    r = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(r.returncode, 0, r.stderr)
                    self.assertEqual(r.stdout, '42\n')

    def test_contract_failures(self):
        source = (FIXTURES / 'contracts/main.thor').read_text()
        writer = source.replace('.write(xs)', '.read(xs)')
        self.check_owner_cause(writer, "Parameter 'xs' is written", [(127, 136), (165, 175)],
                               ('check', 'build', 'run', 'vet'))
        for before, after, spans in (
                ('delete(xs)', '', [(423, 435), (454, 456)]),
                ('return xs }\n\n@(contract={.consume', 'return xs[:] }\n\n@(contract={.consume',
                 [(333, 342), (376, 378)]),
                ('return make([]int, 3)', 'row := make([]int, 3); defer delete(row); return row', [(88, 144)]),
                ('return make([]int, 3)', 'a := make([]int, 3); return a[:]', [(111, 122)]),
                ('return xs }\n    return', 'return make([]int, 2) }\n    return', [(287, 301)]),
                ('row := make_row()', 'row ~:= make_row()', [(502, 505)]),
                ('release(moved)', 'defer delete(moved)\n    release(moved)', [(619, 632)]),
                ('release(moved)', 'release(moved[:])', [(613, 630)]),
                ('release(moved)', '', [(596, 608)]),
                ('release(moved)', 'release(moved)\n    fmt.println(row[0])', [(644, 647), (596, 608)]),
                ('release(moved)', 'release(moved)\n    fmt.println(part[0])', [(644, 648), (596, 608)]),
                ('release(moved)', 'release(moved)\n    fmt.println(moved[0])', [(644, 649), (613, 627)])):
            with self.subTest(after=after):
                self.check_owner_cause(source.replace(before, after), 'contract:', spans, ('build', 'vet'))
        # Confirm the same obligations survive assertion elision and optimization.
        for bad in (writer, source.replace('release(moved)', 'release(moved[:])')):
            (self.directory / 'main.thor').write_text(bad)
            for flags in PROFILES:
                checked = self.run_command(THOR, 'build', *flags)
                self.assertEqual(checked.returncode, 1, checked.stderr)
                self.assertIn('contract:', checked.stderr)

    def test_contract_choices(self):
        self.check_package('contract_choice', '0\n1\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        flipped = source.replace('    fmt.println(part[0])\n    step(b)',
                                 '    step(b)\n    fmt.println(part[0])')
        for variant, pos in (
                (flipped, (390, 394)),
                (flipped.replace('len(a) > len(b)', 'false'), (380, 384)),
                (flipped.replace('    step(b)', '    second :> part[:]; step(b)')
                 .replace('println(part[0])', 'println(second[0])'), (409, 415)),
                (source.replace('.read(a)', '.exclusive(a)').replace('step(b)', 'step(a)')
                 .replace('    fmt.println(part[0])', '    fmt.println(a[0])\n    fmt.println(part[0])'),
                 (405, 409))):
            self.check_owner_cause(variant, 'contract:', [pos], ('build', 'vet'))
        path.write_text(flipped.replace('len(a) > len(b)', 'true'))
        for flags in PROFILES:
            r = self.run_command(THOR, 'run', *flags)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertEqual(r.stdout, '0\n1\n')

    def test_contract_guard(self):
        self.check_package('contract_guard', '3\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        text = path.read_text()
        for variant, spans in (
                (text.replace('if !ok', 'if ok'), [(260, 261), (229, 243)]),
                (text.replace('if !ok', 'ok = false; if !ok'), [(273, 274), (229, 243)]),
                (text.replace('return true', 'return false'), [(123, 162)]),
                (text.replace('if dispose { delete(xs); return true }; return false',
                              'delete(xs); return false'), [(33, 62)])):
            self.check_owner_cause(variant, 'contract:', spans, ('build', 'vet'))
        reversed_guard = text.replace('if ok}', 'if !ok}').replace(
            'delete(xs); return true }; return false', 'delete(xs); return false }; return true')
        for good in (text.replace('drop(a, false)', 'drop(a, true)'), reversed_guard.replace('if !ok {', 'if ok {')):
            path.write_text(good)
            for flags in PROFILES:
                r = self.run_command(THOR, 'run', *flags)
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertEqual(r.stdout, '3\n')

    def test_two_callback_slots_and_nested_slice(self):
        source = """package main
import "core:fmt"
Reader :: proc(#ro xs: []int) -> int
first :: proc(#ro xs: []int) -> int { return xs[0] }
last :: proc(#ro xs: []int) -> int { return xs[len(xs)-1] }
Panel :: struct { items: [2]Reader, rows: [][]int }
read :: proc(p: Panel, index: int) -> int {
    return p.items[index](p.rows[index])
}
main :: proc() {
    a := [2]int{2, 3}
    b := [2]int{5, 7}
    rows := [2][]int{a[:], b[:]}
    p := Panel{{first, last}, rows[:]}
    fmt.println(read(p, 0), read(p, 1))
}
"""
        self.check_native_pair(source, source.replace('#ro ', ''), '2 7\n')

    def test_field_slice_call_permissions(self):
        source = """package main
import "core:fmt"
Record :: struct { xs: []int }
put :: proc(#mut data: []int) { data[0] = 9 }
main :: proc() {
    backing := [1]int{1}
    r := Record{xs = backing[:]}
    copy := r
    put(copy.xs)
    fmt.println(backing[0])
}
"""
        self.check_native_pair(source, source.replace('#mut ', ''), '9\n')
        for arg in ('r.xs', 'copy.xs'):
            bad = source.replace('r := Record', 'r :> Record').replace('put(copy.xs)', f'put({arg})')
            if arg == 'r.xs':
                bad = bad.replace('    copy := r\n', '')
            (self.directory / 'main.thor').write_text(bad)
            for flags in PROFILES:
                for command in ('build', 'run', 'vet'):
                    with self.subTest(arg=arg, command=command, flags=flags):
                        args = [f for f in flags if command != 'vet' or not f.startswith('-o:')]
                        res = self.run_command(THOR, command, '--diagnostic-format=json', *args)
                        self.assertEqual(res.returncode, 1, res.stderr)
                        error = json.loads(res.stderr)['errors'][0]
                        self.assertIn('Cannot pass a read-only slice to #mut', error['msgs'][0])
                        self.assertEqual(diagnostic_span(bad, error), arg)

    def test_slice_permissions(self):
        self.check_package('permissions', '3\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        raw = path.read_text()
        active = raw.replace('proxy(a, b)', 'proxy(b, a)')
        for text, expected in (
                (raw.replace('#mut ', ''), '3\n'),
                (raw.replace('proxy(a, b)', 'proxy(#runtime(a[:]), b)'), '3\n'),
                (active.replace('dst[0] = src[0] + 3', '').replace('#mut ', ''), '0\n')):
            path.write_text(text)
            for flags in PROFILES:
                with self.subTest(flags=flags, text=text):
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, expected)

    def test_slice_permission_diagnostics(self):
        raw = (FIXTURES / 'permissions/main.thor').read_text()
        active = raw.replace('proxy(a, b)', 'proxy(b, a)')
        reject = "Cannot pass a read-only slice to 'proxy'"
        for text, msg, spans in (
                (active, reject, [(256, 257), (197, 198), (166, 171), (83, 89)]),
                (active.replace('#mut ', '').replace('proxy(b, a)', 'proxy(b, a[:])'),
                 reject, [(251, 255), (192, 193), (161, 166), (78, 84)]),
                (raw.replace('#mut ', '#ro '), 'Cannot modify slice elements', [(82, 88), (64, 67)]),
                (active.replace('dst[0] = src[0] + 3', ''), reject,
                 [(237, 238), (178, 179), (147, 152), (65, 68)]),
                (raw.replace('#ro src, #mut dst', '#mut src, dst'), reject,
                 [(249, 250), (193, 194), (153, 160), (56, 59)])):
            self.check_owner_cause(text, msg, spans, ('build', 'run', 'vet'))

    def test_recursive_slice_permissions(self):
        raw = ('package main\nimport "core:fmt"\n'
               'a :: proc(xs: []int, n: int) { if n > 0 { b(xs[:], n - 1) } }\n'
               'b :: proc(ys: []int, n: int) { if n > 0 { a(ys, n - 1) } else { ys[0] = 9 } }\n'
               'main :: proc() {\n    row ~:> make([]int, 2)\n    a(row, 1)\n'
               '    fmt.println(row[0])\n}\n')
        self.check_owner_cause(raw, "Cannot pass a read-only slice to 'a'",
                               [(221, 224), (192, 195), (75, 80), (157, 162)], ('build', 'run', 'vet'))
        for program, expected in ((raw.replace('ys[0] = 9', 'fmt.println(ys[0])'), '0\n0\n'),
                                  (raw.replace('~:>', '~:='), '9\n')):
            (self.directory / 'main.thor').write_text(program)
            for flags in PROFILES:
                with self.subTest(flags=flags, expected=expected):
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, expected)

    def test_permission_counterexample_is_specific(self):
        from . import permissions
        accepted = permissions.probe()
        self.assertEqual(accepted, [])

    def test_operator_counterexamples_are_rejected_at_the_source(self):
        from . import operator_diagnostics
        issues = operator_diagnostics.probe()
        self.assertEqual(issues, [])

    def test_native_companion_shares_storage_and_keeps_its_bounds(self):
        self.check_package('companion', '42\n', ('safe', 'undetermined'))
        main, helper = (self.directory / f for f in ('main.thor', 'helper.odin'))
        caller, body = main.read_text(), helper.read_text()
        store = 'store :: proc(xs: []int, i: int, v: int) { xs[i] = v }\n'
        plus = 'plus :: proc(a: int, b: int) -> int { return a + b }\n'
        for app, lib, expected in (
                (caller.replace('row[i] = 42', 'store(row, count(row) - 1, 42)'), body + store, '42\n'),
                (caller, body.replace('return xs[i]', 'return len(xs[i:])'), '1\n'),
                (caller.replace('fmt.println(fetch(row, count(row) - 1))',
                                'fmt.println(plus(fetch(row, count(row) - 1), count(row)))'),
                 body + plus, '45\n'),
                (caller.replace('42', '#run plus(20, 22)'), body + plus, '42\n')):
            main.write_text(app)
            helper.write_text(lib)
            for flags in PROFILES:
                with self.subTest(expected=expected, flags=flags):
                    ran = self.run_command(THOR, 'run', *flags)
                    self.assertEqual((ran.returncode, ran.stdout), (0, expected), ran.stderr)
            vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
            self.assertEqual(vet.returncode, 0, vet.stderr)
            report = json.loads(vet.stderr)
            self.assertIn(report['memory_safety']['verdict'], ('safe', 'undetermined'))

    def test_native_companion_rename_and_static_error(self):
        shutil.copytree(FIXTURES / 'companion', self.directory, dirs_exist_ok=True)
        helper = self.directory / 'helper.odin'
        raw = helper.read_text()
        for replacement, start in (('xs[-1]', 70), ('len(xs[-1:])', 74)):
            text = raw.replace('xs[i]', replacement)
            helper.write_text(text)
            for ext in ('.odin', '.thor', '.odin'):
                if helper.suffix != ext:
                    helper = helper.rename(helper.with_suffix(ext))
                for command in ('check', 'build', 'run', 'vet'):
                    with self.subTest(ext=ext, command=command, replacement=replacement):
                        observed = self.run_command(THOR, command, '--diagnostic-format=json')
                        if ext == '.thor':
                            self.assertEqual(observed.returncode, 0, observed.stderr)
                            if command == 'run':
                                self.assertEqual(observed.stdout, '42\n' if start == 70 else '1\n')
                            continue
                        self.assertEqual(observed.returncode, 1, observed.stderr)
                        issue, = json.loads(observed.stderr)['errors']
                        self.assertIn('negative value', issue['msgs'][0])
                        pos = issue['pos']
                        self.assertEqual(Path(pos['file']).resolve(), helper.resolve())
                        self.assertEqual((pos['offset'], pos['end_offset']), (start, start + 2))
                        self.assertEqual(text[start:start + 2], '-1')

    def test_native_companion_runtime_index(self):
        shutil.copytree(FIXTURES / 'companion', self.directory, dirs_exist_ok=True)
        main = self.directory / 'main.thor'
        main.write_text(main.read_text().replace('count(row) - 1', 'i'))
        helper = self.directory / 'helper.odin'
        body = helper.read_text()
        for expression, expected in (('xs[i]', '42\n'), ('len(xs[i:])', '1\n')):
            helper.write_text(body.replace('xs[i]', expression))
            for flags in PROFILES[:2]:
                with self.subTest(expression=expression, flags=flags):
                    stopped = self.run_command(THOR, 'run', *flags)
                    self.assertNotEqual(stopped.returncode, 0)
                    self.assertRegex(stopped.stderr + stopped.stdout, r'(?i)(bounds|indices)')
            helper = helper.rename(helper.with_suffix('.thor'))
            for flags in PROFILES:
                ran = self.run_command(THOR, 'run', *flags)
                self.assertEqual((ran.returncode, ran.stdout), (0, expected), ran.stderr)
            helper = helper.rename(helper.with_suffix('.odin'))

    def test_migrated_bounds_at_definition(self):
        self.check_package('migrated', '42\n', ('safe', 'undetermined'))
        main = self.directory / 'main.thor'
        lib = self.directory / 'helper.thor'
        original = lib.read_text()
        app = main.read_text().replace(' /*odin-bounds*/', '')
        main.write_text(app)
        # These are comments, but none is an active package marker.
        for text in ('\n/*odin-bounds*/', ' /*odin-bounds */',
                     ' /*other*/ /*odin-bounds*/'):
            lib.write_text(original.replace('package main', 'package main' + text))
            response = self.run_command(THOR, 'run')
            self.assertEqual((response.returncode, response.stdout), (0, '42\n'), response.stderr)
        for marker in (' /*odin-bounds*/', '\t/*odin-bounds*/'):
            lib.write_text(original.replace('package main', 'package main' + marker))
            # Build the negative case with checking on. Native trap execution
            # is covered by test_migrated_native_sequence_bounds.
            for flags in PROFILES[:2]:
                checked = self.run_command(THOR, 'build', *flags)
                self.assertEqual(checked.returncode, 0, checked.stderr)
            main.write_text(app.replace('len(row) - 4', 'len(row) - 1'))
            for flags in PROFILES:
                response = self.run_command(THOR, 'run', *flags)
                self.assertEqual((response.returncode, response.stdout), (0, '42\n'), response.stderr)
            main.write_text(app)
        # After a warm marked build, the same code under Thor bounds
        # must see an ordinary from-end index again.
        lib.write_text(original)
        result = self.run_command(THOR, 'run')
        self.assertEqual((result.returncode, result.stdout), (0, '42\n'), result.stderr)

    def test_driver_preserves_compatibility_option_and_program_data(self):
        path = self.directory / 'main.thor'
        plain = ('package main\nimport "core:fmt"\n'
                 'main :: proc() { a := [2]int{1,42}; fmt.println(a[-1]) }\n')
        tagged = plain.replace('package main', 'package main\t /*odin-bounds*/')
        for source, options in ((tagged, ()), (plain, ('--odin-compatible',))):
            path.write_text(source)
            offset = source.index('-1')
            for action in ('build', 'run', 'vet'):
                with self.subTest(action=action, options=options):
                    refusal = self.run_command(THOR, action, '--diagnostic-format=json', *options)
                    self.assertEqual(refusal.returncode, 1, refusal.stderr)
                    self.assertEqual(refusal.stdout, '')
                    issue, = json.loads(refusal.stderr)['errors']
                    self.assertIn('negative value', issue['msgs'][0])
                    pos = issue['pos']
                    self.assertEqual((pos['offset'], pos['end_offset']), (offset, offset+2))
                    self.assertEqual(Path(pos['file']).resolve(), path.resolve())
        # Reuse the same path after the rejected builds. A program argument
        # that looks like an option may never activate compatibility mode.
        for source, argv in ((plain, ('--', '--odin-compatible')),
                             (plain.replace('a[-1]', 'a[1]'), ('--odin-compatible',)),
                             (plain, ())):
            path.write_text(source)
            for flags in PROFILES:
                with self.subTest(flags=flags, argv=argv):
                    result = self.run_command(THOR, 'run', *flags, *argv)
                    self.assertEqual((result.returncode, result.stdout), (0, '42\n'), result.stderr)

    def test_generic_header_permission_is_distinct_from_element_permission(self):
        (self.directory / 'main.thor').write_bytes((FIXTURES / 'migrated/main.thor').read_bytes())
        helper = self.directory / 'helper.thor'
        raw = (FIXTURES / 'migrated/helper.thor').read_text()
        qualified = raw.replace('fn(xs:', 'fn(#ro xs:')
        # Replacing a local header with a shorter view changes the last item.
        for base, body, output in (
                (raw, 'alias := xs\n    alias = xs[:2]\n    return alias[i]', '0\n'),
                (qualified, 'alias :> xs\n    return alias[i]', '42\n')):
            helper.write_text(base.replace('xs[i]', body))
            for flags in PROFILES:
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual((result.returncode, result.stdout), (0, output), result.stderr)
        for base, body in (
                (qualified, 'alias := xs\n    return alias[i]'),
                (raw, 'locked :> xs\n    alias := locked\n    return alias[i]')):
            rejected = base.replace('xs[i]', body)
            helper.write_text(rejected)
            for action in ('build', 'run', 'vet'):
                with self.subTest(action=action, body=body):
                    error = self.run_command(THOR, action, '--diagnostic-format=json')
                    self.assertEqual(error.returncode, 1, error.stderr)
                    first = json.loads(error.stderr)['errors'][0]
                    self.assertIn('Cannot create a writable slice alias', first['msgs'][0])
                    self.assertEqual(Path(first['pos']['file']).resolve(), helper.resolve())
                    self.assertEqual(diagnostic_span(rejected, first), 'alias')

    def test_generic_borrow_at_selected_definition(self):
        helper = self.directory / 'helper.thor'
        main = self.directory / 'main.thor'
        template = (FIXTURES / 'migrated/helper.thor').read_text()
        main.write_bytes((FIXTURES / 'migrated/main.thor').read_bytes())
        for name, prefix in (('xs', ''), ('alias', 'alias :> xs\n    '),
                             ('view', 'view :> xs[:]\n    '), ('alias', 'alias := xs\n    '),
                             ('view', 'view := xs[:]\n    ')):
            read = f'return {name}[i]'
            write = f'{name}[i] = 99'
            rejected = template.replace('xs[i]', prefix + write + '\n    ' + read)
            helper.write_text(rejected)
            for action in ('build', 'run', 'vet'):
                for flags in PROFILES:
                    used = tuple(f for f in flags if f != '-o:speed' or action != 'vet')
                    with self.subTest(prefix=prefix, action=action, flags=used):
                        result = self.run_command(THOR, action, '--diagnostic-format=json', *used)
                        self.assertEqual(result.returncode, 1, result.stderr)
                        first = json.loads(result.stderr)['errors'][0]
                        self.assertIn('storage borrowed from an input', first['msgs'][0])
                        self.assertEqual(Path(first['pos']['file']).resolve(), helper.resolve())
                        self.assertEqual(diagnostic_span(rejected, first), write)
            helper.write_text(template.replace('xs[i]', prefix + read))
            for flags in PROFILES:
                with self.subTest(prefix=prefix, flags=flags):
                    good = self.run_command(THOR, 'run', *flags)
                    self.assertEqual((good.returncode, good.stdout), (0, '42\n'), good.stderr)

    def test_definition_site_bounds_and_warm_edits(self):
        # Exercise the exact fixed-parameter sibling used in the reference.
        helper = self.directory / 'helper.thor'
        main = self.directory / 'main.thor'
        original = (FIXTURES / 'migrated/helper.thor').read_text().replace('$T', 'int')
        marked = (FIXTURES / 'migrated/main.thor').read_text()
        ordinary = marked.replace(' /*odin-bounds*/', '')
        for policy, traps in ((' /*odin-bounds*/', True), ('\t/*odin-bounds*/', True),
                              ('\n/*odin-bounds*/', False), (' /*odin-bounds */', False),
                              ('', False)):
            helper.write_text(original.replace('package main', 'package main' + policy))
            main.write_text(ordinary if traps else marked)
            for flags in PROFILES[:2] if traps else PROFILES:
                with self.subTest(policy=policy, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    if traps:
                        self.assertNotEqual(result.returncode, 0)
                        self.assertRegex(result.stdout + result.stderr, r'(?i)(bounds|indices)')
                    else:
                        self.assertEqual((result.returncode, result.stdout), (0, '42\n'),
                                         result.stderr)

    def test_migration_dynamic_places(self):
        path = self.directory / 'main.thor'
        fixed = 'row := [3]int{1,2,3}'
        owned = 'row ~:= make([]int,3)'
        for initialization, body, expected in (
                (fixed, 'fmt.println(row[i])', '3'),
                (fixed.replace(':=', ':>'), 'fmt.println(row[i])', '3'),
                (owned + '; row[2]=42', 'fmt.println(row[i])', '42'),
                (owned, 'fmt.println(len(row[i:]))', '1'),
                (owned, 'row[i]=7; fmt.println(row[2])', '7')):
            for marker in (' /*odin-bounds*/', ''):
                path.write_text(f'package main{marker}\nimport "core:fmt"\n'
                                f'main :: proc() {{ {initialization}; i:=-1; {body} }}\n')
                for flags in PROFILES[:2] if marker else PROFILES:
                    with self.subTest(body=body, init=initialization, marker=marker, flags=flags):
                        result = self.run_command(THOR, 'run', *flags)
                        if marker:
                            self.assertNotEqual(result.returncode, 0)
                            self.assertRegex(result.stdout + result.stderr, r'(?i)(bounds|indices)')
                        else:
                            self.assertEqual((result.returncode, result.stdout), (0, expected+'\n'),
                                             result.stderr)

    def test_migrated_static_index_errors(self):
        template = ('package main /*odin-bounds*/\nmain :: proc() {\n'
                    ' a ~:= make([]int, 2)\n BODY\n}\n')
        for expression, message, spans in (
                ('a[-1] = 1', 'negative value', [(71, 73)]),
                ('a[1 - 2] = 1', 'negative value', [(71, 76)]),
                ('n := len(a[:-1])', 'negative value', [(81, 83)]),
                ('n := len(a[1:0])', 'Invalid slice indices', [(82, 83)]),
                ('n := len(a[12 : 1 + 1  ])', 'Invalid slice indices', [(85, 90)])):
            with self.subTest(expression=expression):
                self.check_owner_cause(template.replace('BODY', expression), message, spans,
                                       ('check', 'build', 'run', 'vet'))

    def test_decision_program(self):
        self.check_package('decisions', '0\n3\n2\n7\n22\n7\n22\n1\n0\n1\n1\n23\n22\n23\n22\n'
                           '-1\n0\n9\n6\n42\n42\n12\n13\n', ('safe', 'undetermined'))

    def test_decision_order(self):
        source = (FIXTURES / 'decisions/main.thor').read_text()
        selector = 'row[mark(0)], x = switch mark(3)'
        hit = 'case 3, 4: mark(x), mark(row[0])'
        pick = 'mark(-1) in mark(0)..<mark(9)'
        branch = 'x, row[mark(1)] = switch mark(i)'
        start = [0, 3, 2]
        commits = [7, 22, 7, 22]
        loop = [1, 0, 1, 1, 23, 22, 23, 22]
        end = [-1, 0, 9, 6, 42, 42, 12, 13]
        skip = source.replace(selector, 'row[mark(0)], x = (switch mark(2)')
        skip = skip.replace('    }\n    fmt.println(row[0])', '    })\n    fmt.println(row[0])')
        skip = skip.replace('case >= mark(1):', 'case >= mark(3):')
        extra = """    switch mark(2) {
    case: fmt.println(90)
    case < mark(1), 2: fmt.println(92)
    case > mark(0): fmt.println(91)
    }
    switch {
    case x < 2: fmt.println(44)
    case x > 8: fmt.println(x)
    }
"""
        cond = """    x = switch {
    case mark(x) < 4: mark(0)
    case: break
    }
    fmt.println(x)
"""
        for name, variant, numbers in (
                ('original', source, start + commits + loop + end),
                ('break', skip, [0, 2, 2, 3, 22, 7, 1, 0, 1, 1, 8, 7, 8, 7] + end),
                ('first', source.replace(selector, 'row[mark(0)], x = switch mark(1)'),
                 [0, 1, 2, 50, 51, 50, 51, 1, 0, 1, 1, 52, 51, 52, 51] + end),
                ('late', source.replace(selector, 'row[mark(0)], x = switch mark(8)'),
                 [0, 8, 2, 1, 52, 53, 52, 53, 1, 0, 1, 1, 54, 53, 54, 53] + end),
                ('short', source.replace(hit, 'case mark(3), mark(4): mark(x), mark(row[0])'),
                 start + [3] + commits + loop + end),
                ('second', source.replace(hit, 'case mark(2), mark(3): mark(x), mark(row[0])'),
                 start + [2, 3] + commits + loop + end),
                ('closed', source.replace(hit, 'case mark(1)..=mark(3): mark(x), mark(row[0])'),
                 start + [1, 3] + commits + loop + end),
                ('guard', source.replace(branch, 'x, row[mark(1)] = switch')
                 .replace('case 0: break', 'case mark(i) == 0: break'), start + commits + loop + end),
                ('statement', source.replace('    y :>', extra + '    y :>'),
                 start + commits + loop + [2, 1, 92, 23] + end),
                ('single', source.replace('    y :>', cond + '    y :>'),
                 start + commits + loop + [23, 23] + end),
                ('nested', source.replace(pick, 'mark(6) in mark(0)..=mark(6)')
                 .replace('? mark(40)', '? mark(7) > 6 ? mark(40) : mark(45)'),
                 start + commits + loop + [6, 0, 6, 7, 40, 40, 12, 13]),
                ('legacy', source.replace('..<mark(9)', '..mark(9)'), start + commits + loop + end),
                ('comment', source.replace('mark(40)\n', 'mark(40) // live?\n'),
                 start + commits + loop + end)):
            if name != 'original':
                self.assertNotEqual(variant, source)
            (self.directory / 'main.thor').write_text(variant)
            for flags in PROFILES:
                with self.subTest(name=name, flags=flags):
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, ''.join(f'{x}\n' for x in numbers))

    def test_decision_boundaries(self):
        source = (FIXTURES / 'decisions/main.thor').read_text()
        path = self.directory / 'main.thor'
        for alternative in ('row[mark(3)]', '#run classify(2)'):
            variant = source.replace('mark(50)', alternative)
            path.write_text(variant)
            for flags in PROFILES:
                with self.subTest(arm=alternative, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, '0\n3\n2\n7\n22\n7\n22\n1\n0\n1\n1\n23\n22\n23\n22\n'
                                                   '-1\n0\n9\n6\n42\n42\n12\n13\n')
        # Compile the selected fault only in the checked bounds profiles.
        fault = source.replace('mark(50)', 'row[mark(3)]').replace('switch mark(3)', 'switch mark(1)')
        path.write_text(fault)
        for flags in PROFILES[:2]:
            compiled = self.run_command(THOR, 'build', *flags)
            self.assertEqual(compiled.returncode, 0, compiled.stderr)

    def test_decision_write_locations(self):
        source = (FIXTURES / 'decisions/main.thor').read_text()
        path = self.directory / 'main.thor'
        path.write_text(source.replace('x := 7', 'x :> 7'))
        expected = [(312, 313), (549, 550)]
        for command in ('build', 'run', 'vet'):
            with self.subTest(command=command):
                response = self.run_command(THOR, command, '--diagnostic-format=json')
                self.assertEqual(response.returncode, 1, response.stderr)
                self.assertEqual(response.stdout, '')
                spans = []
                for cause in json.loads(response.stderr)['errors']:
                    self.assertIn("Cannot write immutable storage 'x'", cause['msgs'][0])
                    positions = [m['pos'] for m in [cause, *cause.get('related', [])]]
                    primary, binder = positions
                    self.assertEqual((binder['offset'], binder['end_offset']), (287, 288))
                    spans.append((primary['offset'], primary['end_offset']))
                    for pos in positions:
                        self.assertEqual(Path(pos['file']).resolve(), path.resolve())
                self.assertEqual(spans, expected)

    def test_decision_rejections(self):
        source = (FIXTURES / 'decisions/main.thor').read_text()
        for old, new, message, span in (
                ('case 3, 4: mark(x), mark(row[0])', 'case 3: mark(8)',
                 'Every switch value arm must return 2 results', (384, 391)),
                ('    case: 14\n', '', 'A switch expression requires a default arm', (133, 206)),
                ('case 0: break', 'case true: break', 'Cannot convert untyped value', (597, 601))):
            with self.subTest(before=old):
                self.check_owner_cause(source.replace(old, new), message, [span], ('build', 'run', 'vet'))

    def test_source_location_edit_classification(self):
        from . import metadata_edit
        before = (FIXTURES / 'metadata_edit/before.thor').read_bytes()
        for flags in PROFILES:
            with self.subTest(flags=flags):
                prior, after, disk = metadata_edit.observe(flags)
                self.assertEqual(after, prior)
                self.assertEqual(disk, before.replace(b'import "core:math"', b''))

    def test_allocation_context_is_part_of_the_call(self):
        choose = ('choose :: proc(x: bool) { if x { row ~:= make([]int,2) } }\n'
                  '@(no_alloc) main :: proc() { choose(false)')
        adapter = 'apply :: proc(f: proc()) { f() }\nleaf :: proc() {'
        caller = '}\n@(no_alloc) main :: proc() { apply(leaf) }'
        flag = '@(no_alloc) main :: proc() { flag := false; '
        branch = 'if flag { row ~:= make([]int,2) } }'
        path = self.directory / 'main.thor'
        for positive, negative, spans in (
                (choose + ' }', choose + '; choose(true) }',
                 [(46, 67), (92, 130), (116, 128)]),
                (adapter + caller, adapter + ' row ~:= make([]int, 2) ' + caller,
                 [(63, 85), (108, 130), (117, 128), (40, 43)]),
                (flag + branch, flag + 'flag = true; ' + branch, [(80, 101), (33, 105)])):
            with self.subTest(negative=negative):
                path.write_text('package main\n' + positive + '\n')
                for flags in PROFILES:
                    outcome = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(outcome.returncode, 0, outcome.stderr)
                    self.assertEqual(outcome.stdout, '')
                self.check_owner_cause('package main\n' + negative + '\n',
                                       'scoped cleanup', spans, ('build', 'run', 'vet'))

    def test_promotion_live_receiver(self):
        expected = '3\n7\n65\n56\n6\n1\n8\n9\n7\n1\n3\n8\n'
        self.check_package('promotion', expected, ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        observed = (FIXTURES / 'promotion' / 'edited.txt').read_text()
        # Tie the second Lean input to the same source with just these three edits.
        original = path.read_text()
        self.assertEqual(observed, original.replace('read :: proc', 'read :: fn')
                         .replace('p := Pair{1,2}', 'p :> Pair{1,2}').replace('x := 9', 'x :> 9'))
        for attempt in range(2):
            applied = self.run_command(THOR, 'vet', '--apply')
            self.assertEqual(applied.returncode, 0, applied.stderr)
            text = path.read_text()
            self.assertIn('using arg: $T', text)
            self.assertNotIn("'arg' declared but not used", applied.stderr)
            if attempt == 0:
                after = text
            else:
                self.assertEqual(text, after)
        for variant in dict.fromkeys((after, observed)):
            path.write_text(variant)
            for flags in PROFILES:
                run = self.run_command(THOR, 'run', *flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout, expected)

    def promoted(self, line, decl=''):
        return ('package main\nimport "core:fmt"\nPair :: struct { x: int, y: int }\n'
                + decl + 'main :: proc() { ' + line + ' }\n')

    def test_promotion_order_and_scope(self):
        path = self.directory / 'main.thor'
        for line, decl, out in (
                ('p := Pair{3,4}; using p; p,x=Pair{1,2},y;fmt.println(p.x);fmt.println(p.y)', '', '4\n2\n'),
                ('p := Pair{3,4}; using p; x,p=y,Pair{1,2};fmt.println(p.x);fmt.println(p.y)', '', '1\n2\n'),
                ('p := Pair{3,4}; q:=Pair{7,8}; using p; if true {using q; fmt.println(x)};fmt.println(x)',
                 '', '7\n3\n'),
                ('p:=Pair{1,2}; t:=Tag{4}; using p,t; fmt.println(x+y+z)', 'Tag :: struct { z:int }\n', '7\n'),
                ('fmt.println(#run read(Pair{3,4}))', 'read :: fn(using arg:Pair) -> int { return x+y }\n', '7\n')):
            path.write_text(self.promoted(line, decl))
            for flags in PROFILES:
                with self.subTest(line=line, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, out)

    def test_promotion_rejection(self):
        for line, decl, msg, sites in (
                ('p :> Pair{3,4}; using p; x=7;fmt.println(x)', '',
                 "Cannot write immutable storage 'p'", [(107, 108), (82, 83)]),
                ('p := Pair{3,4}; x:=9; using p;fmt.println(x)', '', 'Namespace collision', [(104, 109)]),
                ('p := Pair{3,4}; using p; x:=9;fmt.println(x)', '', "Redeclaration of 'x'", [(107, 108)]),
                ('p := Pair{3,4}; q:=Pair{7,8}; using p,q;fmt.println(x)', '', 'Namespace collision', [(112, 117)]),
                ('fmt.println(f(Pair{3,4}))', 'f :: proc(using arg:Pair) -> int { x=7; return x+y }\n',
                 "Cannot assign to 'x'", [(100, 101)]),
                ('fmt.println(f(Pair{3,4},2))', 'f :: proc(using arg:Pair,x:int) -> int { return x+y }\n',
                 'Namespace collision', [(81, 84)]),
                ('@(unused) p:=Pair{3,4};using p;fmt.println(x)', '',
                 "Cannot use 'p'", [(111, 112), (92, 93)]),
                ('fmt.println(f(Pair{3,4}))', 'f :: fn(using arg:$T) -> int { x+y }\n',
                 'Pure using parameters require a resolved record schema', [(79, 85)])):
            with self.subTest(line=line, decl=decl):
                self.check_owner_cause(self.promoted(line, decl), msg, sites, ('build', 'run', 'vet'))

    def test_iteration_trace(self):
        self.check_package('iteration', '1\n3\n11\n3\n3\n13\n4\n6\n24\n6\n25\n6\n9\n8\n31\n32\n40\n47\n42\n50\n51\n',
                           ('safe', 'undetermined'))

    def test_iteration_range_edges(self):
        text = ('package main\nimport "core:fmt"\n'
                'mark :: proc(x:int)->int { fmt.println(x); return x }\n'
                'main :: proc() { '
                'for i:int in -2..<0 do fmt.println(i); '
                'last:=2; for j:int in 1..=last { fmt.println(j); last=0 }; '
                'for i:int in mark(4)..=mark(7) { if i==5 do break; fmt.println(i) }; '
                'for j:int in 9223372036854775806..=9223372036854775807 { '
                'fmt.println(j); if j<0 do break }; '
                'for k:int in 1..=2 { k:=42; fmt.println(k) } }\n')
        path = self.directory / 'main.thor'
        path.write_text(text)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, '-2\n-1\n1\n4\n7\n4\n7\n9223372036854775806\n9223372036854775807\n42\n42\n')

    def test_iteration_unvisited_overflow(self):
        path = self.directory / 'main.thor'
        pre = ('package main\nimport "core:fmt"\nmain :: proc() { '
               'row ~:= make([]int,129); for _,(i:i8) in row { ')
        for action in ('break', 'return', 'continue'):
            path.write_text(pre + 'if int(i)==127 { fmt.println(int(i)); ' + action + ' } } }\n')
            report = self.run_command(THOR, 'vet', '--diagnostic-format=json')
            self.assertEqual(report.returncode, 0, report.stderr)
            self.assertIn(json.loads(report.stderr)['memory_safety']['verdict'], ('safe', 'undetermined'))
            for flags in PROFILES:
                with self.subTest(action=action, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.stdout, '127\n')
                    if action == 'continue':
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn('Typed loop index is out of range for its declared type.', result.stderr)
                        # Odin's panic can omit its location without assertions.
                        # If present, the location is the declared index type.
                        if not flags or 'main.thor' in result.stderr:
                            self.assertIn('main.thor(3:52)', result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)

    def test_iteration_switch_jump_cleanup(self):
        path = self.directory / 'main.thor'
        for jump, expected in [('break', '1\n11\n12\n3\n13\n'), ('continue', '1\n11\n3\n13\n')]:
            text = ('package main\nimport "core:fmt"\nmain :: proc() { '
                    'for i:int in 1..=3 { switch i { case 2: row ~:= make([]int,2); row[1]=i; '
                    'if row[1]==2 { ' + jump + ' }; fmt.println(99); case: fmt.println(i) }; '
                    'fmt.println(i+10) } }\n')
            path.write_text(text)
            for flags in PROFILES:
                with self.subTest(jump=jump, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, expected)

    def test_iteration_host_and_empty_view(self):
        path = self.directory / 'main.thor'
        path.write_text('package main\nimport "core:fmt"\nf :: fn(n: int) -> int { total := 0; '
                        'for i:int in 0..=n { total = total+i }; return total }\n'
                        'main :: proc() { fmt.println(#run f(4)); row ~:= make([]int,2); '
                        'for v,(j:u16) in row[1:1] { fmt.println(v+int(j)) } }\n')
        for flags in PROFILES:
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, '10\n')

    def test_iteration_index_widths(self):
        names = ('int', 'uint', 'i8', 'u8', 'i16', 'u16', 'i32', 'u32', 'i64', 'u64')
        clauses = ['for v,(i:' + name + ') in row { fmt.println(v+' +
                   ('i' if name == 'int' else 'int(i)') + ') }' for name in names]
        source = ('package main\nimport "core:fmt"\nmain :: proc() { '
                  'row ~:= make([]int,2); row[1]=7; ' + '; '.join(clauses) + ' }\n')
        path = self.directory / 'main.thor'
        path.write_text(source)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, '0\n8\n' * len(names))

    def test_range_scope_and_membership(self):
        path = self.directory / 'main.thor'
        pre = 'package main\nimport "core:fmt"\nmain :: proc() { '
        for body, lines in (
                ('i:=2;for i in i..=4 {fmt.println(i)};fmt.println(i)', [2, 3, 4, 2]),
                ('i:=2;for i in i..<i+2 {fmt.println(i)};fmt.println(i)', [2, 3, 2]),
                ('i:=3;for i in 1..<i {for i in 0..<i {fmt.println(i)};fmt.println(i)};fmt.println(i)',
                 [0, 1, 0, 1, 2, 3]),
                ('for _ in 1..<3 {fmt.println(1)}', [1, 1]),
                ('m:=3;for m in 0..<m {if m==1 {continue};fmt.println(m)};fmt.println(m)', [0, 2, 3]),
                ('hi:=4;for i in 0..<hi {fmt.println(i);hi=hi-1};fmt.println(hi)', [0, 1, 2]),
                ('i:=3;for i:int in 1..<i {fmt.println(i)};fmt.println(i)', [1, 2, 3]),
                ('k:=3;for k in 1..<k do fmt.println(k)\nfmt.println(k)', [1, 2, 3]),
                ('v:=1;for v in 1..<3 {fmt.println(v);break};fmt.println(v)', [1, 1]),
                ('i:=3;if i in 1..<i {fmt.println(8)};fmt.println(i)', [3]),
                ('i:=4;for i in 1..<i {defer fmt.println(i);if i==2 {break}};fmt.println(i)', [1, 2, 4])):
            path.write_text(pre + body + ' }\n')
            for flags in PROFILES:
                with self.subTest(body=body, profile=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, ''.join(f'{n}\n' for n in lines))
        for annotation in ('', ':int'):
            text = pre + f'i:=3;for i{annotation} in 1..<i {{ i=9 }};fmt.println(i) }}\n'
            start = text.index('i=9')
            self.check_owner_cause(text, "Cannot assign to 'i'", [(start, start + 1)],
                                   ('build', 'run', 'vet'))

    def test_iteration_binder_identity(self):
        pre = 'package main\nimport "core:fmt"\nmain :: proc() { '
        for body, phrase, spans in (
                ('for i:int in 1..<4 { if i==2 { i=5 }; fmt.println(i) }',
                 "Cannot assign to 'i'", [(79, 80)]),
                ('row ~:= make([]int,3); for v,(i:i8) in row { i = 6; fmt.println(v+int(i)) }',
                 "Cannot write immutable storage 'i'", [(93, 94), (78, 79)]),
                ('row ~:= make([]int,3); for v,(i:i8) in row { fmt.println(v+i) }',
                 'Mismatched types', [(106, 107)])):
            self.check_owner_cause(pre + body + ' }\n', phrase, spans, ('build', 'run', 'vet'))

    def test_optional_results(self):
        self.check_package('optional', '1\n3\n3\n13\n14\n27\n5\n15\n15\n7\n15\n4\n17\n4\n5\n11\n',
                           ('safe', 'undetermined'))

    def test_optional_positions_and_named_return_errors(self):
        prefix = ('package main\npair :: proc() -> (int, int, bool) { return 3, 4, false }\n'
                  'main :: proc() { ')
        for statement, reason, positions in (
                ('_,b := pair() or_else (7,8)', 'position 1 is discarded', [(111,112)]),
                ('a,b := pair() or_else (_,8)', 'no matching discarded', [(111,112)]),
                ('a,b := pair() or_else (1,2,3)', '3 values', [(110,117)]),
                ('a,b := pair() or_else (1,)', 'at least two', [(110,114)]),
                ('a,b := pair() or_else (1,false)', 'Cannot convert', [(113,118)]),
                ('a,b := pair() or_return', 'at least one return', [(95,111)]),
                ('a,b :> pair() or_else (1,2); b = 3', 'immutable', [(117,118),(90,91)])):
            with self.subTest(statement=statement):
                self.check_owner_cause(prefix + statement + ' }\n', reason, positions,
                                       ('build','run','vet'))

    def test_optional_reached_and_dormant_host_panic(self):
        text = ('package main\npair :: proc() -> (int, int, bool) { return 3, 4, false }\n'
                'f :: proc() -> int { a,b := pair() or_panic; return a+b }\n'
                'main :: proc() { x := #run f() }\n')
        self.check_owner_cause(text, 'unexpected failure', [(151,159),(99,114)],
                               ('build','run','vet'))
        path = self.directory / 'main.thor'
        for alt in (text.replace('false', 'true'), text.replace('a,b :=', 'if true { return 9 }; a,b :=')):
            path.write_text(alt)
            result = self.run_command(THOR, 'run')
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_host_route_precedes_any_host_work(self):
        text = ('package main\nimport "core:fmt"\nmain :: proc() {\n'
                '    x : int > 7\n    x = 1\n    fmt.println(x)\n}\n')
        self.check_owner_cause(text, "Cannot write immutable storage 'x'",
                               [(68, 69), (52, 53)], ('build', 'run', 'vet'))
        path = self.directory / 'main.thor'
        path.write_text(text.replace('x : int > 7', 'x : int = 7'))
        for flags in PROFILES:
            ran = self.run_command(THOR, 'run', *flags)
            self.assertEqual((ran.returncode, ran.stdout), (0, '1\n'), ran.stderr)

    def test_host_failure_across_files(self):
        main, helper = (self.directory / f for f in ('main.thor', 'helper.thor'))
        main.write_text('package main\nmain :: proc() { x := #run f() }\n')
        text = ('package main\npair :: proc() -> (int, int, bool) { return 3, 4, false }\n'
                'f :: proc() -> int { a,b := pair() or_panic; return a+b }\n')
        for flag in ('false', 'true', 'false'):
            helper.write_text(text.replace('false', flag))
            for verb in ('build', 'run', 'vet'):
                with self.subTest(verb=verb, flag=flag):
                    response = self.run_command(THOR, verb, '--diagnostic-format=json')
                    if flag == 'true':
                        self.assertEqual(response.returncode, 0, response.stderr)
                        self.assertEqual(response.stdout, '')
                        continue
                    self.assertEqual(response.returncode, 1, response.stderr)
                    top, = json.loads(response.stderr)['errors']
                    self.assertIn('unexpected failure', top['msgs'][0])
                    inner, = top['related']
                    for notice, file, offsets in ((top, main, (35, 43)),
                                                  (inner, helper, (99, 114))):
                        position = notice['pos']
                        self.assertEqual(Path(position['file']).resolve(), file.resolve())
                        self.assertEqual((position['offset'], position['end_offset']), offsets)

    def test_optional_runtime_panic(self):
        text = ('package main\npair :: proc() -> (int, int, bool) { return 3, 4, false }\n'
                'main :: proc() { a,b := pair( ) or_panic }\n')
        path = self.directory / 'main.thor'
        path.write_text(text)
        report = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        self.assertEqual(report.returncode, 0, report.stderr)
        self.assertIn(json.loads(report.stderr)['memory_safety']['verdict'], ('safe', 'undetermined'))
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        for flags in PROFILES:
            with self.subTest(flags=flags):
                build = self.run_command(THOR, 'build', *flags)
                self.assertEqual(build.returncode, 0, build.stderr)
                for result in (self.run_command(image), self.run_command(THOR, 'run', *flags)):
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(result.stdout, '')
                    self.assertIn('main.thor(3:25) panic: unexpected failure\n'
                                  '  expression: pair( )\n  procedure: main\n  error: false', result.stderr)

    def test_optional_return_requires_a_group_and_result_slots(self):
        prefix = 'package main\np :: proc(b: bool) -> (int,bool) { return 7,b }\n'
        for statement, loc in [('1 + p(true) or_return', (90,107)), ('p(true) or_return + 1', (86,103))]:
            text = prefix + 'f :: proc()->bool { v := ' + statement + '; return true }\nmain :: proc() { _ = f() }\n'
            self.check_owner_cause(text, 'not wrapped in parentheses', [loc], ('build','run','vet'))
        unnamed = (prefix + 'f :: proc()->(int,bool) { v := p(true) or_return; return v,true }\n'
                   'main :: proc() { x,y := f() }\n')
        self.check_owner_cause(unnamed, 'return values are named', [(92,109)], ('build','run','vet'))

    def test_optional_discard_masks(self):
        # Compare every combination against an independent observation.
        # The producer's mark must survive even the all-discarded pattern.
        source = ('package main\nimport "core:fmt"\n'
                  'mark :: proc(x: int) -> int { fmt.println(x); return x }\n'
                  'attempt :: proc(ok: bool) -> (int,int,int,bool) { '
                  'fmt.println(9); return 1,2,3,ok }\nmain :: proc() {\n')
        expected = []
        for ready in (True, False):
            for mask in range(8):
                targets, defaults, reads = [], [], []
                expected.append(9)
                for i in range(3):
                    keep = mask & (1 << i)
                    name = f'n{int(ready)}_{mask}_{i}'
                    targets.append(name if keep else '_')
                    defaults.append(f'mark({i+4})' if keep else '_')
                    if keep:
                        if not ready:
                            expected.append(i+4)
                        reads.append((name, i+1 if ready else i+4))
                # Use assignment so every target, including all blanks,
                # remains legal without introducing any new names.
                source += ''.join(f'    {name} := 0\n' for name, _ in reads)
                source += (f'    {", ".join(targets)} = attempt({str(ready).lower()}) '
                           f'or_else ({", ".join(defaults)})\n')
                for name, value in reads:
                    source += f'    fmt.println({name})\n'
                    expected.append(value)
        (self.directory / 'main.thor').write_text(source + '}\n')
        for flags in PROFILES:
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, ''.join(f'{n}\n' for n in expected))

    def test_attributes_on_distinct_declarations(self):
        self.check_package('attributes', '41\n7\n', ('safe', 'undetermined'))
        source = (self.directory / 'main.thor').read_text()
        # The initializer runs even when the name is deliberately unused.
        # The inner x shadows it. No use can escape the inner scope.
        path = self.directory / 'main.thor'
        path.write_text(source.replace('when false { fmt.println(x) }',
                                       'if true { x := 9; fmt.println(x) }'))
        for flags in PROFILES:
            with self.subTest(flags=flags):
                response = self.run_command(THOR, 'run', *flags)
                self.assertEqual(response.returncode, 0, response.stderr)
                self.assertEqual(response.stdout, '41\n9\n7\n')

    def test_attribute_call_path_and_mandatory_diagnostics(self):
        source = (FIXTURES / 'attributes/main.thor').read_text()
        for old, new, phrase, spans in (
                ('when false', 'if false', 'marked @(unused)', [(321, 322), (235, 236)]),
                ('if false', 'if true', 'scoped cleanup',
                 [(105, 127), (181, 372), (342, 349), (148, 158)]),
                ('.unused, ', '.leak, ', 'Unknown vet check', [(265, 270)])):
            with self.subTest(replacement=new):
                self.check_owner_cause(source.replace(old, new), phrase, spans,
                                       ('check', 'build', 'run', 'vet'))

    def test_attribute_diagnostic_identity(self):
        for body, phrase, spans in (
                ('main :: proc() { @(unused) x := 3; x = 2 }',
                 'marked @(unused)', [(48, 49), (40, 41)]),
                ('main :: proc() { @(unused) x := 3; y := x; z := x }',
                 'marked @(unused)', [(53, 54), (40, 41)]),
                ('main :: proc() { @(unused, unused) x := 3 }',
                 'Duplicate @(unused)', [(32, 38)]),
                ('main :: proc() { @(unused) @(unused) x := 3 }',
                 'Duplicate @(unused)', [(42, 48)]),
                ('main :: proc() { @(unused) row := make([]int,3); delete(row) }',
                 'marked @(unused)', [(69, 72), (40, 43)]),
                ('@(unused) f :: proc() {}\nmain :: proc() { cb := f; cb() }',
                 'marked @(unused)', [(61, 62), (23, 24)]),
                ('@(unused) size :: 3\nmain :: proc() { x := size }',
                 'marked @(unused)', [(55, 59), (23, 27)]),
                ('@(unused) main :: proc() {}', 'entry point', [(15, 21)]),
                ('@(no_alloc) f :: proc(cb: proc()) { cb() }\nmain :: proc() {}',
                 'unknown allocation effects', [(49, 53), (30, 55)]),
                ('@(no_alloc) x :: 2\nmain :: proc() {}', 'inspectable body', [(13, 24)]),
                ('main :: proc() { @(no_alloc) x := 3 }', 'inspectable body', [(30, 41)]),
                ('f :: proc() { row ~:= make([]int, 2) }\n@(no_alloc) main :: proc() { cb := f; cb() }',
                 'scoped cleanup', [(27, 49), (72, 96), (90, 94)]),
                ('@(no_alloc) f :: proc() { f(); row ~:= make([]int, 2) }\nmain :: proc() {}',
                 'scoped cleanup', [(44, 66), (30, 68)]),
                ('@(no_alloc) main :: proc() { @(unused) row ~:= make([]int, 2) }',
                 'scoped cleanup', [(42, 74), (33, 76)]),
                ('main :: proc() { @(vet_ignore={.immutable}) x :> 1; x = 2 }',
                 'immutable storage', [(65, 66), (57, 58)]),
                ('main :: proc() { @(unused) x := 3; _ = x }',
                 'marked @(unused)', [(52, 53), (40, 41)]),
                ('@(no_alloc) main :: proc() { x := make([]int,2); delete(x) }',
                 "builtin 'make'", [(47, 60), (33, 73)])):
            with self.subTest(body=body):
                self.check_owner_cause('package main\n' + body + '\n', phrase, spans,
                                       ('build', 'run', 'vet'))

    def test_attribute_inactive_and_directed_cases(self):
        path = self.directory / 'main.thor'
        for body in ('@(no_alloc) f :: proc() { f() }\nmain :: proc() {}',
                     'main :: proc() { @(unused) row ~:= make([]int,3) }',
                     'f :: proc() {}\n@(no_alloc) main :: proc() { cb := f; cb() }',
                     '@(unused) f :: proc() {}\nmain :: proc() { when false { f() } }',
                     'step :: proc() -> int { row ~:= make([]int, 2); return 42 }\n'
                     '@(no_alloc) main :: proc() { n := #run step() }'):
            path.write_text('package main\n' + body + '\n')
            for flags in PROFILES:
                with self.subTest(body=body, flags=flags):
                    response = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(response.returncode, 0, response.stderr)
                    self.assertEqual(response.stdout, '')

    def test_attribute_recommendations_follow_their_own_binder(self):
        text = ('package main\n'
                '@(vet_ignore={.unused}) import "core:math"\n'
                '@(vet_ignore={.fn,.unused})\n'
                'twice :: proc(x: int) -> int { return x*2 }\n'
                'main :: proc() {\n'
                '    @(vet_ignore={.unused,.immutable,.semicolon}) hidden := 2;\n'
                '    @(vet_ignore={.immutable}) spare := 3;\n'
                '    @(vet_ignore={.unused}) normal := 4;\n'
                '}\n')
        path = self.directory / 'main.thor'
        path.write_text(text)
        expected = text.replace('@(vet_ignore={.immutable}) spare := 3;',
                                '@(unused) @(vet_ignore={.immutable}) spare := 3').replace('4;', '4')
        for attempt in range(2):
            with self.subTest(attempt=attempt):
                result = self.run_command(THOR, 'vet', '--apply')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(path.read_text(), expected)

    def test_caller_metadata_from_original_syntax(self):
        self.check_package('metadata', '41\nstep() + 1\n3 + 4\nreport(1 + 2)\n14\n-3 * 4\n\n8\n20\n',
                           ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        text = path.read_text()
        # Only the original source location moves. Omitted defaults capture
        # an empty expression even though a value was passed to the body.
        path.write_text('\n' + text.replace('optional(3+4, capture(8))', 'optional(3+4)'))
        result = self.run_command(THOR, 'run')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, '41\nstep() + 1\n3 + 4\nreport(1 + 2)\n15\n-3 * 4\n\n3 + 4\n21\n')

    def test_caller_metadata_uses_parameter_position(self):
        self.check_package('metadata_target', '(3 + 4) * 5\n-6 * 2\n', ('safe', 'undetermined'))
        source = (self.directory / 'main.thor').read_text()
        self.check_owner_cause(source.replace('expression(y)', 'expression(x)'),
                               'Incompatible automatic', [(222, 226)], ('build', 'run', 'vet'))

    def test_caller_metadata_cannot_be_overridden_or_retargeted(self):
        text = (FIXTURES / 'metadata/main.thor').read_text()
        for before, after, token, reason in (
                ('cb(3+4)', 'cb(3+4, capture(8))', 'capture(8)', 'is automatic'),
                ('report(1+2)', 'report(1+2, whole = capture(7))', 'whole = capture(7)', 'is automatic'),
                ('#caller_expression(n)', '#caller_expression', 'capture', 'Incompatible automatic')):
            with self.subTest(after=after):
                source = text.replace(before, after)
                start = source.index(token, source.index('cb: Callback ='))
                self.check_owner_cause(source, reason, [(start, start + len(token))],
                                       ('build', 'run', 'vet'))

    def test_dependent_result_is_a_type_only_argument(self):
        expected = '4\n31\n5\n7\n32\n9\n5\n31\n6\n'
        self.check_package('dependent', expected, ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        for override in ('', ', int', ', R=int'):
            with self.subTest(override=override):
                path.write_text(source.replace(', R=int', override))
                res = self.run_command(THOR, 'run')
                self.assertEqual(res.returncode, 0, res.stderr)
                self.assertEqual(res.stdout, expected)

    def test_dependent_type_conflict_and_bad_witness(self):
        text = (FIXTURES / 'dependent/main.thor').read_text()
        for old, new, token, message in (
                ('R=int', 'R=bool', 'apply(mark(5), plus, R=bool)', 'result_type must match'),
                ('R=int', 'bool', 'apply(mark(5), plus, bool)', 'result_type must match'),
                ('result_type_of(f(x))', 'result_type_of(f(R))', 'ti.result_type_of(f(R))',
                 'cannot resolve the callback'),
                ('result_type_of(f(x))', 'result_type_of(f(x,x))', 'apply(mark(4), plus)',
                 'Cannot resolve the mapping callback')):
            with self.subTest(new=new):
                source = text.replace(old, new)
                start = source.index(token)
                self.check_owner_cause(source, message, [(start, start+len(token))],
                                       ('build', 'run', 'vet'))

    def test_query_checks_a_generic_witness_without_executing_it(self):
        self.check_package('query', '7\n1\n2\n93\n3\n', ('safe', 'undetermined'))

    def test_static_callback_results_across_assignment(self):
        # Both procedures have the same callable type, with different
        # result labels. A query must never run the operand, even on nil.
        template = """package main
import "core:fmt"
import ti "thor:intrinsics"

a :: proc(x: int) -> (amount: int, ready: bool) { return x, true }
b :: proc(x: int) -> (size: int, ok: bool) { return x+1, false }
probe :: proc() -> int { fmt.println(1234); return 3 }
main :: proc() {
    f: proc(x: int) -> (value: int, valid: bool) = a
    f = b
    v: ti.result_type_of(f(probe())) = {6, true}
    x, y := f(v.value)
    fmt.println(v.value, v.valid, x, y)
}
"""
        inferred = template.replace('f: proc(x: int) -> (value: int, valid: bool) = a',
                                    'f := a').replace('v.value', 'v.amount').replace(
                                        'v.valid', 'v.ready')
        nil = template.replace('f = b', 'f = nil').replace(
            '    x, y := f(v.value)\n', '').replace('v.valid, x, y', 'v.valid')
        with tempfile.TemporaryDirectory(prefix='thor-query-') as work:
            source = (Path(work) / 'main.thor').resolve()
            for mode, text, expected in (
                ('explicit', template, '6 true 7 false\n'),
                ('inferred', inferred, '6 true 7 false\n'),
                ('nil', nil, '6 true\n'),
            ):
                with self.subTest(mode=mode):
                    source.write_text(text, encoding='utf-8')
                    self.check_package(source, expected, ('safe', 'undetermined'))

    def test_surface_query_named(self):
        self.check_package('query-named', '6 true\n', ('safe', 'undetermined'))

    def test_surface_query_slots(self):
        self.check_package('query-slots', '6 true\n', ('safe', 'undetermined'))

    def test_surface_query_local(self):
        self.check_package('query-local', '6 true\n', ('safe', 'undetermined'))

    def test_surface_query_inline(self):
        self.check_package('query-inline', '7 false\n', ('safe', 'undetermined'))

    def test_surface_query_indirect(self):
        self.check_package('query-indirect', '5\n', ('safe', 'undetermined'))

    def test_surface_query_callback(self):
        self.check_package('query-callback', '5\n', ('safe', 'undetermined'))

    def test_surface_query_linked(self):
        self.check_package('query-linked', '8\n', ('safe', 'undetermined'))

    def test_surface_query_route(self):
        self.check_package('query-route', '8\n', ('safe', 'undetermined'))

    def test_surface_query_fill(self):
        self.check_package('query-fill', '8\n', ('safe', 'undetermined'))

    def test_surface_query_unseen(self):
        self.check_package('query-unseen', '9\n', ('safe', 'undetermined'))

    def test_surface_where_value(self):
        self.check_package('where-value', '3 6\n', ('safe', 'undetermined'))

    def test_surface_where_range(self):
        self.check_package('where-range', '3 6\n', ('safe', 'undetermined'))

    def test_surface_where_pair(self):
        self.check_package('where-pair', '3 6\n', ('safe', 'undetermined'))

    def test_surface_where_both(self):
        self.check_package('where-both', '9\n', ('safe', 'undetermined'))

    def test_surface_query_parameter(self):
        self.check_package('query-parameter', '5\n', ('safe', 'undetermined'))

    def test_surface_where_combined(self):
        self.check_package('where-combined', '9\n', ('safe', 'undetermined'))

    def test_surface_where_distinct(self):
        self.check_package('where-distinct', '9\n', ('safe', 'undetermined'))

    def test_surface_query_chain(self):
        self.check_package('query-chain', '11\n', ('safe', 'undetermined'))

    def test_surface_query_poly(self):
        self.check_package('query-poly', '16 true\n', ('safe', 'undetermined'))

    def test_surface_query_owned(self):
        self.check_package('query-owned', 'tag=4\n', ('safe', 'undetermined'))

    def test_surface_query_scoped(self):
        self.check_package('query-scoped', 'tag=5\n', ('safe', 'undetermined'))

    def test_surface_where_set(self):
        self.check_package('where-set', 'true false\n', ('safe', 'undetermined'))

    def test_surface_where_membership(self):
        self.check_package('where-membership', 'true false\n', ('safe', 'undetermined'))

    def test_query_selection_diagnostics(self):
        # Check the call's own type obligations even though none of the
        # calls within the query should ever run.
        for fixture, before, after, blame, why in (
                ('query-owned', 'v: Label = forward(4)\n    defer delete(v)',
                 'v ~: Label = forward(4)', 'Label', 'scoped storage'),
                ('query-scoped', 'v ~:> forward(len(n))', 'v ~: string = forward(len(n))',
                 'string', 'scoped storage'),
                ('query-poly', '[int, bool]', '[bool]', 'T in [bool]', 'evaluated to false'),
                ('query-poly', '[int, bool]', '[int]', 'T in [int]', 'evaluated to false'),
                ('query-poly', 'keep(mark(99), twice)', 'keep(mark(99), flip)',
                 'flip', 'Cannot assign'),
                ('query-owned', 'forward(99)', 'forward(false)', 'false', 'Cannot convert'),
                ('where-membership', '1..=3', '1..<3', 'N in 1..<3', 'evaluated to false'),
                ('where-set', '1..=3', '1..<3', 'N in 1..<3', 'evaluated to false'),
                ('query-inline', 'value: ti.result_type_of(pair(probe(n)))',
                 'R :: ti.result_type_of(pair(probe(n)))\n    value: R', 'n', 'Undeclared name'),
                ('query-callback', 'v: ti.result_type_of(cb(probe(2)))',
                 'R :: ti.result_type_of(cb(probe(2)))\n    v: R',
                 'ti.result_type_of(cb(probe(2)))', "Expected a procedure type for 'type_proc_return_type'"),
                ('query-indirect', 'v: ti.result_type_of(choose()(probe(1)))',
                 'R :: ti.result_type_of(choose()(probe(1)))\n    v: R', 'choose()', 'context'),
                ('query-inline', 'n := 2', 'ti := 2\n    n := ti', 'ti.result_type_of', 'has no field'),
                ('query-named', 'value: int, valid: bool', 'value: int, value: bool',
                 'ti.result_type_of(pair(probe(1)))', 'field names collide'),
                ('query-unseen', '    return x\n}\nmain', '    return false\n}\nmain',
                 'false', 'Cannot convert'),
                ('query-callback', 'cb(probe(2))', 'cb()', 'ti.result_type_of(cb())', 'cannot resolve'),
                ('query-indirect', 'probe(1)', 'false', 'false', 'Cannot convert'),
                ('query-fill', 'put(probe(9))', 'put()', 'result_type_of(put())', 'cannot resolve'),
                ('query-route', 'x=probe(9)', 'y=probe(9)',
                 'ti.result_type_of(put(y=probe(7), y=probe(9)))', 'cannot resolve'),
                ('query-slots', 'value.v1', 'value.valid', 'value.valid', 'has no field'),
                ('where-range', '..=limit', '..<limit', 'N in 3..<limit', 'evaluated to false'),
                ('where-both', 'choose(9, 2)', 'choose(9, 5)', 'N in 2..<5', 'evaluated to false'),
                ('where-distinct', 'Kind, bool', 'int, bool', 'T in [int, bool]', 'evaluated to false'),
                ('where-value', '[3, limit]', '[3, missing]', 'N in [3, missing]', 'constant boolean')):
            path = self.directory / 'main.thor'
            src = (FIXTURES / fixture / 'main.thor').read_text(encoding='utf8')
            self.assertEqual(src.count(before), 1)
            changed = src.replace(before, after)
            path.write_text(changed, encoding='utf8')
            for action in ('build', 'run', 'vet'):
                with self.subTest(fixture=fixture, action=action):
                    result = self.run_command(THOR, action, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stdout, '')
                    error = json.loads(result.stderr)['errors'][0]
                    self.assertEqual(Path(error['pos']['file']).resolve(), path.resolve())
                    self.assertEqual(diagnostic_span(changed, error), blame)
                    self.assertIn(why, error['msgs'][0])

    def test_unevaluated_query_reports_invalid_operands(self):
        text = (FIXTURES / 'query/main.thor').read_text()
        original = 'choose(mark(91), mark(92))'
        file = self.directory / 'main.thor'
        for call, blame, message in (
                ('choose(mark(91), false)', 'false', 'Cannot convert'),
                ('mark(false)', 'false', 'Cannot convert'),
                ('choose(mark(91))', None, 'cannot resolve'),
                ('put()', None, 'no return values')):
            source = text.replace(original, call)
            if call == 'put()':
                source += '\nput :: proc() { fmt.println(90) }\n'
            file.write_text(source)
            token = blame or f'ti.result_type_of({call})'
            start = source.index(token)
            for action in ('build', 'run', 'vet'):
                with self.subTest(action=action, call=call):
                    res = self.run_command(THOR, action, '--diagnostic-format=json')
                    self.assertEqual(res.returncode, 1, res.stderr)
                    self.assertEqual(res.stdout, '')
                    error = json.loads(res.stderr)['errors'][0]
                    pos = error['pos']
                    self.assertEqual(Path(pos['file']).resolve(), file.resolve())
                    self.assertEqual((pos['offset'], pos['end_offset']), (start, start + len(token)))
                    self.assertIn(message, error['msgs'][0])

    def test_omitted_callback_is_distinct_from_explicit_nil(self):
        self.check_package('defaults', '7\n3\n3\n6\n9\n', ('safe', 'undetermined'))

    def test_override_does_not_specialize_unused_default(self):
        self.check_package('overridden', '11\n', ('safe', 'undetermined'))

    def test_override_cannot_hide_capture(self):
        text = (FIXTURES / 'overridden/main.thor').read_text()
        broken = text.replace('x + 1 < y', 'x && b')
        self.assertEqual(broken[101:102], 'b')
        file = self.directory / 'main.thor'
        file.write_text(broken)
        for verb in ('build', 'run', 'vet'):
            with self.subTest(verb=verb):
                response = self.run_command(THOR, verb, '--diagnostic-format=json')
                self.assertEqual(response.returncode, 1, response.stderr)
                error = json.loads(response.stderr)['errors'][0]
                where = error['pos']
                self.assertEqual(Path(where['file']).resolve(), file.resolve())
                self.assertEqual((where['offset'], where['end_offset']), (101, 102))
                self.assertIn("cannot capture enclosing parameter 'b'", error['msgs'][0])

    def test_callback_dispatch(self):
        self.check_package('callbacks', '5\n16\n4\n49\n8\n9\n', ('safe', 'undetermined'))

    def test_callback_results(self):
        self.check_package('callbackresults', '42\n', ('safe', 'undetermined'))

    def test_callback_absence(self):
        self.check_package('callbackvoid', '7\n', ('safe', 'undetermined'))
        # The unconditional nil call is a trap in the source model. Check
        # native acceptance without depending on an OS-specific panic.
        source = (FIXTURES / 'callbacknil.thor').read_text()
        (self.directory / 'main.thor').write_text(source)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                checked = self.run_command(THOR, 'build', *flags)
                self.assertEqual(checked.returncode, 0, checked.stderr)

    def test_callback_conversions(self):
        source = (FIXTURES / 'callbackbad.thor').read_text()
        for text, span in [
                (source, (230, 238)),
                (source.replace('= twice\n    f = ordinary', '= ordinary'), (216, 224)),
                (source.replace('    f: Callback = twice\n    f = ordinary\n', '')
                       .replace('4, f', '4, ordinary'), (214, 222)),
                (source.replace('f: Callback = twice\n    f = ordinary',
                                'erased: proc(int) -> int = twice\n    f: Callback = erased'), (253, 259))]:
            with self.subTest(span=span):
                self.check_owner_cause(text, 'fn callback contract', [span],
                                       ('build', 'run', 'vet'))

    def test_arithmetic_program(self):
        self.check_package('arithmetic',
                           '-4\n2\n3\n2\n512\n1\n1\n2\n11\n13\n4\n-3\n-3\n9\n6\n9\n9\n81\n',
                           ('safe', 'undetermined'))

    def test_arithmetic_diagnostics(self):
        src = (FIXTURES / 'arithmetic/main.thor').read_text()
        for before, after, message, locations in [
                ('b :> admit(2)', 'b :> 2 ** -1', 'nonnegative exponent', [(284, 291)]),
                ('mark(1), mark(2)', 'mark(1), true', 'Cannot convert', [(402, 406), (381, 388)]),
                ('b :> admit(2)', 'b :> 1 in [1, true] ? 3 : 4', 'Cannot convert',
                 [(293, 297), (284, 285)]),
                ('T in [int, Same] && T not_in [bool]', 'T in [int]',
                 'clause evaluated to false', [(104, 114)]),
                ('T in [int, Same] && T not_in [bool]', 'T in [int, Same], T not_in [int]',
                 'clause evaluated to false', [(122, 136)])]:
            with self.subTest(edit=after):
                self.assertEqual(src.count(before), 1)
                self.check_owner_cause(src.replace(before, after), message, locations,
                                       ('build', 'run', 'vet'))

    def test_membership_context(self):
        for expression, expected in [
                ('n in [true, false]', [[(57, 61), (51, 52)], [(63, 68), (51, 52)]]),
                ('1 in [true, 1]', [[(51, 65)], [(63, 64), (51, 52)]]),
                ('n in [2]bool{true, false}', [[(51, 76)]]),
                ('1 in [2]int{true, 1}', [[(63, 67)]])]:
            path = self.directory / 'main.thor'
            path.write_text('package main\nvalue :: proc(n: int) -> int { return ' + expression +
                            ' ? n : -1 }\nmain :: proc() { if value(4) == 10 { return } }\n')
            for command in ('build', 'run', 'vet'):
                with self.subTest(expression=expression, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    notices = json.loads(result.stderr)['errors']
                    spans = []
                    for notice in notices:
                        entries = [notice, *notice.get('related', [])]
                        positions = [entry['pos'] for entry in entries]
                        spans.append([(p['offset'], p['end_offset']) for p in positions])
                        for p in positions:
                            self.assertEqual(Path(p['file']).resolve(), path.resolve())
                    self.assertEqual(spans, expected)

    def test_dynamic_exponent_failure(self):
        # A dynamic negative exponent must fail even without user assertions.
        (self.directory / 'main.thor').write_text(
            'package main\nimport "core:fmt"\n'
            'value :: proc(n: int) -> int {return 2 ** n}\n'
            'main :: proc() { fmt.println(value(-2)) }\n')
        for flags in PROFILES:
            with self.subTest(flags=flags):
                build = self.run_command(THOR, 'build', *flags)
                self.assertEqual(build.returncode, 0, build.stderr)
                result = self.run_command(THOR, 'run', *flags)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, '')
                self.assertIn('panic: Integer power requires a nonnegative exponent', result.stderr)

    def test_parallel_places(self):
        self.check_package('places', '-2\n0\n2\n6\n7\n5\n7\n5\n3\n1\n2\n1\n32\n',
                           ('safe', 'undetermined'))

    def test_parallel_places_overlap(self):
        source = (FIXTURES / 'places' / 'main.thor').read_text()
        stores = 'box.pair.left, box.pair.right, box.tag = box.tag, box.pair.left, box.pair.right'
        picks = 'row[mark(-2)], view[mark(0)], row[mark(2)] = mark(row[2]), mark(7), mark(row[1])'
        prefix = [-2, 0, 2, 6, 7, 5, 7, 5]
        swap = [3, 1, 2, 1, 32]
        for before, after, numbers in (
                (stores, 'box, box.pair.left = Box{Pair{11, 12}, 13}, box.tag',
                 prefix + [3, 12, 13, 1, 32]),
                (stores, 'box.pair, box.pair.left = Pair{8,9}, 10', prefix + [10, 9, 3, 1, 32]),
                (stores, 'box.pair.left, box.pair = 10, Pair{8,9}', prefix + [8, 9, 3, 1, 32]),
                (stores, 'box.pair.left, row[0], box.tag = row[1], box.pair.right, box.pair.left',
                 prefix + [7, 2, 1, 1, 32]),
                (picks, '_, view[mark(0)], _ = mark(17), mark(23), mark(27)',
                 [0, 17, 23, 27, 23, 6] + swap),
                (picks, 'row[mark(1):][mark(-1)], row[mark(-2)] = mark(9), mark(18)',
                 [1, -1, -2, 9, 18, 18, 9] + swap),
                ('i, row[i] = 1, 32',
                 'other ~:= make([]int, 3)\n    cur := row\n    cur, cur[mark(0)] = other, mark(32)'
                 '\n    fmt.println(cur[0])', prefix + [3, 1, 2, 0, 32, 0, 0, 32])):
            self.assertEqual(source.count(before), 1)
            (self.directory / 'main.thor').write_text(source.replace(before, after))
            for flags in PROFILES:
                with self.subTest(assignment=after, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, ''.join(f'{n}\n' for n in numbers))

    def test_parallel_places_diagnostics(self):
        source = (FIXTURES / 'places' / 'main.thor').read_text()
        commands = ('build', 'run', 'vet')
        self.check_owner_cause(source.replace('view :=', 'view :>'), 'read-only slice access',
                               [(286, 299), (251, 255)], commands)
        self.check_owner_cause(source.replace('i := 0', 'i :> 0'), "Cannot write immutable storage 'i'",
                               [(618, 619), (607, 608)], commands)
        path = self.directory / 'main.thor'
        path.write_text(source.replace('box :=', 'box :>'))
        for command in commands:
            with self.subTest(command=command):
                result = self.run_command(THOR, command, '--diagnostic-format=json')
                self.assertEqual(result.returncode, 1, result.stderr)
                errors = json.loads(result.stderr)['errors']
                self.assertEqual(len(errors), 3)
                for error, at in zip(errors, [(435, 448), (450, 464), (466, 473)]):
                    self.assertIn("Cannot write immutable storage 'box'", error['msgs'][0])
                    positions = [x['pos'] for x in [error, *error.get('related', [])]]
                    self.assertEqual([(x['offset'], x['end_offset']) for x in positions],
                                     [at, (405, 408)])
                    for pos in positions:
                        self.assertEqual(Path(pos['file']).resolve(), path.resolve())
        path.write_text(source.replace('view[mark(0)]', 'view[mark(2)]'))
        for flags in PROFILES[:2]:
            result = self.run_command(THOR, 'build', *flags)
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_parallel_cross_checks(self):
        path = self.directory / 'main.thor'
        source = (FIXTURES / 'places-scope.thor').read_text()
        normal = source
        for name in ('a', 'b'):
            normal = normal.replace(f'{name} ~:= make([]int, 2)',
                                    f'{name} := make([]int, 2)\n    defer delete({name})')
        permission = (FIXTURES / 'permissions/main.thor').read_text().replace(
            'dst[0] = src[0] + 3', 'dst[0], dst[1] = src[0]+3, 1')
        for text, out in (
                ((FIXTURES / 'places-stage.thor').read_text(), '32\n54\n'),
                (normal, '93\n'),
                (source.replace('a, b = b, a', 'a[0], b[1] = b[1], a[0]'), '0\n'),
                (permission, '3\n')):
            path.write_text(text)
            for flags in PROFILES:
                with self.subTest(expected=out, flags=flags):
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, out)
        self.check_owner_cause(normal.replace('a, b = b, a', 'a, b = b, b'),
                               "named allocation 'a'", [(63, 64), (189, 212)], ('build', 'vet'))
        self.check_owner_cause((FIXTURES / 'places-input.thor').read_text(),
                               'storage borrowed from an input', [(66, 93)], ('build', 'vet'))
        for change, span in (('a, b = b, a', (135, 146)), ('a = b', (135, 140)),
                             ('a, _ = b, a[0]', (135, 149)),
                             ('if true { a, b = b, a }', (145, 156)),
                             ('alias := b\n    a, b = alias, a', (150, 165))):
            with self.subTest(statement=change):
                self.check_owner_cause(source.replace('a, b = b, a', change),
                                       'cannot be rebound to a borrowed scoped view',
                                       [span, (88, 89)], ('build', 'run', 'vet'))

    def test_parallel_contract_boundary(self):
        source = (FIXTURES / 'contracts/main.thor').read_text()
        plain = source.replace('xs[2] = 42', 'xs[0] = 7; xs[2] = 42')
        (self.directory / 'main.thor').write_text(plain)
        for flags in PROFILES:
            result = self.run_command(THOR, 'run', *flags)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, '42\n')
        parallel = source.replace('xs[2] = 42', 'xs[0], xs[2] = 7, 42')
        (self.directory / 'main.thor').write_text(parallel)
        for flags in PROFILES:
            run = self.run_command(THOR, 'run', *flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout, '42\n')
        vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        self.assertEqual(vet.returncode, 0, vet.stderr)
        self.assertEqual(json.loads(vet.stderr)['memory_safety']['verdict'], 'safe')
        self.check_owner_cause(parallel.replace('.write(xs)', '.read(xs)'),
                               "Parameter 'xs' is written", [(127, 136), (165, 185)], ('build', 'vet'))

    def test_array_parameter_coverage_control(self):
        # Surface.Tests.pairOutput now covers this original source.
        source = ('package main\nimport "core:fmt"\n'
                  'show :: proc(x: [2]int) { fmt.println(x) }\n'
                  'main :: proc() { show([2]int{1, 2}) }\n')
        (self.directory / 'main.thor').write_text(source, encoding='utf8')
        for flags in PROFILES:
            build = self.run_command(THOR, 'build', *flags)
            self.assertEqual(build.returncode, 0, build.stderr)
            run = self.run_command(THOR, 'run', *flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout, '[1, 2]\n')
        vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        self.assertEqual(vet.returncode, 0, vet.stderr)
        self.assertEqual(json.loads(vet.stderr)['memory_safety']['verdict'], 'safe')

    def test_fixed_values(self):
        self.check_package('fixed-values',
                           '[10, 20, 30]\n[[1, 2], [3, 4]]\n3\n[[5, 6], [7, 8]]\n'
                           '7\n[1, 0.25]\n[true, false]\n[0, 0]\n[]\n',
                           ('safe', 'undetermined'))

    def test_argument_values_and_referenced_elements(self):
        source = """package main
import "core:fmt"
write :: proc(s: []int) -> int { s[0] = 8; return 1 }
read :: proc(old: [3]int, n: int, now: [3]int) { fmt.println(old[0], n, now[0]) }
share :: proc(old: [dynamic]int, n: int, now: [dynamic]int) {
    now[0] = 7
    fmt.println(len(old), len(now), old[0], n, now[1])
}
main :: proc() {
    a := [3]int{3,4,5}
    read(a, write(a[:]), a)
    d := make([dynamic]int, 1, 4)
    defer delete(d)
    share(old=d, n=append(&d, 2), now=d)
    fmt.println(d[0], len(d))
}
"""
        self.check_native_pair(source, source, '3 1 8\n1 2 7 1 2\n7 2\n')

    def test_printable_character_data_matches_sdk(self):
        from . import unicode_print
        text = unicode_print.TABLE.read_text(encoding='utf8')
        masks = unicode_print.pages(text)
        generated = unicode_print.generate()
        self.assertEqual((HERE / 'P3RichPrintable.lean').read_text(encoding='utf8'), generated)
        # Compare every change in membership, including empty and full pages.
        expected = []
        prior = False
        for i in range(0x110000):
            inside = bool(masks[i // 256] & (1 << (i % 256)))
            if inside != prior:
                expected.append(str(i))
                prior = inside
        (self.directory / 'main.odin').write_text("""package main
import "core:fmt"
import "core:unicode"
main :: proc() {
    prior := false
    for i in 0..<0x110000 {
        inside := unicode.is_printable(rune(i))
        if inside != prior {
            fmt.println(i)
            prior = inside
        }
    }
}
""")
        reply = self.run_command('odin', 'run', '.')
        self.assertEqual(reply.returncode, 0, reply.stderr)
        self.assertEqual(reply.stdout.splitlines(), expected)

    def test_quoted_unicode_controls_and_symbols(self):
        source = r'''package main
import "core:fmt"
main :: proc() {
    s := "A\x7f\u0080\u00a0\u00adβ\u0301\u200d界🔥\U000e0100\U0010FFFF"
    fmt.println(f"{s:q}")
}
'''
        expected = r'"A\x7f\u0080\u00a0\u00adβ\u0301\u200d界🔥\U000e0100\U0010ffff"' + '\n'
        odin = source.replace('fmt.println(f"{s:q}")', r'fmt.printf("%q\n", s)')
        self.check_native_pair(source, odin, expected)

    def test_fixed_views(self):
        self.check_package('fixed-views',
                           '[1, 2, 3]\n[2, 9]\n[1, 2, 9]\n[1, 2, 3]\n'
                           '[5, 6]\n[4, 8]\n[6, 8, 4]\n[6, 8, 4]\n',
                           ('safe', 'undetermined'))

    def test_fixed_order(self):
        self.check_package('fixed-order',
                           '2\n99\n5\n6\n-1\n6\n0\n1\n7\n8\n[7, 8]\n0\n2\n[7, 8]\n',
                           ('safe', 'undetermined'))

    def test_fixed_transport(self):
        self.check_package('fixed-transport',
                           '[1, 2]\n[9, 2]\n1\n[1, 2, 3]\n[42, 2, 3]\n'
                           '4\n[4, 5, 6]\n[1, 2, 3]\n',
                           ('safe', 'undetermined'))

    def test_record_argument(self):
        self.check_package('record-argument', '2\n', ('safe', 'undetermined'))

    def test_record_layout(self):
        expected = ('9\n2\n1\n'
                    'Envelope{origin = Pair{x = 1, y = 2}, enabled = false, count = 9}\n'
                    'Envelope{origin = Pair{x = 1, y = 2}, enabled = false, count = 9}\n'
                    'Envelope{origin = Pair{x = 9, y = 2}, enabled = true, count = 1}\n'
                    '14\n[Pair{x = 13, y = 14}, Pair{x = 4, y = 5}]\n'
                    'Envelope{origin = Pair{x = 0, y = 0}, enabled = false, count = 0}\n')
        self.check_package('record-layout', expected, ('safe', 'undetermined'))
        # Move the type dependency before its user and place the alias last.
        (self.directory / 'types.thor').unlink()
        (self.directory / 'aaa.thor').write_text(
            'package main\nPair :: struct { x, y: int }\nAlias :: Pair\n')
        again = self.run_command(THOR, 'run')
        self.assertEqual(again.returncode, 0, again.stderr)
        self.assertEqual(again.stdout, expected)

    def test_text_argument(self):
        self.check_package('text-argument', '["a", "b"]\n', ('safe', 'undetermined'))

    def test_constant_text(self):
        self.check_package('constant-text',
                           '6\nababab\nθ!θ!\n\n["A", "B", "C"]\n'
                           '["a\\nb", "\\t\\"\\\\"]\n["β", "λ"]\n'
                           '2\n["", ""]\n1\ntrue\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        for body, column, reason in (
                ('x :> "ab"; fmt.println(x * 3)', 41, 'compile-time constant operands'),
                ('n := 3; fmt.println("ab" * n)', 38, 'compile-time constant operands'),
                ('fmt.println("x" * -1)', 30, 'nonnegative count'),
                ('fmt.println("x" * 16777217)', 30, '16 MiB compile-time limit')):
            path.write_text('package main\nimport "core:fmt"\nmain :: proc() { ' + body + ' }\n')
            for action in ('build', 'run', 'vet'):
                with self.subTest(action=action, body=body):
                    response = self.run_command(THOR, action)
                    self.assertNotEqual(response.returncode, 0)
                    self.assertIn(f'main.thor(3:{column})', response.stderr)
                    self.assertIn(reason, response.stderr)

    def test_multi_argument(self):
        self.check_package('multi-argument', '42\n', ('safe', 'undetermined'))

    def test_named_packs(self):
        self.check_package('named-packs', '4\n4\n4\n5\n-1\n0\n0\n9\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        for before, after, site, message in (
                ('a, b :=', 'a, b, c :=', '19:5', 'Assignment count mismatch'),
                ('right: int', 'right: bool', '8:17', "Cannot convert '9' to 'bool'"),
                ('return v, v+1', 'return v', '11:5', 'Expected 2 return values'),
                ('    fmt.println(v)', '    defer left = 100\n    fmt.println(v)', '6:11',
                 'Assignments to named return values within')):
            path.write_text(source.replace(before, after))
            for action in ('build', 'run', 'vet'):
                with self.subTest(action=action, replacement=after):
                    result = self.run_command(THOR, action)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(f'main.thor({site})', result.stderr)
                    self.assertIn(message, result.stderr)

    def test_repeated_calls(self):
        self.check_package('repeated-calls', '1\n2\n3\n2\n3\ntrue\n4\ntrue\n',
                           ('safe', 'undetermined'))

    def test_loop_array(self):
        self.check_package('loop-array', '6\n', ('safe', 'undetermined'))

    def test_loop_captures(self):
        self.check_package('loop-captures', '1\n5\n3\n[1, 5, 3]\n60\n1\n42\n2\n3\n1\n8\n3\n',
                           ('safe', 'undetermined'))

    def test_loop_control(self):
        self.check_package('loop-control', '0\n4\n[6, 3]\n13\n23\n1\n2\n2\n1\n2\n3\n0\n',
                           ('safe', 'undetermined'))
        # A zero-length fixed array and an empty slice are different
        # in Odin even though neither would execute an iteration.
        path = self.directory / 'main.thor'
        path.write_text(path.read_text().replace('data[1:1]', '[0]int{}'))
        for action in ('build', 'run', 'vet'):
            result = self.run_command(THOR, action)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Cannot iterate over the type '[0]int'", result.stderr)
            self.assertIn('main.thor(31:14)', result.stderr)

    def test_loop_range(self):
        self.check_package('loop-range', '10\n', ('safe', 'undetermined'))

    def test_loop_tests(self):
        self.check_package('loop-tests', '0\n3\n10\n3\n11\n3\n12\n3\n20\n1\n2\n31\n2\n32\n',
                           ('safe', 'undetermined'))

    def test_loop_switch(self):
        self.check_package('loop-switch', '5\n', ('safe', 'undetermined'))

    def test_switch_range_keys(self):
        self.check_package('switch-overlap', '11\n11\n11\n44\n55\n3\n',
                           ('safe', 'undetermined'))

    def test_switch_formation(self):
        path = self.directory / 'main.thor'
        for source, column, reason in (
            ('v := switch 1 { case 1: 7 }; fmt.println(v)', 23, 'requires a default arm'),
            ('v := switch 1 { case 1: 7; case: break }; fmt.println(v)', 23,
             'requires an ordinary = assignment'),
            ('switch 2 { case 1..=4: fmt.println(1); case 4: fmt.println(2) }', 62,
             "Duplicate case '4'"),
            ('switch { case < 3: fmt.println(1) }', 32, 'require a value switch selector'),
            ('switch 2 { case 2: continue }', 37, "'continue' only allowed"),
        ):
            path.write_text('package main\nimport "core:fmt"\nmain :: proc() { ' + source + ' }\n')
            for action in ('build', 'run', 'vet'):
                with self.subTest(source=source, action=action):
                    result = self.run_command(THOR, action)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(f'main.thor(3:{column})', result.stderr)
                    self.assertIn(reason, result.stderr)

    def test_switch_order(self):
        self.check_package('switch-order', '1\n2\n200\n3\n2\n3\n200\n5\n2\n3\n4\n100\n10\n50\n51\n52\n6\n7\n12\n',
                           ('safe', 'undetermined'))

    def test_switch_packs(self):
        self.check_package('switch-packs', '1\n2\n3\n7\nseven\n2\ntwo\n3.5\n',
                           ('safe', 'undetermined'))

    def test_switch_stores(self):
        self.check_package('switch-stores', '0\n1\n3\n[10, 20]\n0\n1\n4\n20\n10\n[20, 10]\n1\n31\n3\n',
                           ('safe', 'undetermined'))

    def test_switch_ranges(self):
        self.check_package('switch-ranges', '3\n4\n6\n2\n3\n20\n2\n99\n99\n',
                           ('safe', 'undetermined'))

    def test_parameter_default(self):
        self.check_package('parameter-default', '6\n',
                           ('safe', 'undetermined'))

    def test_call_written(self):
        self.check_package('call-written',
                           '3\n2\n1\n123\n5\n4\n450\n7\n8\n780\n',
                           ('safe', 'undetermined'))

    def test_call_default(self):
        self.check_package('call-default',
                           '70\n4\n9\n5\n',
                           ('safe', 'undetermined'))

    def test_call_group(self):
        self.check_package('call-group',
                           'sum\n5\ntotal\n7\n',
                           ('safe', 'undetermined'))

    def test_call_infer(self):
        self.check_package('call-infer',
                           'score\n24\noverridden\n15\n',
                           ('safe', 'undetermined'))

    def test_call_context(self):
        self.check_package('call-context',
                           '6\n1 + 2\n\nexplain(1 + 2)\n10\n5 + 1\n4\nexplain(second = 4, first = 5 + 1)\n10\n3\n7\nexplain(3, second = 7)\n',
                           ('safe', 'undetermined'))

    def test_call_capture(self):
        self.check_package('call-capture',
                           '12\nstep(12) + 3\n1 + 2\noverride\n',
                           ('safe', 'undetermined'))

    def test_call_external(self):
        self.check_package('call-external',
                           '4\n',
                           ('safe', 'undetermined'))

    def test_call_gap(self):
        self.check_package('call-gap',
                           '12\n',
                           ('safe', 'undetermined'))

    def test_call_field(self):
        self.check_package('call-field',
                           'total: 6\n',
                           ('safe', 'undetermined'))

    def test_call_formation(self):
        path = self.directory / 'main.thor'
        # Check declared defaults even when that slot is supplied.
        for body, site, reason in (
            ('f :: proc(n: int = true) -> int { return n }\n'
             'main :: proc() { fmt.println(f(2)) }',
             '3:20', "Cannot convert untyped value"),
            ('f :: proc(n: int, k: int = 3) -> int { return n+k }\n'
             'main :: proc() { fmt.println(f(2, n=1)) }',
             '4:35', "Duplicate parameter 'n'"),
            ('f :: proc(n: int, k: int = 3) -> int { return n+k }\n'
             'main :: proc() { fmt.println(f(k=2, 1)) }',
             '4:37', "Non-named parameter"),
            ('tick :: proc(n: int) -> int { fmt.println(n); return n }\n'
             'show :: proc(n: int = tick(8)) -> int { return n }\n'
             'main :: proc() { fmt.println(show(3)) }',
             '4:23', "Default parameter must be a constant"),
            ('g :: proc(a: int, b :> #caller_expression(a)) -> string { return b }\n'
             'main :: proc() { fmt.println(g(1, "custom")) }',
             '4:35', "automatic (:>)"),
            ('g :: proc(a, b: int = 3) -> int { return a+b }\n'
             'main :: proc() { fmt.println(g()) }',
             '3:24', "default parameters can only be applied to single values"),
            ('add :: proc(a: int, b: int = a) -> int { return a+b }\n'
             'main :: proc() { fmt.println(add(4)) }',
             '3:30', "Default parameter cannot be another parameter"),
        ):
            path.write_text('package main\nimport "core:fmt"\n' + body + '\n')
            for action in ('build', 'run', 'vet'):
                with self.subTest(body=body, action=action):
                    result = self.run_command(THOR, action)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(f'main.thor({site})', result.stderr)
                    self.assertIn(reason, result.stderr)

    def test_field_order(self):
        self.check_package('field-order', '11\n4\n20\n{0011} 0x14 true!\n5\n6\n5-6\n',
                           ('safe', 'undetermined'))

    def test_field_owned(self):
        self.check_package('field-owned', '3\nn=1\n3\nn=2\nresult=9\ntwice 14\n',
                           ('safe', 'undetermined'))

    def test_field_type(self):
        self.check_package('field-type', '"Liv" 4C 69 76 bool +0035 1,000\n{Liv}\n\n',
                           ('safe', 'undetermined'))

    def test_field_lazy(self):
        self.check_package('field-lazy', '7\n9\n0007 9\n',
                           ('safe', 'undetermined'))

    def test_field_alias(self):
        self.check_package('field-alias', '2\ninput "42"\ntrue\n42\n',
                           ('safe', 'undetermined'))

    def test_field_exit(self):
        self.check_package('field-exit', 'i = 1\ni = 2\n2\ni = 1\ni = 2\ni = 3\n0\n',
                           ('safe', 'undetermined'))

    def test_field_double(self):
        self.check_package('field-double', '0008\n9\n',
                           ('safe', 'undetermined'))

    def test_field_native(self):
        self.check_package('field-native', 'line\nλ |--λa---| 0x20\n',
                           ('safe', 'undetermined'))

    def test_optional_array(self):
        self.check_package('optional-array', '6\n9\n',
                           ('safe', 'undetermined'))

    def test_optional_values(self):
        self.check_package('optional-values', 'true\n12\n14\nfalse\n3\n4\n3\n4\nfalse\n5\n5\ntrue\n12\n',
                           ('safe', 'undetermined'))

    def test_optional_through(self):
        self.check_package('optional-through', 'false\nfalse\n9\n9\nfalse\ntrue\n89\ntrue\n42\n42\ntrue\n',
                           ('safe', 'undetermined'))

    def test_optional_stop(self):
        self.check_package('optional-stop', '7\n14\n10\n',
                           ('safe', 'undetermined'))

    def test_optional_short(self):
        self.check_package('optional-short', '1\n45\nfalse\n2\n4\n45\ntrue\n',
                           ('safe', 'undetermined'))

    def test_optional_all(self):
        self.check_package('optional-all', 'true\nfalse\nfalse\n77\n',
                           ('safe', 'undetermined'))

    def test_member_array(self):
        self.check_package('member-array', 'true\n',
                           ('safe', 'undetermined'))

    def test_member_order(self):
        self.check_package('member-order', '3\n3\n7\n8\ntrue\n9\n10\ntrue\nfalse\ntrue\n',
                           ('safe', 'undetermined'))

    def test_member_slice(self):
        self.check_package('member-slice', 'false\ntrue\ntrue\ntrue\nfalse\ntrue\n',
                           ('safe', 'undetermined'))

    def test_member_count(self):
        self.check_package('member-count', '1\n2\n3\nfalse\n3\n2\n3\ntrue\ntrue\ntrue\nfalse\nfalse\ntrue\ntrue\ntrue\n',
                           ('safe', 'undetermined'))

    def test_member_text(self):
        self.check_package('member-text', 'true\nfalse\ntrue\ntrue\ntrue\n',
                           ('safe', 'undetermined'))

    def test_member_const(self):
        self.check_package('member-const', 'true\ntrue\ntrue\n',
                           ('safe', 'undetermined'))

    def test_member_powers(self):
        self.check_package('member-powers', '2\n3\n2\n512\n3\n-9\n24\ntrue\n512\nfalse\n',
                           ('safe', 'undetermined'))

    def test_member_live(self):
        self.check_package('member-live', '8\ntrue\n8\n',
                           ('safe', 'undetermined'))

    def test_member_gather(self):
        self.check_package('member-gather', 'true\n',
                           ('safe', 'undetermined'))

    def test_gather_order(self):
        self.check_package('gather-order', '8\n1\n6\n2\n3\n10\n2 6 10\n',
                           ('safe', 'undetermined'))

    def test_gather_change(self):
        self.check_package('gather-change', '1 5 7 2\n',
                           ('safe', 'undetermined'))

    def test_gather_empty(self):
        self.check_package('gather-empty', '0 0 false\n',
                           ('safe', 'undetermined'))

    def test_gather_shadow(self):
        self.check_package('gather-shadow', '5 8 7\n',
                           ('safe', 'undetermined'))

    def test_gather_range(self):
        self.check_package('gather-range', '3 4\n',
                           ('safe', 'undetermined'))

    def test_gather_map(self):
        self.check_package('gather-map', '25\n',
                           ('safe', 'undetermined'))

    def test_gather_endpoints(self):
        self.check_package('gather-endpoints', '-2\n1\n4\n3\n-2 1 0\n',
                           ('safe', 'undetermined'))

    def test_gather_last(self):
        self.check_package('gather-last', '1 9223372036854775807\n',
                           ('safe', 'undetermined'))

    def test_gather_inner(self):
        self.check_package('gather-inner', '1\n2\n3\n1\n1\n2\n3\n4\n2\n',
                           ('safe', 'undetermined'))

    def test_table_order(self):
        self.check_package('table-order', '4\n10\n4\n12\n1\n13\n2 12 0 true false\n',
                           ('safe', 'undetermined'))

    def test_table_views(self):
        self.check_package('table-views', '1 2 true true true 8\n',
                           ('safe', 'undetermined'))

    def test_table_empty(self):
        self.check_package('table-empty', '0 0 false 0 false\n',
                           ('safe', 'undetermined'))

    def test_table_keys(self):
        self.check_package('table-keys', '4 1 0 true 4\n',
                           ('safe', 'undetermined'))

    def test_global_constants(self):
        self.check_package('env-chain', 'na!na! long 3\n', ('safe', 'undetermined'))
        override = self.run_command(THOR, 'run', '.', '-define:STEPS=1')
        self.assertEqual(override.returncode, 0, override.stderr)
        self.assertEqual(override.stdout, 'na!na! short 1\n')

    def test_string_instantiation(self):
        self.check_package('env-stride', 'xyxy \nok\n', ('safe', 'undetermined'))

    def test_global_shadow(self):
        self.check_package('env-shadow', '2 4 1\n', ('safe', 'undetermined'))

    def test_package_scope(self):
        self.check_package('env-file', 'nana! 5\n', ('safe', 'undetermined'))

    def test_service_callback_storage(self):
        source = """package main
import "core:fmt"
import "thor:basic"
source: [3]int
index: int
keep :: proc(v: int) -> bool {
    source[index] += 100
    if index < 2 { source[index+1] += 10 }
    index += 1
    return v % 2 == 1
}
compare :: proc(a, b: int) -> bool {
    source[0] += 1
    return a < b
}
main :: proc() {
    source = {1, 2, 3}
    out := basic.filter(source[:], keep)
    defer delete(out)
    fmt.println(out, source)
    copy := basic.sorted(source[:], compare)
    defer delete(copy)
    fmt.println(copy, source[0] > 101)
}
"""
        native = source.replace('import "thor:basic"', 'import "core:slice"')
        native = native.replace('    out := basic.filter(source[:], keep)', """    out := make([dynamic]int)
    for i in 0..<len(source) {
        old := source[i]
        if keep(old) { append(&out, old) }
    }""")
        native = native.replace('    copy := basic.sorted(source[:], compare)', """    copy := make([]int, len(source))
    for v, i in source { copy[i] = v }
    slice.sort_by(copy, compare)""")
        self.check_native_pair(source, native, '[1, 13] [101, 112, 113]\n[101, 112, 113] true\n')

    def test_poly_basic(self):
        self.check_package('poly-basic', "4 true 12 3 false\n",
                           ('safe', 'undetermined'))

    def test_poly_scalar(self):
        self.check_package('poly-scalar', "true 12 4\n",
                           ('safe', 'undetermined'))

    def test_poly_alias(self):
        self.check_package('poly-alias', "8 12 21\n",
                           ('safe', 'undetermined'))

    def test_poly_switch(self):
        self.check_package('poly-switch', "10 5\n3\n",
                           ('safe', 'undetermined'))

    def test_poly_forward(self):
        self.check_package('poly-forward', "2 true\n",
                           ('safe', 'undetermined'))

    def test_poly_order(self):
        self.check_package('poly-order', "2\n7\n9\n",
                           ('safe', 'undetermined'))

    def test_poly_chain(self):
        self.check_package('poly-chain', "12\n",
                           ('safe', 'undetermined'))

    def test_poly_active(self):
        self.check_package('poly-active', "3\n4\n5\n",
                           ('safe', 'undetermined'))

    def test_poly_multi(self):
        self.check_package('poly-multi', "14 false\n",
                           ('safe', 'undetermined'))

    def test_poly_rotate(self):
        self.check_package('poly-rotate', "8\n16\n8\n",
                           ('safe', 'undetermined'))

    def test_poly_skip(self):
        self.check_package('poly-skip', "1 false\n",
                           ('safe', 'undetermined'))

    def test_poly_implicit_returns(self):
        source = THOR.parent / 'examples' / 'implicit_returns' / 'demo.thor'
        self.check_package(source, "20 24 28\n",
                           ('safe', 'undetermined'))

    def test_bundled_extrema(self):
        source = THOR.parent / 'examples' / 'extrema' / 'demo.thor'
        self.check_package(source, 'Spread min/max examples passed.\n',
                           ('safe', 'undetermined'))

    def test_sdk_names(self):
        self.check_package('sdk-names', "wild true 7\n10\nshadow 23\n",
                           ('safe', 'undetermined'))

    def test_sdk_mixed(self):
        self.check_package('sdk-mixed', "10 0\nsum=9\n",
                           ('safe', 'undetermined'))

    def test_sdk_slice(self):
        self.check_package('sdk-slice', "[1, 4, 3, 2, 5]\n[5, 2, 3, 4, 1]\n9\n",
                           ('safe', 'undetermined'))

    def test_sdk_read(self):
        self.check_package('sdk-read', "-9223372036854775803\n6\n",
                           ('safe', 'undetermined'))

    def test_sdk_order(self):
        self.check_package('sdk-order', "0\n4\n[5, 2, 7, 4]\n1\n3\n9\n",
                           ('safe', 'undetermined'))

    def test_sdk_multi(self):
        self.check_package('sdk-multi', "outer\n[10, 9, 7] 26\n",
                           ('safe', 'undetermined'))

    def test_sdk_dual(self):
        self.check_package('sdk-dual', "3\n",
                           ('safe', 'undetermined'))

    def test_initval_chain(self):
        self.check_package('initval-chain', "9\n",
                           ('safe', 'undetermined'))

    def test_initval_after(self):
        self.check_package('initval-after', "9\n",
                           ('safe', 'undetermined'))

    def test_initval_nested(self):
        self.check_package('initval-nested', "9\n",
                           ('safe', 'undetermined'))

    def test_initval_concat(self):
        self.check_package('initval-concat', "[2, 4, -1, 8] 4 2\n",
                           ('safe', 'undetermined'))

    def test_initval_squares(self):
        self.check_package('initval-squares', "[0, 4, 16, 36, 64]\n",
                           ('safe', 'undetermined'))

    def test_initval_visits(self):
        self.check_package('initval-visits', "[5, 8] 5 2\n",
                           ('safe', 'undetermined'))

    def test_initval_none(self):
        self.check_package('initval-none', "0\n",
                           ('safe', 'undetermined'))

    def test_initval_grouped(self):
        self.check_package('initval-grouped', "[3, 5, 7, 9]\n",
                           ('safe', 'undetermined'))

    def test_initval_assert(self):
        self.check_package('initval-assert', "4\n",
                           ('safe', 'undetermined'))

    def test_initval_lazy(self):
        self.check_package('initval-lazy', "true\n",
                           ('safe', 'undetermined'))

    def test_initval_multi(self):
        self.check_package('initval-multi', "4 6\n",
                           ('safe', 'undetermined'))

    def test_initval_rem(self):
        self.check_package('initval-rem', "[-1, 0, -2, -1, 0, 1, 2, 0] -1 1\n",
                           ('safe', 'undetermined'))

    def test_initval_typed(self):
        self.check_package('initval-typed', "[3, 5, 7] 7\n",
                           ('safe', 'undetermined'))

    def test_initval_alias(self):
        self.check_package('initval-alias', "[10, 4, 6] [2, 4, 6]\n",
                           ('safe', 'undetermined'))

    def test_initval_fromcall(self):
        self.check_package('initval-fromcall', "[4, 6, 8, 10]\n",
                           ('safe', 'undetermined'))

    def test_pick_spelling(self):
        self.check_package('pick-spelling', "13\n",
                           ('safe', 'undetermined'))

    def test_pick_tags(self):
        self.check_package('pick-tags', "18\n",
                           ('safe', 'undetermined'))

    def test_pick_capture(self):
        self.check_package('pick-capture', "2 + 5 7\n",
                           ('safe', 'undetermined'))

    def test_slicefield_access(self):
        for name, before, after, origin, *more in (
                ("frozen", "a[1] = 9", "cp.items[0] = 9", "sealed"),
                ("reslot", "cp.left.items[0] = 222", "cp.right.items[0] = 222", "sealed"),
                ("arrsealed", "a[1] = 7", "cp.items[1] = 7", "rows"),
                ("rebuilt", "cp.count = 7", "cp.items[1] = 7", "a"),
                ("replace", "b := [2]int{8,9}", "old := cp\n b := [2]int{8,9}", "sealed", "cp.items[0] = 12", "old.items[0] = 12")):
            with self.subTest(name=name):
                raw = (FIXTURES / f'slicefield-{name}/main.thor').read_text()
                code = raw.replace(before, after)
                if more:
                    code = code.replace(*more)
                title = (more[1] if more else after).split(' = ')[0]
                access = code.index(title)
                start = code.index(origin + ' :>')
                self.check_owner_cause(code, 'Cannot modify slice elements',
                                       [(access, access + len(title)), (start, start + len(origin))],
                                       ('build', 'run', 'vet'))

    def test_slicefield_shallow(self):
        self.check_package('slicefield-shallow', "Row{count = 1, items = [23, 7]}\nRow{count = 7, items = [23, 7]}\n[5, 23, 7]\n",
                           ('safe', 'undetermined'))

    def test_slicefield_frozen(self):
        self.check_package('slicefield-frozen', "Row{count = 7, items = [9, 7]}\n1\n",
                           ('safe', 'undetermined'))

    def test_slicefield_replace(self):
        self.check_package('slicefield-replace', "Row{count = 7, items = [12, 9]}\n[5, 6, 7]\n[12, 9]\n",
                           ('safe', 'undetermined'))

    def test_slicefield_nested(self):
        self.check_package('slicefield-nested', "Pair{first = Row{count = 1, items = [6, 7]}, second = Row{count = 2, items = [8, 14]}}\nPair{first = Row{count = 12, items = [6, 7]}, second = Row{count = 2, items = [8, 14]}}\n",
                           ('safe', 'undetermined'))

    def test_slicefield_assoc(self):
        self.check_package('slicefield-assoc', "Bag{ok = false, data = [3, 5], pinned = true}\nBag{ok = false, data = [], pinned = false}\n",
                           ('safe', 'undetermined'))

    def test_slicefield_reslot(self):
        self.check_package('slicefield-reslot', "Pair{left = Row{count = 4, items = [222, 12]}, right = Row{count = 2, items = [222, 12]}}\nPair{left = Row{count = 1, items = [9, 10]}, right = Row{count = 2, items = [222, 12]}}\n",
                           ('safe', 'undetermined'))

    def test_slicefield_rebuilt(self):
        self.check_package('slicefield-rebuilt', "Row{count = 7, items = [3, 4]}\n",
                           ('safe', 'undetermined'))

    def test_slicefield_snapshot(self):
        self.check_package('slicefield-snapshot', "Row{count = 31, items = [42, 2]}\nRow{count = 17, items = [42, 2]}\n",
                           ('safe', 'undetermined'))

    def test_slicefield_rebind(self):
        self.check_package('slicefield-rebind', "[11, 44]\n[33, 22]\nRow{count = 101, items = [33, 22]}\nRow{count = 102, items = [11, 44]}\n",
                           ('safe', 'undetermined'))

    def test_slicefield_arrsealed(self):
        self.check_package('slicefield-arrsealed', "Row{count = 9, items = [3, 7]}\n[Row{count = 1, items = [3, 7]}, Row{count = 2, items = [7]}]\n",
                           ('safe', 'undetermined'))

    def test_slicefield_trace(self):
        self.check_package('slicefield-trace', "Row{count = 2, items = [2, 88]}\n[1, 2, 88]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_keep_protected_result(self):
        for name, before, after, write, update, expected in (
                ('writetwo', '_, two :=', 'two, _ :>', 'two[0] = 31', 'a[1] = 31', '[31, 7]'),
                ('split', '_, tail :=', 'tail, _ :>', 'tail[0] = 33', 'a[0] = 33', '[33]')):
            original = (FIXTURES / f'viewcall-{name}/main.thor').read_text()
            text = original.replace(before, after).replace(write, update)
            (self.directory / 'main.thor').write_text(text)
            for flags in PROFILES:
                with self.subTest(name=name, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, expected + '\n[1, 2]\n')

    def test_viewcall_restrictions(self):
        wrong_counts = []
        for name, before, after, reason, site, span in (
                ("grouped", "both(b[:],lock)", "both(lock,b[:])", "#mut parameter 'first'", "both(lock", "lock"),
                ("rec", "if n <= 1 { return xs[0] }", "if n <= 1 { xs[0] = 3; return xs[0] }", "to 'get'", "get(lock", "lock"),
                ("writetwo", "_, two := parts(lock,b[:])", "two, _ := parts(lock,b[:])", "Cannot create a writable slice alias", "two, _ :=", "two"),
                ("implicit", "view :> read_only(a[:])", "view := read_only(a[:])", "Cannot create a writable slice alias", "view :=", "view"),
                ("named", "go(dst=b[:],src=lock)", "go(dst=lock,src=b[:])", "to 'go'", "go(dst=lock", "dst=lock"),
                ("readonly", "return data[0]", "data[0] = 8; return data[0]", "Cannot modify slice elements", "data[0] = 8", "data[0]"),
                ("forwarded", "through(b[:])", "through(lock)", "to 'through'", "through(lock", "lock"),
                ("split", "_, tail := get(lock,b[:])", "tail, _ := get(lock,b[:])", "Cannot create a writable slice alias", "tail, _ :=", "tail"),
                ("alias", "#ro xs: Nums", "#ro xs: int", "#ro requires a slice parameter", "#ro xs: int", "xs"),
        ):
            original = (FIXTURES / f'viewcall-{name}/main.thor').read_text()
            text = original.replace(before, after)
            start = text.index(site) + site.index(span)
            (self.directory / 'main.thor').write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(name=name, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    found = [(e['pos']['offset'], e['pos']['end_offset'])
                             for e in errors if reason in e['msgs'][0]]
                    self.assertIn((start, start + len(span)), found, errors)
                    if any('Assignment count mismatch' in e['msgs'][0] for e in errors):
                        wrong_counts.append(name)
        self.assertEqual(wrong_counts, [])

    def test_viewcall_grouped(self):
        self.check_package('viewcall-grouped', "2 3\n[6, 2]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_rec(self):
        self.check_package('viewcall-rec', "[6, 2]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_peritem(self):
        self.check_package('viewcall-peritem', "[6, 7]\n[1, 2]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_writetwo(self):
        self.check_package('viewcall-writetwo', "[31, 2]\n[31, 2]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_request(self):
        self.check_package('viewcall-request', "[7, 2]\n[41, 7]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_readonly(self):
        self.check_package('viewcall-readonly', "[5, 6]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_mixed(self):
        self.check_package('viewcall-mixed', "[5, 25, 7]\n[25, 2]\n[5, 25]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_named(self):
        self.check_package('viewcall-named', "[1, 6]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_split(self):
        self.check_package('viewcall-split', "[33]\n[1, 33]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_alias(self):
        self.check_package('viewcall-alias', "[1, 18]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_implicit(self):
        self.check_package('viewcall-implicit', "[7, 2]\n[5, 6, 7]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_skip(self):
        self.check_package('viewcall-skip', "18\n[1, 4]\n",
                           ('safe', 'undetermined'))

    def test_viewcall_forwarded(self):
        self.check_package('viewcall-forwarded', "[4, 2]\n[5, 6, 7]\n",
                           ('safe', 'undetermined'))

    def test_copyview_restrictions(self):
        cases = (
            ('pure', 'a[:],xs', 'xs,a[:]', 'Pure code cannot mutate', 'copy(xs,a[:])'),
            ('chain', 'send(r,a[2:])', 'send(a[2:],r)', "to 'send'", 'r'),
            ('alive', 'copy(a[:],part)', 'copy(part,a[:])', 'read-only slice', 'copy(part,a[:])'),
            ('named', 'dst=', 'src=', "group 'copy'", 'copy'),
            ('named', ',dst=a[1:]', '', "group 'copy'", 'copy'),
            ('swap', '[3]int', '[3]u64', 'mismatched argument #2', 'b[:]'),
            ('ordered', 'show(1,a[1:])', '1', "group 'copy'", 'copy'),
        )
        trials = []
        for name, before, after, msg, span in cases:
            original = (FIXTURES / f'copyview-{name}/main.thor').read_text()
            self.assertIn(before, original)
            text = original.replace(before, after)
            trials.append((text, msg, span))
        pure = (FIXTURES / 'copyview-pure/main.thor').read_text().replace('fn(xs', 'fn(#mut xs')
        trials.append((pure.replace('a[:],xs', 'xs,a[:]'), 'Pure code cannot mutate', 'copy(xs,a[:])'))
        trials.append((pure.replace('a := [5]', 'a :> [5]'), '#mut parameter', 'a[:]'))
        trials.append(('package main\nbad :: fn(xs: []int) -> []int { return xs[1:] }\nmain :: proc() {}\n',
                       'cannot return borrowed storage', '[]int'))
        for i, (text, reason, span) in enumerate(trials):
            (self.directory / 'main.thor').write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(case=i, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    found = [diagnostic_span(text, e)
                             for e in errors if reason in e['msgs'][0]]
                    self.assertIn(span, found, errors)

    def test_copyview_qualifiers(self):
        original = (FIXTURES / 'copyview-pure/main.thor').read_text()
        for prefix in ('#mut ', '#ro '):
            (self.directory / 'main.thor').write_text(original.replace('fn(xs', f'fn({prefix}xs'))
            result = self.run_command(THOR, 'run')
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, '3\n')

    def test_copyview_right(self):
        self.check_package('copyview-right', "[1, 1, 2, 3, 4]\n4\n",
                           ('safe', 'undetermined'))

    def test_copyview_left(self):
        self.check_package('copyview-left', "[2, 3, 4, 5, 5]\n4\n",
                           ('safe', 'undetermined'))

    def test_copyview_same(self):
        self.check_package('copyview-same', "3\n[1, 2, 3, 4, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_empty(self):
        self.check_package('copyview-empty', "0\n0\n[1, 2, 3, 4, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_swap(self):
        self.check_package('copyview-swap', "2\n[1, 2, 6, 7, 5]\n[6, 7, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_literal(self):
        self.check_package('copyview-literal', "2\n[1, 2, 9, 7, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_blank(self):
        self.check_package('copyview-blank', "[1, 1, 2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_copyview_named(self):
        self.check_package('copyview-named', "3\n[1, 1, 2, 3, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_alive(self):
        self.check_package('copyview-alive', "[3, 3]\n[2, 3, 3, 4, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_local(self):
        self.check_package('copyview-local', "[0, 1, 2, 0]\n[1, 2, 3, 4, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_cloned(self):
        self.check_package('copyview-cloned', "[2, 3, 4, 5]\n[2, 42, 4, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_scoped(self):
        self.check_package('copyview-scoped', "[1, 2, 3, 4]\n[1, 2, 3, 4, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_nil(self):
        self.check_package('copyview-nil', "0\n0\n[]\n",
                           ('safe', 'undetermined'))

    def test_copyview_ordered(self):
        self.check_package('copyview-ordered', "1\n2\n4\n[1, 1, 2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_copyview_reversed(self):
        self.check_package('copyview-reversed', "1\n2\n4\n[1, 1, 2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_copyview_chain(self):
        self.check_package('copyview-chain', "[1, 2, 1, 2, 3]\n",
                           ('safe', 'undetermined'))

    def test_copyview_pure(self):
        self.check_package('copyview-pure', "3\n",
                           ('safe', 'undetermined'))

    def test_copyview_shadow(self):
        self.check_package('copyview-shadow', "35\n",
                           ('safe', 'undetermined'))

    def test_copyview_later(self):
        self.check_package('copyview-later', "[42, 2, 42, 2, 5]\n",
                           ('safe', 'undetermined'))

    def test_copyview_zero(self):
        self.check_package('copyview-zero', "0\n[]\n",
                           ('safe', 'undetermined'))

    def test_copyview_over(self):
        self.check_package('copyview-over', "3\n[1, 2, 2, 3]\n[1, 2, 2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_copyview_mod(self):
        self.check_package('copyview-mod', "[2, 3, 49, 5, 5]\n",
                           ('safe', 'undetermined'))

    def test_bignum_bndigits(self):
        self.check_package('bignum-bndigits', "true 1234567890123456789012345678901234567890\nfalse true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnreplace(self):
        self.check_package('bignum-bnreplace', "true true\n-2/3 1/3\n",
                           ('safe', 'undetermined'))

    def test_bignum_bngeneric(self):
        self.check_package('bignum-bngeneric', "12 14 5/3\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnswap(self):
        self.check_package('bignum-bnswap', "true true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnfrac(self):
        self.check_package('bignum-bnfrac', "7/12 true true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnowned(self):
        self.check_package('bignum-bnowned', "21\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnops(self):
        self.check_package('bignum-bnops', "true true true true\ntrue true true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bneffects(self):
        self.check_package('bignum-bneffects', "-8\n6\n5\n-3/4 -3/5 true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnzeros(self):
        self.check_package('bignum-bnzeros', "true\nfalse\ntrue\n",
                           ('safe', 'undetermined'))

    def test_bignum_bntext(self):
        self.check_package('bignum-bntext', "true true 5/3 true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnpower(self):
        self.check_package('bignum-bnpower', "9999999999999999800000000000000001 true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnwide(self):
        self.check_package('bignum-bnwide', "340282366920938463454151235394913435647\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnsource(self):
        self.check_package('bignum-bnsource', "true true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bncompound(self):
        self.check_package('bignum-bncompound', "true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bninvalid(self):
        self.check_package('bignum-bninvalid', "false true false true\n",
                           ('safe', 'undetermined'))

    def test_bignum_big_runtime(self):
        source = THOR.parent / 'examples' / 'big_runtime' / 'demo.thor'
        self.check_package(source, "Integer: 123456789012345678901234567890123456789012345678901234567890\nZero: 0/1\nFinite: 1/10\nRepeating: 1/6\nNormalized: -3/4\nUpdated: 22/13\nIndependent copy: -3/4\nNumerator: 22\nDenominator: 13\nAll big-number runtime examples passed.\n",
                           ('safe', 'undetermined'))

    def test_bignum_big_operators(self):
        source = THOR.parent / 'examples' / 'big_operators' / 'demo.thor'
        self.check_package(source, "Exact product: 15241578753238836750495351562536198787501905199875019052100\nUpdated a: 50\nIndependent b: 11\n-7 / 3: -2\n-7 % 3: -1\n-7 %% 3: 2\n7 %% -3: -2\nComplement: -6\nArithmetic shift: -4\nXor: 6\nPower: 1606938044258990275541962092341162602522202993782792835301376\n1/3 + 1/4: 7/12\nExact remainder: 1/3\nNegative power: 27/8\nGeneric Integer: 5\nExplicit conversion: 5\nAll big-number runtime operator examples passed.\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnpair(self):
        self.check_package('bignum-bnpair', "-7/2 true false true\n",
                           ('safe', 'undetermined'))

    def test_bignum_bnliteral(self):
        self.check_package('bignum-bnliteral', "true\n",
                           ('safe', 'undetermined'))

    def test_bignum_diagnostics(self):
        cases = (
            ("bnwide", "Integer(high)", "high + Integer(1)", "of type 'u128'", "high"),
            ("bnwide", "340282366920938463463374607431768211455", "340282366920938463463374607431768211456", "Cannot convert numeric", "340282366920938463463374607431768211456"),
            ("bngeneric", "twice(Integer(7))", "Integer(7) + Rational(5,6)", "of type 'Rational'", "Rational(5,6)"),
            ("bnfrac", "n := q.numerator", "q.numerator = 4\n    n := q.numerator", "properties are read-only", "q.numerator"),
            ("bngeneric", "Rational(5, 6)", "Rational(5, 0)", "denominator must not be zero", "0"),
            ("bngeneric", "Rational(5, 6)", "Rational(5, 2-2)", "denominator must not be zero", "2-2"),
            ("bnliteral", "Integer(3.0)", "Integer(1.25)", "whole number exactly", "1.25"),
            ("bnliteral", "Integer(3.0)", "Integer(3)/0", "divisor must not be zero", "0"),
            ("bnliteral", "Integer(3.0)", "Integer(3)**-1", "nonnegative exponent", "-1"),
            ("bnliteral", "Integer(3.0)", "Integer(3)<<-1", "nonnegative", "-1"),
        )
        for fixture, old, new, reason, span in cases:
            source = (FIXTURES / ('bignum-' + fixture) / 'main.thor').read_text()
            self.assertEqual(source.count(old), 1)
            text = source.replace(old, new)
            (self.directory / 'main.thor').write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(command=command, replacement=new):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    found = [diagnostic_span(text, e)
                             for e in errors if reason in e['msgs'][0]]
                    self.assertIn(span, found, errors)

    def test_staging_hostbig(self):
        self.check_package('staging-hostbig', "246913578024691357802469135780 true\n",
                           ('safe', 'undetermined'))

    def test_staging_hostratio(self):
        self.check_package('staging-hostratio', "23/30\n",
                           ('safe', 'undetermined'))

    def test_staging_hostloop(self):
        self.check_package('staging-hostloop', "true 15511210043330985984000000\n",
                           ('safe', 'undetermined'))

    def test_staging_hostbranches(self):
        self.check_package('staging-hostbranches', "9 5\n",
                           ('safe', 'undetermined'))

    def test_staging_hostinner(self):
        self.check_package('staging-hostinner', "5\n",
                           ('safe', 'undetermined'))

    def test_staging_hostskip(self):
        self.check_package('staging-hostskip', "15\n",
                           ('safe', 'undetermined'))

    def test_staging_hosttwo(self):
        self.check_package('staging-hosttwo', "3\n",
                           ('safe', 'undetermined'))

    def test_staging_hostlocal(self):
        self.check_package('staging-hostlocal', "13/9\n",
                           ('safe', 'undetermined'))

    def test_staging_hostcallback(self):
        self.check_package('staging-hostcallback', "42\n",
                           ('safe', 'undetermined'))

    def test_staging_hostdefer(self):
        self.check_package('staging-hostdefer', "6\n",
                           ('safe', 'undetermined'))

    def test_staging_big_comptime(self):
        source = THOR.parent / 'examples' / 'big_comptime' / 'demo.thor'
        self.check_package(source, "22 to the twentieth power: 705429498686404044207947776\nCompile-time arbitrary-precision checks passed\n",
                           ('safe', 'undetermined'))

    def test_staging_diagnostics(self):
        cases = (
            ("hostbranches", "x := #run choose(3)", "input := 3\n    x := #run choose(input)", "compile-time known", "input"),
            ("hostdefer", "inc(4)", "missing(4)", "requires a resolved direct call", "#run missing(4)"),
            ("hostdefer", "inc(4)", "inc(#runtime inc(3))", "compile-time known", "#runtime inc(3)"),
            ("hostinner", "a := #run inc(1)", "a := #run inc(n)", "compile-time known", "n"),
            ("hosttwo", "n += 1", "n += _", "cannot be used as a value", "_"),
            ("hostdefer", "return x+1", "fmt.println(x); return x+1", "Pure code cannot call", "fmt.println"),
            ("hostdefer", "inc(4)", "inc(4, 5)", "Too many arguments", "inc(4, 5)"),
        )
        for fixture, old, new, reason, span in cases:
            source = (FIXTURES / ('staging-' + fixture) / 'main.thor').read_text()
            self.assertEqual(source.count(old), 1)
            text = source.replace(old, new)
            (self.directory / 'main.thor').write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(command=command, replacement=new):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    found = [diagnostic_span(text, e)
                             for e in errors if reason in e['msgs'][0]]
                    self.assertIn(span, found, errors)

    def test_staging_repeated_conversion_gap(self):
        # The formal control uses the same single edit. If the checker
        # gains the missing proof, require the answer on every profile.
        source = (FIXTURES / 'staging-hostloop/main.thor').read_text()
        text = source.replace('product :: proc', 'product :: fn', 1)
        self.assertNotEqual(source, text)
        (self.directory / 'main.thor').write_text(text)
        checked = self.run_command(THOR, 'build', '--diagnostic-format=json')
        if checked.returncode == 0:
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder).resolve() / 'main.thor'
                path.write_text(text)
                self.check_package(path, 'true 15511210043330985984000000\n',
                                   ('safe', 'undetermined'))
            return
        for command in ('build', 'run', 'vet'):
            with self.subTest(command=command):
                result = (checked if command == 'build' else
                          self.run_command(THOR, command, '--diagnostic-format=json'))
                self.assertEqual(result.returncode, 1, result.stderr)
                errors = json.loads(result.stderr)['errors']
                self.assertEqual(len(errors), 1)
                pos = errors[0]['pos']
                self.assertEqual(text[pos['offset']:pos['end_offset']], 'Integer(i)')
                self.assertIn('needs generation tracking', errors[0]['msgs'][0])

    def test_embedded_reclocal(self):
        self.check_package('embedded-reclocal', "6 4 true 17\n",
                           ('safe', 'undetermined'))

    def test_embedded_recsite(self):
        self.check_package('embedded-recsite', "Pair{a = 4, b = 5}\nPair{b = 6, a = 7}\n",
                           ('safe', 'undetermined'))

    def test_embedded_recowned(self):
        self.check_package('embedded-recowned', "true\n",
                           ('safe', 'undetermined'))

    def test_embedded_recnested(self):
        self.check_package('embedded-recnested', "4 true false true true\n",
                           ('safe', 'undetermined'))

    def test_embedded_reczeros(self):
        self.check_package('embedded-reczeros', "true true true\ntrue true\n",
                           ('safe', 'undetermined'))

    def test_embedded_recswap(self):
        self.check_package('embedded-recswap', "true true\n",
                           ('safe', 'undetermined'))

    def test_embedded_recorder(self):
        self.check_package('embedded-recorder', "30\n12\ntrue true\n",
                           ('safe', 'undetermined'))

    def test_embedded_recreturn(self):
        self.check_package('embedded-recreturn', "true\n",
                           ('safe', 'undetermined'))

    def test_embedded_recview(self):
        self.check_package('embedded-recview', "11 true\n",
                           ('safe', 'undetermined'))

    def test_embedded_big_numbers(self):
        source = THOR.parent / 'examples' / 'big_numbers' / 'demo.thor'
        self.check_package(source, "Integer: 123456789012345678901234567890123456789012345678901234567890\nExact decimal: 1000000000000000000000000000000000000001/10000000000000000000000000000000000000000\nZero Integer: 0\nZero Rational: 0/1\nFraction: 22/13\nRepeating: 1/6\nOriginal numerator: 22\nOriginal denominator: 13\nReplaced fraction: 1/2\nAnonymous component: 7\nIndependent copy: 10\nSwapped a: 10\nSwapped b: 20\nReturned copy: 10\nLocal return: 123\nDirect member copy: 42\nAll Integer/Rational stage-two examples passed.\n",
                           ('safe', 'undetermined'))

    def test_embedded_diagnostics(self):
        cases = (
            ("reclocal", "p.x = p.y + 2", "q.x = 7", "Undeclared name", "q"),
            ("reclocal", "p.x = p.y + 2", "p.bad = 6", "has no field", "p.bad"),
            ("recowned", "b := Box{x}", "b := Box{n=x, n=x}", "Duplicate field", "n"),
            ("recowned", "b := Box{x}", "b := Box{true}", "Cannot assign value", "true"),
            ("recnested", "part := row.money.ratio.numerator", "row.money.ratio.numerator = Integer(1)\n    part := Integer(9)", "properties are read-only", "row.money.ratio.numerator"),
            ("recview", "e.view[0] = 11", "frozen.view[0] = 11", "read-only slice access", "frozen.view[0]"),
            ("reczeros", "tag: bool", "tag: int, tag: bool", "Redeclaration", "tag"),
            ("recsite", "fmt.println(y)", "fmt.println(y)\n    fmt.println(x)", "Undeclared name", "x"),
            ("recowned", "x := Integer(8)", "x := Integer(8)\n    d :> Box{x}\n    d.n = Integer(3)", "Cannot write immutable storage", "d.n"),
        )
        for fixture, old, new, reason, span in cases:
            source = (FIXTURES / ('embedded-' + fixture) / 'main.thor').read_text()
            self.assertEqual(source.count(old), 1)
            text = source.replace(old, new)
            (self.directory / 'main.thor').write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(command=command, replacement=new):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    found = [diagnostic_span(text, e)
                             for e in errors if reason in e['msgs'][0]]
                    self.assertIn(span, found, errors)

    def test_embedded_layout(self):
        # The reader's layout is specific to this 64-bit runtime ABI.
        source = self.directory / 'main.thor'
        source.write_text("""package main
import "core:fmt"
Line :: struct { flag: bool, n: Integer, q: Rational, end: int }
main :: proc() {
    fmt.println(size_of(Integer), align_of(Integer), size_of(Rational), align_of(Rational))
    fmt.println(offset_of(Line, n), offset_of(Line, q), offset_of(Line, end), size_of(Line))
}
""")
        output = self.run_command(THOR, 'run', '.')
        self.assertEqual(output.returncode, 0, output.stderr)
        self.assertEqual(output.stdout, "56 8 112 8\n8 64 176 184\n")

    def test_numtext_fmtbig(self):
        self.check_package('numtext-fmtbig', "123456789012345678901234567890 | 123,456,789,012,345,678,901,234,567,890 | 0x18EE90FF6C373E0EE4E3F0AD2\nInteger Integer(123456789012345678901234567890) 123456789012345678901234567890 1.2345678901234567890123456789E+29\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtround(self):
        self.check_package('numtext-fmtround', "0.12 0.38 -0.12 -0.38 12.5%\n1/8 1/8 Rational(1, 8) Rational +00001/8\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtpower(self):
        self.check_package('numtext-fmtpower', "1e+04 1.000E+04 9999.95 10,000.0\n0.0001 1e-05 0.000000e+00\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtverb(self):
        self.check_package('numtext-fmtverb', "0xff 0xFF 0b11111111 0o377 0z193 +0000255\n+000000255  0,000,255 0x0000FF -0x000ff\n|     255| Integer|Integer(255)|     255|\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtunit(self):
        self.check_package('numtext-fmtunit', "1b 1023B 1.00 KiB -1.5kib\n1.00YiB 1,024.00 YiB\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtflags(self):
        self.check_package('numtext-fmtflags', "[2] [2] [2e+00] [    2/1] [+002/1]\n-0.0 0 0\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtwidth(self):
        self.check_package('numtext-fmtwidth', "8\n7\n9\n7\n0000008|      9\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtcopy(self):
        self.check_package('numtext-fmtcopy', "3.14286 (22/7)\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtword(self):
        self.check_package('numtext-fmtword', "1.00 KiB 1024.00 +1.0e+03 1.02e+03 102400%\n1E+06 0 7e+04\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtwide(self):
        self.check_package('numtext-fmtwide', "u128 340,282,366,920,938,463,463,374,607,431,768,211,455 0xffffffffffffffffffffffffffffffff 3.403e+38\ni8 -13 -000013 -0xd\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtmixed(self):
        self.check_package('numtext-fmtmixed', "9|    +9|+009| u32|009\n12|   +12|+012| int|012\n",
                           ('safe', 'undetermined'))

    def test_numtext_fmtscale(self):
        self.check_package('numtext-fmtscale', "1023.00B 1024kib -1 b\n1e+06 0.3333  5.00  \n",
                           ('safe', 'undetermined'))

    def test_numtext_diagnostics(self):
        cases = (
            ("fmtround", "{a:.2f}", "{a:g}", "requires explicit precision", "a"),
            ("fmtround", "{a:.2f}", "{a:X}", "Rational formatting does not support", "a"),
            ("fmtround", "{a:.2f}", "{a:,}", "Grouping requires", "a"),
            ("fmtbig", "{x:,}", "{x:,s}", "Grouping requires", "x"),
            ("fmtbig", "{x}", "{x:h}", "Integer formatting does not support", "x"),
            ("fmtverb", "{a:#x}", "{a:,x}", "Grouping requires", "a"),
            ("fmtwidth", "0{width()}d", "0{true}d", "width must have an integer type", "true"),
            ("fmtwidth", "0{width()}d", "0{item(3)}d", "width must have an integer type", "item(3)"),
            ("fmtmixed", "{x:04T}", "{x:^04T}", "Centered interpolation", "^04T"),
        )
        for fixture, old, new, reason, span in cases:
            source = (FIXTURES / ('numtext-' + fixture) / 'main.thor').read_text()
            self.assertEqual(source.count(old), 1)
            text = source.replace(old, new)
            (self.directory / 'main.thor').write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(command=command, replacement=new):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    found = [diagnostic_span(text, e)
                             for e in errors if reason in e['msgs'][0]]
                    self.assertIn(span, found, errors)

    def test_slicelit_shared(self):
        self.check_package('slicelit-shared', "[8, 42, 5]\n[8, 4, 5]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_order(self):
        self.check_package('slicelit-order', "1\n2\n3\n[11, 12, 13]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_storage(self):
        self.check_package('slicelit-storage', "[2, 2, 3]\n[2, 2, 3]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_static(self):
        self.check_package('slicelit-static', "[1, 2, 3]\n[1, 2, 3]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_alias(self):
        self.check_package('slicelit-alias', "6\n[2, 3]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_dynamic(self):
        self.check_package('slicelit-dynamic', "[0, 1]\n[1, 2]\n[2, 3]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_empty(self):
        self.check_package('slicelit-empty', "0\n0\n",
                           ('safe', 'undetermined'))

    def test_slicelit_context(self):
        self.check_package('slicelit-context', "[15, 7]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_typed(self):
        self.check_package('slicelit-typed', "[11, 7]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_recursive(self):
        self.check_package('slicelit-recursive', "4\n10\n70\n",
                           ('safe', 'undetermined'))

    def test_slicelit_delayed(self):
        self.check_package('slicelit-delayed', "1\n1\n9\n18\n",
                           ('safe', 'undetermined'))

    def test_slicelit_loop(self):
        self.check_package('slicelit-loop', "10\n1\n2\n",
                           ('safe', 'undetermined'))

    def test_slicelit_instance(self):
        self.check_package('slicelit-instance', "[1, 2]\n[3, 4]\n[1, 2]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_diagnostics(self):
        cases = (
            ("returned", "xs :>", "xs :=", "Cannot create a writable slice alias", "xs"),
            ("static", "fmt.println(literal)", "literal[0] = 42", "read-only slice access", "literal[0]"),
            ("typed", "fmt.println(data)", "data[1] = 2", "read-only slice access", "data[1]"),
            ("shared", "8, 3, 5", "8, true, 5", "Cannot convert", "true"),
            ("context", "11, 7", "11, \"abc\"", "Cannot convert", "\"abc\""),
            ("dynamic", "defer fmt.println(data)", "data[0] = 4", "read-only slice access", "data[0]"),
            ("empty", "fmt.println(len(also))", "copy(also, zero)", "Cannot modify destination", "copy(also, zero)"),
            ("shared", "numbers[1] = 42", "frozen[1] = 42", "read-only slice access", "frozen[1]"),
            ("alias", "fmt.println(sum(literal))", "v := literal\n    fmt.println(v)", "Cannot create a writable slice alias", "v"),
            ("typed", "11, 7", "11, 18446744073709551616", "Cannot convert numeric value", "18446744073709551616"),
        )
        self.check_slice_edits("slicelit-", cases)

    def test_seqmake_diagnostics(self):
        self.check_slice_edits("seqmake-", (
            ("lengths", "len(part)", "true", "Cannot convert", "true"),
            ("length", "count(xs[1:])", '"x"', "mismatched argument #2", '"x"'),
            ("branch", "count(n)", "missing", "Undeclared name", "missing"),
            ("zeros", "make([]int, n)", "make([]int, n == 0)", "mismatched argument #2", "n == 0"),
        ))

    def check_slice_edits(self, prefix, cases, *, expected_exit=1):
        for fixture, old, new, reason, span in cases:
            source = (FIXTURES / (prefix + fixture) / 'main.thor').read_text()
            self.assertEqual(source.count(old), 1)
            text = source.replace(old, new)
            (self.directory / 'main.thor').write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(command=command, fixture=fixture):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, expected_exit, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    found = [diagnostic_span(text, e)
                             for e in errors if reason in e['msgs'][0]]
                    self.assertIn(span, found, errors)

    def test_policy_rejections(self):
        allocation = 'tmp ~:= make([]int, 2); _ = tmp; '
        cleanup = 'implicit scoped cleanup'
        binding = 'tmp ~:= make([]int, 2)'
        self.check_slice_edits('effect-', (
            ('module', "return n+1", allocation + "return n+1",
             cleanup, binding),
            ('unused', "x := [1,2]", "x ~:= make([]int,2)",
             cleanup, "x ~:= make([]int,2)"),
            ('called', "return n+1", allocation + "return n+1",
             cleanup, binding),
            ('cycle', "return a(n-1)", allocation + "return a(n-1)",
             cleanup, binding),
            ('deferred', "p^ += 1", allocation + "p^ += 1",
             cleanup, binding),
            ('rec', "return 0", allocation + "return 0",
             cleanup, binding),
            ('reporting', "panic(\"zero\")", allocation + "panic(\"zero\")",
             cleanup, binding),
            ('retained', "return use(3)", "return use(6)",
             cleanup, "x ~:= make([]int, N)"),
            ('runtime', "\nrun ::", "\n@(no_alloc) run ::",
             cleanup, "x ~:= #run g(2)"),
            ('generic', "return n+n", allocation + "return n+n",
             cleanup, binding),
            ('indirect', "return x+1", allocation + "return x+1",
             cleanup, binding),
            ('alias', "return x+1", allocation + "return x+1",
             cleanup, binding),
            ('worker', "return x+1", allocation + "return x+1",
             cleanup, binding),
            ('swap', "return x+1", allocation + "return x+1",
             cleanup, binding),
            ('stable', "return x+1", allocation + "return x+1",
             cleanup, binding),
            ('swap', "k = inc", "if x>0 { k = inc }",
             "unknown allocation effects", "k(x)"),
            ('local', "@(no_alloc)", "@(no_alloc, no_alloc)",
             "Duplicate @(no_alloc)", "no_alloc"),
            ('main', "x := [1,2,3]", "x ~:= make([]int,3)",
             cleanup, "x ~:= make([]int,3)"),
            ('defaulted', "return n+1", allocation + "return n+1",
             cleanup, binding),
            ('textlit', "\"abc\"", "f\"value {1}\"",
             "may allocate generated runtime storage", "f\"value {1}\""),
            ('block', "continue", allocation + "continue",
             cleanup, binding),
            ('deferred', "defer inc(p); inc(p)", "defer delete(make([]int,3)); inc(p)",
             "builtin 'make'", "make([]int,3)"),
            ('local', "@(no_alloc)", "@(no_alloc=true)",
             "takes no value or arguments", "no_alloc=true"),
            ('short', "return !b || b", "return !b || len(make([]int,3))>0",
             "builtin 'make'", "make([]int,3)"),
            ('release', "drain ::", "@(no_alloc) drain ::",
             "builtin 'delete'", "delete(x)"),
            ('dispose', "drain ::", "@(no_alloc) drain ::",
             "builtin 'delete'", "delete(x)"),
            ('printarg', "fmt.println(n+1)", "fmt.println(make([]int,n))",
             "builtin 'make'", "make([]int,n)"),
            ('runtime', "run :: proc() -> int { x ~:= #run g(2); return len(x) }", "@(no_alloc) run :: proc() -> int { x := #run g(2); return len(x) }",
             "materializing this compile-time result", "#run g(2)"),
        ))

    def test_policy_siblings(self):
        base = self.directory
        # File policy stays on the marked file. The reason for a failure
        # may be in the body of an unmarked procedure in a different file.
        for fixture, name, line, owner in (
            ('cross', 'main.thor', 'return n + 2', 'work'),
            ('scoped', 'helper.thor', 'return n+2', 'do_it'),
            ('omit', 'helper.thor', 'return 8', 'main'),
        ):
            self.directory = base / fixture
            self.directory.mkdir()
            src = FIXTURES / ('effect-' + fixture)
            for file in src.glob('*.thor'):
                shutil.copyfile(file, self.directory / file.name)
            target = self.directory / name
            text = target.read_text()
            self.assertEqual(text.count(line), 1)
            binding = 'tmp ~:= make([]int, 2)'
            text = text.replace(line, binding + '; _ = tmp; ' + line)
            target.write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(mode=command, fixture=fixture):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    spans = [diagnostic_span(text, e)
                             for e in errors if Path(e['pos']['file']).name == name
                             and "Required by '" + owner + "'" in e['msgs'][0]]
                    self.assertIn(binding, spans, errors)

    def test_policy_output_and_disposal(self):
        base = self.directory
        for key, line in (('release', '1'), ('dispose', '1'), ('fmt', 'value 3'),
                          ('literal', '[3, 4]'), ('empty', '[]'), ('printarg', '4')):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('effect-' + key, line + '\n', ('safe', 'undetermined'))

    def test_temporary_effects(self):
        base = self.directory
        for key, output in (('source', 'ok\n'), ('zero', '0\n'),
                            ('nested', '4\n'), ('later', '8\n3\n')):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('effect-temp-' + key, output, ('safe', 'undetermined'))

    def test_caption_profiles(self):
        base = self.directory
        for key, expected in {
            'alias': "Row{caption = \"π\", age = 9}\ntrue 2\n",
            'default': "Note{message = \"\", number = 0}\ntrue 0\nhello\n",
            'dynamic': "Entry{title = \"new\", n = 7}\nEntry{title = \"entry 7\", n = 7}\ntrue 7\n",
            'escapes': "Envelope{label = \"one\\ntwo\"}\n7\n",
            'field': "first 1\nsecond 1\n",
            'length': "5\n",
            'mixed': "Record{tag = \"other\", ready = true, data = [4, 5, 9]}\nRecord{tag = \"item\", ready = true, data = [4, 5, 9]}\n",
            'nested': "Box{title = \"x\", item = Part{tag = \"old\", amount = 19}}\nBox{title = \"x\", item = Part{tag = \"café\", amount = 19}}\ncafé 5\n",
            'pair': "Names{a = \"north\", b = \"south\"}\nNames{a = \"south\", b = \"north\"}\nchanged north north\n",
            'ring': "Entry{title = \"one\", n = 1}\nEntry{title = \"two\", n = 2}\nEntry{title = \"two\", n = 3}\n",
            'simple': "Card{live = true, title = \"Ada\", count = 3}\nAda 3 3 true\n",
            'table': "[Name{short = \"red\", id = 8}, Name{short = \"blue\", id = 9}]\nblue\n",
            'borrowed': "record 4\n",
            'echo': "Card{label = \"new\"}\nnew\n",
            'empty': "Box{title = \"used\", note = \"\", n = 6}\nBox{title = \"\", note = \"ok\", n = 6}\n",
            'fill': "first second\n",
            'local': "Row{tag = \"alpha\", n = 9}\n",
            'nestedswap': "Box{a = Part{tag = \"south\", id = 2}, b = Part{tag = \"north\", id = 1}}\n",
            'repeat': "b\na\nb\n",
            'sixteen': "Box{label = \"0123456789abcdef\"}\n16\n",
            'timing': "R\nL\nPair{left = \"L\", right = \"R\"}\n",
            'unicode': "Record{tag = \"aπb\"}\n4\n",
        }.items():
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('caption-' + key, expected, ('safe', 'undetermined'))

    def test_header_rejections(self):
        self.check_slice_edits('header-', (
            ('header', 's="π!"', 's=7',
             'Cannot convert', '7'),
            ('single', 'a="different"', 'a=false',
             'Cannot convert', 'false'),
            ('branch', '"eight"', '9',
             'Cannot convert', '9'),
            ('branch', '8,"eight"', '8',
             'Every switch value arm', '8'),
            ('branch', 'unreachable()', 'panic()',
             'is missing in procedure call', 'panic()'),
            ('branch', 'a,b:=', 'a,a:=',
             'Redeclaration', 'a'),
            ('immutable', 'fmt.println(s)', 's="new"\n    fmt.println(s)',
             'Cannot write immutable storage', 's'),
            ('blank', 'f"bye {3}"', 'missing',
             'Undeclared name', 'missing'),
            ('blank', '2,f"bye {3}"', '2',
             'Every switch value arm', '2'),
            ('blank', '1,f"hello {2}"', '1,f"hello {2}",3',
             'Every switch value arm', '1,f"hello {2}",3'),
            ('blankstore', 'set[int]{1,2}', 'missing',
             'Undeclared name: missing', 'missing'),
            ('set', '1,1,2,3,3', '1,1,"bad"',
             'Cannot convert', '"bad"'),
            ('set', '3 in s', 'false in s',
             'Cannot convert', 'false'),
            ('select', 'flag:=false', 'flag:=0',
             "Non-boolean condition in 'if' statement", 'flag'),
            ('call', '1,"one"', 'true,"one"',
             'Cannot convert', 'true'),
            ('call', 'n,s:=pair()', 'n,s,t:=pair()',
             'Assignment count mismatch', 'n'),
            ('switchcounter', 'case:break', 'case:missing,"abc"',
             'Undeclared name', 'missing'),
            ('live', 'b:=s', 's:=s',
             'Redeclaration', 's'),
        ))
        # The generated switch spans two lines. The error is on the second
        # destination, with a separate note on the immutable declaration.
        text = (FIXTURES / 'header-switchcounter/main.thor').read_text().replace('s:="old"', 's:> "old"')
        (self.directory / 'main.thor').write_text(text)
        for command in ('check', 'build', 'run', 'vet'):
            with self.subTest(command=command, fixture='switchcounter', binding='s'):
                result = self.run_command(THOR, command, '--diagnostic-format=json')
                self.assertEqual(result.returncode, 1, result.stderr)
                error, = json.loads(result.stderr)['errors']
                self.assertIn("Cannot write immutable storage 's'", error['msgs'][0])
                note, = error['related']
                self.assertIn('Immutable storage declared here', note['message'])
                for row, line, column in ((error, 8, 7), (note, 7, 5)):
                    self.assertEqual(diagnostic_span(text, row), 's')
                    self.assertEqual((row['pos']['line'], row['pos']['column']), (line, column))

    def test_discarded_branch_types(self):
        # An unreachable runtime arm is checked at its own result.
        for fixture, old in (('blank', 'f"bye {3}"'), ('setkeep', 'f"no {2}"')):
            source = (FIXTURES / ('header-' + fixture) / 'main.thor').read_text()
            self.assertEqual(source.count(old), 1)
            text = source.replace(old, 'false')
            (self.directory / 'main.thor').write_text(text)
            for command in ('build', 'run', 'vet'):
                with self.subTest(command=command, fixture=fixture):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    self.assertIn('bool', errors[0]['msgs'][0], errors)
                    self.assertIn('string', errors[0]['msgs'][0], errors)
                    self.assertEqual(diagnostic_span(text, errors[0]), 'false')

    def test_discard_lifetime(self):
        # Each process exits after a single discard. In the last three
        # controls the manual owner remains live by design.
        for part, owned in (
            ('f"a {3}"', False),
            ('set[int]{3,2}', False),
            ('(set[int]{3,2})', False),
            ('set[int]{}', False),
            ('("hello")', False),
            ('set[int]{3}', False),
            ('(f"a {3}")', False),
            ('f!"test {8}"', True),
            ('set[int]{i for i in 1..<3}', True),
            ('[i for i in 0..<3]', True),
        ):
            text = ('package main\nimport "core:fmt"\nmain :: proc() {\n'
                    f'    _={part}; fmt.println(7)\n}}\n')
            (self.directory / 'main.thor').write_text(text, encoding='utf8')
            for flags in PROFILES:
                with self.subTest(expression=part, flags=flags):
                    result = self.run_command(THOR, 'run', '--track-allocations=basic', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, '7\n')
                    if owned:
                        self.assertIn('1 allocation(s)', result.stderr)
                        self.assertIn('still allocated', result.stderr)
                    else:
                        self.assertEqual(result.stderr, '')

    def test_bundled_switch_results(self):
        source = THOR.parent / 'examples' / 'switch-results' / 'demo.thor'
        self.check_package(source, "Multiple switch results and assignment skipping passed.\n")

    def test_header_results(self):
        base = self.directory
        for key, expected, verdict in (
            ('header', "0\nπ! 3\n0\n", 'undetermined'),
            ('single', "different x\n", 'safe'),
            ('unicode', "💡 α 4 2\n", 'undetermined'),
            ('typed', "after\n", 'undetermined'),
            ('field', "end start\n", 'undetermined'),
            ('emptytext', "0 4\n", 'undetermined'),
            ('longtext', "20 16 0123456789abcdef\n", 'undetermined'),
            ('branch', "8 eight\n", 'undetermined'),
            ('call', "7 seven\n", 'safe'),
            ('skiptext', "2 before\n", 'undetermined'),
            ('staged', "3 three\n", 'undetermined'),
            ('readgroup', "beta alpha\n", 'undetermined'),
            ('conditional', "next\n", 'undetermined'),
            ('conditionalnames', "unchanged\n", 'safe'),
            # The deferred read observes the replacement. Both literals have
            # static storage and the final binding is known at scope exit.
            ('late', "after\nafter\n", 'safe'),
            ('deferred', "pong\npong\n", 'undetermined'),
            ('live', "live 3\nlater\n", 'undetermined'),
            ('replace', "value 3\n", 'undetermined'),
            ('fresh', "new 2\n", 'undetermined'),
            ('rescope', "two 2\n", 'undetermined'),
            ('switchnew', "item 1\n", 'undetermined'),
            ('alias', "new owned 1\n", 'undetermined'),
            ('moves', "new 2 old 1\n", 'undetermined'),
            ('duo', "b 2 a 1\n", 'undetermined'),
            ('defswap', "two 2 one 1\n", 'undetermined'),
            ('reshuffle', "two 2 one 1\n", 'undetermined'),
            ('firsteach', "first 7 second 9\n", 'undetermined'),
            ('named', "3 three\n", 'undetermined'),
            ('both', "left 2 right 3\n", 'undetermined'),
            ('pgroup', "n 1 m 2\n", 'undetermined'),
            ('fexplicit', "a 1 b 2\n", 'undetermined'),
            ('retained', "number 8\n", 'undetermined'),
            ('keptpair', "value 2 2\n", 'undetermined'),
            ('keptchoice', "next 3 3\n", 'undetermined'),
            ('keep', "number 8\n", 'safe'),
            ('blank', "1\n", 'safe'),
            ('front', "4\n", 'safe'),
            ('swapblank', "second\n", 'safe'),
            ('fblank', "5\n", 'safe'),
            ('sblank', "text 7\n", 'undetermined'),
            ('immutable', "text 7\n", 'undetermined'),
            ('unselected', "1\n", 'safe'),
            ('discards', "4\n", 'undetermined'),
            ('blankalone', "7\n", 'undetermined'),
            ('blankstore', "7\n", 'undetermined'),
            ('static', "10\n", 'undetermined'),
            ('paren', "5\n", 'undetermined'),
            ('stageset', "2\n", 'undetermined'),
            ('borrow', "7 named 6\n", 'undetermined'),
            ('select', "6 kept 7\n", 'undetermined'),
            ('tern', "6 kept 7\n", 'undetermined'),
            ('whenborrow', "kept 3 4\n", 'undetermined'),
            ('deep', "6 kept 7\n", 'undetermined'),
            ('keypass', "3 2\n", 'undetermined'),
            ('keynest', "3 2\n", 'undetermined'),
            ('set', "3 true true\n", 'safe'),
            ('empty', "0 false\n", 'safe'),
            ('aliasset', "4 true\n", 'undetermined'),
            ('setkeep', "2 true\n", 'undetermined'),
            ('setmask', "3 2\n", 'undetermined'),
            ('keyscope', "2 true\n", 'safe'),
            ('keyimm', "2 true\n", 'safe'),
            ('twice', "2 4\n", 'undetermined'),
            ('testonce', "3 3\n", 'safe'),
            ('order', "2 2 true true\n", 'undetermined'),
            ('switchcounter', "id 4 4\n", 'undetermined'),
            ('retired', "2 4 4\n", 'undetermined'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('header-' + key, expected, (verdict,))

    def test_annotation_errors(self):
        # Each edit must still cite the offending part in the original file.
        use = "marked @(unused)"
        self.check_slice_edits('notice-', (
            ('group', 'fmt.println(9)', 'fmt.println(b)', use, 'b'),
            ('group', 'fmt.println(9)', 'a=7', use, 'a'),
            ('group', 'fmt.println(9)', '_ = &b', use, 'b'),
            ('group', 'fmt.println(9)', '_ = a', use, 'a'),
            ('group', 'fmt.println(9)', 'other:=a; fmt.println(other)', use, 'a'),
            ('group', 'fmt.println(9)', 'fmt.println(f"{a}")', use, 'a'),
            ('group', 'fmt.println(9)', '_ = type_of(b)', use, 'b'),
            ('group', 'fmt.println(9)', '_ = size_of(a)', use, 'a'),
            ('group', 'fmt.println(9)', 'if false { fmt.println(b) }', use, 'b'),
            ('group', 'fmt.println(9)', 'defer fmt.println(a)', use, 'a'),
            ('group', 'fmt.println(9)', 'when true { fmt.println(a) }', use, 'a'),
            ('shadow', 'x:=2', 'x:=x+2', use, 'x'),
            ('shadow', 'fmt.println(3)', 'fmt.println(x)', use, 'x'),
            ('stage', 'when false', 'if false', use, 'x'),
            ('select', 'when true', 'when false', use, 'x'),
            ('guarded', 'return 8', 'return vacant()', use, 'vacant'),
            ('guarded', '"vacant"', 'vacant()', use, 'vacant'),
            ('constlocal', '@(unused)', 'fmt.println(quirk); @(unused)', use, 'quirk'),
            ('localproc', 'fmt.println(2)', 'fmt.println(helper())', use, 'helper'),
            ('joined', 'driver:=1', 'driver:=1; _=driver', use, 'driver'),
            ('group', 'a,b:=', '_,_:=', 'requires a named declaration', 'unused'),
            ('group', 'unused,vet', 'unused,unused,vet', 'Duplicate @(unused)', 'unused'),
            ('group', 'unused,vet', 'unused=true,vet', 'takes no value', 'unused=true'),
            ('group', '@(unused,', '@(unused) @(unused,', 'Duplicate @(unused)', 'unused'),
            ('group', 'a,b:=1,2', 'fmt.println(4)', 'after an attribute', 'fmt'),
            ('stage', '@(unused)', '@(unused);', 'after an attribute', ';'),
            ('advice', '.unused,.immutable', '.unused,.leak', 'Unknown vet check', '.leak'),
            ('advice', '.unused,.immutable', '', 'at least one vet rule', '{}'),
            ('advice', '@(vet_ignore', '@(vet_ignore={.pure}) @(vet_ignore', 'Duplicate @(vet_ignore)', 'vet_ignore={.pure}'),
            ('advice', 'seen:=7', 'seen:=unknown_input', 'Undeclared name', 'unknown_input'),
            ('advice', 'seen:=7', 'seen:>7;seen=10', 'Cannot write immutable', 'seen'),
            ('advice', 'seen:=7', 'seen:=7;seen:=10', 'Redeclaration', 'seen'),
            ('advice', 'main ::', '@(unused) main ::', 'entry point', 'unused'),
            ('flag', 'vet_ignore={.unused}', 'unused', 'applies to variable', 'unused'),
            ('group', 'fmt.println(9)', 'fmt.println(b);fmt.println(a)', use, 'b'),
            ('joined', '@(vet_ignore={.unused})', '@(no_alloc)', 'requires a procedure', '@(no_alloc)'),
            ('watched', 'x:=1', 'x:=1;_=x+false', 'Cannot convert', 'false'),
        ))

    def test_annotation_edits_stay_local(self):
        dest = self.directory / 'main.thor'
        for name, before, after in (
            ('watched', 'y:=2', 'y:>2'),
            ('guarded', 'vacant :: proc', 'vacant :: fn'),
            ('meta', '', ''), ('none', '', ''), ('joined', '', ''), ('advice', '', ''),
        ):
            original = (FIXTURES / ('notice-' + name) / 'main.thor').read_bytes()
            expected = original.replace(before.encode(), after.encode())
            dest.write_bytes(original)
            for turn in (1, 2):
                with self.subTest(package=name, turn=turn):
                    result = self.run_command(THOR, 'vet', '--apply')
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(dest.read_bytes(), expected)

    def test_unused_sibling(self):
        main = self.directory / 'main.thor'
        helper = self.directory / 'helper.thor'
        main.write_text('package main\nmain :: proc() {}\n')
        helper.write_text('package main\n@(unused) pending :: proc() {}\n')
        for cmd in ('build', 'run', 'vet'):
            accepted = self.run_command(THOR, cmd)
            self.assertEqual(accepted.returncode, 0, accepted.stderr)
        text = 'package main\nmain :: proc() {}\nother :: proc() { pending() }\n'
        main.write_text(text)
        for cmd in ('build', 'run', 'vet'):
            with self.subTest(command=cmd):
                response = self.run_command(THOR, cmd, '--diagnostic-format=json')
                self.assertEqual(response.returncode, 1, response.stderr)
                errors = [e for e in json.loads(response.stderr)['errors']
                          if 'marked @(unused)' in e['msgs'][0]]
                self.assertEqual(len(errors), 1, response.stderr)
                self.assertEqual(Path(errors[0]['pos']['file']).name, 'main.thor')
                self.assertEqual(diagnostic_span(text, errors[0]), 'pending')

    def test_notice_results(self):
        base = self.directory
        for key, expected, verdict in (
            ('flag', "3\n", 'undetermined'),
            ('ignored', "7\n", 'safe'),
            ('both', "8\n", 'safe'),
            ('retained', "8\n", 'undetermined'),
            ('guarded', "vacant\n", 'safe'),
            ('advice', "7\n", 'safe'),
            ('legacy', "6\n", 'undetermined'),
            ('muted', "3\n", 'safe'),
            ('meta', "1\n", 'safe'),
            ('label', "3\n", 'safe'),
            ('watched', "3\n", 'safe'),
            ('group', "9\n", 'safe'),
            ('mixed', "9\n", 'safe'),
            ('joined', "3\n", 'safe'),
            ('bare', "2\n", 'safe'),
            ('localproc', "2\n", 'safe'),
            ('constlocal', "6\n", 'safe'),
            ('none', "5\n", 'safe'),
            ('effect', "hello\nbye\n", 'safe'),
            ('order', "2\n", 'safe'),
            ('automatic', "5\n", 'safe'),
            ('slot', "stale\n", 'safe'),
            ('inside', "9\n", 'safe'),
            ('shadow', "2\n3\n", 'safe'),
            ('shadowouter', "8\n", 'safe'),
            ('stage', "ok\n", 'safe'),
            ('cond', "3\n", 'safe'),
            ('select', "7\n", 'safe'),
            ('block', "1\n", 'safe'),
            ('scnested', "3\n4\n1\n", 'safe'),
            ('scswap', "3 2\n2 3\n", 'safe'),
            ('scforward', "9\n", 'safe'),
            ('scslot', "2\n12\n", 'safe'),
            ('scimmutable', "6\n2\n", 'safe'),
            ('scloop', "1\n2\n3\n", 'undetermined'),
            ('sccaseinner', "7\n6\n", 'safe'),
            ('scdefer', "4\n1\n", 'safe'),
            ('scmasking', "4\n2\n", 'safe'),
            ('sclocked', "4\n1\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('notice-' + key, expected, (verdict,))

    def test_stopping_errors(self):
        self.check_slice_edits('static-', (
            ('before', "unreachable()", "unreachable(1)",
             "Too many arguments for 'unreachable', expected 0, got 1", ")"),
            ('before', "n+2", "unreachable()",
             "A switch expression with only nonreturning arms requires an ex", "switch n {case 1:unreachable()\ncase: unreachable()}"),
            ('returnpack', "panic(\"no\")", "panic()",
             "Parameter 'message' of type 'string' is missing in procedure c", "panic()"),
            ('returnpack', "7,\"ok\"", "7",
             "Every switch value arm must return 2 results", "7"),
            ('shadowed', "->int{return 7}", "{}",
             "'unreachable()' call does not return a value and cannot be use", "unreachable()"),
            ('capture', "panic(\"wrong order\")", "unreachable(n)",
             "Too many arguments for 'unreachable', expected 0, got 1", ")"),
        ))

    def test_stopping_arms(self):
        base = self.directory
        for key, expected, verdict in (
            ('returnpack', "7 ok\n", 'safe'),
            ('before', "5\n", 'safe'),
            ('contextless', "12\n", 'safe'),
            ('nestedstop', "3\n", 'safe'),
            ('shadowed', "7\n", 'safe'),
            ('capture', "[5, 4] 1\n", 'undetermined'),
            ('stopskip', "3\n", 'undetermined'),
            ('stopfirst', "3 4\n", 'safe'),
            ('lastarm', "7\n", 'safe'),
            ('defaultarm', "7\n", 'safe'),
            ('oncearm', "2 3 3\n", 'safe'),
            ('armdefer', "6\n9\n", 'safe'),
            ('integerarm', "8 11\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('static-' + key, expected, (verdict,))

    def test_static_siblings(self):
        self.check_package('static-siblings', '7 8 6 21\n', ('undetermined',))

    def test_static_group_errors(self):
        self.check_slice_edits('static-', (
            ('pair', "7,\"seven\"", "7",
             "Every switch value arm must return 2 results", "7"),
            ('pair', "7,\"seven\"", "7,8,9",
             "Every switch value arm must return 2 results", "7,8,9"),
            ('pair', "7,\"seven\"", "7,",
             "expected an operand", "case"),
            ('pair', "7,\"seven\"", "break",
             "Syntax Error: Only declarations are allowed at file scope, g", "#switch {case true: break\ncase: missing,missing}"),
            ('pair', "missing,missing", "break",
             "Syntax Error: Only declarations are allowed at file scope, g", "#switch {case true: 7,\"seven\"\ncase: break}"),
            ('pair', "missing,missing", "",
             "expected an operand", "}"),
            ('pair', "7,\"seven\"", "n:=3; n,4",
             "A switch expression arm contains only result expressions or ", ":"),
            ('pair', "case: missing,missing", "case true: 1,2",
             "A switch expression requires a default arm.", "#switch {case true: 7,\"seven\"\ncase true: 1,2}"),
            ('pair', "A,B ::", "A,A ::",
             "Redeclaration of 'A' in this scope", "A"),
            ('pair', "true", "missing",
             "Undeclared name: missing", "missing"),
            ('pair', "true", "false",
             "Undeclared name: missing", "missing"),
            ('pkgblank', "7, 9", "missing,9",
             "Undeclared name: missing", "missing"),
            ('bothblank', "3, 4", "1, missing",
             "Undeclared name: missing", "missing"),
            ('depends', "B+3,5", "B+3,missing",
             "Invalid declaration value 'B + 3'", "B+3"),
            ('localref', "B+1,7", "B+1,missing",
             "Invalid declaration value 'B + 1'", "B+1"),
            ('localref', "A,B ::", "A,A ::",
             "Redeclaration of 'A' in this scope", "A"),
            ('typecase', "4,5", "128,5",
             "Cannot convert numeric value '128' from 'A' to 'i8' from 'un", "A"),
            ('order', "3,4", "3",
             "Every switch value arm must return 2 results", "3"),
            ('mask', "7,8", "7,missing",
             "Undeclared name: missing", "missing"),
            ('mark', "true: 3", "true: false",
             "Invalid compile-time switch cases.", "#switch {case true: false\n    case:8}"),
            ('skip', "a,b=#", "a,b:=#",
             "break in a switch expression requires an ordinary = assignme", "#switch {case true:break\n    case: missing}"),
            ('reassign', "b,a", "b",
             "Every switch value arm must return 2 results", "b"),
            ('returns', "case: missing", "case: break",
             "break in a switch expression requires an ordinary = assignme", "#switch {case true: (7 if b else 9),\"yes\"\ncase: break}"),
            ('active', "case 1:", "case 1: 4, false\ncase 1:",
             "Duplicate constant switch case.", "#switch 1 {case 1: 4, false\ncase 1: 2, true\ncase: 3, false}"),
            ('effects', "next(&n),next(&n),next(&n)", "next(&n),next(&n)",
             "Every switch value arm must return 3 results", "next(&n),next(&n)"),
        ))

    def test_static_results(self):
        base = self.directory
        for key, expected, verdict in (
            ('pair', "7 seven\n", 'safe'),
            ('active', "2 true\n", 'safe'),
            ('three', "4 i true\n", 'safe'),
            ('forward', "1 value\n", 'safe'),
            ('after', "5 6 11\n", 'safe'),
            ('unselected', "4 5\n", 'safe'),
            ('simple', "3 4\n", 'safe'),
            ('cond', "5 6\n", 'safe'),
            ('self', "5 5\n", 'safe'),
            ('local', "3 three\n", 'undetermined'),
            ('typecase', "4 5\n", 'safe'),
            ('label', "4 5\n", 'safe'),
            ('calc', "30 11\n", 'safe'),
            ('reverse', "5 5\n", 'safe'),
            ('depends', "8 5\n", 'safe'),
            ('plain', "5 5\n", 'safe'),
            ('external', "5 7\n", 'safe'),
            ('wrapped', "1 2\n", 'undetermined'),
            ('third', "1 2\n", 'safe'),
            ('mixed', "3 8\n", 'undetermined'),
            ('plainforward', "5 5\n", 'safe'),
            ('swap', "2 1\n", 'undetermined'),
            ('skip', "1 2\n", 'undetermined'),
            ('visit', "[1, 2] 1\n", 'undetermined'),
            ('mark', "[3, 2] 1\n", 'undetermined'),
            ('returns', "7 yes\n", 'undetermined'),
            ('localref', "8 7\n", 'undetermined'),
            ('order', "3 4\n", 'undetermined'),
            ('localshadow', "4 4\n", 'undetermined'),
            ('mask', "7\n", 'undetermined'),
            ('maskass', "7\n", 'undetermined'),
            ('field', "b\n", 'undetermined'),
            ('packs', "7 yes\n", 'undetermined'),
            ('lshadow', "7 7\n", 'undetermined'),
            ('chain', "15 7 8 6 36\n", 'safe'),
            ('chained', "7 9 2 3\n", 'undetermined'),
            ('localblank', "9\n", 'undetermined'),
            ('localforward', "17 9 8\n", 'undetermined'),
            ('staged', "19 1\n", 'undetermined'),
            ('double', "[1, 2] 2\n", 'undetermined'),
            ('each', "[8, 9] 2\n", 'undetermined'),
            ('outer', "3 4\n", 'undetermined'),
            ('dropped', "18 9\n", 'safe'),
            ('bothblank', "9\n", 'safe'),
            ('reassign', "4 3\n", 'undetermined'),
            ('effects', "1 3 3\n", 'undetermined'),
            ('declared', "3 true\n", 'undetermined'),
            ('pkgblank', "9\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('static-' + key, expected, (verdict,))

    def test_enum_identity(self):
        base = self.directory
        for key, expected, verdict in (
            ('argument', "special ordinary\n", 'safe'),
            ('badcast', "%!(BAD ENUM VALUE=3) 3\n", 'safe'),
            ('binding', "zero active 9\n", 'safe'),
            ('casted', "special true\n", 'safe'),
            ('comparison', "true true true\n", 'safe'),
            ('duplicate', "one 1\n", 'safe'),
            ('identity', "special ordinary 2 true\n", 'safe'),
            ('numeric', "active true 10\n", 'undetermined'),
            ('qualified', "true false last ordinary\n", 'undetermined'),
            ('reassign', "last\n", 'safe'),
            ('refvalue', "four 2\n", 'safe'),
            ('typed', "-2 13 -3 first\n", 'safe'),
            ('zero', "ordinary 0\n", 'safe'),
            ('zerov', "%!(BAD ENUM VALUE=0) 0 %!(BAD ENUM VALUE=8)\n", 'safe'),
            ('aliasreset', "4 a\n", 'safe'),
            ('reset', "h low\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('enum-' + key, expected, (verdict,))

    def test_enum_values(self):
        base = self.directory
        for key, expected, verdict in (
            ('addpair', "special\n", 'safe'),
            ('argleft', "true true\n", 'safe'),
            ('bool', "special\n", 'safe'),
            ('cond', "special\n", 'safe'),
            ('constval', "4 7 11\n", 'safe'),
            ('conv', "1\n", 'safe'),
            ('default', "special last\n", 'safe'),
            ('doubled', "special false\n", 'undetermined'),
            ('enum32', "two\n", 'safe'),
            ('float', "special\n", 'safe'),
            ('generic', "special true\n", 'undetermined'),
            ('namecount', "2 0\n", 'safe'),
            ('neg', "%!(BAD ENUM VALUE=-1)\n", 'safe'),
            ('pure', "special\n", 'safe'),
            ('stage', "special\n", 'undetermined'),
            ('step', "%!(BAD ENUM VALUE=19) 19\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('enum-' + key, expected, (verdict,))

    def test_enum_selectors(self):
        base = self.directory
        for key, expected, verdict in (
            ('cover', "2\n", 'safe'),
            ('dupswitch', "1\n", 'safe'),
            ('res', "7\n", 'safe'),
            ('srange', "2\n", 'safe'),
            ('counted', "5 1\n", 'safe'),
            ('default2', "9\n", 'safe'),
            ('defaulted', "11\n", 'safe'),
            ('dynamic', "1\n", 'safe'),
            ('part', "9\n", 'safe'),
            ('presult', "9\n", 'safe'),
            ('ranged', "7\n", 'safe'),
            ('signed', "2\n", 'safe'),
            ('single', "1\n", 'safe'),
            ('unused', "after\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('enum-' + key, expected, (verdict,))

    def test_enum_records(self):
        base = self.directory
        for key, expected, verdict in (
            ('projection', "1 45 ordinary\n", 'safe'),
            ('type', "true true true\n", 'undetermined'),
            ('display', "Record{side = 1, angle = 45, kind = \"special\"}\n", 'safe'),
            ('empty', "Record{side = 0, angle = 0, kind = \"ordinary\"}\n", 'safe'),
            ('replace', "Record{side = 3, angle = 60, kind = \"special\"}\n", 'safe'),
            ('skip', "Record{side = 1, angle = 45, kind = \"ordinary\"}\n", 'safe'),
            ('take', "Record{side = 3, angle = 60, kind = \"special\"}\n", 'safe'),
            ('flip', "Record{side = 45, angle = 1, kind = \"last\"}\n", 'safe'),
            ('compound', "Record{side = 3, angle = 43, kind = \"special\"}\n", 'safe'),
            ('compare', "true true true\n", 'safe'),
            ('partialfields', "Record{side = 0, angle = 0, kind = \"special\"}\n", 'safe'),
            ('reordered', "Record{side = 7, angle = 2.5, kind = \"last\"}\n", 'safe'),
            ('copy', "ordinary special 20 45\n", 'safe'),
            ('immutable', "45 ordinary\n", 'safe'),
            ('helper', "Record{side = 2, angle = 47, kind = \"last\"}\n", 'safe'),
            ('relayed', "special\n", 'safe'),
            ('nested', "last 3.5\n", 'safe'),
            ('packed', "Row{yes = true, tag = \"active\", amount = -3, total = 9}\n", 'safe'),
            ('padded', "Row{hint = 18, mode = \"low\", flag = true, weight = 4.25}\n", 'safe'),
            ('duration', "1µs 4\n", 'safe'),
            ('bigname', "true false\n", 'safe'),
            ('aliasrecord', "ordinary special true\n", 'undetermined'),
            ('fhalf', "0.5 1.5 2.5\n", 'undetermined'),
            ('large', "55340232221128654851 -3 10.5\n", 'undetermined'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('enum-' + key, expected, (verdict,))

    def test_live_promoted_receiver(self):
        source = """package main
import "core:fmt"
Leaf :: struct { data: [2]int }
Branch :: struct { using leaf: ^Leaf }
Tree :: struct { using node: Branch }
main :: proc() {
    a := Leaf{{2, 3}}
    b := Leaf{{5, 7}}
    c := Leaf{{11, 13}}
    t := Tree{Branch{&a}}
    p := &t
    using p
    data[-1] += 10
    saved := &data[-1]
    t.node.leaf = &b
    data[-1] += 20
    next := Tree{Branch{&c}}
    p = &next
    data[-1] += 30
    saved^ += 1
    { data := 41; fmt.println(data) }
    fmt.println(a.data[1], b.data[1], c.data[1], t.data[-1])
}
"""
        # Spell out both the embedding and the index independently in Odin.
        native = source.replace('    using p\n', '').replace('t.data[-1]', 't.node.leaf.data[1]')
        native = native.replace('data[-1]', 'p.node.leaf.data[1]')
        self.check_native_pair(source, native, '41\n14 27 43 27\n')

    def test_promoted_collision_before_use(self):
        source = """package main
First :: struct { data: int }
Second :: struct { data: int }
Both :: struct { using a: First, using b: Second }
main :: proc() { _ = Both{} }
"""
        self.check_rejected_pair(source, "'data' is already declared")

    def test_enum_using(self):
        base = self.directory
        for key, expected, verdict in (
            ('address', "Pair{x = 2, y = 3}\n", 'safe'),
            ('aliased', "Pair{x = 5, y = 3}\n", 'safe'),
            ('byconst', "3\n", 'safe'),
            ('byvalue', "3 90 last\n", 'safe'),
            ('delayed', "Pair{x = 8, y = 1}\n", 'undetermined'),
            ('early', "Pair{x = 5, y = 6}\n", 'safe'),
            ('enumset', "2\n", 'safe'),
            ('explicits', "Record{side = 1, angle = 45, kind = \"ordinary\"}\nRecord{side = 2, angle = 20, kind = \"last\"}\n", 'safe'),
            ('explicitstar', "Pair{x = 3, y = 2}\n", 'safe'),
            ('inner', "Pair{x = 7, y = 8}\n", 'safe'),
            ('pointer', "Pair{x = 3, y = 2}\n", 'safe'),
            ('promoted', "Record{side = 1, angle = 45, kind = \"ordinary\"}\nRecord{side = 3, angle = 60, kind = \"special\"}\n", 'safe'),
            ('promotion', "Record{side = 1, angle = 45, kind = \"ordinary\"}\nRecord{side = 9, angle = 47, kind = \"last\"}\n", 'safe'),
            ('relay', "Pair{x = 8, y = 3}\n", 'safe'),
            ('replaced', "Record{side = 1, angle = 45, kind = \"ordinary\"}\nRecord{side = 8, angle = 32, kind = \"last\"}\n", 'safe'),
            ('self', "Pair{x = 3, y = 2}\n", 'safe'),
            ('two', "3 true\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('enum-' + key, expected, (verdict,))

    def test_enum_extra(self):
        base = self.directory
        for key, expected, verdict in (
            ('array', "last ordinary\n", 'safe'),
            ('cast32', "special\n", 'safe'),
            ('aliasprint', "R{k = \"foo\", bad = %!(BAD ENUM VALUE=7)}\n", 'safe'),
            ('durationrec', "R{value = 2µs, flag = true}\n", 'safe'),
            ('genericrec', "last\n", 'undetermined'),
            ('localenum', "waiting\n", 'safe'),
            ('localrec', "R{mode = \"last\", x = 4}\n", 'safe'),
            ('mixed', "Name{name = \"ok\", row = Record{side = 1, angle = 45, kind = \"last\"}}\n", 'undetermined'),
            ('packageconstant', "special true\n", 'safe'),
            ('typedconstant', "special true\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('enum-' + key, expected, (verdict,))

    def test_enum_rejections(self):
        self.check_slice_edits('enum-', (
            ('identity', "ordinary, special, last", "ordinary, special, ordinary",
             "'ordinary' is already declared in this enumeration", "ordinary"),
            ('typed', "high = 12", "high = 32768",
             "Cannot convert numeric value '32768'", "32768"),
            ('typed', "i16 {low = -3, first, high = 12, next}", "u8 {low = 0, first, high = 255, next}",
             "overflows base type", "next"),
            ('typed', "enum i16", "enum f32",
             "Base type for enumeration must be an integer", "enum f32 {low = -3, first, high = 12, next"),
            ('typed', "low = -3", "low = first",
             "Undeclared name: first", "first"),
            ('identity', "k : Kind = .special", "k := .special",
             "Cannot determine type for implicit selector expression '.special'", "special"),
            ('identity', "k : Kind = .special", "k : Kind = .missing",
             "Undeclared name 'missing' for type 'Kind'", "missing"),
            ('identity', "Kind.ordinary", "Kind.absent",
             "Type 'Kind' has no field 'absent'", "Kind"),
            ('identity', "k : Kind = .special", "k : Kind = 1",
             "Cannot convert untyped value '1' to 'Kind'", "1"),
            ('reassign', "x = .last", "x = 1",
             "Cannot convert untyped value '1' to 'Kind'", "1"),
            ('argument', "flip(.ordinary)", "flip(1)",
             "Cannot convert untyped value '1' to 'Kind'", "1"),
            ('argument', "return .special", "return 1",
             "Cannot convert untyped value '1' to 'Kind'", "1"),
            ('default', "Kind = .special", "Kind = .missing",
             "Undeclared name 'missing' for type 'Kind'", "missing"),
            ('aliasrecord', ".ordinary,.special", ".ordinary,Kind.special",
             "Cannot assign value 'Kind.special' of type 'Kind' to 'Other' in a structure literal", "Kind.special"),
            ('aliasrecord', "p.left,p.right", "p.left==p.right,p.right",
             "Cannot compare expression. Mismatched types 'Kind' and 'Other'.", "p.left==p.right"),
            ('res', "case .ordinary,.special", "case .ordinary",
             "Unhandled switch case: special", "switch x {case .ordinary: 4\n    case .last: 7}"),
            ('res', "case .last: 7", "case .special: 7",
             "Unhandled switch case: last", "switch x {case .ordinary,.special: 4\n    case .special: 7}"),
            ('res', "case .ordinary,.special: 4", "case .ordinary,.special: bad_name",
             "Undeclared name: bad_name", "bad_name"),
            ('defaulted', "case .ordinary,.special", "case .ordinary",
             "Unhandled switch case: special", "switch x {case .ordinary: 1\n    case .last: 9\n    case: 11}"),
            ('dupswitch', "case .c:", "case .b,.c:",
             "Duplicate case '.b'", "b"),
            ('presult', "case: 9", "case .last: 9",
             "A #partial switch expression requires a default arm.", "#partial switch x {case .ordinary: 1\n    case .last: 9}"),
            ('part', "#partial switch", "switch",
             "Unhandled switch cases:", "switch x {case .ordi"),
            ('immutable', "fmt.println", "r.kind = .last; fmt.println",
             "Cannot write immutable storage 'r'", "r.kind"),
            ('byvalue', "return side", "side = 1; return side",
             "Cannot assign to 'side'", "side"),
            ('self', "using p:^Pair", "using p:Pair",
             "Cannot assign to 'x'", "x"),
            ('self', "using p:^Pair", "using p:^Pair, x:int = 0",
             "Namespace collision while 'using' procedure argument 'p' of: x", "p"),
            ('pointer', "p:=Pair", "p:>Pair",
             "Cannot take a mutable address of immutable storage 'p'", "&p"),
            ('pointer', "fmt.println(p)", "p^.x=1; fmt.println(p)",
             "Cannot dereference 'p' of type 'Pair'", "p"),
            ('compound', "r.angle-=2", "r.angle-=r.side",
             "Mismatched types", "-="),
            ('compound', "r.kind+=Kind.special", "r.kind+=.missing",
             "Undeclared name 'missing' for type 'Kind'", "missing"),
        ))

    def test_enum_implicit_signed_boundary(self):
        # Keep this Odin discrepancy separate from the rejected cases.
        # The member constant and its stored value do not agree.
        src = (FIXTURES / 'enum-typed/main.thor').read_text()
        text = src.replace('high = 12', 'high = 32767').replace('= .first', '= .next')
        (self.directory / 'main.thor').write_text(text)
        result = self.run_command(THOR, 'run')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, '-32768 32768 -3 %!(BAD ENUM VALUE=-32768)\n')

    def test_enum_member_layout(self):
        # The declaration order breaks ties for duplicate numeric codes.
        # An explicit initializer can reset the next implicit value.
        program = """package main
import "core:fmt"
Mode :: enum i16 {low = -3, first, high = 12, next}
Id :: enum u8 {first = 255, reset = 0, one, also = 1, two}
main :: proc() {
    selected : Mode = .first
    missing : Mode
    fmt.println(int(selected), int(Mode.next), i16(Mode.low), selected)
    fmt.println(Id.also, int(Id.two), Id.first, Id.reset)
    fmt.println(missing, Mode(8))
}
"""
        expected = ("-2 13 -3 first\none 2 first reset\n"
                    "%!(BAD ENUM VALUE=0) %!(BAD ENUM VALUE=8)\n")
        source = self.directory / 'main.thor'
        native = self.directory / 'reference.odin'
        # Keep the reference out of the package used by Thor.
        native.write_text(program, encoding='utf8')
        for flags in PROFILES:
            with self.subTest(native=flags):
                response = self.run_command('odin', 'run', native, '-file', *flags)
                self.assertEqual(response.returncode, 0, response.stderr)
                self.assertEqual(response.stdout, expected)
        native.unlink()
        source.write_text(program, encoding='utf8')
        for flags in PROFILES:
            with self.subTest(thor=flags):
                response = self.run_command(THOR, 'run', *flags)
                self.assertEqual(response.returncode, 0, response.stderr)
                self.assertEqual(response.stdout, expected)
        for old, new, detail in (
                ('reset = 0', 'reset', 'overflows base type'),
                ('reset = 0', 'reset = -1', 'Cannot convert numeric value'),
                ('also = 1', 'one = 1', 'already declared in this enumeration'),
                (': Mode = .first', ': Mode = 1', 'Cannot convert untyped value'),
                (': Mode = .first', ':= .first', 'Cannot determine type')):
            changed = program.replace(old, new)
            self.assertNotEqual(changed, program)
            source.write_text(changed, encoding='utf8')
            line = program[:program.index(old)].count('\n') + 1
            for action in ('build', 'run', 'vet'):
                with self.subTest(change=new, action=action):
                    bad = self.run_command(THOR, action)
                    self.assertNotEqual(bad.returncode, 0)
                    self.assertIn(detail, bad.stderr)
                    self.assertIn(f'main.thor({line}:', bad.stderr)

    def test_nominal_boundaries(self):
        base = self.directory
        for key, expected, verdict in (
            ('files', '15ns true 2\n', 'undetermined'),
            ('addtyped', '0\n', 'safe'),
            ('typedneg', '255\n', 'safe'),
            ('floats', '0\n', 'safe'),
            ('round', '0\n', 'safe'),
            ('divint', '-3 2\n', 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('nominal-' + key, expected, (verdict,))
        self.directory = base
        self.check_slice_edits('nominal-', (
            ('addtyped', 'v+1', 'D(255)+1', "cannot be represented by 'D'", 'D(255)+1'),
            ('addtyped', 'v+1', 'u8(255)+1', "cannot be represented by 'u8'", 'u8(255)+1'),
            ('addtyped', 'v+1', 'D(128)*2', "cannot be represented by 'D'", 'D(128)*2'),
            ('addtyped', 'v+1', 'u8(i16(300))', "Cannot cast", 'i16(300)'),
            ('addtyped', 'v:=D(255)', 'v :: D(255)', "cannot be represented by 'D'", 'v+1'),
            ('typedneg', '-v', '-D(1)', 'unsigned constant cannot be negated', '-'),
            ('typedneg', 'D(1)', 'D(1.5)', 'Cannot cast', '1.5'),
        ))

    def test_nominal_rejections(self):
        self.check_slice_edits('nominal-', (
            ('angle', "add(v, 2.25)", "add(v, f64(2.25))",
             "Cannot assign value 'f64(2.25)' of type 'f64' to 'Angle' in a procedure argument", "f64(2.25)"),
            ('alias', "show(Distance(5))", "show(int(5))",
             "Cannot assign value 'int(5)' of type 'int' to 'Distance' in a procedure argument", "int(5)"),
            ('alias', "return t * 3", "return int(t) * 3",
             "Cannot assign value 'int(t) * 3' of type 'int' to 'Distance' in return statement", "int(t) * 3"),
            ('integer', "A(y) - x", "y - x",
             "Mismatched types in binary expression 'y - x' : 'B' vs 'A'", "-"),
            ('same', "x == Feet(y)", "x == y",
             "Cannot compare expression. Mismatched types 'Feet' and 'Yards'.", "x == y"),
            ('diff', "a := Length(8)", "a:Length = Other(8)",
             "Cannot assign value 'Other(8)' of type 'Other' to 'Meter' in a variable declaration", "Other(8)"),
            ('arr', "Meter(6)", "Other(6)",
             "Cannot assign value 'Other(6)' of type 'Other' to 'Meter' in an array literal", "Other(6)"),
            ('reassign', "x = 4", "x = Other(4)",
             "Cannot assign value 'Other(4)' of type 'Other' to 'Meter' in assignment", "Other(4)"),
            ('reassign', "x := Meter(3)", "x :> Meter(3)",
             "Cannot write immutable storage 'x'", "x"),
            ('timed', "seconds(duration)", "seconds(i64(duration))",
             "Cannot assign value 'i64(duration)' of type 'i64' to 'Duration' in a procedure argument", "i64(duration)"),
            ('direct', "duration_seconds(Second)", "duration_seconds(i64(1))",
             "Cannot assign value 'i64(1)' of type 'i64' to 'Duration' in a procedure argument", "i64(1)"),
            ('unitsalias', "t.duration_seconds(x)", "t.duration_seconds(y)",
             "Cannot assign value 'y' of type 'Second' to 'Duration' in a procedure argument", "y"),
            ('shadowing', "t.duration_seconds(t.Duration(x))", "t.duration_seconds(x)",
             "Cannot assign value 'x' of type 'Duration (package main)' to 'Duration (package time)' in a procedure argument", "x"),
            ('ticker', "v := t.Duration", "t := 1\n    v := t.Duration",
             "'t' of type 'int' has no field 'Duration'", "t.Duration"),
            ('direct', "Duration, Second, duration_seconds", "Duration, duration_seconds",
             "Undeclared name: Second", "Second"),
            ('timed', "duration := time.Second", "duration := time.Unknown",
             "'Unknown' is not declared by 'time'", "time.Unknown"),
            ('units', "time.Second,", "time.Duration(),",
             "Missing argument in conversion to 'Duration'", "time.Duration()"),
            ('genericf', "D(1.5)", "D(1.5,1.25)",
             "Too many arguments in conversion to 'D'", "D(1.5,1.25)"),
            ('directw', "i32(-5)", "i32(3000000000)",
             "Cannot cast '3000000000' as 'i32' from 'untyped integer'", "3000000000"),
            ('small', "N(255)", "N(256)",
             "Cannot cast '256' as 'N' from 'untyped integer'", "256"),
            ('alias', "Alias :: Distance", "Alias :: Other\nOther :: Alias",
             "Illegal declaration cycle of `Alias`", "Alias"),
            ('alias', "Distance :: distinct int", "Distance :: distinct int\nDistance :: distinct f64",
             "Redeclaration of 'Distance' in this scope", "Distance"),
            ('phase', "x=v", "x=Other(7)",
             "Cannot assign value 'Other(7)' of type 'Other' to 'Meter' in assignment", "Other(7)"),
            ('swap', "a,b=b,a", "a,b=Other(b),a",
             "Cannot assign value 'Other(b)' of type 'Other' to 'Meter' in assignment", "Other(b)"),
            ('stagen', "step(12)", "step(i64(12))",
             "Cannot assign value 'i64(12)' of type 'i64' to 'Day' in a procedure argument", "i64(12)"),
            ('named', "return x+3", "return Other(x)",
             "Cannot assign value 'Other(x)' of type 'Other' to 'Meter' in return statement", "Other(x)"),
            ('aliasgen', "make_value(Meter,2)", "make_value(Meter,Other(2))",
             "fn safety: this generic specialization has no checked ownership/lifetime proof", "fn($T:typeid, n:int)->T { return T(n) }"),
            ('nested', "return d + 2", "return d + Other(2)",
             "Mismatched types in binary expression 'd + Other(2)' : 'Meter' vs 'Other'", "+"),
        ))
        # Native analysis currently stops before Odin can give the
        # underlying argument or name error on these two edits.
        self.check_slice_edits('nominal-', (
            ('timed', "return time.duration_seconds(value)", "return time.duration_seconds(i64(value))",
             "Compiler analysis limitation: unresolved pure call specialization remains unresolved for this program", "time.duration_seconds(i64(value))"),
            ('timed', "import \"core:time\"", "import tm \"core:time\"",
             "Compiler analysis limitation: unresolved native generic slice branch specialization remains unresolved for this program", "value"),
        ), expected_exit=3)

    def test_nominal_identity(self):
        base = self.directory
        for key, expected, verdict in (
            ('angle', "true 1.5\n", 'safe'),
            ('alias', "6 15\n", 'safe'),
            ('width', "10 true -8\n", 'safe'),
            ('same', "true\n", 'safe'),
            ('integer', "3\n", 'safe'),
            ('assoc', "4 2\n", 'undetermined'),
            # The checked SDK call in nominal-timed is tested by test_finite_checked_sdk.
            ('ticker', "-0.5 60000000000\n", 'undetermined'),
            ('direct', "1 2\n", 'undetermined'),
            ('units', "1s 9223372036854775807 -1e-09\n", 'undetermined'),
            ('negative', "true -1 -1\n", 'undetermined'),
            ('bool', "true false\n", 'safe'),
            ('diff', "true false false\n", 'undetermined'),
            ('nested', "6\n", 'safe'),
            ('lhs', "11 true -8 16 2 2\n", 'safe'),
            ('arr', "8 true\n", 'undetermined'),
            ('generic', "1 2 2\n", 'undetermined'),
            ('aliasgen', "2 4\n", 'undetermined'),
            ('aliascast', "4 true\n", 'undetermined'),
            ('default', "2.5 1\n", 'safe'),
            ('genericf', "2.25\n", 'undetermined'),
            ('blank', "0 true\n", 'undetermined'),
            ('named', "7\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('nominal-' + key, expected, (verdict,))

    def test_nominal_time(self):
        base = self.directory
        for key, expected, verdict in (
            ('bypass', "4 true\n", 'undetermined'),
            ('staged', "4\n", 'undetermined'),
            ('reassign', "4\n", 'safe'),
            ('explicit', "2.75 true\n", 'undetermined'),
            ('castint', "2 2 2\n", 'safe'),
            ('enumflags', "true false true\n", 'safe'),
            ('minmax', "-2562047h47m16.854775808s 2562047h47m16.854775807s\n", 'undetermined'),
            ('minute', "1ns 1µs 1ms 1s 1m0s 1h0m0s\n", 'undetermined'),
            ('fraction', "1.25µs -1.25ms 1h0m5.000000012s 0s\n", 'safe'),
            ('rounded', "true true\n", 'undetermined'),
            ('late', "false false\n", 'undetermined'),
            ('cast', "true false true\n", 'undetermined'),
            ('unitsalias', "1m0s 60000000000 60\n", 'undetermined'),
            ('shadowing', "false true\n", 'undetermined'),
            ('twice', "1 1\n", 'undetermined'),
            ('durationg', "1m0s 1\n", 'undetermined'),
            ('dec', "2.5 0.4 -5 5\n", 'safe'),
            ('clockzero', "0s\n", 'safe'),
            ('base', "-2 -1 -21\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('nominal-' + key, expected, (verdict,))

    def test_nominal_storage(self):
        base = self.directory
        for key, expected, verdict in (
            ('swap', "5 3\n", 'safe'),
            ('mutate', "1 true\n", 'undetermined'),
            ('float', "9 true\n", 'undetermined'),
            ('stagef', "3.5 true\n", 'undetermined'),
            ('stagen', "13 true\n", 'undetermined'),
            ('stageglobal', "8 true\n", 'undetermined'),
            ('stagetime', "2s true\n", 'undetermined'),
            ('slice', "999.000001ms 999000001\n", 'undetermined'),
            ('combo', "3 4\n", 'undetermined'),
            ('latechange', "5\n", 'undetermined'),
            ('phase', "3\n", 'safe'),
            ('wide', "55340232221128654851\n", 'undetermined'),
            ('small', "1\n", 'safe'),
            ('rounded16', "2.25\n", 'undetermined'),
            ('negzero', "-0\n", 'safe'),
            ('flag', "true\n", 'safe'),
            ('directf', "4\n", 'safe'),
            ('directw', "-10\n", 'safe'),
            ('temporal', "59m59s\n", 'undetermined'),
            ('separate', "5 4\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('nominal-' + key, expected, (verdict,))

    def test_lexical_instances(self):
        base = self.directory
        for key, expected, verdict in (
            ('cap', "9\n", 'safe'),
            ('choose', "1 2\n", 'undetermined'),
            ('const', "10\n", 'safe'),
            ('forward', "5\n", 'safe'),
            ('generic', "4 true\n", 'undetermined'),
            ('inner', "6\n", 'safe'),
            ('later', "10\n", 'safe'),
            ('local', "5\n", 'safe'),
            ('nested', "2\n", 'safe'),
            ('recur', "24\n", 'undetermined'),
            ('same', "7\n", 'safe'),
            ('sibling', "7\n", 'safe'),
            ('stage', "5 8\n", 'undetermined'),
            ('callback', "4 7\n", 'undetermined'),
            ('callbackalias', "12\n", 'safe'),
            ('callsboth', "3 9\n", 'undetermined'),
            ('capreal', "5 10\n", 'safe'),
            ('childexplicit', "1 true\n", 'undetermined'),
            ('childgeneric', "10 16\n", 'undetermined'),
            ('childstage', "10 16\n", 'undetermined'),
            ('compound', "12\n", 'safe'),
            ('enumcap', "1 2\n", 'undetermined'),
            ('localhost', "9\n", 'undetermined'),
            ('mixedcap', "7 7 11\n", 'undetermined'),
            ('mutcallback', "-5 -32\n", 'undetermined'),
            ('mutual', "true true\n", 'undetermined'),
            ('negative', "-9223372036854775808 9223372036854774784\n", 'safe'),
            ('packagehost', "4 7\n", 'safe'),
            ('precision', "-4 7\n", 'safe'),
            ('shaden', "5 2\n", 'safe'),
            ('signed', "-3 4 0 0\n", 'safe'),
            ('twolevels', "10 16\n", 'undetermined'),
            ('width', "16777216 16777217 16777220\n", 'safe'),
            ('bridge', "5 8\n", 'undetermined'),
            ('collapsed', "8 3\n", 'safe'),
            ('defer', "2\n1\n", 'safe'),
            ('dispatch', "7 8 8\n", 'undetermined'),
            ('dynamic', "5 16777216\n", 'undetermined'),
            ('exact', "5\n", 'safe'),
            ('forwardalias', "7\n", 'safe'),
            ('keymatch', "-4 4\n", 'undetermined'),
            ('mainhost', "8\n", 'undetermined'),
            ('mutate', "2 2\n", 'safe'),
            ('onlylocal', "3 5\n", 'undetermined'),
            ('pair', "4 7\n", 'safe'),
            ('shadow', "9 4\n", 'safe'),
            ('siblings', "6 7\n", 'safe'),
            ('view', "7 2\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('nested-' + key, expected, (verdict,))

    def test_lexical_conversions(self):
        base = self.directory
        for key, expected, verdict in (
            ('scalar', "9 1.5 0.25\n", 'undetermined'),
            ('narrow', "7 254\n", 'undetermined'),
            ('multiple', "1.5 1.5\n", 'undetermined'),
            ('deeper', "1.5 8\n", 'undetermined'),
            ('boolean', "1 0 1 0\n", 'safe'),
            ('value', "1 0\n", 'safe'),
            ('counter', "1 1\n", 'safe'),
            ('condition', "false true true true\n", 'safe'),
            ('offset', "8\n", 'safe'),
            ('passed', "5 8\n", 'undetermined'),
            ('localbias', "7\n", 'safe'),
            ('truth', "false true\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('nested-' + key, expected, (verdict,))

    def test_captured_integer_comparison(self):
        # A captured constant must deliver both distinct instances.
        path = self.directory / 'main.thor'
        source = (FIXTURES / 'nested-bridge' / 'main.thor').read_text()
        pure = source.replace("add :: proc", "add :: fn")
        for text in (pure, pure.replace("#run add", "add")):
            path.write_text(text)
            for action in ('build', 'run', 'vet'):
                with self.subTest(host='#run' in text, action=action):
                    result = self.run_command(THOR, action, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 0, result.stderr)
                    if action == 'build':
                        exe = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
                        run = self.run_command(exe)
                        self.assertEqual(run.returncode, 0, run.stderr)
                        self.assertEqual(run.stdout, "5 8\n")
                    elif action == 'run':
                        self.assertEqual(result.stdout, "5 8\n")
                    else:
                        self.assertIn(json.loads(result.stderr)['memory_safety']['verdict'],
                                      ('safe', 'undetermined'))

    def test_lexical_calling_convention(self):
        base = self.directory
        for key, expected in (
            ('small', "1 [9, 2]\n"),
            ('large', "1 [9, 2, 3]\n"),
            ('largecopy', "5 [9, 2, 3]\n"),
            ('indirect', "1 1\n"),
            ('relay', "1 [9, 2, 3]\n"),
            ('buf', "[42] 3\n"),
            ('varbuf', "5 9\n"),
            ('dtype', "3 true\n"),
            ('recval', "3 true\n"),
            ('alias', "3 6\n"),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('nested-' + key, expected, ('undetermined',))

    def test_lexical_rejections(self):
        self.check_slice_edits('nested-', (
            ('local', "    plus :: proc(x:int) -> int {return x+1}",
             "    step := 3\n    plus :: proc(x:int) -> int {return x+step}",
             "Undeclared name: step", "step"),
            ('local', "    plus :: proc(x:int) -> int {return x+1}",
             "    step :> 3\n    plus :: proc(x:int) -> int {return x+step}",
             "Undeclared name: step", "step"),
            ('stage', "return N+n",
             "return value+n",
             "Undeclared name: value", "value"),
            ('generic', "return v",
             "return x",
             "Undeclared name: x", "x"),
            ('local', "    fmt.println(plus(4))",
             "    plus :: proc() -> int {return 0}\n    fmt.println(plus(4))",
             "Redeclaration of 'plus' in this scope", "plus"),
            ('local', "    fmt.println(plus(4))",
             "    fmt.println(plus(true))",
             "Cannot convert", "true"),
            ('local', "    fmt.println(plus(4))",
             "    fmt.println(plus())",
             "Parameter 'x' of type 'int' is missing in procedure call", "plus()"),
            ('local', "    fmt.println(plus(4))",
             "    fmt.println(plus(4,5))",
             "Too many arguments for 'plus', expected 1 arguments, got 2", "plus(4,5)"),
            ('local', "return x+1",
             "return false",
             "Cannot convert", "false"),
            ('forward', "return x+1",
             "return y+1",
             "Undeclared name: y", "y"),
            ('generic', "fmt.println(f(int,4),f(bool,true))",
             "fmt.println(g(2))",
             "Undeclared name: g", "g"),
            ('inner', "return g(n)",
             "return g(false)",
             "Cannot convert", "false"),
            ('sibling', "return g(x)+1",
             "return g(false)+1",
             "Cannot convert", "false"),
            ('const', "N :: 4",
             "N := 4",
             "Undeclared name: N", "N"),
            ('generic', "g :: proc(v:T)",
             "g :: proc(v:Z)",
             "Undeclared name: Z", "Z"),
            ('nested', "fmt.println(f(1))",
             "fmt.println(g(1))",
             "Undeclared name: g", "g"),
            ('stage', "return g(value)",
             "return g(false)",
             "Cannot convert", "false"),
            ('mixedcap', "return N + y",
             "return N + unknown",
             "Undeclared name: unknown", "unknown"),
            ('callback', "return x+N",
             "return false",
             "Cannot convert", "false"),
            ('signed', "return int(x)",
             "return int(x,x)",
             "Too many arguments in conversion to 'int'", "int(x,x)"),
            ('shaden', "return N+1",
             "return undeclared",
             "Undeclared name: undeclared", "undeclared"),
            ('local', "    fmt.println(plus(4))",
             "    _ = plus(4)\n    broken :: proc() -> int { return missing }",
             "Undeclared name: missing", "missing"),
            ('local', "    fmt.println(plus(4))",
             "    _ = plus(4)\n    broken :: proc() -> int { return false }",
             "Cannot convert", "false"),
            ('compound', "K :: 3",
             "K :: missing",
             "Invalid declaration value 'M + 2'", "M+2"),
        ))

    def test_type_argument_profiles(self):
        base = self.directory
        for key, expected, verdict in (
            ('basic', "4 true\n", 'safe'),
            ('trailing', "3 3\n", 'undetermined'),
            ('mixed', "true 4\n", 'undetermined'),
            ('pair', "3 false\n", 'undetermined'),
            ('bind', "9 false\n", 'safe'),
            ('forward', "false 12\n", 'safe'),
            ('run', "3 true\n", 'undetermined'),
            ('select', "9 true\n", 'safe'),
            ('condition', "9 false\n", 'safe'),
            ('callback', "9\n", 'safe'),
            ('scalar', "12 1.5 hello\n", 'undetermined'),
            ('alias', "8 5\n", 'undetermined'),
            ('defaulted', "5 9\n", 'undetermined'),
            ('recur', "7 true\n", 'safe'),
            ('fixed', "Pair{key = 4, flag = true}\n", 'undetermined'),
            ('zero', "0 false\n", 'safe'),
            ('tcast', "3 3\n", 'safe'),
            ('strings', "echo\n", 'undetermined'),
            ('staticmix', "10 7\n", 'undetermined'),
            ('puregroup', "2 false\n", 'safe'),
            ('unused', "9 5\n", 'safe'),
            ('slices', "3\n", 'undetermined'),
            ('simple', "7\n", 'undetermined'),
            ('namedOrder', "5\n2\n7\n", 'undetermined'),
            ('reorder', "5\n2\n5 2\n", 'undetermined'),
            ('join', "true true 9 4\n", 'undetermined'),
            ('shape', "1 4\n", 'undetermined'),
            ('inferred', "12 false\n", 'undetermined'),
            ('flag', "3 5 7\n", 'safe'),
            ('fraction', "1.5 0.125 -3 255\n", 'safe'),
            ('narrow', "true false false\n", 'undetermined'),
            ('tagged', "true 7 10\n", 'safe'),
            ('read', "4 2\n", 'undetermined'),
            ('owner', "value 4 value false\n", 'safe'),
            ('labels', "2\n3\n32 47\n", 'undetermined'),
            ('typedval', "2 5\n", 'undetermined'),
            ('typedlocal', "3 false -4\n", 'undetermined'),
            ('mixeddef', "7 7\n", 'undetermined'),
            ('binding', "right 12\n", 'undetermined'),
            ('shadowing', "true 9\n", 'safe'),
        ):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('witness-' + key, expected, (verdict,))

    def test_type_argument_rejections(self):
        self.check_slice_edits('witness-', (
            ('basic', "    fmt.println(pick(int,4),pick(bool,true))",
             "    fmt.println(pick(x=7))",
             "Type parameter 'T' is missing", "pick(x=7)"),
            ('basic', "    fmt.println(pick(int,4),pick(bool,true))",
             "    fmt.println(pick(T=int,x=5))",
             "not an expression but a type", "int"),
            ('basic', "    fmt.println(pick(int,4),pick(bool,true))",
             "    fmt.println(pick(int,true))",
             "Cannot convert", "true"),
            ('strings', "    fmt.println(pass(string,\"echo\"))",
             "    x := 6\n    fmt.println(pass(bool,x))",
             "Cannot assign value", "x"),
            ('strings', "    fmt.println(pass(string,\"echo\"))",
             "    fmt.println(pass(Missing,2))",
             "Undeclared name", "Missing"),
            ('basic', "pick :: fn($T: typeid, x: T) -> T { x }\nmain :: proc() {\n    fmt.println(pick(int,4),pick(bool,true))",
             "pick :: proc($T:typeid, $T:typeid, x:T)->T {return x}\nmain :: proc() {\n    fmt.println(pick(int,int,5))",
             "Redeclaration", "T"),
            ('strings', "    fmt.println(pass(string,\"echo\"))",
             "    n := 3\n    fmt.println(pass(n,2))",
             "Expected a type", "n"),
            ('basic', "    fmt.println(pick(int,4),pick(bool,true))",
             "    fmt.println(pick(int,4,6))",
             "Too many arguments", "pick(int,4,6)"),
            ('pair', "    x,y := pair(int,3,bool,false)",
             "    x,y:=pair(int,3,false)",
             "Expected a type", "false"),
            ('unused', "f :: proc($T:typeid, n:int)->int {return n+1}\nmain :: proc() {\n    fmt.println(f(bool,8),f(int,4))",
             "f :: proc($T:typeid)->int{return 4}\nmain :: proc() {\n    fmt.println(f())",
             "Type parameter 'T' is missing", "f()"),
            ('strings', "    fmt.println(pass(string,\"echo\"))",
             "    fmt.println(pass(x=3,int))",
             "Non-named parameter", "int"),
            ('staticmix', "f :: proc($T:typeid,x:T,$N:int) -> T { when N == 2 {return x+x} else {return x} }\nmain :: proc() {\n    fmt.println(f(int,5,2),f(int,7,1))",
             "f :: proc($T:typeid,x:T,$N:int) -> T {return x}\nmain :: proc() {\n    n := 3\n    fmt.println(f(bool,true,n))",
             "Expected a constant value", "n"),
            ('staticmix', "f :: proc($T:typeid,x:T,$N:int) -> T { when N == 2 {return x+x} else {return x} }\nmain :: proc() {\n    fmt.println(f(int,5,2),f(int,7,1))",
             "f :: proc($T:typeid,x:T,$N:int) -> T {return x}\nmain :: proc() {\n    fmt.println(f(bool,true,false))",
             "Cannot convert", "false"),
            ('callback', "    fmt.println(apply(int,7,inc))",
             "    fmt.println(apply(bool,false,inc))",
             "Cannot assign value", "inc"),
            ('condition', "choose :: fn($T:typeid, x:T) -> T { when T != bool { return x+1 } else { return !x } }\nmain :: proc() {\n    fmt.println(choose(int,8),choose(bool,true))",
             "f :: proc($T:typeid,x:T)->T {when T == int {return x+1} else {return 42}}\nmain :: proc() {\n    fmt.println(f(int,4), f(bool,false))",
             "Cannot convert", "42"),
            ('strings', "    fmt.println(pass(string,\"echo\"))",
             "    fmt.println(pass(int,x=7,x=5))",
             "Duplicate parameter", "x=5"),
            ('defaulted', "twice :: fn($T:typeid, x:T, y:T = 2) -> T { x+y }\nmain :: proc() {\n    fmt.println(twice(int,3),twice(int,4,5))",
             "f :: proc($T:typeid,x:T = 2)->T {return x}\nmain :: proc() {\n    fmt.println(f(bool))",
             "Cannot convert", "2"),
            ('strings', "pass :: proc($T: typeid, x: T) -> T { return x }\nmain :: proc() {\n    fmt.println(pass(string,\"echo\"))",
             "f :: fn($T:typeid,x:T)->T {return x}\nmain :: proc() {\n    fmt.println(f(string,\"A\"))",
             "cannot return borrowed storage", "T"),
            ('alias', "    fmt.println(pick(Number,8),pick(int,5))",
             "    Number:=3\n    fmt.println(pick(Number,5))",
             "Expected a type", "Number"),
        ))

    def test_receipt_profiles(self):
        base = self.directory
        for key, expected in {
            'alias': "id 7 id 7\n",
            'both': "Bag{nums = [0, 0], title = \"len 2\"}\n",
            'branch': "Box{label = \"yes 4\"}\n",
            'copy': "Box{label = \"id 4\"}\n",
            'empty': "Pair{first = \"a3\", second = \"\", count = 3}\n",
            'explicit': "Box{label = \"id 4\"}\n",
            'forward': "Box{label = \"id 5\"}\n",
            'frozen': "Box{label = \"id 4\"}\n",
            'keyed': "Pair{first = \"one3\", second = \"two3\", count = 3}\n",
            'late': "Box{label = \"id 8\"}\n",
            'mixed': "Bag{nums = [2, 0], title = \"len 2\"}\n",
            'named': "Box{label = \"id 4\"}\n",
            'nested': "Envelope{data = Box{label = \"id 7\"}, id = 7}\n",
            'pair': "Pair{first = \"a3\", second = \"b3\", count = 3}\n",
            'plain': "Box{label = \"id 4\"}\n",
            'proc': "Box{label = \"id 4\"}\n",
            'rebind': "Box{label = \"n=3\"}\n",
            'slice': "Row{nums = [4, 0]}\n",
            'strlocal': "Box{label = \"id 4\"}\n",
            'duo': "Pair{first = \"n=3\", second = \"n=3\", count = 3}\n",
            'duoalias': "Pair{first = \"n=3\", second = \"n=3\", count = 3}\n",
            'localrows': "Rows{a = [9, 0], b = [0, 0]}\n",
            'nestedrows': "Pair{x = Row{nums = [9, 0]}, y = Row{nums = [0, 0]}}\n",
            'recur': "Box{label = \"n=1\"}\n",
            'sharerows': "Rows{a = [9, 0], b = [9, 0]}\n",
            'tworows': "Rows{a = [9, 0], b = [3, 0]}\n",
        }.items():
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('receipt-' + key, expected, ('safe', 'undetermined'))

    def test_receipt_rejections(self):
        borrowed = 'cannot return borrowed storage'
        outstanding = 'must be released or transferred'
        freed = 'storage was released'
        self.check_slice_edits('receipt-', (
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }\nmain :: proc() {\n    x := wrap(4)",
             "wrap :: fn(s: string) -> Box { return Box{s} }\nmain :: proc() {\n    x := wrap(\"hi\")",
             borrowed, 'Box'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }",
             "wrap :: fn(i: int) -> Box { return Box{\"literal\"} }",
             borrowed, 'Box'),
            ('pair', "pair :: fn(i: int) -> Pair { return Pair{second=f\"b{i}\", count=i, first=f\"a{i}\"} }",
             "pair :: fn(i: int) -> Pair { x := f\"n={i}\"; y := f\"m={i}\"; return {x,x,i} }",
             outstanding, 'y'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }",
             "wrap :: fn(i: int) -> Box { x := f\"n={i}\"; return {f\"m={i}\"} }",
             outstanding, 'x'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }",
             "wrap :: fn(i: int) -> Box { x := f\"n={i}\"; delete(x); return {x} }",
             freed, 'return {x}'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }",
             "wrap :: fn(i: int) -> Box { x := f\"n={i}\"; defer delete(x); return {x} }",
             freed, 'return {x}'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }",
             "wrap :: fn(i: int) -> Box { x ~:= f\"n={i}\"; return {x} }",
             'cannot escape its scope', '{x}'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }",
             "wrap :: fn(i: int) -> Box { if i == 4 { return {f\"ok {i}\"} }; return {\"borrowed\"} }",
             borrowed, 'Box'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }\nmain :: proc() {\n    x := wrap(4)",
             "wrap :: fn(x: Box) -> Box { return x }\nmain :: proc() {\n    x := wrap(Box{\"hi\"})",
             borrowed, 'Box'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }\nmain :: proc() {\n    x := wrap(4)\n    defer delete(x.label)\n    fmt.println(x)",
             "Env :: struct { item: Box }\nwrap :: fn(x: Box) -> Env { return Env{x} }\nmain :: proc() {\n    e := wrap(Box{\"hi\"})\n    fmt.println(e)",
             borrowed, 'Env'),
            ('both', "build :: fn(n: int) -> Bag { return Bag{make([]int,n),f\"len {n}\"} }\nmain :: proc() {\n    b := build(2)\n    defer delete(b.nums)\n    defer delete(b.title)\n    fmt.println(b)",
             "build :: fn(n: int, v: []int) -> Bag { return Bag{v,f\"n={n}\"} }\nmain :: proc() {\n    xs := [2,3]\n    x := build(2,xs[:])\n    fmt.println(x)",
             borrowed, 'Bag'),
            ('mixed', "build :: fn(n: int) -> Bag { xs := make([]int, n); xs[0] = n; return Bag{xs,f\"len {n}\"} }\nmain :: proc() {\n    b := build(2)\n    defer delete(b.nums)\n    defer delete(b.title)\n    fmt.println(b)",
             "build :: fn(n: int) -> Bag { xs := make([]int,n); return Bag{xs[1:],f\"n={n}\"} }\nmain :: proc() {\n    x := build(2)\n    fmt.println(x)",
             borrowed, 'Bag'),
            ('plain', "wrap :: fn(i: int) -> Box { return {f\"id {i}\"} }\nmain :: proc() {\n    x := wrap(4)",
             "wrap :: fn(i: int) -> Box { return {\"borrowed\"} }\nother :: fn(n: int) -> Box { return wrap(n) }\nmain :: proc() {\n    x := other(4)",
             borrowed, 'Box'),
        ))

    def test_caption_return(self):
        self.check_package('caption-return', 'Box{label = "id 4"}\n', ('safe', 'undetermined'))

    def test_caption_rejections(self):
        self.check_slice_edits('caption-', (
            ("simple", "title = \"Ada\"", "title = 4",
             "Cannot convert", "4"),
            ("simple", "count = 3", "title = \"two\"",
             "Duplicate field", "title"),
            ("pair", "v := Names", "v :> Names",
             "Cannot write immutable storage", "v.a"),
            ("nested", "box.item.tag =", "copy.item.tag =",
             "Cannot write immutable storage", "copy.item.tag"),
            ("nested", "fmt.println(get(copy)", "fmt.println(get(copy.item)",
             "Cannot assign", "copy.item"),
            ("pair", "v.a = \"changed\"", "v.a = true",
             "Cannot convert", "true"),
            ("pair", "v.a, v.b =", "v.a, v.c =",
             "has no field", "v.c"),
            ("length", "width :: fn(x: Envelope) -> int { len(x.label) }", "width :: fn(x: Envelope) -> Envelope { x }",
             "cannot return borrowed storage", "Envelope"),
            ("field", "{t, 1}", "{1, t}",
             "Cannot convert", "1"),
            ("field", "{t, 1}", "{t}",
             "Too few values", "}"),
            ("mixed", "data: []int", "data: []string",
             "Cannot assign", "values[:]"),
            ("alias", "len(v.caption)", "len(v.age)",
             "not supported", "len(v.age)"),
        ))

    def test_effect_profiles(self):
        base = self.directory
        for key, expected in {
            'local': "13\n",
            'unused': "21\n",
            'called': "8\n",
            'rec': "4\n",
            'cycle': "2 3\n",
            'deferred': "3\n",
            'after': "[2, 6]\n",
            'view': "[6]\n",
            'generic': "16\n",
            'retained': "6 5\n",
            'host': "3\n",
            'static': "3\n",
            'runtime': "3\n",
            'nested': "5\n",
            'indirect': "42\n",
            'reporting': "5\n",
            'defaulted': "4\n",
            'flag': "3\n",
            'short': "true\n",
            'module': "",
            'tags': "",
            'main': "",
            'block': "7\n",
            'branch': "0 2\n",
            'textlit': "3\n",
            'usealias': "11\n",
            'comptime': "4\n",
            'worker': "10\n",
            'stable': "6 0\n",
            'explicit': "6 0\n",
            'swap': "6 0\n",
            'alias': "6 0\n",
            'cross': "4\n",
            'scoped': "5\n",
            'omit': "",
        }.items():
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('effect-' + key, expected, ('safe', 'undetermined'))

    def test_effect_example(self):
        source = THOR.parent / 'examples' / 'no_alloc' / 'demo.thor'
        self.check_package(source, '', ('safe', 'undetermined'))

    def test_effect_published_owners(self):
        base = self.directory
        for key, line in (('hostlocal', 'n=3'), ('hostclone', 'abc')):
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('label-' + key, line + '\n', ('safe', 'undetermined'))

    def test_ordered_sibling_scope(self):
        source = THOR.parent / 'examples' / 'imports'
        shutil.copyfile(source / 'demo.thor', self.directory / 'demo.thor')
        original = (source / 'selected.thor').read_text()
        for before, after, name in (
            ("sorted([]int", "basic.sorted([]int", "basic"),
            ("print(\"selected:\", result)", "print(sum(result))", "sum"),
            ("/ sorted, print", "/ print", "sorted"),
        ):
            self.assertEqual(original.count(before), 1)
            edited = original.replace(before, after)
            (self.directory / 'selected.thor').write_text(edited)
            for mode in ('build', 'run', 'vet'):
                with self.subTest(mode=mode, name=name):
                    result = self.run_command(THOR, mode, '--diagnostic-format=json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    actual = [edited[e['pos']['offset']:e['pos']['end_offset']] for e in errors
                              if Path(e['pos']['file']).name == 'selected.thor'
                              and 'Undeclared name' in e['msgs'][0]]
                    self.assertIn(name, actual, errors)

    def test_ordered_imports(self):
        source = THOR.parent / 'examples' / 'imports'
        shutil.copyfile(source / 'selected.thor', self.directory / 'selected.thor')
        self.check_package(source / 'demo.thor', "wildcard: [3, 5, 8]\na local variable\nselected: [2, 4, 6]\n",
                           ('safe', 'undetermined'))

    def test_ordered_diagnostics(self):
        self.check_slice_edits('sort-', (
            ("named", "s=\"b0\"", "base=2", "Duplicate parameter 'base'", "base=2"),
            ("named", "s=\"b0\"", "raw=\"b0\"", "No parameter named 'raw'", "raw=\"b0\""),
            ("named", "s=\"b0\"", "s=12", "to 'string'", "12"),
            ("named", "base=12", "base=\"12\"", "to 'int'", "\"12\""),
            ("named", "base=12,s=\"b0\"", "base=12", "is missing in procedure call", "basic._int(base=12)"),
            ("base", "x,ok", "x,ok,t", "Assignment count mismatch", "x"),
            ("sliced", "fmt.println(a,x)", "x[0] = 0; fmt.println(a,x)", "read-only slice access", "x[0]"),
            ("data", "data=a", "source=a", "No parameter named 'source'", "source=a"),
            ("normal", "basic.sorted(a)", "basic.sorted(3)", "polymorphic constraint", "3"),
            ("alias", "b.sorted", "basic.sorted", "Undeclared name", "basic"),
            ("namedelse", "or_else 97", "or_else true", "to 'int'", "true"),
            ("normal", "defer delete(x)", "defer delete(xx)", "Undeclared name", "xx"),
        ))

    def test_ordered_profiles(self):
        base = self.directory
        for key, expected in {
            'normal': "[2, -1, 0, -1] [-1, -1, 0, 4]",
            'empty': "0",
            'direct': "[-4, -4, 0, 5]",
            'locked': "[-4, -4, 3, 5]",
            'base': "-3 true 2748 true",
            'opt': "12 99",
            'overflow': "922337203685477580 false -9223372036854775808 true",
            'borrow': "14 true",
            'sliced': "[1, 7, 4, 2] [4, 7]",
            'again': "[1, 2, 3] [9, 2, 3]",
            'caller': "[1, 2, 3]",
            'alias': "[-3, 9] true",
            'callorder': "rad\nstr\n11 true",
            'data': "[-1, 0, 2, 7]",
            'digits': "0 false 1 false",
            'masked': "0",
            'named': "132 true 12 true",
            'namedelse': "3 71",
            'prefix': "66 true 0 false",
            'radix': "18 true 143 true",
            'signed': "-922337203685477580 false 9223372036854775807 true",
            'status': "0 false -42 true",
            'underscores': "0 false 18 true",
            'zero': "0 false 0 false",
        }.items():
            with self.subTest(fixture=key):
                self.directory = base / key
                self.directory.mkdir()
                self.check_package('sort-' + key, expected + '\n', ('safe', 'undetermined'))

    def test_label_release_paths(self):
        self.check_slice_edits('label-', (
            ("payboth", "v := b ? f\"ok\" : f\"no\"; delete(v)", "v := b ? s : s; delete(v)", "borrowed from an input", "delete(v)"),
            ("payboth", "v := b ? f\"ok\" : f\"no\"; delete(v)", "v := b ? f\"ok\" : s; delete(v)", "borrowed from an input", "delete(v)"),
            ("payboth", "v := b ? f\"ok\" : f\"no\"; delete(v)", "v := f\"ok\"; defer delete(v); b2 := v; delete(b2)", "already released", "delete(v)"),
            ("payboth", "v := b ? f\"ok\" : f\"no\"; delete(v)", "v := f\"ok\"; delete(v); defer delete(v)", "already released", "delete(v)"),
            ("payboth", "v := b ? f\"ok\" : f\"no\"; delete(v)", "v := f\"ok\"; if b { delete(v) }; delete(v)", "already released", "delete(v)"),
            ("payboth", "v := b ? f\"ok\" : f\"no\"; delete(v)", "v := f\"ok\"; if b { return f\"fail\" }; delete(v)", "must be released or transferred", "v"),
            ("payboth", "v := b ? f\"ok\" : f\"no\"; delete(v)", "v := f\"ok\"; defer delete(v); delete(v)", "already released", "delete(v)"),
        ))
        base = self.directory
        for key in ('payboth', 'payother', 'payindirect', 'paymulti'):
            with self.subTest(case=key):
                self.directory = base / key
                self.check_package('label-' + key, 'ok\n', ('safe', 'undetermined'))

    def test_label_diagnostics(self):
        self.check_slice_edits('label-', (
            ("formatted", "return f\"|{s}|\"", "return s", "cannot return borrowed storage", "string"),
            ("simple", "f\"n={n}\"", "\"literal\"", "cannot return borrowed storage", "string"),
            ("alias", "x :=", "x ~:=", "Scoped storage", "b"),
            ("named", "return x", "defer delete(x); return x", "storage was released", "return x"),
            ("deferred", "defer delete(x); ", "", "must be released or transferred", "x"),
            ("deferred", "defer delete(x);", "if n > 0 { delete(x) };", "must be released or transferred", "x"),
            ("paid", "delete(a);", "delete(a); delete(a);", "already released", "delete(a)"),
            ("cleanup", "f\"len={i}\"", "f\"len={x}\"", "storage was released", "x"),
            ("alter", "f\"a{s}\"", "s", "cannot return borrowed storage", "string"),
            ("clone", "strings.clone(s)", "s", "cannot return borrowed storage", "string"),
            ("branch", "f\"neg.{n}\"", "\"negative\"", "cannot return borrowed storage", "string"),
            ("early", "f\"({x})\"", "x", "Scoped storage", "x"),
            ("forward", "return label(n)", "x := label(n); return f\"{x}\"", "must be released or transferred", "x"),
            ("stage", "f\"v{n}\"", "a := f\"{n}\"; return f\"{a}\"", "must be released or transferred", "a"),
        ))

    def test_label_switch_comparisons(self):
        source = THOR.parent / 'examples' / 'switch_comparisons' / 'demo.thor'
        self.check_package(source, "-5 negative\n0 zero through ten\n10 zero through ten\n12 above ten, except twenty\n20 twenty\nlarge\nmatched\n",
                           ('safe', 'undetermined'))

    def test_label_profiles(self):
        base = self.directory
        for key, expected in (
            ('simple', "n=3"),
            ('empty', "0"),
            ('formatted', "|cat|"),
            ('alter', "bcat"),
            ('sw', "-1 negative\n2 low 2\n20 other 20"),
            ('named', "item 4"),
            ('alias', "item 4"),
            ('forward', "item 1"),
            ('deferred', "(item 2)"),
            ('early', "(item 1) [item -1]"),
            ('proc', "1"),
            ('cleanup', "len=2"),
            ('clone', "abc"),
            ('calls', "|abc|"),
            ('raw', "v3"),
            ('mix', "0"),
            ('stage', "v3"),
            ('post', "ok:cat"),
            ('nested', "-1 negative\n2 pair\n20 other 20"),
            ('constarm', "static 3"),
            ('blank', "0"),
            ('typed', "v3"),
            ('branch', "pos.1 neg.-1"),
            ('capture', "|cat|"),
            ('repeat', "end"),
            ('chain', "ok 7"),
            ('paid', "7"),
            ('multi', "left right"),
            ('iteration', "1\n2\n3"),
            ('hostselect', "other 20 negative"),
            ('hostlocal', "n=3"),
            ('hostclone', "abc"),
            ('copy', "(abc)"),
            ('cased', "2"),
            ('capture2', "|q=13|"),
            ('checked', "n=3"),
        ):
            with self.subTest(case=key):
                self.directory = base / key
                self.check_package('label-' + key, expected + '\n', ('safe', 'undetermined'))

    def test_reduction_diagnostics(self):
        self.check_slice_edits('reduce-', (
            ("single", "**[1]int{-4}", "**[0]int{}", "empty fixed array", "[0]int{}"),
            ("many", "**a, 0", "..a, 0", "Positional arguments", "0"),
            ("single", "**[1]int{-4}", "**[]int{-4}", "must be a fixed array", "[]int{-4}"),
            ("floats", "min(2, ..xs)", "min(false, ..xs)", "Cannot convert", "false"),
            ("zero", "[]f32{0, -0.0}", "[]bool{true, false}", "requires ordered", "min(..a)"),
            ("nested", "..a)", "..a, 9)", "Positional arguments", "9"),
            ("nested", "..a)", "..a, ..a)", "Positional arguments", "a"),
            ("floats", "min(2, ..xs)", "min(i8(2), ..xs)", "Cannot assign", "i8(2)"),
            ("words", "127}", "32768}", "Cannot convert", "32768"),
            ("single", "min(..values)", "min(**values)", "must be a fixed array", "values"),
            ("late", "..a[:]", "..a", "must be a slice", "a"),
            ("many", "max(**a, **b)", "max(**a, **[2]f32{1, 3})", "Cannot assign", "[2]f32{1, 3}"),
        ))

    def test_reduction_profiles(self):
        base = self.directory
        for key, expected in (
            ('ordered', "9 true 1234"),
            ('empty', "0 false\n-7 true\n12"),
            ('many', "-8 7"),
            ('single', "-4 2 4"),
            ('drop', "3 true"),
            ('branch', "7 2 2"),
            ('exits', "10\n0 false\n10\n3 true"),
            ('text', "apple rose true"),
            ('notext', "true false"),
            ('floats', "true 1.5 -2"),
            ('words', "127 true 2 true"),
            ('types', "true 0"),
            ('constant', "5 -2 0"),
            ('guarded', "true 0"),
            ('protect', "1 true"),
            ('math', "1 7"),
            ('shadow', "-3 3"),
            ('fun', "-3"),
            ('fallback', "1"),
            ('nested', "2 true"),
            ('limits', "true true -128 255"),
            ('late', "3 90 true"),
            ('limit2', "true true"),
            ('staged', "7"),
            ('zero', "-0 0 -0 0"),
            ('later', "3 true"),
            ('reductions', "-2 9"),
        ):
            with self.subTest(case=key):
                self.directory = base / key
                self.check_package('reduce-' + key, expected + '\n', ('safe', 'undetermined'))

    def test_finite_diagnostics(self):
        self.check_slice_edits('finite-', (
            ("tag", "#run ", "", "not a compile-time known constant", "math.sqrt(9.0)"),
            ("tag", "#run math.sqrt(9.0)", "1 + math.sqrt(9.0)", "not a compile-time known constant", "1 + math.sqrt(9.0)"),
            ("tag", "#run math.sqrt(9.0)", "math.sqrt(9.0) + #run math.sqrt(9.0)", "not a compile-time known constant", "math.sqrt(9.0) + "),
            ("tag", "math.sqrt(9.0)", "math.sqrt(9.0, 4.0)", "No procedures or ambiguous call", "math.sqrt"),
            ("tag", "K :: #run math.sqrt(9.0)", "#assert(math.sqrt(9.0) == 3)\nK :: 3", "not a constant boolean", "#assert(math.sqrt(9.0) == 3)"),
            ("directro", "sqrt(2.0)", "sqrt(2)", "Ambiguous procedure group call", "sqrt"),
            ("directro", "sqrt(2.0)", "sqrt(false)", "No procedures or ambiguous call", "sqrt"),
            ("single", "x:f32", "x:f64", "Cannot assign value", "math.sqrt"),
            ("typed", "x / 4", "x / y", "Mismatched types", "/"),
            ("rounded", "x+1", "x+true", "Cannot convert", "true"),
            ("equality", "a != [true,true]", "a != [true,true,true]", "Mismatched types", "a != "),
            ("equality", "a != [true,true]", "a != [0,1]", "Mismatched types", "a != "),
            ("changed", "a == b", "a < b", "Operator '<' not defined", "a < b"),
            ("mix", "f32(x)", "f32(false)", "Cannot cast", "false"),
            ("root", "C > 1.41", "C < 1.41", "Compile time assertion", "#assert(C < 1.41)"),
            ("compose", "alias.sqrt(n)", "alias.sqrt(true)", "No procedures or ambiguous call", "alias.sqrt"),
            ("narrow", "3/(-2)", "3/0", "Division by zero", "0"),
            ("match", "[a,b] == [a,a]", "[a,b] == [a,b,a]", "Mismatched types", "[a,b]"),
            ("single", "A == root(n)", "A == f64(n)", "Mismatched types", "A == f64(n)"),
        ))

    def test_finite_checked_sdk(self):
        from . import standalone_sdk
        base = self.directory
        for key, expected in standalone_sdk.CASES.items():
            with self.subTest(case=key):
                self.directory = base / key
                self.directory.mkdir()
                verdicts = ('safe',) if key == 'nominal-timed' else ('safe', 'undetermined')
                emitted = self.check_ordinary(standalone_sdk.source(key), expected + '\n', verdicts)
                missing = standalone_sdk.compare(self.directory.resolve(), emitted, expected + '\n',
                                                  module=standalone_sdk.module_for(key))
                self.assertIsNone(missing)

    def test_finite_profiles(self):
        base = self.directory
        for key, expected in (
            ('negzero', "-0 -0 0 true 0 -0"),
            ('typed', "1.4142135 4 0.5 1.5 17"),
            ('equality', "true true true"),
            ('rounded', "true 4 5.5924055e+06 true false true"),
            ('frac', "1 1.5 5 5.5"),
            ('tag', "3"),
            ('inside', "3"),
            ('narrow', "2.2 2.2 2.200000047683716 42 -1 -1"),
            ('divide', "1 true 1.5 1 0.3333333333333333 0"),
            ('directro', "1.4142135623730951 1.4142135 1.414"),
            ('match', "true true true"),
            ('argument', "2"),
            ('rootarg', "4"),
            ('local', "1.4142135623730951"),
            ('letassert', "9"),
            ('stagedsel', "10"),
            ('stagedalias', "0.3535533905932738"),
            ('order', "124 3"),
            ('homonym', "5"),
            ('zero', "0 0 true -0 -0 -0"),
            ('ordered', "true true true true true true"),
            ('under', "0 -0 5e-31 -0 -1"),
            ('large', "1e+100 1e-100 1"),
            ('numeric', "0.30000000000000004 false 5.551115123125783e-17 true"),
            ('division', "0.33333334 0.3333333333333333 0.3333333333333333 2 -2 -2"),
            ('roundtrip', "1.6666666 0.6666667 true 2"),
            ('changed', "false true true true"),
            ('strings', "true true"),
            ('moment', "true [4, 8]"),
            ('late', "4 2"),
            ('lazy', "true false"),
            ('small', "9.999973e-21 1e-150"),
            ('mix', "9 4.5 5 2"),
            ('hostequal', "true false"),
            ('saved', "true [4, 8] [4, 5]"),
            ('expr', "true [4, 8]"),
            ('diff', "false [4, 8]"),
            ('item', "true [4, 8]"),
            ('shortArray', "true [8]"),
            ('indirect', "true [4, 8, 6]"),
            ('direct', "true [4, 8]"),
            ('two', "false [4, 8]"),
            ('comparehost', "true true"),
        ):
            with self.subTest(case=key):
                self.directory = base / key
                self.check_package('finite-' + key, expected + '\n', ('safe', 'undetermined'))

    def test_byref_local(self):
        self.check_package('byref-local', "7\n", ('safe', 'undetermined'))

    def test_byref_twice(self):
        self.check_package('byref-twice', "8\n", ('safe', 'undetermined'))

    def test_byref_bool(self):
        self.check_package('byref-bool', "false\n", ('safe', 'undetermined'))

    def test_byref_same(self):
        self.check_package('byref-same', "9\n", ('safe', 'undetermined'))

    def test_byref_pair(self):
        self.check_package('byref-pair', "3 2\n", ('safe', 'undetermined'))

    def test_byref_alias(self):
        self.check_package('byref-alias', "9 9\n", ('safe', 'undetermined'))

    def test_byref_via(self):
        self.check_package('byref-via', "12\n", ('safe', 'undetermined'))

    def test_byref_nested(self):
        self.check_package('byref-nested', "16\n", ('safe', 'undetermined'))

    def test_byref_defer(self):
        self.check_package('byref-defer', "13\n", ('safe', 'undetermined'))

    def test_byref_element(self):
        self.check_package('byref-element', "[5, 8, 13]\n", ('safe', 'undetermined'))

    def test_byref_slice(self):
        self.check_package('byref-slice', "[9, 8, 7]\n", ('safe', 'undetermined'))

    def test_byref_indexed(self):
        self.check_package('byref-indexed', "once\n[5, 13, 7]\n", ('safe', 'undetermined'))

    def test_byref_field(self):
        self.check_package('byref-field', "7 3\n", ('safe', 'undetermined'))

    def test_byref_capture(self):
        self.check_package('byref-capture', "3 12\n", ('safe', 'undetermined'))

    def test_byref_display(self):
        self.check_package('byref-display', "9 4 3 9\n", ('safe', 'undetermined'))

    def test_byref_branch(self):
        self.check_package('byref-branch', "5 10\n", ('safe', 'undetermined'))

    def test_byref_sc(self):
        self.check_package('byref-sc', "10 17\n", ('safe', 'undetermined'))

    def test_byref_pure(self):
        self.check_package('byref-pure', "11\n", ('safe', 'undetermined'))

    def test_byref_host(self):
        self.check_package('byref-host', "11 9\n", ('safe', 'undetermined'))

    def test_byref_indirect(self):
        self.check_package('byref-indirect', "12\n", ('safe', 'undetermined'))

    def test_byref_pureLoop(self):
        self.check_package('byref-pureLoop', "3 [2, 4]\n", ('safe', 'undetermined'))

    def test_byref_pureArray(self):
        self.check_package('byref-pureArray', "6\n", ('safe', 'undetermined'))

    def test_byref_read(self):
        self.check_package('byref-read', "5\n", ('safe', 'undetermined'))

    def test_byref_recur(self):
        self.check_package('byref-recur', "5\n", ('safe', 'undetermined'))

    def test_byref_nonlocal(self):
        self.check_package('byref-nonlocal', "35\n2\n", ('safe', 'undetermined'))

    def test_byref_iter(self):
        self.check_package('byref-iter', "[5, 8, 13]\n", ('safe', 'undetermined'))

    def test_byref_itfixed(self):
        self.check_package('byref-itfixed', "[5, 7, 11]\n", ('safe', 'undetermined'))

    def test_byref_itdynamic(self):
        self.check_package('byref-itdynamic', "[2, 2, 2]\n", ('safe', 'undetermined'))

    def test_byref_forwarder(self):
        self.check_package('byref-forwarder', "15\n", ('safe', 'undetermined'))

    def test_byref_localView(self):
        self.check_package('byref-localView', "9 12 [4, 5]\n", ('safe', 'undetermined'))

    def test_byref_temp(self):
        self.check_package('byref-temp', "4 8\n", ('safe', 'undetermined'))

    def test_byref_callorder(self):
        self.check_package('byref-callorder', "1\n2\n3\n4\n7\n", ('safe', 'undetermined'))

    def test_byref_named(self):
        self.check_package('byref-named', "4\n2\n3\n1\n124\n", ('safe', 'undetermined'))

    def test_byref_two(self):
        self.check_package('byref-two', "12\n", ('safe', 'undetermined'))

    def test_byref_none(self):
        self.check_package('byref-none', "0\n", ('safe', 'undetermined'))

    def test_byref_tail(self):
        self.check_package('byref-tail', "6 [3, 4]\n", ('safe', 'undetermined'))

    def test_byref_marked(self):
        self.check_package('byref-marked', "123 4\n", ('safe', 'undetermined'))

    def test_byref_shadow(self):
        self.check_package('byref-shadow', "10\n", ('safe', 'undetermined'))

    def test_byref_guard(self):
        self.check_package('byref-guard', "9 0\n", ('safe', 'undetermined'))

    def test_byref_plus(self):
        self.check_package('byref-plus', "12\n", ('safe', 'undetermined'))

    def test_byref_sub(self):
        self.check_package('byref-sub', "6\n", ('safe', 'undetermined'))

    def test_byref_product(self):
        self.check_package('byref-product', "27\n", ('safe', 'undetermined'))

    def test_byref_explicit(self):
        self.check_package('byref-explicit', "8\n", ('safe', 'undetermined'))

    def test_byref_computed(self):
        self.check_package('byref-computed', "[6, 4] 1\n", ('safe', 'undetermined'))

    def test_byref_deferred(self):
        self.check_package('byref-deferred', "12\n", ('safe', 'undetermined'))

    def test_byref_fieldEffect(self):
        self.check_package('byref-fieldEffect', "12\n", ('safe', 'undetermined'))

    def test_byref_branchEffect(self):
        self.check_package('byref-branchEffect', "6 2\n", ('safe', 'undetermined'))

    def test_byref_hostEffect(self):
        self.check_package('byref-hostEffect', "12 12\n", ('safe', 'undetermined'))

    def test_byref_mutual(self):
        self.check_package('byref-mutual', "6\n", ('safe', 'undetermined'))

    def test_byref_internal(self):
        self.check_package('byref-internal', "12\n", ('safe', 'undetermined'))

    def test_byref_deferredIter(self):
        self.check_package('byref-deferredIter', "[4, 3, 6]\n", ('safe', 'undetermined'))

    def test_byref_sliced(self):
        self.check_package('byref-sliced', "[1, 8, 10, 2]\n", ('safe', 'undetermined'))

    def test_byref_pick(self):
        self.check_package('byref-pick', "8\n", ('safe', 'undetermined'))

    def test_byref_lateIndex(self):
        self.check_package('byref-lateIndex', "[12, 4] 1\n", ('safe', 'undetermined'))

    def test_byref_hostPlain(self):
        self.check_package('byref-hostPlain', "7 12\n", ('safe', 'undetermined'))

    def test_byref_diagnostics(self):
        self.check_slice_edits("byref-", (
            ("twice", "x := 2", "x :> 2", "Cannot take a mutable address", "&x"),
            ("read", "return xs[0]", "xs[0] = 3; return xs[0]", "cannot mutate or delete", "first(xs)"),
            ("pure", "use_local :: fn(n: int) -> int { y: int; set(&y); return y+n }\nmain :: proc() {\n    x := 4\n    fmt.println(use_local(x))\n}\n", "use_local :: fn(n: ^int) -> int { y: int; set(&y); return y+n^ }\nmain :: proc() {\n    x := 4\n    fmt.println(use_local(&x))\n}\n", "Unsupported pure value type", "^int"),
            ("pure", "dst^ = 7", "fmt.println(dst^); dst^ = 7", "performs I/O", "set(&y)"),
            ("pure", "dst^ = 7", "defer fmt.println(dst^); dst^ = 7", "performs I/O", "set(&y)"),
            ("indirect", "dst^ += n", "fmt.println(n); dst^ += n", "performs I/O", "forward(&y)"),
            ("pure", "dst^ = 7", "if dst^ == 42 { fmt.println(1) }; dst^ = 7", "performs I/O", "set(&y)"),
            ("pureLoop", "increase(local)", "increase(input)", "cannot mutate or delete", "increase(input)"),
            ("bool", "x := true", "x := 1", "to '^bool'", "&x"),
            ("local", "set(&y)", "set(y)", "to '^int'", "y"),
            ("pureLoop", "local ~:=", "local :=", "named allocation 'local'", "local"),
            ("pureLoop", "increase(local)", "other := input; increase(other)", "cannot mutate or delete", "increase(other)"),
            ("pureLoop", "increase(local)", "increase(local); delete(local)", "already released", "local"),
            ("element", "xs := [3]int", "xs :> [3]int", "Cannot take a mutable address", "&xs[-1]"),
            ("recur", "p^ += 1", "fmt.println(n); p^ += 1", "performs I/O", "step(&k,n)"),
            ("read", "return xs[0]", "delete(xs); return 5", "cannot mutate or delete", "first(xs)"),
            ("pure", "set(&y)", "set(&(y+n))", "Cannot take the pointer address", "&"),
            ("local", "set(&y)", "set(&5)", "Cannot take the pointer address", "&"),
        ))

    def test_byref_expiration(self):
        # Compare the reference failure cases with the verdict only.
        # The invalid pointer programs must never be executed natively.
        cases = (
            ("after", "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a := make([]int,2)\n    p := &a[0]\n    delete(a)\n    fmt.println(p^)\n}\n"),
            ("grow", "package main\nimport \"core:fmt\"\n\nmain :: proc() {\n    a ~:= make([dynamic]int,1)\n    p := &a[0]\n    append(&a,7)\n    fmt.println(p^)\n}\n"),
            ("held", "package main\nimport \"core:fmt\"\nwrite :: proc(p: ^int) { p^ = 8 }\nmain :: proc() {\n    a := make([]int,1)\n    p := &a[0]\n    delete(a)\n    write(p)\n}\n"),
            ("forward", "package main\nimport \"core:fmt\"\nwrite :: proc(p: ^int) { p^ = 8 }\nhold :: proc(q: ^int) { defer write(q) }\nmain :: proc() {\n    a ~:= make([dynamic]int,1)\n    p := &a[0]\n    reserve(&a,4)\n    hold(p)\n}\n"),
            ("release", "package main\nimport \"core:fmt\"\nremove :: proc(a: []int,p: ^int) { defer p^ += 1; delete(a) }\nmain :: proc() {\n    a := make([]int,1)\n    remove(a,&a[0])\n}\n"),
            ("lateRhs", "package main\nimport \"core:fmt\"\nremove :: proc(xs: []int) -> int { delete(xs); return 2 }\nmain :: proc() {\n    a := make([]int,1)\n    p := &a[0]\n    p^ += remove(a)\n}\n"),
        )
        for name, text in cases:
            with self.subTest(case=name):
                (self.directory / 'main.thor').write_text(text, encoding="utf8")
                report = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                self.assertIn(report.returncode, (0, 3), report.stderr)
                verdict = json.loads(report.stderr)['memory_safety']['verdict']
                self.assertEqual(verdict, 'unsafe' if report.returncode == 3 else 'undetermined')

    def test_growing_empty(self):
        self.check_package('growing-empty', "[] 0 0\n[5] 1 8\n",
                           ('safe', 'undetermined'))

    def test_growing_capacity(self):
        self.check_package('growing-capacity', "[7, 4] [7] 2 2\n[7, 4, 8] 8\n",
                           ('safe', 'undetermined'))

    def test_growing_batch(self):
        self.check_package('growing-batch', "[0, 0, 1, 2, 3] 12\n",
                           ('safe', 'undetermined'))

    def test_growing_snapshot(self):
        self.check_package('growing-snapshot', "[5] [5, 2] 3\n",
                           ('safe', 'undetermined'))

    def test_growing_ordered(self):
        self.check_package('growing-ordered', "1\n3\n2\n3\n[0, 2, 3] 2 3\n",
                           ('safe', 'undetermined'))

    def test_growing_grow(self):
        self.check_package('growing-grow', "[0, 1, 2, 3, 4, 5, 6, 7, 8] 16 8 [2, 3]\n",
                           ('safe', 'undetermined'))

    def test_growing_within(self):
        self.check_package('growing-within', "[9, 0, 11] [9]\n[9, 0, 0] 3 3\n",
                           ('safe', 'undetermined'))

    def test_growing_reserve(self):
        self.check_package('growing-reserve', "[0, 11] 5\n[0, 11, 0, 0, 0, 0] 6\n",
                           ('safe', 'undetermined'))

    def test_growing_clear(self):
        self.check_package('growing-clear', "[5] [5, 0] 5\n",
                           ('safe', 'undetermined'))

    def test_growing_late(self):
        self.check_package('growing-late', "[0, 1, 2]\n")

    def test_growing_spread(self):
        self.check_package('growing-spread', "[0, 3, 4] 2 10\n",
                           ('safe', 'undetermined'))

    def test_growing_self(self):
        self.check_package('growing-self', "[3, 7, 3, 7]\n",
                           ('safe', 'undetermined'))

    def test_growing_loop(self):
        self.check_package('growing-loop', "0 0\n1 1\n4 2\n[1, 2, 5]\n")

    def test_growing_lock(self):
        self.check_package('growing-lock', "3 3 [0, 0, 0]\n")

    def test_growing_pop(self):
        self.check_package('growing-pop', "11 [2] 2\n",
                           ('safe', 'undetermined'))

    def test_growing_spread1(self):
        self.check_package('growing-spread1', "[0, 4] 1 10\n",
                           ('safe', 'undetermined'))

    def test_growing_header(self):
        self.check_package('growing-header', "[14] [14, 8] [14]\n",
                           ('safe', 'undetermined'))

    def test_growing_copy(self):
        self.check_package('growing-copy', "2 2 [8, 0, 7]\n",
                           ('safe', 'undetermined'))

    def test_growing_resized(self):
        self.check_package('growing-resized', "[0, 0, 0, 0, 0, 0] 6\n",
                           ('safe', 'undetermined'))

    def test_growing_generate(self):
        self.check_package('growing-generate', "[1, 2, 3, 4, 5]\n5\n",
                           ('safe', 'undetermined'))

    def test_growing_input(self):
        self.check_package('growing-input', "[42] 3\n",
                           ('safe', 'undetermined'))

    def test_growing_capture(self):
        self.check_package('growing-capture', "[0, 4] 1 [0, 4]\n[0] [0, 4]\n",
                           ('safe', 'undetermined'))

    def test_growing_back(self):
        self.check_package('growing-back', "[2, 7, 3]\n",
                           ('safe', 'undetermined'))

    def test_growing_range(self):
        self.check_package('growing-range', "[0, 10]\n[1]\n[2]\n",
                           ('safe', 'undetermined'))

    def test_growing_reuse(self):
        self.check_package('growing-reuse', "[7, 8, 9]\n",
                           ('safe', 'undetermined'))

    def test_growing_none(self):
        self.check_package('growing-none', "[] 0 0 0\n",
                           ('safe', 'undetermined'))

    def test_growing_lens(self):
        self.check_package('growing-lens', "2 [0] [0, 2] 1 [0, 2] 2\n",
                           ('safe', 'undetermined'))

    def test_growing_shallow(self):
        self.check_package('growing-shallow', "[0, 2] [0] 1 [0, 2] [0]\n",
                           ('safe', 'undetermined'))

    def test_growing_fixed(self):
        self.check_package('growing-fixed', "[33, 2] 33 7 [33, 2]\n",
                           ('safe', 'undetermined'))

    def test_growing_snaps(self):
        self.check_package('growing-snaps', "[0] 1 [0, 2]\n",
                           ('safe', 'undetermined'))

    def test_growing_sing(self):
        self.check_package('growing-sing', "10\n")

    def test_growing_emptyCap(self):
        self.check_package('growing-emptyCap', "0 3\n[17] 3\n",
                           ('safe', 'undetermined'))

    def test_growing_move(self):
        self.check_package('growing-move', "[4] 1 [4] [4]\n",
                           ('safe', 'undetermined'))

    def test_growing_nested(self):
        self.check_package('growing-nested', "8 2 4 1 8 2\n",
                           ('safe', 'undetermined'))

    def test_growing_atCell(self):
        self.check_package('growing-atCell', "19 3 22 19\n",
                           ('safe', 'undetermined'))

    def test_growing_location(self):
        self.check_package('growing-location', "1\n2\n2 22 19\n",
                           ('safe', 'undetermined'))

    def test_growing_snapshotCall(self):
        self.check_package('growing-snapshotCall', "112\n",
                           ('safe', 'undetermined'))

    def test_growing_resizeHold(self):
        self.check_package('growing-resizeHold', "0 1 [9]\n[0] [0]\n",
                           ('safe', 'undetermined'))

    def test_growing_named(self):
        self.check_package('growing-named', "[0] 1 [0, 2]\n",
                           ('safe', 'undetermined'))

    def test_growing_kinds(self):
        self.check_package('growing-kinds', "19 19 19 2 22 19\n",
                           ('safe', 'undetermined'))

    def test_growing_views(self):
        self.check_package('growing-views', "19 19 2 19 2 22 19\n",
                           ('safe', 'undetermined'))

    def test_growing_pre(self):
        self.check_package('growing-pre', "2 22 19\n",
                           ('safe', 'undetermined'))

    def test_growing_after(self):
        self.check_package('growing-after', "2 22 19\n",
                           ('safe', 'undetermined'))

    def test_growing_index(self):
        self.check_package('growing-index', "9 9 []\n",
                           ('safe', 'undetermined'))

    def test_growing_scoped_example(self):
        self.check_package(HERE.parents[1] / 'examples/scoped_owners/main.thor',
                           '[1, 2, 3] [2, 4, 6] [0, 1, 4, 9, 16]\n',
                           ('safe', 'undetermined'))

    def test_growing_diagnostics(self):
        self.check_slice_edits("growing-", (
            ("lock", "fmt.println(len(a), cap(a), a[:])", "append(&a, 2)",
             "Cannot take a mutable address", "&a"),
            ("empty", "append(&a, 5)", "append(&a, true)", "Cannot convert", "true"),
        ))

    def test_growing_expiration(self):
        # Match the invalid transitions in P3GeneralGrowLimits.lean. Vet
        # may improve its verdict. Never execute any of these programs.
        cases = (
            ("stale", "    a ~:= make([dynamic]int, 1)\n    v := a[:]\n    append(&a, 3)\n    fmt.println(v[0])"),
            ("dead", "    a := make([dynamic]int, 1)\n    b := a\n    delete(a)\n    fmt.println(b)"),
            ("double", "    a := make([dynamic]int, 2)\n    b := a\n    delete(a)\n    delete(b)"),
            ("spread", "    a ~:= make([dynamic]int, 2)\n    append(&a, ..a[:])\n    fmt.println(a)"),
            ("unscoped", "    a ~:= make([dynamic]int, 1)\n    delete(a)"),
            ("reserved", "    a ~:= make([dynamic]int,1,3)\n    v := a[:]\n    reserve(&a, 5)\n    fmt.println(v[0])"),
        )
        for name, body in cases:
            with self.subTest(case=name):
                source = 'package main\nimport "core:fmt"\n\nmain :: proc() {\n' + body + '\n}\n'
                (self.directory / 'main.thor').write_text(source, encoding='utf8')
                report = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                self.assertIn(report.returncode, (0, 3), report.stderr)
                verdict = json.loads(report.stderr)['memory_safety']['verdict']
                self.assertEqual(verdict, 'unsafe' if report.returncode == 3 else 'undetermined')

    def test_owncall_moving(self):
        self.check_package('owncall-moving', "7\n[4, 8]\n",
                           ('safe', 'undetermined'))

    def test_owncall_from_input(self):
        self.check_package('owncall-from_input', "[10, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_pure(self):
        self.check_package('owncall-pure', "[10, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_branch(self):
        self.check_package('owncall-branch', "[9, 3, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_forward(self):
        self.check_package('owncall-forward', "[10, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_pforward(self):
        self.check_package('owncall-pforward', "[10, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_named(self):
        self.check_package('owncall-named', "[9, 11, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_mut(self):
        self.check_package('owncall-mut', "[10, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_explicit(self):
        self.check_package('owncall-explicit', "[10, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_conditional(self):
        self.check_package('owncall-conditional', "[9, 3, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_terminal(self):
        self.check_package('owncall-terminal', "[0, 0, 0]\n")

    def test_owncall_pack(self):
        self.check_package('owncall-pack', "[4, 0] 4 [1, 9]\n",
                           ('safe', 'undetermined'))

    def test_owncall_implicit(self):
        self.check_package('owncall-implicit', "[0, 0, 0]\n")

    def test_owncall_drop(self):
        self.check_package('owncall-drop', "0\n1\n2\n",
                           ('safe', 'undetermined'))

    def test_owncall_again(self):
        self.check_package('owncall-again', "[10, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_from_scoped(self):
        self.check_package('owncall-from_scoped', "[18, 0] [17, 0]\n",
                           ('safe', 'undetermined'))

    def test_owncall_literal(self):
        self.check_package('owncall-literal', "[3, 2, 1]\n")

    def test_owncall_maker(self):
        self.check_package('owncall-maker', "[0, 0, 0]\n")

    def test_owncall_skip(self):
        self.check_package('owncall-skip', "1\n2\n3\n[7] [0, 0]\n",
                           ('safe', 'undetermined'))

    def test_owncall_locked(self):
        self.check_package('owncall-locked', "[0, 0] [0]\n",
                           ('safe', 'undetermined'))

    def test_owncall_pick(self):
        self.check_package('owncall-pick', "[4] [0, 0]\n",
                           ('safe', 'undetermined'))

    def test_owncall_before(self):
        self.check_package('owncall-before', "[7] []\n",
                           ('safe', 'undetermined'))

    def test_owncall_after(self):
        self.check_package('owncall-after', "[7] []\n",
                           ('safe', 'undetermined'))

    def test_owncall_later(self):
        self.check_package('owncall-later', "[42, 5] 6 [42, 5]\n",
                           ('safe', 'undetermined'))

    def test_owncall_debt(self):
        self.check_package('owncall-debt', "[9, 11, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_cycle(self):
        self.check_package('owncall-cycle', "[10, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_both(self):
        self.check_package('owncall-both', "[9, 11, 4] [2, 3, 4]\n",
                           ('safe', 'undetermined'))

    def test_owncall_diagnostics(self):
        self.check_slice_edits("owncall-", (
            ("pure", "slice.clone(xs[1:])", "xs[:]", "cannot return borrowed storage", "[]int"),
            ("pure", "slice.clone(xs[1:])", "copy := xs; return copy", "cannot return borrowed storage", "[]int"),
            ("moving", "slice.clone(work)", "work", "cannot escape its scope", "work"),
            ("moving", "return slice.clone(work)", "b := work; return b", "cannot escape its scope", "b"),
            ("terminal", "fmt.println(a)", "a[0] = 4", "read-only slice access", "a[0]"),
            ("debt", "return own", "return slice.clone(xs)", "named allocation 'own'", "own"),
            ("debt", "return own", "if len(own) > 0 { return slice.clone(xs) }\n    return own", "named allocation 'own'", "own"),
            ("debt", "own[1] = 11", "other := slice.clone(xs)\n    other[0] = 2\n    own[1] = 11", "named allocation 'other'", "other"),
            ("debt", "return own", "return own[1:]", "cannot return borrowed storage", "[]int"),
        ))

    def test_owncall_stale_results(self):
        # Check the verdict only. Never execute these programs.
        source = (FIXTURES / 'owncall-terminal' / 'main.thor').read_text()
        for text in (source.replace('return make([]int, 3)',
                                    'a := make([]int, 3); defer delete(a); return a'),
                     source.replace('fmt.println(a)', 'delete(a)'),
                     source.replace('fmt.println(a)', 'delete(a)').replace('~:>', '~:=')):
            with self.subTest(text=text):
                (self.directory / 'main.thor').write_text(text)
                report = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                self.assertEqual(report.returncode, 3, report.stderr)
                self.assertEqual(json.loads(report.stderr)['memory_safety']['verdict'], 'unsafe')

    def test_slicelit_returned(self):
        self.check_package('slicelit-returned', "7\n",
                           ('safe', 'undetermined'))

    def test_slicelit_own(self):
        self.check_package('slicelit-own', "[0, 8]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_repay(self):
        self.check_package('slicelit-repay', "[0, 27]\n",
                           ('safe', 'undetermined'))

    def test_slicelit_sub(self):
        self.check_package('slicelit-sub', "[8, 9]\n8\n",
                           ('safe', 'undetermined'))

    def test_seqmake_length(self):
        self.check_package('seqmake-length', "2\n[0, 0]\n[4, 5]\n", ('safe',))

    def test_seqmake_lengths(self):
        self.check_package('seqmake-lengths', "[2, 3, 4]\n", ('safe',))

    def test_seqmake_zeros(self):
        self.check_package('seqmake-zeros', "0\n3\n", ('safe', 'undetermined'))

    def test_seqmake_repeated(self):
        self.check_package('seqmake-repeated', "[1, 0]\n[0, 2, 0]\n[0, 0, 3, 0]\n", ('safe', 'undetermined'))

    def test_seqmake_branch(self):
        self.check_package('seqmake-branch', "2\n2\n", ('safe', 'undetermined'))

    def test_dims_shapes(self):
        self.check_package('dims-shapes', "[0, 0, 0, 6]\n[0, 6, 0, 0, 0]\n", ('safe', 'undetermined'))

    def test_dims_zeros(self):
        self.check_package('dims-zeros', "0 false false 0 1 false\n7 true false\n", ('safe', 'undetermined'))

    def test_dims_extents(self):
        self.check_package('dims-extents', "[3, 0]\n[0, 7]\n[[false, false], [false, false]]\n", ('safe', 'undetermined'))

    def test_dims_barrier(self):
        self.check_package('dims-barrier', "visit\n9 5\n", ('safe', 'undetermined'))

    def test_dims_constfn(self):
        self.check_package('dims-constfn', "[0, 3, 0]\n", ('safe', 'undetermined'))

    def test_dims_typed(self):
        self.check_package('dims-typed', "9 4 4 5\n", ('safe', 'undetermined'))

    def test_dims_advanced(self):
        self.check_package('dims-advanced', "[1, 2]\n12\n", ('safe', 'undetermined'))

    def test_dims_bundled(self):
        source = THOR.parent / 'examples' / 'comptime_modes' / 'demo.thor'
        self.check_package(source, '49 49 49 49 9 16\n', ('safe', 'undetermined'))

    def test_dims_barrier_demand(self):
        file = self.directory / 'main.thor'
        file.write_text('package main\nimport "core:fmt"\n'
                        'work :: proc(x: int) -> int { return #runtime (x+1) }\n'
                        'wrapper :: proc(x: int) -> int { return work(x) }\n'
                        'ANSWER :: #run wrapper(7)\n'
                        'main :: proc() { fmt.println(ANSWER) }\n', encoding='utf8')
        for mode in ('normal', 'override', 'aggressive', 'required', 'normal'):
            with self.subTest(mode=mode):
                cmd = self.run_command(THOR, 'run', '.', '--comptime=' + mode)
                if mode == 'override':
                    self.assertEqual(cmd.returncode, 0, cmd.stderr)
                    self.assertEqual(cmd.stdout, '8\n')
                else:
                    self.assertNotEqual(cmd.returncode, 0, cmd.stdout)
                    self.assertIn('#runtime', cmd.stderr)
                    self.assertIn('main.thor(3:', cmd.stderr)

    def test_init_calls(self):
        self.check_package('init-calls', '4 16\n', ('safe', 'undetermined'))

    def test_init_chain(self):
        self.check_package('init-chain', '3 6 10\n', ('safe', 'undetermined'))

    def test_init_texts(self):
        self.check_package('init-texts', 'demo true\n', ('safe', 'undetermined'))

    def test_init_reentrant(self):
        self.check_package('init-reentrant', '30 9\n', ('safe', 'undetermined'))

    def test_init_deferred(self):
        self.check_package('init-deferred', '11 55\n', ('safe', 'undetermined'))

    def test_init_borrowed(self):
        # Scalar transfer and fn ownership are separate obligations.
        file = self.directory / 'main.thor'
        file.write_text('package main\nimport "core:fmt"\n'
                        'TEXT :: version()\nversion :: fn() -> string { "demo" }\n'
                        'main :: proc() {fmt.println(TEXT)}\n', encoding='utf8')
        for flags in PROFILES:
            with self.subTest(flags=flags):
                built = self.run_command(THOR, 'build', *flags)
                self.assertNotEqual(built.returncode, 0, built.stdout)
                self.assertIn('cannot return borrowed storage', built.stderr)
                self.assertIn('main.thor(4:', built.stderr)

    def test_use_scope(self):
        self.check_package('use-scope', 'before\nnested\nclosing nested\nafter\n',
                           ('safe', 'undetermined'))

    def test_use_namespace(self):
        self.check_package('use-namespace', "1\nok 2\n", ('safe', 'undetermined'))

    def test_use_hidden(self):
        self.check_package('use-hidden', "[-2, -1, 0]\n", ('safe', 'undetermined'))

    def test_use_picked(self):
        self.check_package('use-picked', "value=3\ndone\n", ('safe', 'undetermined'))

    def test_use_select_strings(self):
        self.check_package('use-select-strings', "true true false\n", ('safe', 'undetermined'))

    def test_use_alias_cross(self):
        self.check_package('use-alias-cross', "3\n5\n7\n", ('safe', 'undetermined'))

    def test_use_qualified(self):
        self.check_package('use-qualified', "true true false\n7\n", ('safe', 'undetermined'))

    def test_bundled_repetition(self):
        source = THOR.parent / 'examples' / 'string-repetition' / 'main.thor'
        self.check_package(source, 'aaa aaab aaaaaaaaaaaaz hi!hi! ---\n', ('safe', 'undetermined'))

    def test_bundled_callbacks(self):
        source = THOR.parent / 'examples' / 'pure_callbacks' / 'demo.thor'
        self.check_package(source, 'compile time: 49\nruntime square: 64\nruntime triple: 24\n',
                           ('safe', 'undetermined'))

    def test_control_post(self):
        self.check_package('control-post', 'leave 0\npost 0\nbody 1\nleave 1\npost 1\nleave 2\nafter 9\n',
                           ('safe', 'undetermined'))

    def test_control_update(self):
        self.check_package('control-update', '11 22\n1 2\n13 24\n3 4\n',
                           ('safe', 'undetermined'))

    def test_control_print(self):
        self.check_package('control-print', '1\n2\n3\nn=1 2 3 true\n',
                           ('safe', 'undetermined'))

    def test_direct_result_update(self):
        path = self.directory / 'main.thor'
        source = (FIXTURES / 'control-update/main.thor').read_text()
        path.write_text(source.replace('defer x += 10', 'defer x = x+10'))
        for action in ('build', 'run', 'vet'):
            with self.subTest(action=action):
                result = self.run_command(THOR, action)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('main.thor(5:11)', result.stderr)
                self.assertIn('Assignments to named return values', result.stderr)

    def test_param_order(self):
        self.check_package('param-order', '6\n8\n7\n4\n9\n6\n',
                           ('safe', 'undetermined'))

    def test_param_branch(self):
        self.check_package('param-branch', '-2\n4\n',
                           ('safe', 'undetermined'))

    def test_param_loop(self):
        self.check_package('param-loop', '120\n24\n',
                           ('safe', 'undetermined'))

    def test_param_same(self):
        self.check_package('param-same', '3\n2\n',
                           ('safe', 'undetermined'))

    def test_field_formation(self):
        path = self.directory / 'main.thor'
        path.write_text('package main\nimport "core:fmt"\n'
                        'main :: proc() { fmt.println(f"{true:x}") }\n')
        for action in ('build', 'run', 'vet'):
            result = self.run_command(THOR, action)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('main.thor(3:33)', result.stderr)
            self.assertIn('Boolean formatting requires', result.stderr)

    def test_typed_concatenation(self):
        # The two programs differ only in a local binding's writability.
        original = (FIXTURES / 'typed-concatenation/main.thor').read_text()
        path = self.directory / 'main.thor'
        for immutable in (True, False):
            path.write_text(original if immutable else original.replace(' > ', ' = '))
            for action in ('build', 'run', 'vet'):
                with self.subTest(immutable=immutable, action=action):
                    result = self.run_command(THOR, action)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    if action == 'run':
                        self.assertEqual(result.stdout, '[1, 0.25]\n[1, 2, 3]\n')

    def test_native_widths(self):
        expected = ('0.1\n0.1\n0.1\n2048\n2052\n1.6777216e+07\n1.677722e+07\n'
                    '9.007199254740992e+15\n9.007199254740996e+15\n'
                    '0.1235\n0.12345679\n0.123456789\n-0\n')
        self.check_package('native-widths', expected, ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text(encoding='utf8')
        for before, after, where in (
                ('small(half)', 'small(single)', '12:23'),
                ('medium(single)', 'medium(double)', '13:24'),
                ('large(double)', 'large(half)', '14:23'),
                ('medium(16777217)', 'medium(3.5e38)', '17:24')):
            path.write_text(source.replace(before, after), encoding='utf8')
            for command in ('check', 'build', 'run', 'vet'):
                with self.subTest(command=command, change=after):
                    result = self.run_command(THOR, command)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(f'main.thor({where})', result.stderr)

    def test_typed_signatures(self):
        self.check_package('typed-signatures', '2\n3\n0.3\n0.25\n2\n3\n4\n5\n',
                           ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text(encoding='utf8')
        for before, after, where, why in (
                ('n: f64 = 3', 'n: int = 2.5', '9:14', 'int'),
                ('show(false, 5)', 'n := 5; show(false, n)', '18:25', 'f64'),
                ('show(false, 5)', 'if false { show(true, false) }', '18:27', 'f64'),
                ('b ? x : y', 'b', '5:5', 'f64')):
            changed = source.replace(before, after)
            self.assertNotEqual(changed, source)
            path.write_text(changed, encoding='utf8')
            for command in ('check', 'build', 'run', 'vet'):
                with self.subTest(command=command, change=after):
                    result = self.run_command(THOR, command)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(f'main.thor({where})', result.stderr)
                    self.assertIn(why, result.stderr)

    def test_constant_expression_boundaries(self):
        common = '0.3\n7\n16\n-0\n9223372036854775807\n-9223372036854775808\n'
        expected = common + '0.4\n1\n' + common + '-0\n1\n'
        self.check_package('constant-expressions', expected, ('safe', 'undetermined'))
        # A typed local rounds at initialization. A mathematical constant
        # expression with no intervening binding keeps the extra unit.
        path = self.directory / 'main.thor'
        source = path.read_text(encoding='utf8')
        changed = source.replace('x :> (10000000000000000.0 + 1.0)',
                                 'n := 10000000000000000.0\n    x :> (n + 1.0)')
        path.write_text(changed, encoding='utf8')
        for flags in PROFILES:
            result = self.run_command(THOR, 'run', *flags)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, common + '0.4\n0\n' + common + '-0\n0\n')

    def test_scalar_decimal_display(self):
        tail = '999999\n1e+06\n0.0001\n1e-05\n1.2345678901234567\n9.007199254740992e+15\n1.25\n'
        self.check_package('native-number', '3.5\n' + tail + '0.1\n' + tail,
                           ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text(encoding='utf8')
        path.write_text(source.replace('3.5', '-3.5'), encoding='utf8')
        changed = self.run_command(THOR, 'run')
        self.assertEqual(changed.returncode, 0, changed.stderr)
        self.assertEqual(changed.stdout, '-3.5\n' + tail + '0.1\n' + tail)

    def test_source_composition(self):
        self.check_package('source-composition', '16\n4\n0\n1\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        original = path.read_text(encoding='utf8')
        # The multiplier for show(4) now comes from the other arm.
        path.write_text(original.replace('n < 10', 'n < 4'), encoding='utf8')
        changed = self.run_command(THOR, 'run')
        self.assertEqual(changed.returncode, 0, changed.stderr)
        self.assertEqual(changed.stdout, '12\n4\n0\n1\n')
        path.write_text(original.replace('3 : 2', '3 : false'), encoding='utf8')
        for action in ('build', 'run', 'vet'):
            bad = self.run_command(THOR, action)
            self.assertNotEqual(bad.returncode, 0, bad.stderr)
            self.assertIn('main.thor(5:', bad.stderr)
            self.assertEqual(bad.stdout, '')

    def test_linked_recursion(self):
        expected = '1\n2\n3\n4\n10\n0\n'
        self.check_package('linked-recursion', expected, ('safe', 'undetermined'))
        original = self.directory / 'total.thor'
        first = self.directory / 'aa.thor'
        original.rename(first)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, expected)
        for duplicate in (True, False):
            if duplicate:
                shutil.copyfile(first, original)
            else:
                original.unlink()
                first.unlink()
            for command in ('build', 'run', 'vet'):
                with self.subTest(duplicate=duplicate, command=command):
                    failed = self.run_command(THOR, command)
                    self.assertEqual(failed.returncode, 1, failed.stderr)
                    self.assertIn('total', failed.stderr)
                    self.assertNotIn(expected, failed.stdout)

    def test_control_choices_and_named_failure(self):
        expected = '11\n22\n0\n1\n2\n4\n10\n0\n2\n2\n4\n8\n7\n7\n3 false\n3 false\n'
        self.check_package('choice-order', expected, ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        path.write_text(source.replace('case: break', 'case: fallthrough'))
        for verb in ('check', 'build', 'run', 'vet'):
            with self.subTest(verb=verb):
                refused = self.run_command(THOR, verb)
                self.assertEqual(refused.returncode, 1, refused.stderr)
                self.assertIn('(26:15)', refused.stderr)
                self.assertIn('fallthrough', refused.stderr)
                self.assertNotIn('11\n22\n', refused.stdout)

    def test_deferred_result_snapshots(self):
        expected = '20\n1\n11\n3\n21\n103\n3\n8\n108\n8\n'
        self.check_package('return-capture', expected, ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        bare = source.replace('return mark(3)', 'answer = mark(3)\n            return')
        bare = bare.replace('return mark(8)', 'answer = mark(8)\n    return')
        extra = source.replace('defer fmt.println(20 + i)',
                               'defer fmt.println(20 + i)\n        defer answer += 5')
        stopped = source.replace('return mark(3)', 'break').replace('work(3)', 'work(2)')
        pair = """package main
import "core:fmt"
f :: proc(b:bool)->(x, y:int) {
    defer fmt.println(x,y)
    defer x += 10
    defer y += 20
    if b { return 1, 2 }
    x = 3
    y = 4
    return
}
main :: proc() {
    x,y:=f(true)
    fmt.println(x,y)
    x,y=f(false)
    fmt.println(x,y)
}
"""
        for code, output in ((bare, expected), (extra, expected.replace('103', '108')),
                             (stopped, '20\n1\n11\n21\n8\n108\n8\n8\n108\n8\n'),
                             (pair, '11 22\n1 2\n13 24\n3 4\n')):
            path.write_text(code)
            for flags in PROFILES:
                with self.subTest(code=code, flags=flags):
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, output)

    def test_shadowed_parameter_slots(self):
        self.check_package('shadow-slot', '103\n13\n2\n')
        path = self.directory / 'main.thor'
        source = path.read_text()
        # The initializer and final return read the parameter. Only uses in
        # between refer to the inner storage, including both assignments.
        for argument, expected in (('0', '0\n'), ('-1', '-1\n'), ('5', '106\n16\n5\n')):
            path.write_text(source.replace('shadow(2)', f'shadow({argument})'))
            for flags in PROFILES:
                with self.subTest(argument=argument, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, expected)
        path.write_text(source.replace('x :=', 'x :>'))
        for action in ('build', 'run', 'vet'):
            with self.subTest(action=action):
                result = self.run_command(THOR, action)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertEqual(result.stderr.count("Cannot write immutable storage 'x'"), 2)
                for line in (7, 9):
                    self.assertIn(f'main.thor({line}:9)', result.stderr)
                self.assertEqual(result.stderr.count('main.thor(6:9)'), 2)
                self.assertNotIn('main.thor(4:', result.stderr)

    def test_grouped_item_places(self):
        # Both invocations and the standalone file must observe the write
        # through the view. Each selected index has one visible side effect.
        self.check_package('grouped-place', '1\n-2\n6\n2\n1\n-2\n6\n6\n6\n',
                           ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        for variant, expected in (
                (source.replace('a == 6', 'a == 5'), '1\n-2\n6\n2\n3\n-2\n6\n6\n0\n'),
                (source.replace('(row)', 'row').replace('(view)', 'view'),
                 '1\n-2\n6\n2\n1\n-2\n6\n6\n6\n'),
                (source.replace('(view)[mark(-2)] = mark(6)',
                                '(view)[mark(-2)], row[0] = mark(6), mark(7)'),
                 '1\n-2\n6\n7\n2\n1\n-2\n6\n6\n6\n')):
            path.write_text(variant)
            for flags in PROFILES:
                with self.subTest(variant=variant, flags=flags):
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, expected)

    def test_grouped_item_types(self):
        source = (FIXTURES / 'grouped-place' / 'main.thor').read_text()
        path = self.directory / 'main.thor'
        for key in ('[mark(2)]', '[mark(-2)] ='):
            variant = source.replace(key, key.replace(key[1:key.index(']')], 'true'))
            path.write_text(variant)
            for action in ('build', 'run', 'vet'):
                with self.subTest(key=key, action=action):
                    result = self.run_command(THOR, action)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    line = variant[:variant.index('[true]')].count('\n') + 1
                    self.assertIn(f'main.thor({line}:', result.stderr)
                    self.assertIn('true', result.stderr)
                    self.assertEqual(result.stdout, '')

    def test_signed_subscripts(self):
        self.check_package('subscripts', '1\n-1\n-2\n6\n3\n6\n23\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        for limits, expected in (
                ('mark(1):', '1\n-2\n6\n4\n0\n23\n'),
                (':mark(-1)', '-1\n-2\n6\n4\n6\n23\n'),
                ('mark(-4):mark(4)', '-4\n4\n-2\n6\n3\n6\n23\n'),
                ('mark(-5):mark(5)', '-5\n5\n-2\n6\n5\n0\n23\n'),
                ('mark(4):mark(4)', '4\n4\n0\n0\n17\n')):
            variant = source.replace('mark(1):mark(-1)', limits)
            if limits == 'mark(4):mark(4)':
                variant = variant.replace('    middle[mark(-2)] = mark(6)\n', '')
            path.write_text(variant)
            for flags in PROFILES:
                with self.subTest(limits=limits, flags=flags):
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, expected)

    def test_signed_checked_traps_compile(self):
        # A checked runtime failure is a valid translation. Do not run
        # the trapping binaries or rely on an unchecked result.
        source = (FIXTURES / 'subscripts' / 'main.thor').read_text()
        variants = [source.replace('mark(1):mark(-1)', limits) for limits in
                    ('mark(4):mark(2)', 'mark(-6):mark(4)', 'mark(1):mark(6)')]
        variants.append(source.replace('row[2]', 'row[5]'))
        for i, variant in enumerate(variants):
            (self.directory / 'main.thor').write_text(variant)
            with self.subTest(case=i):
                result = self.run_command(THOR, 'build')
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_final_binding(self):
        self.check_package('renew', '0\n3\n6\n')
        path = self.directory / 'main.thor'
        source = path.read_text()
        scoped = source.replace('row :=', 'row ~:=').replace('    defer delete(row)\n', '')
        eager = source.replace('old := row', 'delete(row)').replace('    delete(old)\n', '')
        factory = source.replace(
            'value ::', 'make_row :: fn() -> []int { return make([]int, 1) }\nvalue ::'
        ).replace('row = make([]int, 1)', 'row = make_row()')
        guarded = source.replace('i < n', 'i < n && row[0] < 3')
        nested = source.replace('    delete(old)', '    if n > 0 { defer delete(old) } else { delete(old) }')
        for case, body in [('tilde', scoped), ('eager', eager), ('factory', factory),
                           ('guarded', guarded), ('nested', nested)]:
            path.write_text(body)
            for flags in PROFILES:
                with self.subTest(case=case, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, '0\n3\n3\n' if case == 'guarded' else '0\n3\n6\n')
            vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
            self.assertEqual(vet.returncode, 0, vet.stderr)
            self.assertEqual(json.loads(vet.stderr)['memory_safety']['verdict'], 'safe')

    def test_final_binding_rejections(self):
        source = (FIXTURES / 'renew' / 'main.thor').read_text()
        def span(text, phrase, last=False):
            start = text.rindex(phrase) if last else text.index(phrase)
            return start, start + len(phrase)
        for case, text, message, first in (
                ('missed', source.replace('    delete(old)\n', ''),
                 "named allocation 'row'", 'row'),
                ('retired', source.replace('row[0] = row[0]', 'row[0] = old[0]'),
                 'before this use', 'old[0]'),
                ('twice', source.replace('if i == 3 { return', 'if i == 3 { defer delete(old); return'),
                 'before this cleanup', 'delete(old)')):
            with self.subTest(case=case):
                related = ([span(text, 'return row[0]')] if case == 'missed' else
                           [span(text, 'delete(old)'), span(text, 'make([]int, 1)')])
                self.check_owner_cause(text, message,
                                       [span(text, first, case == 'twice'), *related],
                                       ('build', 'run', 'vet'))

    def test_owned_return_release(self):
        src = (FIXTURES / 'owners' / 'main.thor').read_text()
        for code, message, spans in (
                ('delete(row); return row', 'released', [(162, 172), (149, 160), (115, 129)]),
                ('defer delete(row); return row', 'released', [(168, 178), (155, 166), (115, 129)]),
                ('alias := row; delete(alias); return row', 'released',
                 [(178, 188), (163, 176), (115, 129)]),
                ('extra := make([]int, 1); return row', "named allocation 'extra'", [(149, 154)]),
                ('return row[:]', 'borrowed storage', [(96, 101), (156, 162)])):
            with self.subTest(code=code):
                self.check_owner_cause(src.replace('return row', code), message, spans)

    def test_owned_retained_alias(self):
        source = (FIXTURES / 'owners' / 'main.thor').read_text()
        self.assertEqual(source.encode()[248:249], b'b')
        for statement, primary in (
                ('alias := #runtime(b); alias[0] = 4', (289, 297)),
                ('alias := #runtime(b[:]); alias[0] = 4', (292, 300)),
                ('alias := #runtime(b[-1:1]); alias[-1] = 4', (295, 304)),
                ('alias := #runtime(b[0:1]); alias[0] = 4', (294, 302)),
                ('alias := #runtime(b); second := #runtime(alias); second[0] = 4', (316, 325))):
            # A mutable declaration itself requires writable access. When
            # both aliases are fixed, the write must carry all binding sites.
            with self.subTest(statement=statement):
                self.check_owner_cause(source.replace('fmt.println(read(a))', statement),
                                       'read-only slice access', [(267, 272), (248, 249)],
                                       ('build', 'run', 'vet'))
            fixed = statement.replace(':=', ':>')
            sites = [(248, 249), (267, 272)]
            if 'second' in fixed:
                sites.append((289, 295))
            with self.subTest(statement=fixed):
                self.check_owner_cause(source.replace('fmt.println(read(a))', fixed),
                                       'read-only slice access', [primary, *sites],
                                       ('build', 'run', 'vet'))
        self.check_owner_cause(source.replace('fmt.println(read(a))',
                                              'alias := #runtime(b); fmt.println(read(alias))'),
                               'read-only slice access', [(267, 272), (248, 249)],
                               ('build', 'run', 'vet'))
        for statement, expected in (
                ('alias :> #runtime(b); fmt.println(read(alias))', '8\n8\n'),
                ('alias := #runtime(a); alias[0] = 5; fmt.println(read(a))', '5\n8\n')):
            with self.subTest(statement=statement):
                path = self.directory / 'main.thor'
                path.write_text(source.replace('fmt.println(read(a))', statement))
                result = self.run_command(THOR, 'run')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, expected)

    def test_owned_early_release(self):
        # These edits are checked only by vet. Never launch either program.
        src = (FIXTURES / 'owners' / 'main.thor').read_text()
        path = self.directory / 'main.thor'
        self.assertEqual(src.encode()[235:243], b'relay(4)')
        for change in ('delete(a)', 'alias := a; delete(alias)'):
            with self.subTest(change=change):
                path.write_text(src.replace('a ~:= relay(4)', 'a ~:= relay(4); ' + change))
                result = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                verdict = json.loads(result.stderr)['memory_safety']
                self.assertIn((verdict['verdict'], result.returncode),
                              [('unsafe', 3), ('undetermined', 0)])
                if verdict['verdict'] == 'unsafe':
                    self.assertTrue(verdict['trace'])
                else:
                    self.assertGreater(verdict['undetermined_count'], 0)

    def test_owned_inputs(self):
        for body in ('return xs', 'return xs[:]', 'hold := xs; return hold', 'v := xs[:]; return v'):
            with self.subTest(body=body):
                text = 'package main\nfoo :: fn(xs: []int) -> []int { ' + body + ' }\nmain :: proc() {}\n'
                self.check_owner_cause(text, 'borrowed storage', [(37, 42), (23, 25)],
                                       ('build', 'run', 'vet'))
        for operation, end in (('delete(xs)', 55), ('xs[0] = 5', 54)):
            with self.subTest(operation=operation):
                text = ('package main\nfoo :: fn(xs: []int) -> []int { ' + operation +
                        '; return make([]int, 1) }\nmain :: proc() {}\n')
                self.check_owner_cause(text, 'borrowed from an input', [(45, end)])

    def test_choice(self):
        self.check_package('choice', '13\n15\n', ('safe', 'undetermined'))
        path = self.directory / 'main.thor'
        source = path.read_text()
        active = source.replace('case < 5:', 'case < 21:')
        self.assertEqual(active.encode()[580:585], b'value')
        path.write_text(active)
        for action in ('build', 'run', 'vet'):
            with self.subTest(action=action):
                answer = self.run_command(THOR, action, '--diagnostic-format=json')
                self.assertEqual(answer.returncode, 1, answer.stderr)
                data = json.loads(answer.stderr)
                self.assertEqual(data['error_count'], 1)
                error = data['errors'][0]
                self.assertIn('compile-time known', error['msgs'][0])
                span = error['pos']
                self.assertEqual(Path(span['file']).resolve(), path.resolve())
                self.assertEqual((span['offset'], span['end_offset']), (580, 585))
                self.assertEqual(answer.stdout, '')

    def test_choice_effects(self):
        path = self.directory / 'main.thor'
        # Keep the file path fixed across selector, declaration and body edits.
        for body, expected in (
                ('x := #switch 5 {case: 3; case 5: 1}; fmt.println(x)', 1),
                ('x := #switch 5 {case 5,unknown: 7; case: 3}; fmt.println(x)', 7),
                ('x := #switch 5 {case 3..=5: 8; case: 3}; fmt.println(x)', 8),
                ('x := #switch 5 {case < 8: 9; case < 7: 4; case: 3}; fmt.println(x)', 9),
                ('x := 2; x = #switch 4 {case 4: break; case: 8}; fmt.println(x)', 2),
                ('x := 2; #switch 3 {case 3: x=7; x=x+1; case: x=0}; fmt.println(x)', 8),
                ('when true { v := 3 }; fmt.println(v)', 3),
                ('#switch 3 { case 3: v := 4 }; fmt.println(v)', 4),
                ('when true { fmt.println(7) } else when bad { missing() }', 7),
                ('v :> 4; when false { v = 5 }; fmt.println(v)', 4)):
            path.write_text('package main\nimport "core:fmt"\nmain :: proc() {\n' + body + '\n}\n')
            with self.subTest(body=body):
                result = self.run_command(THOR, 'run')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, f'{expected}\n')

    def test_choice_import(self):
        shutil.copytree(FIXTURES / 'modules', self.directory, dirs_exist_ok=True)
        main = self.directory / 'main.thor'
        calc = self.directory / 'calc' / 'math.thor'
        original = calc.read_text()
        source = main.read_text().replace('bump(answer(5))',
            'bump(#switch calc.LEVEL { case 6: answer(5); case: 0 })')
        bare = source.replace('calc.LEVEL', 'LEVEL').replace('answer, twice', 'answer, twice, LEVEL')
        for text, multiplier, expected in ((source, 3, 21), (source, 4, 9), (bare, 3, 21)):
            with self.subTest(multiplier=multiplier, selected=text == bare):
                main.write_text(text)
                calc.write_text(original + f'\nLEVEL :: 2 * {multiplier}\n')
                result = self.run_command(THOR, 'run')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, f'{expected}\n')

    def test_choice_errors(self):
        path = self.directory / 'main.thor'
        for body, msg in (
                ('x := #switch 5 {case 5: 1}', 'requires a default arm'),
                ('x := 2; x = #switch 4 {case 4: 8}', 'requires a default arm'),
                ('x := #switch 5 {case 5: 1; case: 3; case: 2}', 'only one default arm'),
                ('x := #switch 1 {case 1: 3; case 1: 4; case: 2}', 'Duplicate constant'),
                ('x := #switch 1 {case 1,1: 3; case: 4}', 'Duplicate constant'),
                ('x := #switch 1 {case 0..=2: 3; case 1: 4; case: 2}', 'overlapping constant'),
                ('x := #switch 5 {case 5: 1; case == 5: 3}', 'for equality'),
                ('x :> 4; if false { x = 5 }', 'immutable')):
            path.write_text('package main\nimport "core:fmt"\nmain :: proc() {\n' +
                            body + '\nfmt.println(x)\n}\n')
            with self.subTest(body=body):
                result = self.run_command(THOR, 'build')
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(msg, result.stderr)

    def test_staging_failure_span(self):
        source = (FIXTURES / 'staging' / 'main.thor').read_text()
        active = source.replace('is_zero(1)', 'is_zero(0)')
        self.assertEqual(active.encode()[341:345], b'base')
        path = self.directory / 'main.thor'
        path.write_text(active)
        for action in ('build', 'run', 'vet'):
            with self.subTest(action=action):
                answer = self.run_command(THOR, action, '--diagnostic-format=json')
                self.assertEqual(answer.returncode, 1, answer.stderr)
                data = json.loads(answer.stderr)
                self.assertEqual(data['error_count'], 1)
                error = data['errors'][0]
                self.assertIn('compile-time known', error['msgs'][0])
                span = error['pos']
                self.assertEqual(Path(span['file']).resolve(), path.resolve())
                self.assertEqual((span['offset'], span['end_offset']), (341, 345))
                self.assertEqual(answer.stdout, '')

    def test_recursive_specializations_across_files(self):
        self.check_package('specialize', '2\n3\n2\n')
        # Vary data, source ordering and the generic implementation while
        # keeping the package paths fixed. Reuse must respect each edit.
        for name, old, new, expected in [
                ('main', 'false, mark', 'true, mark', '2\n3\n3\n'),
                ('main', 'pick(false', 'pick(true', '2\n3\n5\n'),
                ('models/data', 'if use_first', 'if !use_first', '2\n3\n3\n'),
                ('main', 'true, mark(2)', 'ready = true', '3\n0\n')]:
            path = self.directory / (name + '.thor')
            original = path.read_text()
            with self.subTest(edit=new):
                self.assertIn(old, original)
                path.write_text(original.replace(old, new, 1))
                result = self.run_command(THOR, 'run')
                path.write_text(original)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, expected)
        restored = self.run_command(THOR, 'run')
        self.assertEqual(restored.returncode, 0, restored.stderr)
        self.assertEqual(restored.stdout, '2\n3\n2\n')

    def test_generic_type_and_name_conflicts(self):
        shutil.copytree(FIXTURES / 'specialize', self.directory, dirs_exist_ok=True)
        for name, old, new, location in [
                ('main', 'amount, 5', 'amount, true', 'data.thor(7:9)'),
                ('main', 'first =', 'second =', 'main.thor(12:58)'),
                ('helper', 'lib.pick', 'models.pick', 'helper.thor(8:22)'),
                ('models/data', 'times - 1', 'false', 'data.thor(14:25)')]:
            path = self.directory / (name + '.thor')
            original = path.read_text()
            with self.subTest(edit=new):
                self.assertIn(old, original)
                path.write_text(original.replace(old, new, 1))
                result = self.run_command(THOR, 'build')
                path.write_text(original)
                self.assertGreater(result.returncode, 0, result.stderr)
                self.assertIn(location, result.stderr)
                self.assertIn('Error:', result.stderr)

    def test_module_graph_and_transitive_edit(self):
        self.check_package('modules', '21\n')
        # This single file is reached directly and through calc/../leaf.
        leaf = self.directory / 'leaf' / 'base.thor'
        original = leaf.read_text()
        for text, expected in [(original.replace('x + 1', 'x + 2'), '24\n'), (original, '21\n')]:
            leaf.write_text(text)
            result = self.run_command(THOR, 'run')
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, expected)

    def test_module_names_and_selection(self):
        shutil.copytree(FIXTURES / 'modules', self.directory, dirs_exist_ok=True)
        path = self.directory / 'main.thor'
        text = path.read_text()
        hidden = text.replace('import * "leaf"', 'import _ "leaf" / bump')
        for src in [hidden, text.replace('bump(', 'leaf.bump(')]:
            path.write_text(src)
            result = self.run_command(THOR, 'run')
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, '21\n')
        for src, problem in [(hidden.replace('bump(', 'leaf.bump('), 'Undeclared name: leaf'),
                             (text.replace('bump(', 'other.bump('), 'Undeclared name: other'),
                             (text.replace('bump(', 'calc.bump('), "'bump' is not declared by 'calc'")]:
            with self.subTest(error=problem):
                path.write_text(src)
                result = self.run_command(THOR, 'build')
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('main.thor(7:17)', result.stderr)
                self.assertIn(problem, result.stderr)
        path.write_text(text.replace('"calc"', '"sdk:calc"'))
        root = self.directory.resolve()
        found = f'-collection:sdk={root}'
        missing = f'-collection:sdk={root / "absent"}'
        result = self.run_command(THOR, 'run', missing, found)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, '21\n')
        bad = self.run_command(THOR, 'build', found, missing)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn('calc', bad.stderr)

    def test_call_execution_and_unwind(self):
        from . import standalone
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'calls.thor').read_text()
        path.write_text(raw)
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        for flags in PROFILES:
            with self.subTest(flags=flags):
                build = self.run_command(THOR, 'build', *flags)
                self.assertEqual(build.returncode, 0, build.stderr)
                launched = self.run_command(image)
                invoked = self.run_command(THOR, 'run', *flags)
                for result in (launched, invoked):
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, '2\n3\n29\n')
        vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        self.assertEqual(vet.returncode, 0, vet.stderr)
        # A checker improvement can change undetermined to safe. Neither
        # result replaces the universal startup proof in P3CallTests.
        self.assertIn(json.loads(vet.stderr)['memory_safety']['verdict'], ('safe','undetermined'))
        output = self.run_command(THOR, 'transpile')
        self.assertEqual(output.returncode, 0, output.stderr)
        package = Path(output.stdout.strip())
        cwd = self.directory.resolve()
        before = standalone.observe_all(cwd, package, True, True)
        paths = standalone.collection_args(cwd, package)
        native = self.run_command('odin', 'run', package, *paths)
        self.assertEqual(native.returncode, 0, native.stderr)
        self.assertEqual(native.stdout, '2\n3\n29\n')
        self.assertEqual(standalone.observe_all(cwd, package, True, True), before)
        self.assertEqual(path.read_text(), raw)

    def test_call_trace_enters_the_callee(self):
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'call_stale.thor').read_bytes()
        path.write_bytes(raw)
        # Inspect only. This has no defined execution past the marked use.
        report = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        self.assertEqual(report.returncode, 3, report.stderr)
        verdict = json.loads(report.stderr)['memory_safety']
        self.assertEqual(verdict['verdict'], 'unsafe')
        sites = [event['pos'] for event in verdict['trace']]
        for site in sites:
            self.assertEqual(Path(site['file']).resolve(), path.resolve())
        spans = [(site['offset'],site['end_offset']) for site in sites]
        self.assertEqual(spans, [(40,139),(58,72),(53,54),(77,78),(91,100),(110,118),(187,193)])
        self.assertEqual([raw[lo:hi] for lo,hi in spans[-2:]], [b'first(b)', b'row[0]'])
        self.assertEqual(path.read_bytes(), raw)

    def test_cross_file_arguments_and_inactive_arm(self):
        # Same source strings as the two-file Lean example.
        path = self.directory / 'main.thor'
        helper = self.directory / 'helper.thor'
        path.write_text('package main\nimport "core:fmt"\nmain :: proc() { fmt.println(delta(7, 2)) }\n')
        body = 'package main\ndelta :: fn(a: int, b: int) -> int { a - b * 2 }\n'
        helper.write_text(body)
        for suffix,expected in [('a - b * 2', '3'), ('(a - b) * 2', '10'), ('b - a * 2','-12')]:
            helper.write_text(body.replace('a - b * 2',suffix))
            for flags in PROFILES:
                with self.subTest(suffix=suffix, flags=flags):
                    invoked = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(invoked.returncode, 0, invoked.stderr)
                    self.assertEqual(invoked.stdout, expected + '\n')
        invalid = ('package main\ndelta :: proc(a: int, b: int) -> int {\n'
                   '    z :> a - b\n    if false { z = 0 }\n    return z\n}\n')
        helper.write_text(invalid)
        for command in ('build','run','vet'):
            with self.subTest(command=command):
                result = self.run_command(THOR,command,'--diagnostic-format=json')
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertEqual(result.stdout, '')
                doc = json.loads(result.stderr)
                self.assertNotIn('memory_safety',doc)
                error, = doc['errors']
                self.assertIn('immutable',error['msgs'][0])
                note, = error['related']
                for item,key in [(error,'z = 0'), (note,'z :>')]:
                    pos = item['pos']
                    self.assertEqual(Path(pos['file']).resolve(), helper.resolve())
                    self.assertEqual((pos['offset'],pos['end_offset']),(invalid.index(key),invalid.index(key)+1))

    def test_scope_execution_matches_the_reference(self):
        from . import standalone
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'scopes.thor').read_bytes()
        path.write_bytes(raw)
        name = self.directory.name + ('.exe' if platform.system() == 'Windows' else '')
        for flags in PROFILES:
            with self.subTest(flags=flags):
                build = self.run_command(THOR, 'build', *flags)
                self.assertEqual(build.returncode, 0, build.stderr)
                binary = self.run_command(self.directory / name)
                invoked = self.run_command(THOR, 'run', *flags)
                for result in (binary, invoked):
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, '10\n')
        vet = self.run_command(THOR, 'vet')
        self.assertEqual(vet.returncode, 0, vet.stderr)
        self.assertIn('Memory safety: safe', vet.stderr + vet.stdout)
        output = self.run_command(THOR, 'transpile')
        self.assertEqual(output.returncode, 0, output.stderr)
        package = Path(output.stdout.strip())
        cwd = self.directory.resolve()
        files = standalone.observe_all(cwd, package, True, True)
        paths = standalone.collection_args(cwd, package)
        native = self.run_command('odin', 'run', package, *paths)
        self.assertEqual(native.returncode, 0, native.stderr)
        self.assertEqual(native.stdout, '10\n')
        self.assertEqual(standalone.observe_all(cwd, package, True, True), files)
        self.assertEqual(path.read_bytes(), raw)

    def test_report_and_cache_options_preserve_the_selected_project(self):
        path = self.directory / 'main.thor'
        for sample, verdict, status in (('scopes', 'safe', 0), ('retired', 'unsafe', 3)):
            raw = (FIXTURES / (sample + '.thor')).read_bytes()
            path.write_bytes(raw)
            baseline = None
            for options in (('--diagnostic-format=json',),
                            ('--diagnostic-format=json', '--unverified', '--no-cache'),
                            ('--unverified=show', '--diagnostic-format', 'json'),
                            ('--unverified=summary', '-json-errors', '--cache-dir', 'cache path'),
                            ('--unverified=summary', '-json-errors', '--cache-dir', 'cache path')):
                with self.subTest(sample=sample, options=options):
                    result = self.run_command(THOR, 'vet', *options)
                    self.assertEqual(result.returncode, status, result.stderr)
                    report = json.loads(result.stderr)['memory_safety']
                    self.assertEqual(report['verdict'], verdict)
                    sites = [(event['pos']['offset'], event['pos']['end_offset'])
                             for event in report['trace']]
                    if baseline is None:
                        baseline = sites
                    self.assertEqual(sites, baseline)
                    self.assertEqual(path.read_bytes(), raw)
            if sample == 'scopes':
                for flags in PROFILES:
                    run = self.run_command(THOR, 'run', *flags, '--no-cache', '--', '--unverified=error')
                    self.assertEqual((run.returncode, run.stdout), (0, '10\n'), run.stderr)
        # An unverified reporting option alone does not enable extra vet
        # checks in build or run. Never attempt to execute the retired fixture.
        path.write_bytes((FIXTURES / 'scopes.thor').read_bytes())
        for command in ('build', 'run'):
            result = self.run_command(THOR, command, '--unverified')
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('--unverified requires Thor vet checks', result.stderr)

    def test_scope_retired_read_has_the_exact_feasible_trace(self):
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'retired.thor').read_bytes()
        path.write_bytes(raw)
        # Inspect only. An invalid memory access has no required result.
        plain = self.run_command(THOR, 'vet')
        self.assertEqual(plain.returncode, 3, plain.stderr)
        self.assertIn('Memory safety: unsafe', plain.stdout + plain.stderr)
        report = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        self.assertEqual(report.returncode, 3, report.stderr)
        doc = json.loads(report.stderr)
        events = doc['memory_safety']['trace']
        self.assertEqual(doc['memory_safety']['verdict'], 'unsafe')
        positions = [event['pos'] for event in events]
        for pos in positions:
            self.assertEqual(Path(pos['file']).resolve(), path.resolve())
        # Same half-open spans as P3BlockTests.trace. Allocation is
        # evaluated before binding the variable on its left.
        self.assertEqual([(p['offset'], p['end_offset']) for p in positions],
                         [(39,134),(57,71),(52,53),(76,77),(90,99),(109,113)])
        self.assertEqual(raw[109:113], b'b[0]')
        self.assertEqual(path.read_bytes(), raw)

    def test_mapping_commands(self):
        path = self.directory / 'main.thor'
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        order = (FIXTURES / 'mapping/order.thor').read_bytes()
        named = (FIXTURES / 'mapping/named.thor').read_bytes()
        nested = (FIXTURES / 'mapping/nested.thor').read_bytes()
        inputs = '[3, -5, 1, 7, 3]'
        for name, raw, expected in [
                ('order', order, ['[2, 4, 6, 8]']),
                ('named', named, ['91', '[4, -4, 2, 8, 4]', inputs]),
                ('nested', nested, ['[10, -8]', '[]']),
                ('one worker', order.replace(b'workers=2', b'workers=1'),
                 ['1', '2', '3', '4', '[2, 4, 6, 8]']),
                ('one job', named.replace(b'jobs=a', b'jobs=a[1:2]'), ['91', '[-4]', inputs]),
                ('empty', named.replace(b'jobs=a', b'jobs=a[:0]'), ['91', '[]', inputs])]:
            path.write_bytes(raw)
            for flags in PROFILES:
                with self.subTest(name=name, flags=flags):
                    built = self.run_command(THOR, 'build', path.name, *flags)
                    self.assertEqual(built.returncode, 0, built.stderr)
                    direct = self.run_command(image)
                    run = self.run_command(THOR, 'run', path.name, *flags)
                    for observed in (direct, run):
                        self.assertEqual(observed.returncode, 0, observed.stderr)
                        lines = observed.stdout.splitlines()
                        if name == 'order':
                            # Chunks can overlap. Each individual chunk stays
                            # ordered and the caller cannot print before join.
                            calls, lines = lines[:4], lines[4:]
                            self.assertCountEqual(calls, ['1', '2', '3', '4'])
                            self.assertLess(calls.index('1'), calls.index('2'))
                            self.assertLess(calls.index('3'), calls.index('4'))
                        self.assertEqual(lines, expected)
                    image.unlink()
            result = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(json.loads(result.stderr)['memory_safety']['verdict'], ('safe', 'undetermined'))
            self.assertEqual(path.read_bytes(), raw)

    def test_mapping_failure_boundary(self):
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'mapping/negative.thor').read_bytes()
        self.assertEqual(raw[151:183], b'b.pmap(a[:0], twice, workers=-1)')
        path.write_bytes(raw)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'run', path.name, *flags)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('pmap: workers must be nonnegative', result.stderr)
                # The release runtime can omit the source prefix. Whenever
                # one is supplied, it must still refer to the original call.
                if not flags or 'main.thor(' in result.stderr:
                    self.assertIn('main.thor(9:11)', result.stderr)
                self.assertEqual(result.stdout, '')
        path.write_bytes(raw.replace(b'twice, workers=-1', b'nil'))
        invalid = self.run_command(THOR, 'check', path.name)
        self.assertNotEqual(invalid.returncode, 0)
        self.assertIn('mapping callback', invalid.stderr)
        # Inspect the stale slice statically. Never execute this variant.
        raw = (FIXTURES / 'mapping/stale.thor').read_bytes()
        self.assertEqual(raw[177:195], b'b.pmap(old, twice)')
        path.write_bytes(raw)
        vet = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
        self.assertIn(vet.returncode, (0, 3), vet.stderr)
        verdict = json.loads(vet.stderr)['memory_safety']['verdict']
        self.assertIn((verdict, vet.returncode), {('unsafe', 3), ('undetermined', 0)})
        self.assertEqual(path.read_bytes(), raw)

    def test_value_hash_replay(self):
        # Compare explicit FNV64a selection through basic and direct calls.
        # An octet escape and a UTF-8 character can produce different bytes.
        expected = {
            'text': '11831194018420276491 14695981039346656037\n6208927799098176170\n',
            'bytes': ('15657387632538499263 15657387632538499263\n'
                      '775192014602372663 12638352127299873646\n'),
            'direct': '17249556772767078167 17249556772767078167 true\n',
        }
        self.replay_values('value_hash', expected, {'text', 'direct'})

    def test_number_replay(self):
        cases = {
            'whole': '40 11 10\n',
            'fraction': '27/8 7 12\n',
            'large': f'{123456789012345678901234567890 * 10**21} {2**100}\n-2 -1 -2\n',
            'operators': '1 -5 -8 -6 6 -4 -14\n2 -1 -1 512\n-3/2 1/2 1/1 -2/7\n',
            'scoped': '5 2/3 5/1 0\n',
        }
        self.replay_values('numbers', cases, {'scoped'})

    def replay_values(self, folder, cases, undecided):
        root = FIXTURES / folder
        path = self.directory / 'main.thor'
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        for name, output in cases.items():
            raw = (root / (name + '.thor')).read_bytes()
            path.write_bytes(raw)
            for flags in PROFILES:
                with self.subTest(name=name, flags=flags):
                    built = self.run_command(THOR, 'build', path.name, *flags)
                    self.assertEqual(built.returncode, 0, built.stderr)
                    direct = self.run_command(image)
                    launched = self.run_command(THOR, 'run', path.name, *flags)
                    for observed in (direct, launched):
                        self.assertEqual(observed.returncode, 0, observed.stderr)
                        self.assertEqual(observed.stdout, output)
                    image.unlink()
            vet = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
            self.assertEqual(vet.returncode, 0, vet.stderr)
            verdict = json.loads(vet.stderr)['memory_safety']['verdict']
            # Some library calls and scoped conversions are still unresolved in vet.
            self.assertIn(verdict, ('safe', 'undetermined') if name in undecided else ('safe',))
            self.assertEqual(path.read_bytes(), raw)

    def test_number_rejection(self):
        root = FIXTURES / 'numbers'
        path = self.directory / 'main.thor'
        for name, old, new, location, message in [
            ('whole', 'a *= 2', 'a = Rational(3, 2)', '10:9', 'Rational'),
            ('whole', 'a *= 2', 'a = Integer(1) ** -1', '10:23', 'nonnegative exponent'),
            ('fraction', 'Rational(-2, -3)', 'Rational(2, 0)', '9:21', 'denominator'),
            ('large', 'Integer(-7) / 3', 'Integer(-7) / 0', '10:31', 'divisor'),
            ('fraction', 'x = Rational(-2, -3) ** -3', 'x.numerator = Integer(9)', '9:5', 'Error:'),
            ('scoped', 'a += 3', 'x = Rational(1, 2)', '8:5', 'Error:'),
        ]:
            text = (root / (name + '.thor')).read_text()
            self.assertEqual(text.count(old), 1)
            path.write_text(text.replace(old, new))
            for action in ('check', 'build', 'vet'):
                with self.subTest(name=name, action=action, change=new):
                    refused = self.run_command(THOR, action, path.name)
                    self.assertEqual(refused.returncode, 1, refused.stderr)
                    self.assertIn(f'main.thor({location})', refused.stderr)
                    self.assertIn(message, refused.stderr)
                    self.assertIn(new, refused.stderr)

    def test_worker_replay(self):
        root = FIXTURES / 'workers'
        path = self.directory / 'main.thor'
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        for name, output in [('ranges', '2\n2\n'), ('owner', '3\n'),
                             ('readers', '0\n'), ('endpoint', '1\n')]:
            raw = (root / (name + '.thor')).read_bytes()
            path.write_bytes(raw)
            for flags in PROFILES:
                with self.subTest(name=name, flags=flags):
                    built = self.run_command(THOR, 'build', path.name, *flags)
                    self.assertEqual(built.returncode, 0, built.stderr)
                    direct = self.run_command(image)
                    launched = self.run_command(THOR, 'run', path.name, *flags)
                    for observed in (direct, launched):
                        self.assertEqual(observed.returncode, 0, observed.stderr)
                        self.assertEqual(observed.stdout, output)
                    image.unlink()
            vet = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
            self.assertEqual(vet.returncode, 0, vet.stderr)
            self.assertEqual(json.loads(vet.stderr)['memory_safety']['verdict'], 'safe')
            self.assertEqual(path.read_bytes(), raw)

    def test_worker_deferred_binding_survives_only_without_transfer(self):
        raw = (FIXTURES / 'workers' / 'owner.thor').read_text()
        base = raw.replace("    delete(b)\n", "")
        path = self.directory / 'main.thor'
        for before, owner in [('send', 'a'), ('next', 'b')]:
            code = base.replace(before + ' :=', f'defer delete({owner})\n    {before} :=')
            path.write_text(code)
            for command in ('check', 'build', 'vet'):
                with self.subTest(owner=owner, command=command):
                    result = self.run_command(THOR, command)
                    if owner == 'a':
                        self.assertEqual(result.returncode, 1, result.stderr)
                        self.assertIn('main.thor(13:11)', result.stderr)
                        self.assertIn('deferred or scoped release requires a live whole owner', result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(path.read_text(), code)
            if owner == 'b':
                for flags in PROFILES:
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, '3\n')

    def test_worker_refusal(self):
        root = FIXTURES / 'workers'
        path = self.directory / 'main.thor'
        changes = [
            ('ranges', 'a, 2, 5', 'a, 1, 5', 13, 14, 'range may overlap'),
            ('ranges', 'w.wait(left)', 'w.wait(right)', 15, 5, 'Complete a job once'),
            ('ranges', 'w.wait(left)', '', 16, 17, 'worker has exclusive'),
            ('readers', '_ = xs[i]', 'xs[i] = xs[i] + 1', 12, 22, 'read worker'),
            ('owner', 'delete(b)', 'delete(a)', 18, 12, 'use requires'),
            ('endpoint', 'w.wait(k)', 'defer w.wait(k)', 15, 17, 'worker has exclusive'),
        ]
        for name, before, after, line, col, message in changes:
            original = (root / (name + '.thor')).read_text()
            self.assertEqual(original.count(before), 1)
            changed = original.replace(before, after)
            path.write_text(changed)
            for command in ('check', 'build', 'vet'):
                with self.subTest(name=name, change=after, command=command):
                    result = self.run_command(THOR, command)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn(f'main.thor({line}:{col})', result.stderr)
                    self.assertIn('contract:', result.stderr)
                    self.assertIn(message, result.stderr)
                    self.assertEqual(path.read_text(), changed)

    def test_shared_ticket_commands(self):
        path = self.directory / 'main.thor'
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        for name, output in [('owners', 'false false true false 42'), ('child', 'false false'),
                             ('copies', '5 31'), ('defer', 'true false'), ('loop', '17')]:
            raw = (FIXTURES / 'tickets' / (name+'.thor')).read_bytes()
            path.write_bytes(raw)
            for flags in PROFILES:
                with self.subTest(name=name, flags=flags):
                    built = self.run_command(THOR, 'build', path.name, *flags)
                    self.assertEqual(built.returncode, 0, built.stderr)
                    direct = self.run_command(image)
                    run = self.run_command(THOR, 'run', path.name, *flags)
                    for observed in (direct, run):
                        self.assertEqual(observed.returncode, 0, observed.stderr)
                        self.assertEqual(observed.stdout, output.replace(' ', '\n')+'\n')
                    image.unlink()
            result = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
            self.assertEqual(result.returncode, 0, result.stderr)
            verdict = json.loads(result.stderr)['memory_safety']['verdict']
            if name in ('defer', 'loop'):
                self.assertIn(verdict, ('safe', 'undetermined'))
            else:
                self.assertEqual(verdict, 'safe')
            self.assertEqual(path.read_bytes(), raw)

    def test_expired_ticket_has_a_defined_trap(self):
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'tickets/expired.thor').read_bytes()
        self.assertEqual(raw[293:306], b'shared.get(t)')
        for mode, body, message in [
                ('get', raw, 'shared.get needs a live read or write guard'),
                ('set', raw.replace(b'try_read', b'try_write').replace(
                    b'fmt.println(shared.get(t))', b'shared.set(t, 0)\n    fmt.println(1)'),
                 'shared.set needs a live write guard')]:
            path.write_bytes(body)
            for flags in PROFILES:
                with self.subTest(mode=mode, flags=flags):
                    built = self.run_command(THOR, 'build', path.name, *flags)
                    self.assertEqual(built.returncode, 0, built.stderr)
                    result = self.run_command(THOR, 'run', path.name, *flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(message, result.stderr)
                    self.assertNotIn('\n1\n', '\n'+result.stdout)
            # A library guard that fails before dereferencing is a
            # runtime trap. It is not evidence of a bad heap read.
            vet = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
            self.assertEqual(vet.returncode, 0, vet.stderr)
            self.assertIn(json.loads(vet.stderr)['memory_safety']['verdict'], ('safe', 'undetermined'))
            self.assertEqual(path.read_bytes(), body)

    def test_graph_copy_and_shallow_assignment(self):
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'graph/cycle.thor').read_bytes()
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        # One backing cell for both edges, then two distinct children.
        # Equal payloads alone cannot establish their identity.
        split = raw.replace(b'a.right = &b', b'z := Node{value=8}\n    z.left = &a\n    a.right = &z')
        for body, first in ((raw, 12), (split, 8)):
            path.write_bytes(body)
            for flags in PROFILES:
                with self.subTest(shared=body == raw, flags=flags):
                    built = self.run_command(THOR, 'build', path.name, *flags)
                    self.assertEqual(built.returncode, 0, built.stderr)
                    direct = self.run_command(image)
                    run = self.run_command(THOR, 'run', path.name, *flags)
                    for observed in (direct, run):
                        self.assertEqual(observed.returncode, 0, observed.stderr)
                        self.assertEqual(observed.stdout, f'{first}\n7\n5\n3\n')
                    image.unlink()
            result = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
            self.assertEqual(result.returncode, 0, result.stderr)
            doc = json.loads(result.stderr)
            self.assertIn(doc['memory_safety']['verdict'], ('safe', 'undetermined'))
            self.assertEqual(path.read_bytes(), body)

    def test_graph_generation_after_deepfree(self):
        # Check only. Never run a program with a reachable stale read.
        raw = (FIXTURES / 'graph/expired.thor').read_bytes()
        path = self.directory / 'main.thor'
        self.assertEqual(raw[305:312], b'h.value')
        for body in (raw, raw.replace(b'x := h.value', b'x := c.value')):
            path.write_bytes(body)
            result = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
            doc = json.loads(result.stderr)
            self.assertIn((result.returncode, doc['memory_safety']['verdict']),
                          ((0, 'undetermined'), (3, 'unsafe')))
            self.assertEqual(path.read_bytes(), body)

    def test_graph_nil_and_independent_destinations(self):
        path = self.directory / 'main.thor'
        header = ('package main\nimport "core:fmt"\nimport "thor:basic"\n'
                  'Tree :: struct {value: int, next: ^Tree}\nmain :: proc() {\na := Tree{value=1}\n')
        clone = 'c, e := basic.deepclone(b)\nif e != .None { panic("clone") }\n'
        drop = 'f := basic.deepfree(c)\nif f != .None { panic("free") }\n'
        absent = header + 'b := a.next\n' + clone + drop + 'fmt.println(2)\n}\n'
        second = (header + 'a.next = &a\nb := a.next\n' + clone +
                  'd, g := basic.deepclone(c)\nif g != .None { panic("clone") }\n'
                  'c.value = 9\n' + drop +
                  'x := d.next.value\nfmt.println(x)\n'
                  'i := basic.deepfree(d)\nif i != .None { panic("free") }\n}\n')
        for body, expected in ((absent, '2\n'), (second, '1\n')):
            path.write_text(body, encoding='utf-8')
            for flags in PROFILES:
                with self.subTest(source=expected, flags=flags):
                    run = self.run_command(THOR, 'run', path.name, *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, expected)

    def test_nested_arena_generations_and_return(self):
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'arena/nested.thor').read_bytes()
        path.write_bytes(raw)
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        for flags in PROFILES:
            with self.subTest(flags=flags):
                built = self.run_command(THOR, 'build', path.name, *flags)
                self.assertEqual(built.returncode, 0, built.stderr)
                direct = self.run_command(image)
                run = self.run_command(THOR, 'run', path.name, *flags)
                for observed in (direct, run):
                    self.assertEqual(observed.returncode, 0, observed.stderr)
                    self.assertEqual(observed.stdout, '10\n')
                image.unlink()
                self.assertEqual(path.read_bytes(), raw)
        result = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
        self.assertEqual(result.returncode, 0, result.stderr)
        doc = json.loads(result.stderr)
        self.assertIn(doc['memory_safety']['verdict'], ('safe', 'undetermined'))
        self.assertFalse(any('Definite lifetime' in error['msgs'][0] for error in doc['errors']))

    def test_arena_view_outside_its_generation(self):
        # Only inspect this source. Its first bad access is the final read.
        path = self.directory / 'main.thor'
        raw = (FIXTURES / 'arena/expired.thor').read_bytes()
        path.write_bytes(raw)
        result = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
        doc = json.loads(result.stderr)
        self.assertIn((result.returncode, doc['memory_safety']['verdict']),
                      ((0, 'undetermined'), (3, 'unsafe')))
        error, = [item for item in doc['errors'] if 'Definite lifetime' in item['msgs'][0]]
        self.assertIn('lifetime ended', error['msgs'][0])
        pos = error['pos']
        self.assertEqual(Path(pos['file']).resolve(), path.resolve())
        self.assertEqual((pos['offset'], pos['end_offset']), (274, 278))
        self.assertEqual(raw[274:278], b'b[0]')
        self.assertIn((222, 223), [(item['pos']['offset'], item['pos']['end_offset'])
                                    for item in error['related']])
        self.assertEqual(raw[222:223], b'c')
        self.assertEqual(path.read_bytes(), raw)

    def test_provisioned_requests_share_path_and_history(self):
        path = self.directory / 'main.thor'
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        for name in ('arithmetic', 'locked', 'arithmetic'):
            raw = (FIXTURES / (name + '.thor')).read_bytes()
            path.write_bytes(raw)
            for command in ('build', 'run', 'vet'):
                with self.subTest(source=name, command=command):
                    result = self.run_command(THOR, command, path.name)
                    self.assertEqual(path.read_bytes(), raw)
                    self.assertEqual(result.stdout, '')
                    if name == 'locked':
                        self.assertEqual(result.returncode, 1, result.stderr)
                        self.assertIn('immutable', result.stderr)
                        self.assertIn('main.thor(6:9)', result.stderr)
                        self.assertIn('main.thor(4:5)', result.stderr)
                        self.assertNotIn('Memory safety:', result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if command == 'build':
                            executed = self.run_command(image)
                            self.assertEqual(executed.returncode, 0, executed.stderr)
                            self.assertEqual(executed.stdout, '')
                        if command == 'vet':
                            self.assertIn('Memory safety: safe', result.stderr)

    def test_scope_mandatory_error_even_in_skipped_arm(self):
        path = self.directory / 'main.thor'
        path.write_bytes((FIXTURES / 'locked.thor').read_bytes())
        for command in ('build','run','vet'):
            with self.subTest(command=command):
                result = self.run_command(THOR, command, '--diagnostic-format=json')
                self.assertEqual(result.returncode, 1, result.stderr)
                doc = json.loads(result.stderr)
                self.assertNotIn('memory_safety', doc)
                error, = doc['errors']
                self.assertIn('immutable', error['msgs'][0])
                note, = error['related']
                for msg, start in ((error,88),(note,52)):
                    pos = msg['pos']
                    self.assertEqual(Path(pos['file']).resolve(), path.resolve())
                    self.assertEqual((pos['offset'],pos['end_offset']), (start,start+1))
                self.assertEqual(result.stdout, '')

    def test_ordinary_executable_and_run(self):
        path = self.directory/'main.thor'
        args = ['two words', '--extra', 'τ']
        for i, flags in enumerate(PROFILES):
            # A different marker on each build detects reuse of an earlier image.
            path.write_text('package main\nimport "core:fmt"\nimport "core:os"\n'
                            'main :: proc() {\n'
                            f'    fmt.println({i}, os.args[1], os.args[2], os.args[3])\n'
                            '    os.exit(17)\n}\n')
            expected = f'{i} two words --extra τ\n'
            for custom in (False, True):
                with self.subTest(flags=flags, explicit=custom):
                    name = 'chosen name' if custom else self.directory.name
                    if platform.system() == 'Windows':
                        name += '.exe'
                    dest = self.directory/name
                    options = [f'-out:{name}'] if custom else []
                    built = self.run_command(THOR, 'build', *flags, *options)
                    self.assertEqual(built.returncode, 0, built.stderr)
                    program = self.run_command(dest, *args)
                    self.assertEqual(program.returncode, 17, program.stderr)
                    self.assertEqual(program.stdout, expected)
            with self.subTest(flags=flags, verb='run'):
                result = self.run_command(THOR, 'run', *flags, '--', *args)
                self.assertEqual(result.returncode, 17, result.stderr)
                self.assertEqual(result.stdout, expected)

    def test_constant_sequences_program(self):
        self.check_package('constant_sequences',
                           'xyxy\nβββ\n6\n2\n4\nh\\ih\\i\ny\nz\n["aaa", "xyxy"]\n'
                           '[1, 2]\n[1, 2]\n[0, 1]\n[[1, 2], [3, 4]]\n'
                           '[0, 0, 0, 2, 0]\n[1, 2, 3]\n[true, false]\n2\n'
                           '[3]\n[1, 2, 3]\n[1, 2, 3]\n2\n',
                           ('safe', 'undetermined'))

    def test_constant_surrogate_bytes_and_repetition(self):
        source = r'''package main
import "core:fmt"
piece :: "\uD800\U0000DFFF"
repeated :: piece * 2
main :: proc() {
    fmt.println(len(repeated), int(repeated[0]), int(repeated[1]), int(repeated[2]))
    values := [5]string{"\uD7FF", "\uE000", "\uD83D\uDE80", "\U0010FFFF", repeated}
    for s in values {
        for c in s { fmt.printf("%d ", int(c)) }
        fmt.println()
    }
}
'''
        expected = ('12 239 191 189\n55295 \n57344 \n65533 65533 \n'
                    '1114111 \n65533 65533 65533 65533 \n')
        (self.directory/'main.thor').write_text(source)
        ref = self.directory/'reference.odin'
        ref.write_text(source.replace('piece * 2', 'piece + piece'))
        for flags in PROFILES:
            with self.subTest(flags=flags):
                native = self.run_command('odin', 'run', ref, '-file', *flags)
                actual = self.run_command(THOR, 'run', 'main.thor', *flags)
                for result in (native, actual):
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, expected)

    def test_constant_sequences_imports(self):
        shutil.copytree(FIXTURES / 'modules', self.directory, dirs_exist_ok=True)
        main = self.directory / 'main.thor'
        calc = self.directory / 'calc' / 'math.thor'
        original = calc.read_text()
        program = main.read_text().replace(
            'answer(5)', 'answer(len(calc.NUMS ++ [3]) + len(calc.CODE))')
        selected = (program.replace('calc.NUMS', 'NUMS').replace('calc.CODE', 'CODE')
                    .replace('answer, twice', 'answer, twice, CODE, NUMS'))
        for source, n, expected in ((program, 2, 21), (program, 3, 23), (selected, 2, 21)):
            with self.subTest(selected=source == selected, count=n):
                main.write_text(source)
                calc.write_text(original + f'\nCODE :: "x" * N\nNUMS :: [1] ++ [2]\nN :: {n}\n')
                for flags in PROFILES:
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, f'{expected}\n')
                vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                self.assertEqual(vet.returncode, 0, vet.stderr)
                self.assertFalse(json.loads(vet.stderr)['memory_safety']['trace'])

    def test_constant_sequences_diagnostics(self):
        for body, problem, fault in [
                ('fmt.println("ab" * -1)', 'nonnegative count', '"ab" * -1'),
                ('fmt.println("ab" * 8388609)', '16 MiB', '"ab" * 8388609'),
                ('fmt.println(8388609 * "é")', '16 MiB', '8388609 * "é"'),
                ('n := 2; fmt.println("ab" * n)', 'constant operands', '"ab" * n'),
                ('n :> 2; fmt.println(n * "a")', 'constant operands', 'n * "a"'),
                ('x := "ab"; fmt.println(2 * x)', 'constant operands', '2 * x'),
                ('fmt.println([1] ++ []int{2})', 'cannot mix', '[]int{2}'),
                ('fmt.println([] ++ [])', 'element type', '[]'),
                ('fmt.println([] ++ [] ++ [])', 'element type', '[]'),
                ('fmt.println([1] ++ [2] ++ []int{3})', 'cannot mix', '[]int{3}'),
                ('fmt.println([1]int{1} ++ ([1]int{2} ++ [1]i8{3}))',
                 'matching element types', '[1]i8{3}'),
                ('fmt.println([1]int{2} ++ [1]i8{1})', 'matching element types', '[1]i8{1}')]:
            with self.subTest(body=body):
                src = 'package main\nimport "core:fmt"\nmain :: proc() {\n    ' + body + '\n}\n'
                start = src.encode().index(fault.encode())
                self.check_owner_cause(src, problem, [(start, start + len(fault.encode()))],
                                       ('build', 'run', 'vet'))

    def test_constant_sequences_duplicate_cases(self):
        for selector, first, repeated in [('a', '"a"', r'"\x61"'), ('aa', '"a"*2', '"aa"')]:
            with self.subTest(selector=selector):
                body = ('v :: #switch "' + selector + '" { case ' + first + ': 1; case ' +
                        repeated + ': 2; case: 3 }; fmt.println(v)')
                src = 'package main\nimport "core:fmt"\nmain :: proc() {\n    ' + body + '\n}\n'
                start = src.encode().rindex(repeated.encode())
                self.check_owner_cause(src, 'Duplicate case', [(start, start + len(repeated))],
                                       ('build', 'run', 'vet'))

    def test_comprehension_visit(self):
        # Input elements are live. The first accepted visit changes the third.
        self.check_package('gather', '4\n4\n1\n19\n19\n[8, 38]\n[4, 2, 21]\n-2\n1\n[4, 1, 0, 1]\n',
                           ('safe', 'undetermined'))

    def test_comprehension_keyed(self):
        # Even the repeated key and its replacement value both run.
        self.check_package('keyed', '2\ntrue\ntrue\n1\n10\n0\n11\n1\n12\n2\n12\n0\ntrue\n1\n',
                           ('safe', 'undetermined'))

    def test_comprehension_unpack(self):
        self.check_package('flatten', '[2, 3, 2, 3]\n2\n20\n0\n', ('safe', 'undetermined'))

    def test_comprehension_liveness(self):
        cases = [
            ('s := set[int]{2, 1, 2}; a := s; delete(s); fmt.println(2 in a)', (103, 109)),
            ('t := map[int]int{i=i+7 for i in 1..=2}; a := t; delete(t); fmt.println(a[1])',
             (119, 123)),
            ('a := make([]int, 3); b := a; delete(a); c ~:= [x for x in b]; fmt.println(c)',
             (94, 108)),
        ]
        for body, span in cases:
            with self.subTest(body=body):
                src = 'package main\nimport "core:fmt"\nmain :: proc() { ' + body + ' }\n'
                self.check_expired_access(src, span)

    def test_vet_configuration_boundaries(self):
        # Match the configuration prefix recorded in P3VetConfiguration.
        # This covers only invocations that made it through CLI validation.
        path = self.directory / 'main.thor'
        bounds = '-no-bounds-check: dynamic indices can access storage without a checked bounds trap.'
        tests = ('The native test runner chooses entry points and can run tests concurrently. '
                 'Its scheduling and shared storage are outside the single-threaded proof.')
        outside = ': its effects on the entry point, runtime or checked accesses are outside the proof.'
        cases = [
            ([], []),
            (['-disable-assert', '-thread-count:1', '-define:APP=1'], []),
            (['-define:ODIN_APP=1', '-define:APP=1'], ['-define:ODIN_APP=1' + outside]),
            (['-collection:demo=.', '-no-type-assert'],
             ['-collection:demo=.' + outside, '-no-type-assert' + outside]),
            (['-no-type-assert', '-collection:demo=.'],
             ['-no-type-assert' + outside, '-collection:demo=.' + outside]),
            (['-no-bounds-check', '-no-type-assert'], [bounds, '-no-type-assert' + outside]),
            (['-no-entry-point'], ['-no-entry-point: there is no closed executable entry point.']),
            (['-build-mode:test', '-no-bounds-check'], [tests, bounds]),
        ]
        for args, reasons in cases:
            testing = '-build-mode:test' in args
            path.write_bytes(b'package main\nmain :: proc() {}\n')
            if testing:
                # December Odin rejects an empty test package before vet.
                empty = self.run_command(THOR, 'vet', '--diagnostic-format=json', *args)
                self.assertEqual(empty.returncode, 1, empty.stderr)
                self.assertIn('no procedures with @(test)', empty.stderr)
                path.write_text('package main\nimport "core:testing"\n'
                                '@(test)\nprobe :: proc(t: ^testing.T) { _ = t }\n'
                                'main :: proc() {}\n')
            for details in (True, False):
                with self.subTest(args=args, details=details):
                    scope = '--unverified=show' if details else '--unverified=summary'
                    result = self.run_command(THOR, 'vet', '--diagnostic-format=json', scope, *args)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    report = json.loads(result.stderr)['memory_safety']
                    self.assertEqual(report['verdict'], 'undetermined' if reasons else 'safe')
                    self.assertEqual(report['trace'], [])
                    # The required testing import also has a separate, located
                    # source-identity obligation, after the configuration prefix.
                    self.assertEqual(report['undetermined_count'], len(reasons) + int(testing))
                    expected = [(why, None) for why in reasons] if details else []
                    rows = report['undetermined']
                    if testing and details:
                        entry = rows[-1]
                        self.assertEqual(entry['message'],
                                         'Standard package source identities are checked once the other '
                                         'entry and execution obligations are resolved.')
                        self.assertEqual(diagnostic_span(path.read_text(), entry), 'import "core:testing"')
                        rows = rows[:-1]
                    self.assertEqual([(e['message'], e['pos']) for e in rows], expected)

    def test_vet_configuration_before_witness(self):
        src = ('package main\nimport "core:fmt"\nmain :: proc() { '
               's := set[int]{2, 1, 2}; a := s; delete(s); fmt.println(2 in a) }\n')
        (self.directory / 'main.thor').write_bytes(src.encode('utf-8'))
        for option in ('-collection:demo=.', '-no-bounds-check', '-no-type-assert'):
            with self.subTest(option=option):
                result = self.run_command(THOR, 'vet', '--diagnostic-format=json',
                                          '--unverified', option)
                self.assertEqual(result.returncode, 0, result.stderr)
                packet = json.loads(result.stderr)
                report = packet['memory_safety']
                self.assertEqual((report['verdict'], report['trace']), ('undetermined', []))
                self.assertTrue(report['undetermined'][0]['message'].startswith(option + ': '))
                self.assertIsNone(report['undetermined'][0]['pos'])
                findings = [(e['pos']['offset'], e['pos']['end_offset'], e['certainty'])
                            for e in packet['errors'] if e.get('code') == 'thor/lifetime']
                self.assertEqual(findings, [(103, 109, 'definite')])

    def test_comprehension_set_trace(self):
        # Same physical source and byte ranges as P3PathCases. Only vet
        # inspects this program. Never execute the bad access.
        path = self.directory / 'main.thor'
        src = ('package main\nimport "core:fmt"\nmain :: proc() { '
               's := set[int]{2, 1, 2}; a := s; delete(s); fmt.println(2 in a) }\n')
        path.write_bytes(src.encode('utf-8'))
        expected = [(39, 112), (53, 70), (48, 49), (72, 73), (80, 89), (103, 109)]
        for flags in ((), ('--no-cache', '--unverified'), ('--cache-dir', 'own cache'),
                      ('--cache-dir', 'own cache', '--unverified=show')):
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'vet', '--diagnostic-format=json', *flags)
                self.assertEqual(result.returncode, 3, result.stderr)
                report = json.loads(result.stderr)['memory_safety']
                self.assertEqual(report['verdict'], 'unsafe')
                sites = [row['pos'] for row in report['trace']]
                self.assertEqual([(p['offset'], p['end_offset']) for p in sites], expected)
                for p in sites:
                    self.assertEqual(Path(p['file']).resolve(), path.resolve())
                    self.assertEqual((p['line'], p['end_line']), (3, 3))
                self.assertEqual(path.read_bytes(), src.encode('utf-8'))

    def test_comprehension_fixed(self):
        src = ('package main\nimport "core:fmt"\nmain :: proc() { '
               's ~:> [i for i in 1..=4]; s[0] = 7; fmt.println(s) }\n')
        self.check_owner_cause(src, "read-only slice access from 's'", [(74, 78), (48, 49)],
                               ('build', 'run', 'vet'))

    def test_zip_context_and_captured_headers(self):
        source = """package main
import "core:fmt"
import "thor:basic"
Row :: struct { x, y: int }
main :: proc() {
    a := [3]int{4, 5, 6}
    b := [2]int{7, 8}
    col := a[:]
    view: #soa[]Row = basic.zip(x=col, y=b[:])
    pair := basic.zip(col, b[:])
    col = b[:]
    view[1].x += 10
    pair[0]._1 += 1
    fmt.println(len(view), view[1].x, pair[1]._0, a[1], col[0])
}
"""
        native = source.replace('import "thor:basic"\n', '').replace('basic.zip', 'soa_zip')
        self.check_native_pair(source, native, '2 15 15 15 8\n')

    def test_zip_column_views(self):
        self.check_package('columns', '2\n7\n31\n0\n[0, 31, 42, 0]\n99\n0\n',
                           ('safe', 'undetermined'))

    def test_zip_column_authority(self):
        text = (FIXTURES / 'columns' / 'main.thor').read_text()
        for access in ('z.right[0]', 'z[0].right'):
            with self.subTest(access=access):
                edited = text.replace('z.left[0] =', access + ' =')
                self.check_owner_cause(edited, "read-only slice access from 'y'",
                                       [(235, 245), (101, 102)], ('build', 'run', 'vet'))

    def test_zip_shared_columns(self):
        code = ('package main\nimport * "thor:basic"\nmain :: proc() { '
                'a ~:= make([]int, 4); z := zip(x=a, y=a[1:]); '
                'z.x[1], z.y[0] = 11, 22; print(z.x[1]); print(z.y[0]); '
                'single := zip(x=a); print(len(single)) }\n')
        (self.directory / 'main.thor').write_text(code)
        for flags in PROFILES:
            with self.subTest(flags=flags):
                result = self.run_command(THOR, 'run', *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, '22\n22\n4\n')

    def test_service_reductions(self):
        self.check_package('reductions',
                           'true\nfalse\n-1\n2\nfalse\n3\n-4\ntrue\ntrue\ntrue\n-9223372036854775808\n0\n',
                           ('safe', 'undetermined'))

    def test_service_series(self):
        # Slicing the sorted result, duplicate values and a filter
        # through a stored proc all exercise the same caller-owned data.
        self.check_package('series',
                           '4\n-3\n4\n1\n-6\n2\n8\n8\n[2, 8, 8]\n16\n[8, -6, 8, 2]\n[4, -3, 4, 1]\n',
                           ('safe', 'undetermined'))

    def test_zip_expired_column(self):
        source = ('package main\nimport * "thor:basic"\nmain :: proc() { '
                  'x := make([]int, 2); z := zip(col=x); delete(x); print(z.col[0]) }\n')
        self.check_expired_access(source, (107, 115))

    def test_service_expired_source(self):
        # Inspect this invalid program only. Keep the position on the
        # actual call, even when the operand is a copy of the header.
        source = ('package main\nimport * "thor:basic"\nmain :: proc() { '
                  'x := make([]int, 1); y := x; delete(x); print(sum(y)) }\n')
        self.check_expired_access(source, (98, 104))

    def check_expired_access(self, source, span):
        (self.directory / 'main.thor').write_text(source)
        result = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        report = json.loads(result.stderr)
        verdict = report['memory_safety']['verdict']
        self.assertIn(verdict, ('unsafe', 'undetermined'))
        self.assertEqual(result.returncode, 3 if verdict == 'unsafe' else 0)
        findings = [(x['pos']['offset'], x['pos']['end_offset'], x.get('certainty'))
                    for x in report['errors'] if x.get('code') == 'thor/lifetime']
        self.assertEqual(findings, [(*span, 'definite')], report)

    def test_library_outputs(self):
        self.check_package('library',
                           '1,234,567\n6\n42\n    42\n-17\n7\n-17____\n..34,055...\ntrue\nlength=9\n',
                           ('safe', 'undetermined'))

    def test_selected_library_outputs(self):
        self.check_package('selections', '-123,456\n界界界label\n90,210\n',
                           ('safe', 'undetermined'))

    def test_library_bad_grouping(self):
        for value in ('"str"', 'true'):
            statement = f'f.format({value}, grouping=true)'
            source = ('package main\nimport f "thor:format"\nmain :: proc() { x := '
                      + statement + '; delete(x) }\n')
            lo = source.index(statement)
            self.check_owner_cause(source, 'Grouping requires a decimal numeric format',
                                   [(lo, lo + len(statement))], ('build', 'check', 'vet'))

    def test_library_lifetime(self):
        # Only run the analysis. A leak is an independent cleanup question.
        for body, code, span in (
                ('x := f.format(42); y := x; delete(x); print(y)', 'thor/lifetime', (113, 121)),
                ('x := f.format(42); print(x)', 'thor/leak', (80, 92))):
            with self.subTest(body=body):
                text = ('package main\nimport f "thor:format"\nimport * "thor:basic"\n'
                        'main :: proc() { ' + body + ' }\n')
                (self.directory / 'main.thor').write_text(text)
                result = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                report = json.loads(result.stderr)
                findings = [x for x in report['errors'] if x.get('code', '').startswith(code)]
                self.assertEqual([(x['pos']['offset'], x['pos']['end_offset'])
                                  for x in findings], [span], report)
                verdict = report['memory_safety']['verdict']
                if code == 'thor/lifetime':
                    self.assertIn(verdict, ('unsafe', 'undetermined'))
                    self.assertEqual(findings[0]['certainty'], 'definite')
                    self.assertEqual(result.returncode, 3 if verdict == 'unsafe' else 0)
                else:
                    self.assertIn(verdict, ('safe', 'undetermined'))
                    self.assertEqual(result.returncode, 0)

    def test_library_scope_does_not_cross_files(self):
        src = self.directory / 'main.thor'
        helper = self.directory / 'helper.thor'
        src.write_text('package main\nimport * "thor:basic"\n'
                       'main :: proc() { print(1); report() }\n')
        helper.write_text('package main\nreport :: proc() { print(2) }\n')
        rejected = self.run_command(THOR, 'check')
        self.assertEqual(rejected.returncode, 1, rejected.stderr)
        self.assertIn('helper.thor', rejected.stderr)
        self.assertIn('Undeclared name: print', rejected.stderr)
        helper.write_text('package main\nimport _ "thor:basic" / print\n'
                          'report :: proc() { print(2) }\n')
        result = self.run_command(THOR, 'run')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, '1\n2\n')

    def test_library_visibility(self):
        main = self.directory / 'main.thor'
        for binding, body, expected in (
                ('"thor:basic"', 'basic.print(12)', '12'),
                ('_ "thor:basic" / print', 'print(13)', '13'),
                ('* "thor:basic"', 'print := 14; basic.print(print)', '14'),
                ('b "thor:basic" / print', 'b.print(15); print(16)', '15\n16'),
                ('"thor:basic" / range', 'basic.print(17)', '17')):
            with self.subTest(binding=binding):
                main.write_text(f'package main\nimport {binding}\nmain :: proc() {{ {body} }}\n')
                r = self.run_command(THOR, 'run')
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertEqual(r.stdout, expected + '\n')
        for binding, problem in (('"thor:basic" / range', 'Undeclared name'),
                                 ('"thor:basic" / print, print', 'duplicate name'),
                                 ('"thor:basic" / _parse_int', 'not exported')):
            with self.subTest(binding=binding, problem=problem):
                main.write_text(f'package main\nimport {binding}\nmain :: proc() {{ print(2) }}\n')
                r = self.run_command(THOR, 'check')
                self.assertEqual(r.returncode, 1, r.stderr)
                self.assertIn(problem, r.stderr)

    def test_formatted_text(self):
        self.check_package('rich',
                           '{12,345}\n7\n4\n2\n0007/2\n +12,345|0x003039|00,012,345\n'
                           'true|bool|int\n界n=12345界界|n=1\n7\n0b11000000111001\n\\12345\n8\n',
                           ('safe', 'undetermined'))

    def test_format_api_spec(self):
        self.check_package('format-api-spec', '0x00002a\n', ('safe', 'undetermined'))

    def test_format_api_int(self):
        self.check_package('format-api-int', '■42■■\n', ('safe', 'undetermined'))

    def test_format_api_blank(self):
        self.check_package('format-api-blank', '\n', ('safe', 'undetermined'))

    def test_format_api_implicit(self):
        self.check_package('format-api-implicit', '40\n', ('safe', 'undetermined'))

    def test_format_api_alias(self):
        self.check_package('format-api-alias', '   12\n', ('safe', 'undetermined'))

    def test_format_api_first(self):
        self.check_package('format-api-first', '5\n123\n..123\n', ('safe', 'undetermined'))

    def test_format_api_last(self):
        self.check_package('format-api-last', '123\n5\n123..\n', ('safe', 'undetermined'))

    def test_format_api_const(self):
        self.check_package('format-api-const', '____-1,234\n', ('safe', 'undetermined'))

    def test_format_api_group(self):
        self.check_package('format-api-group', '3,456,789\n', ('safe', 'undetermined'))

    def test_format_api_quote(self):
        self.check_package('format-api-quote', '  Aλ\n', ('safe', 'undetermined'))

    def test_format_api_recycle(self):
        self.check_package('format-api-recycle', '10,001\n', ('safe', 'undetermined'))

    def test_format_api_conditional(self):
        self.check_package('format-api-conditional', '__true\n', ('safe', 'undetermined'))

    def test_format_api_escaped(self):
        self.check_package('format-api-escaped', '+++12\n', ('safe', 'undetermined'))

    def test_format_api_inner(self):
        self.check_package('format-api-inner', '6\n123\n   123\n', ('safe', 'undetermined'))

    def test_format_api_ret(self):
        self.check_package('format-api-ret', '-2,345\n', ('safe', 'undetermined'))

    def test_format_api_scoped(self):
        self.check_package('format-api-scoped', '  1\n3\n', ('safe', 'undetermined'))

    def test_format_api_word(self):
        self.check_package('format-api-word', '12,345\n', ('safe', 'undetermined'))

    def test_format_api_hex(self):
        self.check_package('format-api-hex', ' 0x0002A\n', ('safe', 'undetermined'))

    def test_format_api_builtin(self):
        self.check_package('format-api-builtin', '2,300\n', ('safe', 'undetermined'))

    def test_format_api_nested(self):
        self.check_package('format-api-nested', '5\n123\n<..1>\n', ('safe', 'undetermined'))

    def test_format_api_shadow(self):
        self.check_package('format-api-shadow', '15\n', ('safe', 'undetermined'))

    def test_format_api_diagnostics(self):
        path = self.directory / 'main.thor'
        for case, old, new, message, target in (
                ('int', '42', '"tag"', 'Grouping requires', 'f.format('),
                ('group', '3_456_789', 'false', 'integer value', 'group_integer(false)'),
                ('first', 'width=mark(5)', 'width=true', 'Cannot convert', 'true'),
                ('last', 'mark(123), mark(5)', 'value=mark(123), mark(5)',
                 'Non-named parameter', 'mark(5)'),
                ('int', 'align=.Center', 'align=.Unknown', 'Alignment', 'Unknown'),
                ('int', 'out ~:= f.format(42, grouping=true',
                 'runtime := true; out ~:= f.format(42, grouping=runtime',
                 'constant value', 'runtime'),
                ('spec', "verb='x'", "verb='Q'", 'support this verb', 'f.format_spec('),
                ('spec', 'precision=-1, ', '', "Parameter 'precision'", 'f.format_spec('),
                ('spec', '42, false', '42, true', 'Grouping requires', 'f.format_spec('),
                ('group', 'group_integer(3_456_789)', 'group_integer(3_456_789, width=3)',
                 "No parameter named 'width'", 'width=3'),
                ('int', 'out ~:=', 'f := 3; out ~:=', 'has no field', 'f.format')):
            original = (FIXTURES / ('format-api-' + case) / 'main.thor').read_text()
            source = original.replace(old, new)
            self.assertNotEqual(source, original)
            path.write_text(source)
            for command in ('build', 'run', 'vet'):
                with self.subTest(case=case, edit=new, command=command):
                    result = self.run_command(THOR, command, '--diagnostic-format=json')
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(result.stdout, '')
                    error = json.loads(result.stderr)['errors'][0]
                    self.assertIn(message, error['msgs'][0])
                    span = diagnostic_span(source, error)
                    if target.endswith('('):
                        self.assertTrue(span.startswith(target) and span.endswith(')'), span)
                    else:
                        self.assertEqual(span, target)

    def test_format_api_lifetime(self):
        # This variant is only submitted for static analysis.
        original = (FIXTURES / 'format-api-recycle' / 'main.thor').read_text()
        changed = original.replace('out ~:= f.format(copy)\n    delete(source)',
                                   'delete(source)\n    out ~:= f.format(copy)')
        self.assertNotEqual(changed, original)
        (self.directory / 'main.thor').write_text(changed)
        vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
        result = json.loads(vet.stderr)['memory_safety']['verdict']
        self.assertIn(result, ('unsafe', 'undetermined'))
        self.assertEqual(vet.returncode, 3 if result == 'unsafe' else 0)

    def test_format_helper_calls(self):
        self.check_package('format_calls',
                           'n=42\n4\nn=123\n5\n4\n"n=42"|n=|6e3d3432\n'
                           '"A界é🔥"|41E7958C\n',
                           ('safe', 'undetermined'))

    def test_format_helper_contract(self):
        for helper, problem, spans in [
                ('f :: fn(n: string) -> string { return n }',
                 'return borrowed storage', [(35, 41), (21, 22)]),
                ('f :: fn(n: int) -> string { return "test" }',
                 'return borrowed storage', [(32, 38), (48, 54)]),
                ('f :: fn(n: int) -> string { return f"{n}" }\n'
                 'g :: fn(n: int) -> int { x := f(n); return 2 }',
                 "named allocation 'x'", [(82, 83)])]:
            src = 'package main\n' + helper + '\nmain :: proc() {}\n'
            with self.subTest(helper=helper):
                self.check_owner_cause(src, problem, spans, ('build', 'run', 'vet'))

    def test_format_alias_and_ownership(self):
        # Only request analysis for programs that leak or read released data.
        path = self.directory / 'main.thor'
        for body, problem in [
                ('x := f"{42}"; y := x; delete(x); fmt.println(y)', 'lifetime'),
                ('x := f"{1}"; fmt.println(x)', 'leak'),
                ('fmt.println(f!"{1}")', 'leak')]:
            with self.subTest(body=body):
                path.write_text('package main\nimport "core:fmt"\nmain :: proc() {\n    '
                                + body + '\n}\n')
                vet = self.run_command(THOR, 'vet', '--diagnostic-format=json')
                report = json.loads(vet.stderr)
                verdict = report['memory_safety']['verdict']
                if problem == 'lifetime':
                    self.assertIn(verdict, ('unsafe', 'undetermined'))
                    self.assertEqual(vet.returncode, 3 if verdict == 'unsafe' else 0)
                else:
                    self.assertEqual(vet.returncode, 0, report)
                messages = [e['msgs'][0].lower() for e in report['errors']]
                self.assertTrue(any(problem in msg for msg in messages), report)

    def test_format_nested(self):
        path = self.directory / 'main.thor'
        for body, expected in [('fmt.println(f"{f"{42}"}")', '42\n'),
                               ('fmt.println(f"界\\n{{{1}}}")', '界\n{1}\n')]:
            path.write_text('package main\nimport "core:fmt"\nmain :: proc() {\n    '
                            + body + '\n}\n')
            for flags in PROFILES:
                with self.subTest(body=body, flags=flags):
                    result = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, expected)

    def test_format_diagnostics(self):
        for body, problem, fault in [
                ('{42:00d}', 'Duplicate interpolation flag', '00d'),
                ('{42:5.}', 'precision requires', '5.'),
                ('{42:^-7d}', 'Centered interpolation', '^-7d'),
                ("{42:'_'07d}", 'quoted fill', "'_'07d"),
                ('{42:9223372036854775408d}', 'too large', '9223372036854775408d'),
                ('{true:d}', 'Boolean formatting', 'true'),
                ('{true:.1t}', 'Precision is not supported', 'true'),
                ('{42:,x}', 'Grouping requires', '42'),
                ('{42:s}', 'Integer formatting', '42'),
                ('{42:{false}d}', 'width must have an integer type', 'false')]:
            with self.subTest(body=body):
                src = ('package main\nimport "core:fmt"\nmain :: proc() {\n    '
                       'fmt.println(f"界' + body + '")\n}\n')
                start = src.encode().index(fault.encode())
                self.check_owner_cause(src, problem, [(start, start + len(fault.encode()))],
                                       ('build', 'run', 'vet'))

    def test_format_named_cleanup(self):
        src = ('package main\nlabel :: fn(n: int) -> string {\n'
               '    x := f"{n}"\n    return f"{n}"\n}\nmain :: proc() {}\n')
        start = src.index('x :=')
        self.check_owner_cause(src, "named allocation 'x'", [(start, start + 1)],
                               ('build', 'run', 'vet'))

    def test_definition_coverage_controls(self):
        # A missing reference rule is independent of compiler acceptance.
        main = self.directory / 'main.thor'
        for body, expected in [('fmt.println(6 * 7)', '42'),
                               ('fmt.println(3.5)', '3.5'),
                               ('fmt.println(3.5 + 1.25)', '4.75'),
                               ('fmt.println("ab" * 3)', 'ababab'),
                               ('fmt.println([1, 2] ++ [3, 4])', '[1, 2, 3, 4]'),
                               ('n := 42; fmt.println(f"{n}")', '42')]:
            main.write_text('package main\nimport "core:fmt"\nmain :: proc() {\n    ' + body + '\n}\n')
            for flags in PROFILES:
                with self.subTest(body=body, flags=flags):
                    build = self.run_command(THOR, 'build', *flags)
                    self.assertEqual(build.returncode, 0, build.stderr)
                    run = self.run_command(THOR, 'run', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout, expected + '\n')
                    vet = self.run_command(THOR, 'vet', '--diagnostic-format=json',
                                           *(f for f in flags if not f.startswith('-o:')))
                    self.assertEqual(vet.returncode, 0, vet.stderr)
                    report = json.loads(vet.stderr)['memory_safety']
                    self.assertIn(report['verdict'], ('safe', 'undetermined'))
                    self.assertFalse(report['trace'])

    def test_vet_accounting_and_presentation(self):
        # Compare the installed decision projections to the public report.
        # Only perform analysis. Never launch a program with a failed check.
        from tests.test_vet_capabilities import example
        inputs = [
            ('package main\nmain :: proc() {}\n', 'safe', [True, False, True, False], 0),
            ('package main\nmain :: proc() { xs := make([]int, 2); xs[0] = 2 }\n',
             'safe', [True, False, True, False], 1),
            (example('stable-loop'), 'safe', [True, False, False, True], 0),
            ('package main\nmain :: proc() { xs := make([]int, 2); delete(xs); _ = xs[0] }\n',
             'unsafe', [True, True, False, False], 0),
        ]
        path = self.directory / 'main.thor'
        env = dict(os.environ, THOR_VET_PROOF='1')
        for idx, (source, verdict, decision, possible) in enumerate(inputs):
            path.write_text(source)
            for flags in PROFILES:
                args = [flag for flag in flags if not flag.startswith('-o:')]
                unchecked = '-no-bounds-check' in flags
                label = 'undetermined' if unchecked else verdict
                previous = None
                for options, show in (([], False), (['--unverified=summary', '--unverified'], True),
                                      (['--unverified=show', '--unverified=summary'], False)):
                    with self.subTest(case=idx, flags=flags, options=options):
                        observation = subprocess.run(
                            [THOR, 'vet', '--diagnostic-format=json', *args, *options],
                            cwd=self.directory, env=env, text=True, capture_output=True, timeout=90)
                        self.assertEqual(observation.returncode, 3 if label == 'unsafe' else 0,
                                         observation.stderr)
                        report = json.loads(observation.stderr)['memory_safety']
                        self.assertEqual(report['verdict'], label)
                        bits = report['proof_input']['decision']
                        self.assertEqual(bits, [False]*4 if unchecked else decision)
                        self.assertEqual(bool(report['trace']), label == 'unsafe')
                        self.assertEqual(report['leaks'], {'definite': 0, 'unverified': possible})
                        self.assertEqual(report['cleanup_budget_stops'], 0)
                        n = report['undetermined_count']
                        self.assertEqual(n > 0, unchecked)
                        self.assertEqual(len(report['undetermined']), n if show else 0)
                        keys = set()
                        for item in report['undetermined']:
                            pos = item['pos'] or {}
                            self.assertTrue(item['message'])
                            keys.add((item['message'], pos.get('file'), pos.get('offset')))
                        self.assertEqual(len(keys), len(report['undetermined']))
                        projection = (label, bits, n, [event['pos'] for event in report['trace']])
                        if previous is not None:
                            self.assertEqual(projection, previous)
                        previous = projection

    def test_regular_vet_distinguishes_gap_error_and_witness(self):
        path = self.directory/'main.thor'
        path.write_text('package main\nmain :: proc() {}\n')
        def inspect(status, verdict, *flags):
            result = self.run_command(THOR, 'vet', *flags, '--diagnostic-format=json')
            self.assertEqual(result.returncode, status, result.stderr)
            doc = json.loads(result.stderr)
            self.assertEqual(doc['error_count'], 0, doc)
            report = doc['memory_safety']
            self.assertEqual(report['verdict'], verdict)
            return report
        safe = inspect(0, 'safe')
        self.assertEqual((safe['trace'], safe['undetermined_count']), ([], 0))
        gap = inspect(0, 'undetermined', '-no-bounds-check', '--unverified')
        self.assertEqual(gap['trace'], [])
        self.assertGreater(gap['undetermined_count'], 0)
        self.assertIn('-no-bounds-check', gap['undetermined'][0]['message'])
        # This fixture is analyzed only. No command runs this program.
        code = ('package main\nconsume :: proc(xs: []int) { _ = xs[0] }\n'
                'main :: proc() { v := make([]int, 2); alias := v[:]; delete(v); consume(alias) }\n')
        path.write_bytes(code.encode())
        witness = inspect(3, 'unsafe')
        sites = [item['pos'] for item in witness['trace']]
        self.assertTrue(all(Path(p['file']).resolve() == path.resolve() for p in sites))
        trace = [code[p['offset']:p['end_offset']] for p in sites]
        self.assertEqual(trace[-3:], ['delete(v)', 'consume(alias)', 'xs[0]'])
        plain = self.run_command(THOR, 'vet')
        self.assertEqual(plain.returncode, 3)
        self.assertIn('Memory safety: unsafe', plain.stderr + plain.stdout)

    def test_invalid_commands_report_the_original_write(self):
        path = self.directory/'main.thor'
        path.write_bytes((FIXTURES/'forbidden.thor').read_bytes())
        for verb in ('build','run','vet'):
            with self.subTest(verb=verb):
                result = self.run_command(THOR, verb, '--diagnostic-format=json')
                self.assertEqual(result.returncode, 1, result.stderr)
                doc = json.loads(result.stderr)
                self.assertNotIn('memory_safety', doc)
                error, = doc['errors']
                self.assertEqual(error['pos']['offset'], 83)
                self.assertEqual(Path(error['pos']['file']).resolve(), path.resolve())
                self.assertFalse((self.directory/self.directory.name).exists())
                self.assertFalse((self.directory/(self.directory.name+'.exe')).exists())

    def test_ordinary_commands_on_known_counterexamples(self):
        from . import import_paths
        (self.directory/'main.thor').write_bytes((FIXTURES/'unused_block.thor').read_bytes())
        for action in ('build','run','vet'):
            with self.subTest(action=action):
                result = self.run_command(THOR,action)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("'value' declared but not used", result.stderr)
                if action == 'vet':
                    self.assertIn('Memory safety: safe', result.stderr + result.stdout)
        for directory in ('last', 'last=a'):
            with self.subTest(directory=directory):
                failures = import_paths.ordinary(directory)
                self.assertEqual(failures, [])

    def test_installation_five_commands_same_entry(self):
        # Reuse the same entry and working directory across changes. A
        # previous success cannot establish the meaning of a later launch.
        cwd = self.directory
        entry = cwd / 'quad.thor'
        binary = cwd / (cwd.name + ('.exe' if platform.system() == 'Windows' else ''))
        for name, flags in [('quad', ()), ('forbidden', ('--no-cache',)),
                            ('forbidden', ()), ('quad', ())]:
            source = (FIXTURES / (name + '.thor')).read_bytes()
            entry.write_bytes(source)
            generated = self.run_command(THOR, 'transpile', entry.name, *flags)
            self.assertEqual(generated.returncode, 0, generated.stderr)
            odin = cwd / generated.stdout.strip()
            before = odin.read_bytes()
            direct = self.run_command('odin', 'check', odin, '-file')
            self.assertEqual(odin.read_bytes(), before)
            if name == 'quad':
                self.assertEqual(direct.returncode, 0, direct.stderr)
            else:
                self.assertNotEqual(direct.returncode, 0)
                self.assertIn('expression_error_83_', direct.stderr)
            for verb in ('check', 'vet', 'build', 'run'):
                with self.subTest(name=name, flags=flags, verb=verb):
                    result = self.run_command(THOR, verb, entry.name, *flags, '--diagnostic-format=json')
                    self.assertEqual(entry.read_bytes(), source)
                    if name == 'quad':
                        self.assertEqual(result.returncode, 0, result.stderr)
                        if verb == 'vet':
                            verdict = json.loads(result.stderr)['memory_safety']['verdict']
                            self.assertEqual(verdict, 'safe')
                        if verb == 'build':
                            actual = self.run_command(binary)
                            self.assertEqual(actual.returncode, 0, actual.stderr)
                            self.assertEqual(actual.stdout, '')
                            binary.unlink()
                        continue
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stdout, '')
                    self.assertFalse(binary.exists())
                    parsed = json.loads(result.stderr)
                    self.assertNotIn('memory_safety', parsed)
                    problem, = parsed['errors']
                    self.assertEqual(problem['pos']['offset'], 83)
                    self.assertEqual(Path(problem['pos']['file']).resolve(), entry.resolve())

    def test_actual_delivery(self):
        raw = (FIXTURES/'quad.thor').read_bytes()
        # The private import is the only permitted path-dependent text.
        pattern = rb'\nimport __thor_[a-f0-9]{12}_meta "base:intrinsics"\n\Z'
        expected = (FIXTURES/'quad.odin').read_bytes()
        path = self.directory/'quad.thor'
        path.write_bytes(raw)
        for mode in (['--no-cache'], [], []):
            result = self.run_command(THOR, 'transpile', path, *mode)
            self.assertEqual(result.returncode, 0, result.stderr)
            out = Path(result.stdout.strip())
            code = out.read_bytes()
            self.assertRegex(code, pattern)
            self.assertRegex(expected, pattern)
            self.assertEqual(re.sub(pattern, b'', code), re.sub(pattern, b'', expected))
            info = json.loads(Path(str(out)+'.map.json').read_text())
            self.assertEqual(info['sources'][str(path.resolve())].encode(), raw)
            self.assertIn([51,52,str(path.resolve()),51,52,'syntax',False], info['segments'])
        for flags in PROFILES:
            with self.subTest(flags=flags):
                run = self.run_command(THOR, 'run', path, *flags)
                self.assertEqual(run.returncode, 0, run.stderr)

    def test_deferred_generation_is_not_checking(self):
        path = self.directory/'forbidden.thor'
        path.write_bytes((FIXTURES/path.name).read_bytes())
        for flags in PROFILES:
            with self.subTest(flags=flags):
                generation = self.run_command(THOR, 'transpile', path)
                self.assertEqual(generation.returncode, 0, generation.stderr)
                output = Path(generation.stdout.strip())
                raw = output.read_bytes()
                self.assertRegex(raw, rb'__thor_[a-f0-9]{12}_expression_error_83_[0-9]+_end')
                backend = self.run_command('odin', 'build', output, '-file', *flags)
                self.assertNotEqual(backend.returncode, 0)
                self.assertIn('expression_error_83_', backend.stderr)
                self.assertFalse((self.directory/'forbidden').exists())

    def test_build_only_option_needs_a_checked_build(self):
        path = self.directory / 'forbidden.thor'
        path.write_bytes((FIXTURES / path.name).read_bytes())
        flags = ['-o:speed', '--diagnostic-format=json']
        generated = self.run_command(THOR, 'transpile', path, *flags)
        self.assertEqual(generated.returncode, 0, generated.stderr)
        out = Path(generated.stdout.strip())
        before = out.read_bytes()
        self.assertIn(b'expression_error_83_', before)
        usage = self.run_command(THOR, 'check', path, '-o:speed')
        self.assertEqual(usage.returncode, 2, usage.stderr)
        self.assertIn('-o is not supported', usage.stderr)
        checked = self.run_command(THOR, 'build', path, *flags)
        self.assertEqual(checked.returncode, 1, checked.stderr)
        error, = json.loads(checked.stderr)['errors']
        self.assertEqual(error['pos']['offset'], 83)
        self.assertEqual(error['pos']['file'], str(path.resolve()))
        self.assertIn("Cannot write immutable storage 'a'", error['msgs'])

    def test_option_looking_operand_does_not_replace_entry(self):
        entry = self.directory / 'source file.thor'
        entry.write_bytes((FIXTURES / 'quad.thor').read_bytes())
        for args, dest in [(['--output-dir','--certificate'], '--certificate'),
                           (['--output-dir=--'], '--'),
                           (['--output-dir=opt=with spaces'], 'opt=with spaces')]:
            with self.subTest(args=args):
                run = self.run_command(THOR, 'transpile', *args, entry.name)
                self.assertEqual(run.returncode, 0, run.stderr)
                emitted = Path(run.stdout.strip()).resolve(strict=True)
                self.assertTrue(emitted.is_relative_to((self.directory / dest).resolve()))
                self.assertIn(b'quad',emitted.read_bytes())

    def test_collection_fallback_obeys_the_last_binding_and_literal_precedence(self):
        good = self.directory / 'good'
        bad = self.directory / 'bad'
        good.mkdir()
        bad.mkdir()
        (good / 'f.thor').write_bytes((FIXTURES / 'quad.thor').read_bytes())
        (bad / 'f.thor').write_bytes((FIXTURES / 'forbidden.thor').read_bytes())
        flags = ['-collection:lib=bad','-collection:lib=good']
        control = self.run_command(THOR, 'check', 'lib:f.thor', *flags)
        self.assertEqual(control.returncode, 0, control.stderr)
        reverse = self.run_command(THOR, 'check', 'lib:f.thor', *reversed(flags))
        self.assertEqual(reverse.returncode, 1, reverse.stderr)
        self.assertIn("Cannot write immutable storage 'a'", reverse.stderr)
        # The colon is a legal literal filename character on POSIX.
        if platform.system() != "Windows":
            literal = self.directory / 'lib:f.thor'
            literal.write_bytes((FIXTURES / 'forbidden.thor').read_bytes())
            case = self.run_command(THOR, 'check', literal.name, *flags)
            self.assertEqual(case.returncode, 1, case.stderr)
            self.assertIn(literal.name,case.stderr)
            self.assertIn("Cannot write immutable storage 'a'",case.stderr)

    def test_native_target_spellings(self):
        # Check target selection without linking or running foreign code.
        source = """package main
#assert(size_of(int) == 4)
main :: proc() {}
"""
        other = self.directory / 'reference'
        other.mkdir()
        (other / 'main.odin').write_text(source)
        (self.directory / 'main.thor').write_text(source)
        for flag in ('-target:linux_i386', '--target:linux_i386', '-target:LiNuX_i386',
                     '-target=linux_i386', '--target=linux_i386'):
            with self.subTest(flag=flag):
                native = self.run_command('odin', 'check', other, flag)
                self.assertEqual(native.returncode, 0, native.stderr)
                checked = self.run_command(THOR, 'check', flag)
                self.assertEqual(checked.returncode, 0, checked.stderr)
                vet = self.run_command(THOR, 'vet', flag, '-json-errors')
                self.assertEqual(vet.returncode, 0, vet.stderr)
                self.assertEqual(json.loads(vet.stderr)['memory_safety']['target'], 'linux-i386')
        duplicate = self.run_command(THOR, 'vet', '-target:linux_i386','--target=linux_amd64')
        self.assertNotEqual(duplicate.returncode, 0)
        self.assertIn('only be supplied once', duplicate.stderr)
        wide = self.run_command('odin', 'check', other, '-target:linux_amd64')
        self.assertNotEqual(wide.returncode, 0)
        self.assertIn('size_of(int)', wide.stderr)
        vet = self.run_command(THOR, 'vet', '-target:linux_i386')
        self.assertEqual(vet.returncode, 0, vet.stderr)
        self.assertIn('(linux-i386)', vet.stderr)

    def test_flag_classes_agree_with_pinned_cli(self):
        catalog = json.loads((THOR.parent / 'cli/help.json').read_bytes())
        policy = (HERE / 'P3Argv.lean').read_text()
        for name, check, build in [('checkOnly',True,False), ('buildOnly',False,True),
                                   ('otherTools',False,False)]:
            with self.subTest(name=name):
                raw = policy.split('def ' + name + ' :=',1)[1].lstrip()
                actual, _ = json.JSONDecoder().raw_decode(raw)
                expected = [f['name'] for f in catalog['native_flags']
                            if ('check' in f['commands'], 'build' in f['commands']) == (check,build)]
                self.assertEqual(actual,expected)

    def test_immutable_error(self):
        path = self.directory/'forbidden.thor'
        path.write_bytes((FIXTURES/path.name).read_bytes())
        for flags in PROFILES:
            for action in ['check', 'build']:
                with self.subTest(action=action, flags=flags):
                    applicable = [f for f in flags if action != 'check' or f != '-o:speed']
                    run = self.run_command(THOR, action, path, '--diagnostic-format', 'json', *applicable)
                    self.assertEqual(run.returncode, 1, run.stderr)
                    error, = json.loads(run.stderr)['errors']
                    self.assertIn("Cannot write immutable storage 'a'", error['msgs'])
                    for pos, start in [(error['pos'], 83), (error['related'][0]['pos'], 48)]:
                        self.assertEqual(pos['file'], str(path.resolve()))
                        self.assertEqual((pos['offset'],pos['end_offset']), (start,start+1))
                    self.assertFalse((self.directory/'forbidden').exists())

    def test_excluded_body_and_reselection(self):
        # Identical file path and length. Reuse the cache across changes.
        host = {'Darwin': 'darwin', 'Linux': 'linux'}[platform.system()]
        (self.directory/'main.thor').write_text("package main\nmain :: proc() {}\n")
        secondary = self.directory/'part.thor'
        for tag in ('test','lazy','test'):
            text = (f'#+build {host}\n// intervening\n#+{tag}\npackage main\n'
                    'import "unresolvable"\ninvalid :: proc(){ !!!\n')
            secondary.write_bytes(text.encode())
            for action in ('check','test'):
                with self.subTest(tag=tag,command=action):
                    result = self.run_command(THOR, action, '.', '--diagnostic-format=json')
                    skipped = tag == 'test' and action == 'check'
                    self.assertEqual(result.returncode, 0 if skipped else 1, result.stderr)
                    errors = json.loads(result.stderr)['errors']
                    self.assertEqual(not errors, skipped)
                    for err in errors:
                        self.assertEqual(err['pos']['file'], str(secondary.resolve()))
                        self.assertIn(err['pos']['line'], (6,7))

    def test_raw_refusal_has_a_source_projection(self):
        path = self.directory/'quad.thor'
        path.write_bytes((FIXTURES/'forbidden.thor').read_bytes())
        result = self.run_command(THOR, 'check', path, '--raw-diagnostics', '--source-maps')
        self.assertEqual(result.returncode, 1)
        self.assertIn("quad.odin(6:5)",result.stderr)
        self.assertIn("expression_error_83_",result.stderr)
        mapping, = self.directory.rglob('quad.odin.map.json')
        output = mapping.with_suffix('').with_suffix('').read_bytes()
        spans = json.loads(mapping.read_text())['segments']
        start = output.index(b'__thor_')
        row, = (r for r in spans if r[0] <= start < r[1])
        self.assertEqual(row,[83,128,str(path.resolve()),83,84,'Ident',False])
        self.assertRegex(output[start:row[1]],rb'^__thor_[a-f0-9]{12}_expression_error_83_1_end$')

    def test_command_policy(self):
        path = self.directory/'unused.thor'
        path.write_bytes((FIXTURES / 'unused_block.thor').read_bytes())
        for options, wanted in [
            ([], 0), (['--raw-diagnostics'], 1), (['-warnings-as-errors'], 1),
            (['-vet-unused-variables'], 1), ([], 0)
        ]:
            with self.subTest(options=options):
                run = self.run_command(THOR, 'check', path, *options)
                self.assertEqual(run.returncode, wanted, run.stderr)
                self.assertIn("'value' declared but not used", run.stderr)

    def test_literal_rule_under_nesting(self):
        # The four literal bindings and both arms are independently legal.
        # Run in each profile. A compiler change must keep accepting them
        # even if it changes its internal handling of the warning.
        forms = ('value := 1','value : int = 0','value :> 3','value : int > 9')
        bodies = list(forms)
        for choice in ('true', 'false'):
            bodies.append(f'if {choice} {{ {forms[0]} }} else {{ {forms[2]} }}')
            bodies.append(f'if {choice} {{ {forms[3]} }} else {{ {forms[1]} }}')
        deep = forms[1]
        for _ in range(9):
            deep = 'if true { '+deep+' }'
        bodies.append(deep)
        path = self.directory/'main.thor'
        for body in bodies:
            path.write_text('package main\nmain :: proc() { '+body+' }\n')
            with self.subTest(body=body):
                outcome = self.run_command(THOR,'check',path)
                self.assertEqual(outcome.returncode,0,outcome.stderr)
                if body in forms:
                    # The default native policy permits unused locals
                    # directly inside the procedure body. Request vet here.
                    explicit = self.run_command(THOR,'check',path,'-vet-unused-variables')
                    self.assertNotEqual(explicit.returncode,0)
                    self.assertIn("'value' declared but not used",explicit.stderr)
                else:
                    self.assertIn("'value' declared but not used",outcome.stderr)
        # The source reader and the compiler both have to handle siblings
        # with repeated names at distinct slots in disjoint lexical scopes.
        path.write_text('package main\nmain :: proc() {\n'+
                        ''.join('if true { '+body+' }\n' for body in bodies)+'}\n')
        for flags in PROFILES:
            with self.subTest(flags=flags):
                outcome = self.run_command(THOR,'run',path,*flags)
                self.assertEqual(outcome.returncode,0,outcome.stderr)
                self.assertEqual(outcome.stdout,'')
                self.assertIn("'value' declared but not used",outcome.stderr)

    def test_compound_place_order_and_lazy_logic(self):
        # Both readers must evaluate the index and RHS once, in that order.
        # rhs replaces the element before += reads it. The second pair of
        # Boolean updates must run their arguments, the first pair skip them.
        source = """package main
import "core:fmt"

trace: int
vals := [1]int{2}
where_at :: proc() -> int {
  trace = 10 * trace + 1
  return 0
}
rhs :: proc() -> int {
  trace = 10 * trace + 2
  vals[0] = 5
  return 3
}
hit :: proc() -> bool { trace += 10; return true }

main :: proc() {
  vals[where_at()] += rhs()
  fmt.println(vals[0], trace)
  trace = 0
  a, b := false, true
  a &&= hit()
  b ||= hit()
  fmt.println(a, b, trace)
  b &&= hit()
  a ||= hit()
  fmt.println(a, b, trace)
}
"""
        expected = "8 12\nfalse true 0\ntrue true 20\n"
        for compiler, suffix in [('odin', '.odin'), (THOR, '.thor')]:
            path = self.directory / ('main' + suffix)
            path.write_text(source)
            for flags in PROFILES:
                with self.subTest(compiler=compiler, flags=flags):
                    result = self.run_command(compiler, 'run', '.', *flags)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, expected)
            path.unlink()

    def test_direct_odin_policy_on_original_bytes(self):
        # This stays meaningful after the transpiler is fixed. The current
        # toolchain rejects the unchanged declaration in a plain Odin file.
        original = (FIXTURES / 'unused_block.thor').read_bytes()
        path = self.directory / 'unused_block.odin'
        path.write_bytes(original)
        result = self.run_command('odin', 'check', path, '-file')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unused_block.odin(2:28)",result.stderr)
        self.assertIn("'value' declared but not used",result.stderr)
        self.assertEqual(path.read_bytes(),original)

    def test_observed_warning_has_the_original_cause(self):
        from . import standalone
        case = FIXTURES / 'unused_block.thor'
        raw = case.read_bytes()
        for collections in [False, True]:
            with self.subTest(collections=collections):
                seen = []

                def observe(argv, **kw):
                    if argv[0] == 'odin':
                        entry = Path(argv[2])
                        self.assertEqual(argv[1], 'check')
                        self.assertEqual(argv[3], '-file')
                        contents = entry.read_bytes()
                        result = subprocess.run(argv, **kw)
                        seen.append((contents, result.returncode))
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertNotEqual(contents, raw)
                        return result
                    result = subprocess.run(argv, **kw)
                    if argv[1] == 'check':
                        self.assertIn("'value' declared but not used", result.stderr)
                    return result

                failures = standalone.exercise(case, observe, collections=collections)
                self.assertEqual(len(seen), 3)
                self.assertEqual(failures, [])
                self.assertEqual(case.read_bytes(), raw)

    def test_literal_startup_and_verdict(self):
        path = self.directory / 'main.thor'
        image = self.directory / (self.directory.name + ('.exe' if platform.system() == 'Windows' else ''))
        leaves = ['value := 1', 'value : int = 2', 'value :> 3', 'value : int > 4']
        branch = 'if false { ' + leaves[2] + ' } else { ' + leaves[3] + ' }'
        for _ in range(5):
            branch = 'if true { ' + branch + ' }'
        for line in [*leaves, branch, 'if true { ' + leaves[0] + ' } else { ' + branch + ' }']:
            path.write_text('package main\nmain :: proc() { ' + line + ' }\n')
            with self.subTest(line=line):
                report = self.run_command(THOR, 'vet', path.name, '--diagnostic-format=json')
                self.assertEqual(report.returncode, 0, report.stderr)
                memory = json.loads(report.stderr)['memory_safety']
                self.assertIn(memory['verdict'], ('safe', 'undetermined'))
                self.assertEqual(memory['trace'], [])
                self.assertEqual(memory['undetermined_count'] == 0, memory['verdict'] == 'safe')
                for flags in PROFILES:
                    built = self.run_command(THOR, 'build', path.name, *flags)
                    self.assertEqual(built.returncode, 0, built.stderr)
                    for launcher in ([image], [THOR, 'run', path.name, *flags, '--']):
                        result = subprocess.run([*launcher, 'α β', '--unverified'], cwd=self.directory,
                                                input=b'\0abc\n', capture_output=True, timeout=90)
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(result.stdout, b'')
                    image.unlink()

    def test_warning_preserves_initializer_once(self):
        path = self.directory / 'effect.thor'
        path.write_text("""package main
calls: int
take :: proc() -> int { calls += 1; return calls }
main :: proc() {
    if true { value := take() }
    if calls != 1 { panic("initializer count") }
}
""")
        for flags in (*PROFILES, ('-ignore-warnings',)):
            with self.subTest(flags=flags):
                result = self.run_command(THOR,'run',path,*flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stderr.count("'value' declared but not used"),
                                 0 if '-ignore-warnings' in flags else 1)

    def test_overlay_and_same_slot_refresh(self):
        folder = self.directory/'project'
        folder.mkdir()
        source = folder/'main.thor'
        source.write_text('package main\nmain :: proc() { use() }\n')
        other = folder/'other.thor'
        original = 'package main\nuse :: proc() { a, b := 1, 2; b = a; _ = b }\n'
        modified = original.replace(':=', ':>')
        other.write_text(original)
        unsaved = self.directory/'modified.thor'
        unsaved.write_text(modified)
        overlay = self.directory/'overlay.json'
        overlay.write_text(json.dumps({'Replace': {str(other.resolve()): str(unsaved.resolve())}}))
        for override in (False, True, True, False):
            with self.subTest(overlay=override):
                args = ['--overlay', str(overlay)] if override else []
                run = self.run_command(THOR, 'check', folder, '--diagnostic-format=json', *args)
                self.assertEqual(run.returncode, int(override), run.stderr)
                if override:
                    error, = json.loads(run.stderr)['errors']
                    self.assertIn("Cannot write immutable storage 'b'", error['msgs'])
                    self.assertEqual(error['pos']['file'], str(other.resolve()))
                    self.assertEqual(error['pos']['offset'], modified.index('b = a'))
                    self.assertEqual(error['related'][0]['pos']['offset'], modified.index('b :>'))
        self.assertEqual(other.read_text(), original)

    def test_shared_source_with_launch_tail_and_defines(self):
        # A Thor relative index inside a native conditional. The apparent
        # definition and edit switch after -- are arguments to the program.
        source = """package main
import "core:fmt"
pick :: proc(xs: []int) -> int {
    when #config(LAST, true) {
        return xs[-1]
    } else {
        return xs[0]
    }
}
main :: proc() {
    data := [2]int{4, 7}
    fmt.println(pick(data[:]))
}
"""
        path = self.directory / 'main.thor'
        path.write_text(source)
        binary = self.directory / (self.directory.name + ('.exe' if os.name == 'nt' else ''))
        for last, expected in [('true', '7'), ('false', '4'), ('true', '7')]:
            with self.subTest(last=last):
                shared = ('--comptime=required', '-define:LAST=' + last, '-disable-assert')
                build = self.run_command(THOR, 'build', *shared)
                self.assertEqual(build.returncode, 0, build.stderr)
                compiled = self.run_command(binary)
                self.assertEqual(compiled.returncode, 0, compiled.stderr)
                self.assertEqual(compiled.stdout.strip(), expected)
                tail = '-define:LAST=' + ('false' if last == 'true' else 'true')
                run = self.run_command(THOR, 'run', '--no-cache', *shared, '--', tail, '--apply')
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout, compiled.stdout)
                vet = self.run_command(THOR, 'vet', '--unverified=show', *shared)
                self.assertEqual(vet.returncode, 0, vet.stderr)
                self.assertRegex(vet.stderr, r'Memory safety: (safe|undetermined)\b')
                self.assertEqual(path.read_text(), source)

    def test_conditional_callback(self):
        (self.directory/'main.thor').write_text(
            'package main\nimport "core:fmt"\n'
            'apply :: fn(f: fn(x: int) -> int, n: int) -> int { f(n) }\n'
            'main :: proc() { fmt.println(apply(which, 5)) }\n')
        (self.directory/'defs.thor').write_text(
            'package main\nwhen #config(ADD,true) { which :: fn(x:int)->int { x + 1 } }'
            ' else { which :: fn(x:int)->int { x - 1 } }\n')
        for flags in PROFILES:
            for on in (True, False, True):
                with self.subTest(on=on,flags=flags):
                    run = self.run_command(THOR,'run','.',f'-define:ADD={str(on).lower()}', *flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout.strip(), '6' if on else '4')

    def test_original_byte_offsets(self):
        path = self.directory/'quad.thor'
        raw = (FIXTURES/'forbidden.thor').read_bytes()
        for header in ('// ø ⚙\r\n', '\ufeff// µ\n', '/* /* one */ 二 */\n'):
            prefix = header.encode()
            path.write_bytes(prefix+raw)
            result = self.run_command(THOR, 'check', '--diagnostic-format=json', path)
            self.assertEqual(result.returncode, 1, result.stderr)
            error, = json.loads(result.stderr)['errors']
            self.assertEqual(error['pos']['offset'],len(prefix)+83)
            self.assertEqual(error['related'][0]['pos']['offset'],len(prefix)+48)
            self.assertEqual(error['pos']['file'], str(path.resolve()))


if __name__ == '__main__':
    unittest.main()
