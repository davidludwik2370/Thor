"""8.9. Compare a resolved helper run with cold and warm reconstructed values."""
import itertools
import unittest

from tests import test_rust_compiler as base, test_translation_places as places, test_tls as support
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel

POLICIES = ('normal', 'required', 'aggressive', 'override')


def cases():
    def bit(v):
        return str(v).lower()

    # Treat the mode as a set of permitted request kinds. Cross the use
    # of a constant binding with explicit execution independently.
    for mode in POLICIES:
        for debug, fn, run, constant, barrier, known in itertools.product((False, True), repeat=6):
            allowed = (run or mode in ('aggressive', 'override') or
                       fn and (constant or (mode == 'normal' and not debug)))
            execute = known and allowed and (not barrier or mode == 'override')
            phase = 'execute' if execute else 'reject' if run or constant else 'runtime'
            args = f'{{mode := .{mode},debug := {bit(debug)}}}'
            facts = (f'{{bare with pureFn := {bit(fn)},explicitRun := {bit(run)},'
                     f'constant := {bit(constant)},barrier := {bit(barrier)},known := {bit(known)}}}')
            yield f'example : (select {args} {facts}).phase = .{phase} := by decide +kernel'

    for family, fn, explicit, alloc in itertools.product(
            ('plain', 'owned', 'text', 'number', 'aggregateNumber', 'opaque'), (0, 1), (0, 1), (0, 1)):
        ok = family != 'opaque' and (fn or explicit or (family == 'plain' and not alloc))
        phase = 'execute' if ok else 'reject' if explicit else 'runtime'
        f = (f'{{bare with family := .{family},pureFn := {bit(bool(fn))},'
             f'explicitRun := {bit(bool(explicit))},noAlloc := {bit(not alloc)}}}')
        yield f'example : (select {{mode := .override}} {f}).phase = .{phase} := by decide +kernel'

    def guard(v):
        return 'none' if v is None else f'(some {bit(v)})'

    # Compute the possible truth set independently for effectful inputs.
    for stop, left, right, a, b in itertools.product(
            (False, True), (None, False, True), (None, False, True), (False, True), (False, True)):
        def expr(literal, result):
            return f'(inc {bit(result)})' if literal is None else f'(.literal {bit(literal)})'

        g = f'(.logic {bit(stop)} {expr(left,a)} {expr(right,b)} : Guard Nat)'
        op = any if stop else all
        possible = {op((x, y)) for x, y in itertools.product(
            (False, True) if left is None else (left,), (False, True) if right is None else (right,))}
        predicted = next(iter(possible)) if len(possible) == 1 else None
        x, y = (a if left is None else left), (b if right is None else right)
        count = int(left is None) + int(x != stop and right is None)
        yield (f'example : fixed {g} = {guard(predicted)} ∧ '
               f'test {g} 0 = some ({bit(op((x,y)))},{count}) := by decide +kernel')

    for outer, inner in itertools.product((None, False, True), repeat=2):
        ids = [0]
        if outer is not False:
            if outer:
                ids.append(1)
            ids.append(2)
            if inner is not True:
                ids.append(4)
            if inner and outer:
                ids.append(3)
        if outer is not True:
            ids.extend([5] if outer is None else [5, 6])
        yield f'example : visits (branch {guard(outer)} {guard(inner)}) = {ids} := by decide +kernel'

    for limit, elapsed, cap, actual in itertools.product(range(4), range(5), [0, 4], [0, 3, 4, 5]):
        if limit and elapsed >= limit:
            expect = 'some .timeout'
        elif actual > cap:
            expect = 'some .oversized'
        else:
            expect = 'none'
        r = f'{{limit := {cap},produced := {actual},elapsed := {elapsed},deadline := {limit}}}'
        yield f'example : interrupt {r} = {expect} := by decide +kernel'

    # Header windows include empty-at-end, out-of-range, zero-sized,
    # and multi-cell elements. List slicing must never silently clamp.
    cells = [-9, 3, -4, 8, 0]
    for start, n, stride in itertools.product(range(-1, 7), range(4), range(3)):
        end = start + n * stride
        expect = f'some {cells[start:end]}' if 0 <= start <= end <= len(cells) else 'none'
        yield (f'example : view (table [{cells}]) ⟨.slice,{n},{stride},{n},false⟩ '
               f'[0,{start},{n},{stride},1] = {expect} := by decide +kernel')

    for a, b, copies in itertools.product(range(4), range(4), range(3)):
        cells = [(-1)**i * i for i in range(a+b)]
        shape = f'.pair (wrap ⟨.slice,{a},1,{a},false⟩) (wrap ⟨.dynamic,{b},1,{b+5},false⟩)'
        before = [[55]]*copies
        yield (f'example : readBack ⟨recTy,{shape},{cells}⟩ {before} = some {cells} '
               ':= by decide +kernel')

    for field in (
        'env := {policy with mode := .override}', 'env := {policy with debug := true}',
        'env := {policy with host := [2],target := [2]}', 'env := {policy with schema := 2}',
        'env := {policy with flags := [[3]]}', 'env := {policy with tools := [[7]]}',
        'facts := {identity.facts with explicitRun := false}',
        'facts := {identity.facts with barrier := true}', 'facts := {identity.facts with clean := false}',
        'facts := {identity.facts with site := loc 2}',
        'callee := ⟨7,1,1⟩', 'callee := ⟨8,1,0⟩', 'profile := {identity.profile with contract := 3}',
        'arguments := [num 41]', 'captures := [[8]]', 'root := [3]',
        'files := [([4],some [])]', 'files := [([4],some [3])]',
        'units := units.set 2 ⟨[3],[31],[],[[4]]⟩', 'units := units.reverse',
        'regions := [([1],{fromEnd := false}),([2],{}),([3],{})]', 'regions := [([1],{assertions := false}),([2],{}),([3],{})]',
        'regions := [([1],{checked := false}),([2],{}),([3],{})]', 'regions := [([1],{word := .w32}),([2],{}),([3],{})]',
        'regions := [([1],{typeAssertions := false}),([2],{}),([3],{})]',
    ):
        yield f'example : changed {{identity with {field}}} = none := by decide +kernel'


class Kernel(unittest.TestCase):
    def test_cumulative_staging(self):
        main = base.ROOT/'tests/translation_staging.lean'
        with kernel(tuple(modules('ThorStageProgram'))) as (lean, script):
            script.write_text('\n'.join([main.read_text(encoding='utf8'), *cases()])+'\n',
                              encoding='utf8')
            lean(str(script))


UNKNOWN = '''package main
import "core:fmt"
work :: proc(x:int) -> int { return x*2 }
main :: proc() {
    flag := true
    value := switch flag { case true: #run work(6); case: 13 }
    fmt.println(value)
}
'''

LOOPS = '''package main
import "core:fmt"
fail :: proc(n: int) -> int { panic("dead request") }
ok :: proc(n: int) -> int { return n+n }
main :: proc() {
    for false { _ = #run fail(0) }
    for i := 0; false; i += #run fail(1) { _ = #run fail(2) }
    count := 0
    for count < 1 { count += #run ok(1) }
    fmt.println(count)
}
'''

SWITCHES = '''package main
import "core:fmt"
work :: proc(n:int) -> int { return 2*n }
bad :: proc(n:int) -> int { panic("dead request") }
main :: proc() {
    flag := true
    x := switch flag {
    case true: true ? #run work(5) : #run bad(6)
    case: 7
    }
    y := switch true {
    case flag: #run work(8)
    case: #run work(9)
    }
    z := switch {
    case flag: #run work(10)
    case: 0
    }
    fmt.println(x,y,z)
}
'''

MIXED = '''package main
import "core:fmt"
work :: proc(n:int) -> int { return 2*n }
bad :: proc(n:int) -> int { panic("dead request") }
main :: proc() {
    flag := true
    a := switch true {
    case flag: #run work(4)
    case false: #run bad(1)
    case: #run work(5)
    }
    b := switch {
    case: #run bad(2)
    case flag: 2
    case true: #run work(6)
    }
    c := switch 1 {
    case (flag ? 1 : 0), 1, #run bad(3): #run work(7)
    case: #run bad(4)
    }
    d := switch {
    case flag: 3
    case false: #run bad(5)
    case: #run work(8)
    }
    fmt.println(a,b,c,d)
}
'''

GUARDS = '''package main
import "core:fmt"
check :: proc(counter: ^int) -> bool { counter^ += 1; return false }
bad :: proc(n:int) -> int { panic("dead request") }
main :: proc() {
    count := 0
    x := switch {
    case check(&count) || true: 1
    case: #run bad(1)
    }
    y := switch false {
    case check(&count) && false: 2
    case: #run bad(2)
    }
    for check(&count) && false { _ = #run bad(3) }
    if !(check(&count) || true) { _ = #run bad(4) }
    z := (check(&count) || true) ? 3 : #run bad(5)
    w := (check(&count) && false) && #run bad(6) == 0
    v := switch check(&count) || true {
    case true: 4
    case: #run bad(7)
    }
    fmt.println(x,y,z,w,v,count)
}
'''

NESTED = '''package main
import "core:fmt"

OFFSET :: #config(OFFSET, 4)
create :: fn(n: int) -> [2][]int {
    a := make([]int, 2)
    a[0], a[1] = n, n + OFFSET
    return [2][]int{a,a}
}
make_pair :: proc() -> [2][]int { return #run create(7) }
main :: proc() {
    a := make_pair()
    b := make_pair()
    a[0][0] = 88
    delete(a[0])
    b[0][0] = 99
    fmt.println(a[1], b[0], b[1])
    delete(a[1])
    delete(b[0])
    delete(b[1])
}
'''

DYNAMIC = '''package main
import "core:fmt"
make_values :: fn(n: int) -> [dynamic]int {
    a := make([dynamic]int, n, n+5)
    a[0] = 11
    return a
}
build :: proc() -> [dynamic]int { return #run make_values(2) }
main :: proc() {
    a := build()
    b := build()
    a[0] = 44
    fmt.println(a[0],b[0],len(a),cap(a),cap(b))
    delete(a)
    delete(b)
}
'''

OPT = '''package main
import "core:fmt"
get :: proc(n:int) -> (int,bool) #optional_ok { return n+3, false }
main :: proc() {
    value := #run get(9)
    fmt.println(value)
}
'''

TEXT = '''package main
import "core:fmt"
describe :: fn(n: int) -> string { return f"item {n}" }
ITEM :: #run describe(5)
read :: proc() -> string { return #run describe(5) }
main :: proc() {
    x := read()
    y := read()
    if raw_data(x) == raw_data(y) { panic("shared string") }
    delete(x)
    fmt.println(ITEM,y)
    delete(y)
}
'''

UNSUPPORTED = '''package main
Input :: struct { value: int, pointer: ^int }
read_only :: proc(input: Input) -> int { return input.value }
main :: proc() {
    a := #run read_only(Input{7, nil})
    if a != 7 { panic("wrong") }
}
'''

IO = '''package main
import "core:fmt"
work :: proc(x:int)->int {
    fmt.println(x)
    return 2*x
}
main :: proc() {
    flag := false
    value := switch flag { case true: #run work(6); case: 13 }
    fmt.println(value)
}
'''

BARRIER = '''package main
import "core:fmt"
inner :: proc(x: int) -> int { return #runtime (x*x) }
outer :: proc(x: int) -> int { return inner(x) + 1 }
main :: proc() {
    value := #run outer(4)
    fmt.println(value)
}
'''

GENERIC = '''package main
import "core:fmt"
choose :: proc(flag:bool, $n:int) -> int {
    return switch flag {
        case true: #run work(n)
        case:      #run work(n+1)
    }
}
work :: proc(x:int) -> int { return x*3 }
main :: proc() {
    fmt.println(choose(true,2), choose(false,7))
}
'''

RANGE = '''package main
import "core:fmt"
work :: proc(x:int) -> int { return 2*x }
main :: proc() {
    values := [2]int{1, 2}
    for v in values { fmt.println(v + #run work(5)) }
}
'''

DEAD = '''package main
work :: proc(x:int) -> int { panic("never") }
main :: proc() {
    for false { _ = #run work(6) }
}
'''

PANIC = SWITCHES.replace('#run work(5)', '#run bad(5)')
DIRECT_IO = IO.replace('switch flag { case true: #run work(6); case: 13 }', '#run work(6)')
BEFORE = "main.thor(3:26)"
BAD = (
    (UNSUPPORTED, BEFORE, "Unsupported pure value type"),
    (IO, "main.thor(4:5)", "performs I/O"),
    (DIRECT_IO, "main.thor(4:5)", "performs I/O"),
    (PANIC, "main.thor(8:23)", "dead request"),
)
PAIR_OUT = "[7, 11] [99, 11] [7, 11]"


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = places.Native.setUp
    invoke = places.Native.invoke
    profile = places.Native.profile
    delivered = places.Native.delivered
    programs = places.Native.programs

    def failure(self, flags, location, message):
        p = self.invoke('rust', 'build', flags=flags, directory=True)
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        self.assertIn(message, p.stderr)
        self.assertIn(location, p.stderr)
        self.assertNotIn("remains unresolved", p.stderr)
        self.assertNotIn("__thor_", p.stderr)

    def test_required_request_diagnostic_and_no_retry(self):
        for mode, flags in itertools.product(POLICIES, MODES):
            for src, pos, text in BAD:
                with self.subTest(mode=mode, flags=flags, case=pos, src=src):
                    self.source.write_text(src, encoding='utf8')
                    self.failure(['--comptime='+mode, *flags], pos, text)

    def test_only_optional_preparation_failure_can_fall_back(self):
        ordinary = UNSUPPORTED.replace('#run ', '')
        for mode in ('aggressive', 'override'):
            for src, required in [(ordinary, False), (UNSUPPORTED, True), (ordinary, False)]:
                self.source.write_text(src, encoding='utf8')
                opt = ['--comptime='+mode]
                if required:
                    self.failure(opt, BEFORE, "Unsupported pure value type")
                else:
                    self.profile('run', opt)

    def test_lazy_switches_unknown_selector_and_operand(self):
        self.programs(SWITCHES, "10 16 20")
        self.programs(SWITCHES.replace('flag := true', 'flag := false'), "7 18 0")

    def test_later_known_labels_after_an_unknown_match(self):
        self.programs(MIXED, "8 2 14 3")
        self.programs(MIXED.replace('flag := true', 'flag := false'), "10 12 14 16")

    def test_determined_truth_keeps_runtime_effects(self):
        self.programs(GUARDS, "1 2 3 false 4 7")

    def test_explicit_generic_paths_in_runtime_switch(self):
        self.programs(GENERIC, "6 24")

    def test_dead_loop_and_post_with_live_unknown_loop(self):
        self.programs(LOOPS, "2")
        self.programs(RANGE, "11\n12")

    def test_known_false_loop_never_launches_helper(self):
        self.source.write_text(DEAD, encoding='utf8')
        for mode in POLICIES:
            _, counts = self.profile("run", ["--no-cache", "--comptime="+mode])
            self.assertEqual(counts.get("evaluation.helper_compilations", 0), 0, counts)

    def test_selector_and_case_demand_in_every_mode(self):
        for mode in POLICIES:
            for src in (UNKNOWN, UNKNOWN.replace('switch flag { case true:', 'switch true { case flag:')):
                self.source.write_text(src, encoding='utf8')
                value, counts = self.profile('run', ['--comptime='+mode, '--no-cache'])
                self.assertEqual(value.strip(), "12")
                self.assertGreater(counts.get("evaluation.helper_compilations", 0), 0, counts)

    def test_warm_barrier_does_not_change_mode(self):
        self.source.write_text(BARRIER, encoding='utf8')
        for mode in ('override', 'required', 'normal', 'aggressive', 'override'):
            opt = ['--comptime='+mode]
            if mode == 'override':
                value, _ = self.profile('run', opt)
                self.assertEqual(value.strip(), '17')
            else:
                self.failure(opt, 'main.thor(3:39)', '#runtime')

    def test_static_text_and_separately_owned_text(self):
        self.programs(TEXT, "item 5 item 5")

    def test_dynamic_capacity_and_fresh_storage(self):
        self.programs(DYNAMIC, "44 11 2 7 7")

    def test_optional_secondary_result(self):
        self.programs(OPT, "12")

    def test_nested_owners(self):
        self.programs(NESTED, PAIR_OUT)

    def test_config_change_replays_constructor_not_backing_storage(self):
        self.source.write_text(NESTED, encoding='utf8')
        for offset in (4, 9, 4):
            flags = [f'-define:OFFSET={offset}']
            wanted = f'[7, {7+offset}] [99, {7+offset}] [7, {7+offset}]'
            cold, _ = self.delivered(flags)
            warm, _ = self.delivered(flags)
            bypass, _ = self.delivered([*flags, '--no-cache'])
            self.assertEqual(cold, warm)
            self.assertEqual(warm, bypass)
            value, _ = self.profile('run', flags)
            self.assertEqual(value.strip(), wanted)
        self.source.write_text(NESTED.replace('n + OFFSET', 'n - OFFSET'), encoding='utf8')
        value, _ = self.profile('run', ['-define:OFFSET=4'])
        self.assertEqual(value.strip(), '[7, 3] [99, 3] [7, 3]')

    def test_cached_success_then_rejection_then_recovery(self):
        flags = ['--comptime=aggressive']
        for src in [UNKNOWN, IO, UNKNOWN]:
            self.source.write_text(src, encoding='utf8')
            if src == IO:
                self.failure(flags, 'main.thor(4:5)', 'performs I/O')
            else:
                value, _ = self.profile('run', flags)
                self.assertEqual(value.strip(), "12")


class Editor(unittest.TestCase):
    setUpClass = classmethod(support.TLSTests.setUpClass.__func__)
    open = support.TLSTests.open
    position = staticmethod(support.TLSTests.position)

    def test_explicit_run_diagnostic_survives_runtime_context(self):
        for mode in ('aggressive', 'override'):
            client, path = self.open(IO, checker_args='--comptime='+mode)
            found = client.diagnostic(path.as_uri(), contains="performs I/O")
            diag = next(d for d in found if "performs I/O" in d['message'])
            self.assertEqual(diag['range']['start'], self.position(IO, 'fmt.println(x)', 0))
            self.assertFalse(any('remains unresolved' in d['message'] for d in found))
            client.send('textDocument/didChange', {
                'textDocument': {'uri': path.as_uri(), 'version': 2},
                'contentChanges': [{'text': SWITCHES}]})
            client.diagnostic(path.as_uri(), empty=True)

    def test_dead_loop_has_no_execution_error(self):
        for src in (LOOPS, MIXED, GUARDS):
            client, path = self.open(src)
            client.diagnostic(path.as_uri(), empty=True)
