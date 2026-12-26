"""Core 8.6. Dispatch, binding, recursion, value snapshots and frame lifetime."""
import itertools
import unittest

from tests import test_rust_compiler as base, test_translation_places as places
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel


def cases():
    """Independent expectations, including invalid bindings and both depth frontiers."""
    yield 'open InvocationTests ThorInvokePlan\nset_option synthInstance.maxSize 1024'
    yield 'set_option maxHeartbeats 40000000\nset_option maxRecDepth 60000'
    for length in range(5):
        for names in itertools.product('xyzq', repeat=length):
            args = ','.join(f'named "{n}"' for n in names)
            supplied = list(range(1, length+1))
            xs = '['+','.join(f'int {n}' for n in supplied)+']'
            fields = dict(zip(names, supplied))
            expected = 'none'
            if len(fields) == length and 'x' in fields and 'q' not in fields:
                expected = f'some [int {fields["x"]},int {fields.get("y",6)},int {fields.get("z",7)}]'
            yield (f'example : bind .w64 (call3 [{args}]) {xs} = {expected} ∧ '
                   f'marshal .w64 (plan (call3 [{args}])) {xs} = {expected} := by decide +kernel')

    def keys(ids):
        return '['+','.join(f'key {i}' for i in ids)+']'

    for n, loops, depth in itertools.product(range(4), range(4), range(7)):
        enters, leaves, live, cell = [], [], [True], 8
        if depth:
            enters.append(3)
            live.append(True)
            for _ in range(min(2, loops)):
                children = [i % 2+1 for i in range(min(n+1, depth-1))]
                enters.extend(children)
                complete = len(children) == n+1
                live.extend([not complete]*len(children))
                if not complete:
                    break
                leaves.extend(reversed(children))
                cell = n
        answer, code = 'none', 5
        if depth >= n+2 and loops >= 3:
            leaves.append(3)
            live[1] = False
            cell, answer, code = 66, f'some [int {n}]', 0
        yield (f'example : matrix {n} {loops} {depth} = '
               f'(true,{answer},{code},{keys(enters)},{keys(leaves)},[7,{cell}],{str(live).lower()}) '
               ':= by decide +kernel')


class Kernel(unittest.TestCase):
    def test_cumulative_invocations(self):
        main = base.ROOT/'tests/translation_invocations.lean'
        with kernel(tuple(modules('ThorInvokePilot'))) as (lean, script):
            script.write_text('\n'.join([main.read_text(encoding='utf8'), *cases()])+'\n',
                              encoding='utf8')
            lean(str(script))


ORDER = '''package main
import "core:fmt"
log:int
mark::proc(x:int)->int {log=log*10+x;return x}
sub::proc(a:int,b:int=4,c:int=5)->int{return 100*a+10*b+c}
get :: proc()->proc(a:int,b:int,c:int)->int {log=log*10+8;return sub}
main::proc(){
    x:=sub(c=mark(3),a=mark(1),b=mark(2))
    fmt.println(x,log)
    log=0
    y:=get()(mark(1),mark(2),mark(3))
    fmt.println(y,log)
}
'''
ORDER_OUT = "123 312\n123 8123"

CAPTURE = '''package main
import "core:fmt"
Callback :: #type proc(x: int) -> int
first :: proc(x: int) -> int { return x+10 }
second :: proc(x: int) -> int { return x+20 }
replace :: proc(f: ^Callback) -> int { f^ = second; return 5 }
main :: proc() {
    f: Callback = first
    a := f(replace(&f))
    b := f(5)
    fmt.println(a, b)
}
'''
CAPTURE_OUT = "15 25"

EMPTY = '''package main
import "core:fmt"
Cb :: #type proc(x: int) -> int
inc :: proc(x: int) -> int { return x+1 }
replace :: proc(cb: ^Cb) -> (int, bool) {
    if cb^ != nil { return 0, false }
    cb^ = inc
    v := cb^(7)
    cb^ = nil
    return v, cb^ == nil
}
main :: proc() {
    f: Cb
    x, ok := replace(&f)
    fmt.println(x, ok, f == nil)
}
'''
EMPTY_OUT = "8 true true"

CYCLE = '''package main
import "core:fmt"
cell := 8
first :: proc(x: int) -> int {
    fmt.print("a")
    defer fmt.print("A")
    defer cell = x
    if x == 0 { return 10 }
    return second(x-1) + x + 10
}
second :: proc(x: int) -> int {
    fmt.print("b")
    defer fmt.print("B")
    defer cell = x
    if x == 0 { return 20 }
    return first(x-1) + x + 20
}
mixed :: proc(n: int) -> int {
    defer cell = 66
    total := 0
    for i in 0..<2 {
        total += first(n)
        fmt.print(cell)
    }
    return total
}
main :: proc() {
    for n in 0..<5 {
        value := mixed(n)
        fmt.println(" ->", value, cell)
    }
}
'''

ALIAS = '''package main
import "core:fmt"
writer :: proc(dst: ^int) -> int {
    defer dst^ = 61
    dst^ = 41
    return dst^
}
consumer :: proc(value: int) -> (first, second: int) {
    x := value
    first = writer(&x)
    second = x
    return
}
pass :: proc(value: int) -> (int, int) { return consumer(value) }
main :: proc() {
    x := 9
    a, b := pass(x)
    c := writer(&x)
    fmt.println(a, b, c, x)
}
'''
ALIAS_OUT = "41 61 41 61"

GENERIC = '''package main
import "core:fmt"
choose :: proc(a, b: $T, less := proc(x, y: T) -> bool { return x < y }) -> T {
    return a if less(a, b) else b
}
Callback :: fn(x: int) -> int
square :: fn(x: int) -> int { x*x }
apply :: fn(x: $T, cb: fn(T) -> T) -> T { cb(x) }
main :: proc() {
    a := choose(3, 2)
    b := choose(8, 4, less=proc(x, y: int) -> bool { return x > y })
    c := choose(f64(2.75), f64(1.25))
    f: Callback = square
    d := apply(7, f)
    e := #run apply(8, square)
    fmt.println(a, b, c, d, e)
}
'''
GENERIC_OUT = "2 8 1.25 49 64"

CAPTURES = '''package main
import "core:fmt"
Cb :: #type proc(value: int, expression :> #caller_expression(value)) -> string
describe :: proc(n: int, source :> #caller_expression(n)) -> string { return source }
trace: int
mark :: proc(x: int) -> int { trace = 10*trace+x; return x }
main :: proc() {
    f: Cb = describe
    text := f(mark(7)+mark(8))
    fmt.println(text, trace)
}
'''
CAPTURES_OUT = "mark(7) + mark(8) 78"

BAD_AUTO = '''package main
import "core:fmt"
Cb :: #type proc(value: int, expression :> #caller_expression(value)) -> string
describe :: proc(n: int, source :> #caller_expression(n)) -> string { return source }
trace: int
mark :: proc(x: int) -> int { trace = 10*trace+x; return x }
main :: proc() {
    f: Cb = describe
    text := f(2, expression="x")
    fmt.println(text, trace)
}
'''

BAD_TYPE = '''package main
import "core:fmt"
Callback :: #type proc(x: int) -> int
first :: proc(x: bool) -> int { return 9 }
second :: proc(x: int) -> int { return x+20 }
replace :: proc(f: ^Callback) -> int { f^ = second; return 5 }
main :: proc() {
    f: Callback = first
    a := f(replace(&f))
    b := f(5)
    fmt.println(a, b)
}
'''
FORWARD = '''package main
import "core:fmt"
calls: int
pair :: proc() -> (int, int) { calls += 1; return 3, 9 }
sub :: proc(x, y: int) -> int { return x-y }
main :: proc() {
    result := sub(pair())
    fmt.println(result, calls)
}
'''
FORWARD_OUT = "-6 1"

OMITTED = '''package main
import "core:fmt"
show :: proc(a: int, b: int = 8, e :> #caller_expression(b), whole :> #caller_expression) {
    fmt.println(a, b, len(e), whole)
}
main :: proc() {
    show(1)
    show(b = 3+2, a = 4)
}
'''
OMITTED_OUT = "1 8 0 show(1)\n4 5 5 show(b = 3 + 2, a = 4)"


def callback_matrix():
    """Caller names and defaults come from the type, including after rebinding."""
    lines = ['''package main
import "core:fmt"
order: int
mark :: proc(i: int) -> int { order = order*10+i; return i }
F :: #type proc(x: int, y: int = 6, z: int = 7) -> (int, int)
calc :: proc(a: int, b: int = 2, c: int = 3) -> (int, int) {
    return a*100+b*10+c, order
}
other :: proc(c, b, a: int) -> (int, int) {
    return -(c*100+b*10+a), order
}
main :: proc() {
    f: F = calc
''']
    expected = []
    for target, sign in [('calc', 1), ('other', -1)]:
        if target == 'other':
            lines.append('    f = other')
        for size in (1, 2, 3):
            for names in itertools.permutations('xyz', size):
                if 'x' not in names:
                    continue
                args = ', '.join(f'{name}=mark({i})' for i, name in enumerate(names, 1))
                values = {'y': 6, 'z': 7}
                values.update(zip(names, range(1, size+1)))
                result = sign*(values['x']*100+values['y']*10+values['z'])
                expected.append(f'{result} {"123"[:size]}')
                lines.extend(['    {', '        order = 0', f'        a, b := f({args})',
                              '        fmt.println(a, b)', '    }'])
    return '\n'.join(lines)+'\n}\n', '\n'.join(expected)


def cycle_trace():
    rows = []
    for n in range(5):
        names = ('ab'*3)[:n+1]
        total = 10*names.count('a') + 20*names.count('b') + sum(range(n+1))
        events = names + names[::-1].upper() + str(n)
        rows.append(f'{events*2} -> {2*total} 66')
    return '\n'.join(rows)


INVALID = (
    (BAD_AUTO, 'main.thor(9:18)', "Caller metadata parameter 'expression' is automatic"),
    (BAD_TYPE, 'main.thor(8:19)', "Cannot assign value 'first'"),
)


class Native(unittest.TestCase):
    setUpClass = classmethod(places.Native.setUpClass.__func__)
    setUp = places.Native.setUp
    invoke = places.Native.invoke
    profile = places.Native.profile
    delivered = places.Native.delivered
    programs = places.Native.programs

    def test_argument_order_and_indirect_producer(self):
        self.programs(ORDER, ORDER_OUT, odin=True)

    def test_callee_saved_before_argument_reassignment(self):
        self.programs(CAPTURE, CAPTURE_OUT, odin=True)

    def test_replace_nil_slot_and_restore_nil(self):
        self.programs(EMPTY, EMPTY_OUT, odin=True)

    def test_recursive_frames_in_loops(self):
        self.programs(CYCLE, cycle_trace(), odin=True)

    def test_pointer_writes_and_tuple_forwarding(self):
        self.programs(ALIAS, ALIAS_OUT, odin=True)

    def test_specialized_defaults_and_pure_callbacks(self):
        self.programs(GENERIC, GENERIC_OUT)

    def test_automatic_metadata_and_renamed_formals(self):
        self.programs(CAPTURES, CAPTURES_OUT)

    def test_multiple_results_feed_multiple_arguments(self):
        self.programs(FORWARD, FORWARD_OUT, odin=True)

    def test_metadata_before_named_argument_reordering(self):
        self.programs(OMITTED, OMITTED_OUT)

    def test_callback_type_selects_argument_names_and_defaults(self):
        self.programs(*callback_matrix(), odin=True)

    def test_incompatible_signature_and_metadata_override(self):
        for code, location, message in INVALID:
            self.source.write_text(code, encoding='utf8')
            for flags in MODES:
                with self.subTest(location=location, flags=flags):
                    result = self.invoke('rust', 'build', flags=flags, directory=True)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(location, result.stderr)
                    self.assertIn(message, result.stderr)
