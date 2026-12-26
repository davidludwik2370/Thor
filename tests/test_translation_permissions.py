"""Core 8.8. Cross-check mandatory judgments, ownership and erasure."""
import itertools
import unittest

from tests import test_rust_compiler as base, test_translation_places as places
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel


def cases():
    """Independent expectations. Wrong transformations are never executed natively."""
    def bit(v):
        return str(v).lower()

    for pure, source, frozen, write, expired, loan in itertools.product(
            (False, True), ('local', 'input', 'ambient'), (False, True),
            (False, True), (False, True), ('none', 'shared', 'unique')):
        reason = ('frozen' if frozen and write else
                  'effect' if pure and (source == 'ambient' or source == 'input' and write) else
                  'expired' if expired else
                  'borrowed' if loan == 'unique' or loan == 'shared' and write else None)
        params = (f'{bit(pure)} .{source} {bit(frozen)} {bit(write)} {bit(expired)} '
                  + {'none': '[]', 'shared': '[(1,false)]', 'unique': '[(1,true)]'}[loan])
        expect = f'some .{reason}' if reason else 'none'
        yield f'example : permission {params} = {expect} := by decide +kernel'

    for status, guard, dst, available, finish in itertools.product(
            (False, True), (False, True), (False, True), (False, True),
            ('.retain', '.release', '.result', '(.store 7)', '(.store 8)')):
        if status != guard:
            ok = finish == '.retain'
        elif dst:
            ok = available and finish == '(.store 7)'
        else:
            ok = finish in ('.release', '.result')
        args = ' '.join(map(bit, (status, guard, dst, available)))
        yield f'example : moveCase {args} {finish} = {bit(ok)} := by decide +kernel'

    for x, y, conflict in itertools.product(
            ('read', 'write', 'exclusive', 'consume'), ('read', 'write', 'exclusive', 'consume'),
            (False, True)):
        ok = not conflict or {x, y} <= {'read', 'write'}
        def perm(k):
            return '(.consume none)' if k == 'consume' else '.' + k
        args = f'{perm(x)} {perm(y)} {bit(conflict)}'
        yield f'example : overlap {args} = {bit(ok)} := by decide +kernel'

    # Enumerate two scratch roots and every choice of deferred releases / outputs.
    for named, drops, returned in itertools.product(range(4), repeat=3):
        ok = not (drops & returned) and named & (drops | returned) == named
        args = ' '.join(bit(mask & i != 0) for mask in (named, drops, returned) for i in (1, 2))
        yield f'example : settle {args} = {bit(ok)} := by decide +kernel'


    # Each repeated owner needs an independent result slot in traversal order.
    for ids in itertools.product((3, 4, 5), repeat=4):
        unique = [ids.index(i) == index for index, i in enumerate(ids)]
        src = ','.join(f'ref {i}' for i in ids)
        dst = ','.join(f'ref {i if unique[j] else 10+j}' for j, i in enumerate(ids))
        flags = ','.join(map(bit, unique))
        yield (f'example : ThorPermitOwners.route true [3,4,5] [] [{src}] [{dst}] = true ∧ '
               f'ThorPermitOwners.flags [] [{src}] = [{flags}] := by decide +kernel')


class Kernel(unittest.TestCase):
    def test_cumulative_permissions(self):
        main = base.ROOT/'tests/translation_permissions.lean'
        with kernel(tuple(modules('ThorPermitProgram'))) as (lean, script):
            script.write_text('\n'.join([main.read_text(encoding='utf8'), *cases()])+'\n',
                              encoding='utf8')
            lean(str(script))


LATE = '''package main
import "core:fmt"
pair :: fn(n:int) -> (x:[]int, mark:int) {
    x = make([]int,1)
    x[0] = n
    mark = 3
    defer mark = 5
    defer x[0] = 7
    return
}
main :: proc() {
    a, ma := pair(1)
    defer delete(a)
    b, mb := pair(2)
    defer delete(b)
    fmt.println(a,ma,b,mb)
}
'''
LATE_OUT = "[7] 5 [7] 5"

EARLY = '''package main
import "core:fmt"
pair :: proc(n:int) -> (x:[]int, mark:int) {
    x = make([]int,1)
    x[0] = n
    mark = 3
    defer x[0] = 7
    return
}
main :: proc() {
    a, ma := pair(1)
    defer delete(a)
    fmt.println(a,ma)
}
'''
EARLY_OUT = "[7] 3"

ACCESS = '''package main
import "core:fmt"
Box :: struct { a:[2]int, s:[]int, p:^int }
read :: proc(#ro xs:[]int) -> int { return xs[0] }
main :: proc() {
    v := 7
    a := [2]int{3,4}
    b :> Box{{1,2},a[:],&v}
    b.p^ += 2
    a[0] += 1
    fmt.println(b.a,read(b.s),v)
}
'''
ACCESS_OUT = "[1, 2] 4 9"

CALLBACK = '''package main
import "core:fmt"
import "core:slice"
dup :: fn(xs:[]int) -> []int { slice.clone(xs) }
copy_with :: fn(xs:[]int, f:fn(xs:[]int)->[]int) -> []int { f(xs) }
relay :: fn(xs:[]$T) -> []T { copy_with(xs, dup) }
main :: proc() {
    xs := [3]int{2,4,6}
    ys ~:= relay(xs[1:])
    zs ~:> #run relay([]int{1,2,3})
    xs[1] = 99
    fmt.println(ys,zs)
}
'''
CALLBACK_OUT = "[4, 6] [1, 2, 3]"

OWNER = '''package main
import "core:fmt"
@(contract={.take(row) if ok,.owns(slot,row) if ok})
put :: proc(slot:^[]int,row:[]int,keep:bool) -> (ok:bool) {
    if keep { slot^ = row; return true }
    return false
}
@(contract={.consume(xs)})
release :: proc(xs:[]int) {delete(xs)}
probe :: proc(b:bool) {
    row := make([]int,1)
    row[0] = 19
    slot:[]int
    ok := put(&slot,row,b)
    if ok {fmt.println(ok,slot[0]);release(slot)}
    else {fmt.println(ok,row[0]);release(row)}
}
main :: proc() {probe(false);probe(true)}
'''
OWNER_OUT = "false 19\ntrue 19"

BORROW = '''package main
import "core:fmt"
@(contract={.exclusive(xs),.return_view(xs)})
edit :: proc(xs:[]int) -> []int { xs[1] += 1; return xs[1:] }
@(contract={.read(src),.write(dst)})
copy_one :: proc(src,dst:[]int) { dst[0] = src[1] }
main :: proc() {
    xs := make([]int,2)
    xs[1] = 6
    view := edit(xs)
    fmt.println(view[0])
    copy_one(xs,xs)
    fmt.println(xs)
    delete(xs)
}
'''
BORROW_OUT = "7\n[7, 7]"

SCOPED = '''package main
import "core:fmt"
build :: fn(n:int) -> string {
    temp ~:> f"x{n}"
    if n == 0 {return f"{temp}!"}
    return f"{temp}:{len(f"{n+n}")}"
}
main :: proc() {
    a ~:= build(0)
    b ~:= build(12)
    fmt.println(a,b)
}
'''
SCOPED_OUT = "x0! x12:2"

DRAIN = '''package main
import "core:fmt"
@(contract={.drain(rows)})
clear_rows :: proc(rows:[][]int) {for row in rows {delete(row)}}
main :: proc() {
    rows := make([][]int,2)
    for i in 0..<len(rows) {rows[i] = make([]int,1)}
    clear_rows(rows)
    fmt.println(len(rows))
    delete(rows)
}
'''
DRAIN_OUT = "2"

FORWARD = '''package main
import "core:fmt"
@(contract={.take(xs),.return_owned})
forward :: proc(xs:[]int) -> []int {return xs}
main :: proc() {
    xs := make([]int,3)
    xs[1] = 8
    ys := forward(xs)
    fmt.println(ys)
    delete(ys)
}
'''
FORWARD_OUT = "[0, 8, 0]"

REPEATED = '''package main
import "core:fmt"
make_rows :: fn(n: int) -> [2][]int {
    a := make([]int, n)
    a[0] = n
    return [2][]int{a,a}
}
show :: proc(pair: [2][]int) {
    if raw_data(pair[0]) == raw_data(pair[1]) { panic("shared backing") }
    pair[0][0] = 9
    fmt.println(pair[0], pair[1])
    delete(pair[0])
    delete(pair[1])
}
main :: proc() {
    show(make_rows(2))
    pair := #run make_rows(2)
    show(pair)
}
'''
REPEATED_OUT = "[9, 0] [2, 0]\n[9, 0] [2, 0]"

INVALID = (
    (REPEATED.replace("{a,a}", "{a[:],a}"),
     'main.thor(3:28)', "cannot return borrowed storage"),
    (ACCESS.replace("b.p^ += 2", "b.a[0] += 2"),
     'main.thor(9:5)', "Cannot write immutable storage"),
    (ACCESS.replace("b.p^ += 2", "b.s[0] += 2"),
     'main.thor(9:5)', "read-only slice access"),
    (LATE.replace("defer x[0] = 7", "defer delete(x)"),
     'main.thor(9:5)', "storage was released"),
    (CALLBACK.replace("slice.clone(xs)", "xs[:]"),
     'main.thor(4:24)', "cannot return borrowed storage"),
    (OWNER.replace(".owns(slot,row) if ok", ".owns(slot,row) if !ok"),
     'main.thor(3:30)', "same result guard"),
    (OWNER.replace("release(slot)", "release(row)"),
     'main.thor(15:44)', "requires a live owner"),
    (BORROW.replace(".write(dst)", ".read(dst)"),
     'main.thor(5:24)', "Parameter 'dst' is written"),
    (BORROW.replace("    fmt.println(view[0])", "    xs[1] = 0\n    fmt.println(view[0])"),
     'main.thor(12:17)', "needs a live owner"),
    (SCOPED.replace("temp ~:>", "temp :>"),
     'main.thor(4:5)', "named allocation 'temp'"),
    (CALLBACK.replace("dup :: fn", "dup :: proc"),
     'main.thor(6:45)', "Pure fn callback contract"),
    (OWNER.replace("    slot:[]int", "    slot:=make([]int,2)"),
     'main.thor(14:15)', "empty slice slot"),
    (BORROW.replace("    copy_one(xs,xs)", "    delete(xs)\n    copy_one(xs,xs)"),
     'main.thor(13:14)', "requires a live owner"),
)


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = places.Native.setUp
    invoke = places.Native.invoke
    profile = places.Native.profile
    delivered = places.Native.delivered
    programs = places.Native.programs

    def test_late_owned_results_after_unwind(self):
        self.programs(LATE, LATE_OUT)

    def test_ordinary_snapshot(self):
        self.programs(EARLY, EARLY_OUT, odin=True)

    def test_immutable_subobjects_and_pointer_target(self):
        self.programs(ACCESS, ACCESS_OUT)

    def test_pure_generic_callback_and_run(self):
        self.programs(CALLBACK, CALLBACK_OUT)

    def test_both_conditional_ownership_paths(self):
        self.programs(OWNER, OWNER_OUT)

    def test_exclusive_then_overlapping_ordinary_arguments(self):
        self.programs(BORROW, BORROW_OUT)

    def test_scoped_and_temporary_strings(self):
        self.programs(SCOPED, SCOPED_OUT)

    def test_drain_keeps_outer_slice(self):
        self.programs(DRAIN, DRAIN_OUT)

    def test_take_forwards_whole_owner(self):
        self.programs(FORWARD, FORWARD_OUT)

    def test_repeated_owned_result(self):
        self.programs(REPEATED, REPEATED_OUT)

    def test_deferred_cleanup_and_result_masks(self):
        for drops, returned in itertools.product(range(4), repeat=2):
            cleanup = ''.join(f'    defer delete({v})\n' for i, v in enumerate('ab')
                              if drops & (1 << i))
            rows = ','.join(v if returned & (1 << i) else 'nil' for i, v in enumerate('ab'))
            source = ('package main\nmake_rows :: fn(n:int) -> [2][]int {\n'
                      '    a := make([]int,n)\n    b := make([]int,n)\n'
                      + cleanup + '    return [2][]int{' + rows + '}\n}\n'
                      'main :: proc() {\n    pair := make_rows(2)\n'
                      '    for row in pair { delete(row) }\n}\n')
            self.source.write_text(source, encoding='utf8')
            for flags in MODES:
                with self.subTest(drops=drops, returned=returned, flags=flags):
                    result = self.invoke('rust', 'build', flags=flags, directory=True)
                    ok = (drops ^ returned) == 3
                    self.assertEqual(result.returncode, 0 if ok else 1, result.stderr)
                    if not ok:
                        self.assertIn('fn ', result.stderr)

    def test_mandatory_diagnostics_and_spans(self):
        for code, location, message in INVALID:
            self.source.write_text(code, encoding='utf8')
            for flags in MODES:
                with self.subTest(location=location, flags=flags):
                    result = self.invoke('rust', 'build', flags=flags, directory=True)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(location, result.stderr)
                    self.assertIn(message, result.stderr)
                    self.assertNotIn('Thor expression', result.stderr)
