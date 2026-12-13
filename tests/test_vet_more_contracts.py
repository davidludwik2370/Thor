"""Entry proofs must compose with ownership lint without certifying name lookalikes."""
import json
from pathlib import Path
import unittest

from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base


class EntryContracts(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    reviewed_sdk = verdict.ProjectMemoryVerdictTests.reviewed_sdk
    check = verdict.ProjectMemoryVerdictTests.check

    def packet(self, code, *, directory=False):
        self.source.write_text(code)
        result = self.invoke('rust', 'vet', ['--unverified', '-json-errors'], directory=directory)
        self.assertIn(result.returncode, [0, 3], result.stderr)
        return json.loads(result.stderr)

    def rejected(self, code):
        # Vet only. Either a traced violation or an incomplete proof is acceptable.
        packet = self.packet(code)
        self.assertIn(packet['memory_safety']['verdict'], ['unsafe', 'undetermined'], packet)

    def test_bundled(self):
        self.reviewed_sdk()
        for name in ('imports', 'publish', 'or-else-lists', 'scoped_owners',
                     'big_runtime', 'big_operators', 'big_numbers', 'big_comptime'):
            with self.subTest(name=name):
                files = sorted((Path(__file__).parents[1]/'examples'/name).glob('*.thor'))
                for other in files[1:]:
                    (self.app/other.name).write_bytes(other.read_bytes())
                try:
                    packet = self.packet(files[0].read_text(), directory=True)
                finally:
                    for other in files[1:]:
                        (self.app/other.name).unlink()
                m = packet['memory_safety']
                self.assertEqual(m['verdict'], 'safe', m)
                self.assertEqual(m['leaks'], {'unverified': 0, 'definite': 0}, packet['errors'])
                self.assertFalse([e for e in packet['errors'] if 'lifetime' in e['code']])

    def test_sorted_copy_has_independent_storage(self):
        self.reviewed_sdk()
        imports = 'import lib "thor:basic"\nimport str "core:strings"'
        setup = 'xs := []int{4, 2, 1}; ys := lib.sorted(xs); '
        self.check(setup+'defer delete(ys); assert(lib.sum(ys)==7); assert(str.has_suffix("xyz","z"))',
                   'safe', declarations=imports)
        prefix = 'package main\n'+imports+'\nmain :: proc(){'+setup
        self.rejected(prefix+'delete(ys); lib.print(ys)}')
        self.rejected(prefix+'delete(ys); assert(lib.sum(ys)==7)}')
        self.rejected('''package main
sorted :: proc(xs: []int) -> []int { return xs }
main :: proc(){ a:=make([]int,1); b:=sorted(a); delete(b); _=a[0] }''')

    def test_file_results_and_partial_cleanup(self):
        self.reviewed_sdk()
        prefix = '''package main
import files "thor:app"
import "core:os"
import "core:fmt"
main :: proc(){
p := files.resource_path("missing")
defer delete(p)
bytes, err := os.read_entire_file(p, context.allocator)
'''
        good = prefix+'defer delete(bytes); if err==nil { fmt.println(string(bytes)) }}'
        packet = self.packet(good)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        self.assertFalse(any('leak' in e['code'] for e in packet['errors']))
        for code in ('_ = err; _ = bytes', 'if err==nil {delete(bytes)}'):
            with self.subTest(code=code):
                packet = self.packet(prefix+code+'}')
                self.assertTrue(any('leak' in e['code'] for e in packet['errors']), packet)
        self.rejected(prefix+'_ = err; delete(bytes); fmt.println(string(bytes))}')
        self.rejected(prefix+'_ = err; delete(bytes); delete(bytes)}')

    def test_tuple_default_checks_both_producers(self):
        self.reviewed_sdk()
        prefix = '''package main
import "core:fmt"
read :: proc(flag:bool)->(string,int,bool){return "yes", 8, flag}
backup :: proc()->string{fmt.println("default"); return "no"}
'''
        whole = prefix+'''main :: proc(){
v, n := read(true) or_else (backup(),0)
fmt.println(v,n)
v, n = read(false) or_else (backup(),2)
fmt.println(v,n)
}'''
        packet = self.packet(whole)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            run = self.invoke('rust', 'run', flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout.split(), ['yes','8','default','no','2'])
        stale = 'x:=make([]int,2); delete(x); _=x[0]; '
        self.rejected(whole.replace('return "no"', stale+'return "no"'))
        self.rejected(whole.replace('return "yes"', stale+'return "yes"'))
        self.rejected(whole.replace('return "no"', 'x:=make([]u8,2); defer delete(x); return string(x)'))

    def test_scoped_flat_snapshots(self):
        self.reviewed_sdk()
        code = '''package main
import "core:slice"
import "core:fmt"
copy :: proc() -> []int {
    arr ~:= make([]int,2)
    arr[0],arr[1] = 4,5
    arr[0],arr[1] = arr[1],arr[0]
    return slice.clone(arr)
}
main :: proc(){
    out ~:> copy()
    a ~:= make([dynamic]int)
    for x in out {append(&a,x)}
    b ~:= [i*i for i in 1..<6 if i%2==0]
    fmt.println(a[:], b)
}'''
        packet = self.packet(code)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            run = self.invoke('rust', 'run', flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout.strip(), '[5, 4] [4, 16]')
        self.rejected(code.replace('fmt.println(a[:], b)', 'for x in a {append(&a,x)}'))
        self.rejected(code.replace('fmt.println(a[:], b)', 'saved:=a[:]; append(&a,7); fmt.println(saved)'))
        self.rejected(code.replace('return slice.clone(arr)', 'z:=slice.clone(arr); delete(z); return z'))

    def test_logical_clone_replacement_and_borrows(self):
        self.reviewed_sdk()
        code = '''package main
import "core:fmt"
import n "thor:big"
show :: proc(value: $T) {
    text := n.to_string(value)
    defer delete(text)
    fmt.println(text)
}
combine :: proc(x,y:$T)->T { return x+y }
main :: proc(){
    x := Integer(5)
    y := x
    x,y = y+1,x
    x *= 3
    z := combine(x,y)
    delete(y)
    delete(x)
    show(z)
    delete(z)
}'''
        packet = self.packet(code)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            run = self.invoke('rust', 'run', flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout.strip(), '23')
        for variant in ('delete(z); show(z)', 'delete(z); delete(z)', 'defer delete(z); delete(z)',
                        'if true { delete(z) }; show(z)'):
            with self.subTest(variant=variant):
                self.rejected(code.replace('show(z)\n    delete(z)', variant))
        self.rejected(code.replace('defer delete(text)', 'delete(text)'))

    def test_native_owners_and_cleanup_evidence(self):
        self.reviewed_sdk()
        whole = '''package main
import nums "thor:big"
main :: proc() {
    r := nums.fraction(10, 3)
    x := nums.clone(r)
    nums.destroy(&r)
    i := nums.numerator(x)
    defer nums.destroy(&i)
    nums.destroy(&x)
}'''
        packet = self.packet(whole)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        self.assertEqual(packet['memory_safety']['leaks']['unverified'], 0, packet)
        for change in ('', 'if true {return}; nums.destroy(&r)'):
            packet = self.packet(whole.replace('nums.destroy(&r)', change))
            self.assertTrue(any('leak' in e['code'] for e in packet['errors']), packet)
        self.rejected(whole.replace('nums.clone(r)', 'r'))
        self.rejected(whole.replace('nums.numerator(x)', 'nums.numerator(r)'))
        self.rejected(whole.replace('nums.destroy(&x)', 'nums.destroy(&x); nums.destroy(&x)'))
        packet = self.packet('package main\nmain :: proc(){ x:=Integer(123); _=x }')
        self.assertTrue(any('leak' in e['code'] for e in packet['errors']), packet)

    def test_shallow_record_copy_never_becomes_a_second_owner(self):
        self.reviewed_sdk()
        code = '''package main
main :: proc() {
    Box :: struct { data: Integer }
    src := Integer(29)
    b := Box{data=src}
    a := b
    z := b.data
    delete(src)
    delete(b.data)
    _ = a
    delete(z)
}'''
        packet = self.packet(code)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        for action in ('delete(a.data)', 'stale := a.data; delete(stale)', 'delete(b.data)'):
            self.rejected(code.replace('_ = a', action))

    def test_logical_constants_and_callee_body(self):
        self.reviewed_sdk()
        code = '''package main
import "thor:big"
K :: Rational(3,7)
double :: fn(x: Rational) -> Rational { return x+x }
Z :: #run double(K)
main :: proc(){
    a := #run double(K)
    defer delete(a)
    b := double(a)
    defer delete(b)
    assert(b == Z * 2)
}'''
        packet = self.packet(code)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        self.rejected(code.replace('defer delete(a)', 'delete(a)'))
        self.rejected(code.replace('b := double(a)', 'b := double(a); delete(b)'))

    def test_caller_still_owns_results_and_text(self):
        self.reviewed_sdk()
        code = '''package main
import "thor:big"
make_number :: fn() -> Integer {
    x := Integer(6)
    defer delete(x)
    return x+1
}
main :: proc(){
    v := make_number()
    defer delete(v)
    s := big.to_string(v)
    defer delete(s)
}'''
        for expr in ('make_number()', '#run make_number()'):
            with self.subTest(expr=expr):
                source = code.replace('v := make_number()', 'v := '+expr)
                packet = self.packet(source)
                self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
                self.assertFalse([e for e in packet['errors'] if 'lifetime' in e['code'] or 'leak' in e['code']])
                for removed in ('defer delete(s)', 'defer delete(v)'):
                    with self.subTest(removed=removed):
                        leak = self.packet(source.replace(removed, ''))
                        self.assertTrue(any('leak' in e['code'] for e in leak['errors']), leak)
                self.rejected(source.replace('defer delete(v)', 'delete(v)'))

    def test_disabled_bounds_and_closed_numeric_formatter(self):
        self.reviewed_sdk()
        self.check('n:=Integer(5); defer delete(n)', 'undetermined', flags=['-no-bounds-check'])
        self.check('''m: map[typeid]fmt.User_Formatter
format.add_big_formatters(&m)
fmt.set_user_formatters(&m)
defer format.destroy_formatter_registry(&m)
n:=Integer(7)
defer delete(n)
fmt.println(n)''', 'safe', declarations='import "core:fmt"\nimport "thor:format"')

    def test_library_results_are_distinct_and_paths_can_fail(self):
        self.reviewed_sdk()
        code = '''package main
import "core:os"
import "core:fmt"
import "thor:app"
import "thor:basic"
main :: proc() {
    items := []int{4,1,3}
    copy := basic.sorted(items)
    defer delete(copy)
    filename := app.resource_path("missing-resource")
    defer delete(filename)
    data,err := os.read_entire_file(filename,context.allocator)
    defer delete(data)
    if err==nil { panic("unexpected resource") }
    fmt.println(copy, items, basic.sum(copy))
}'''
        packet = self.packet(code)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            run = self.invoke('rust', 'run', flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout.strip(), '[1, 3, 4] [4, 1, 3] 8')
        for name in ('copy', 'filename', 'data'):
            with self.subTest(owner=name):
                leak = self.packet(code.replace(f'defer delete({name})', ''))
                self.assertTrue(any('leak' in e['code'] for e in leak['errors']), leak)

    def test_unproved_alternatives_do_not_inherit_static_storage(self):
        self.reviewed_sdk()
        code = '''package main
import "core:fmt"
choose :: proc(ok:bool) -> (int,string,bool) {return 1,"valid",ok}
main :: proc() {
    _, msg := choose(false) or_else (_, "also valid")
    fmt.println(msg)
}'''
        packet = self.packet(code)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        self.rejected(code.replace('return 1,"valid",ok',
                                   'data:=make([]byte,2); defer delete(data); return 1,string(data),ok'))
        self.rejected(code.replace('fmt.println(msg)', 'delete(msg)'))

    def test_implicit_numeric_owners_need_their_own_cleanup(self):
        self.reviewed_sdk()
        prefix = '''package main
make_number :: fn() -> Integer { return Integer(6) }
main :: proc() {
    original := Rational(11, 3)
    defer delete(original)
'''
        for binding in ('v := original', 'v := original + 3', 'v := original.numerator',
                        'v : Integer = 3', 'v := (make_number())', 'v := (#run make_number())'):
            with self.subTest(binding=binding):
                code = prefix + '    ' + binding + '\n    defer delete(v)\n    assert(v > 0)\n}'
                packet = self.packet(code)
                self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
                self.assertEqual(packet['memory_safety']['leaks'], {'unverified': 0, 'definite': 0}, packet)
                missing = self.packet(code.replace('defer delete(v)', ''))
                notices = [e for e in missing['errors'] if 'leak' in e['code']]
                self.assertEqual([e['pos']['line'] for e in notices], [6], missing)

    def test_repeated_numeric_calls_have_separate_caller_obligations(self):
        self.reviewed_sdk()
        source = '''package main
number :: fn(n: int) -> Integer { return Integer(n) }
main :: proc() {
    first := number(8)
    defer delete(first)
    second := number(8)
    defer delete(second)
    assert(first == second)
}'''
        for omit, lines in (((), []), (('first',), [4]), (('second',), [6]), (('first', 'second'), [4, 6])):
            with self.subTest(omit=omit):
                body = source
                for owner in omit:
                    body = body.replace(f'defer delete({owner})', '')
                packet = self.packet(body)
                self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
                self.assertEqual(sorted(e['pos']['line'] for e in packet['errors']
                                        if 'leak' in e['code']), lines, packet)
        self.rejected(source.replace('defer delete(second)', 'delete(second)'))

    def test_number_cleanup_registration_without_an_entry_proof(self):
        # Make the entry verdict deliberately unavailable. A deferred cleanup
        # must be tied to its declaration, with no earlier way out of the block.
        prefix = '''package main
gate :: proc(ok:bool) -> (int,bool) {return 1,ok}
check :: proc(ok:bool) -> bool {
    first := Integer(23)
    other := first
    defer delete(first)
'''
        for body, notice in (
            ('defer delete(other)', False),
            ('if ok { defer delete(other) }', True),
            ('if !ok { return false }; defer delete(other)', True),
            ('n := gate(ok) or_return; defer delete(other); _ = n', True),
            ('defer delete(other); p := &other; _ = p', True),
            ('{ other := Integer(7); defer delete(other) }', True),
        ):
            with self.subTest(body=body):
                self.source.write_text(prefix+body+'\n    return true\n}\nmain :: proc(){ _ = check(false) }')
                run = self.invoke('rust', 'vet', ['--unverified', '-json-errors', '-no-bounds-check'])
                self.assertEqual(run.returncode, 0, run.stderr)
                packet = json.loads(run.stderr)
                self.assertEqual(packet['memory_safety']['verdict'], 'undetermined', packet)
                lines = [e['pos']['line'] for e in packet['errors'] if 'leak' in e['code']]
                self.assertEqual(lines, [5] if notice else [], packet)

    def test_number_registration_crosses_only_transparent_syntax(self):
        # Force the local registration proof to stand on its own. A comment
        # or a method wrapper is transparent, but its arguments still matter.
        prefix = '''package main
Op :: struct { apply: proc(self: ^Op, n: int) -> int, inspect: proc(self: ^Op, n: ^Integer) -> int }
increment :: proc(self: ^Op, n: int) -> int { return n+1 }
gate :: proc(ok: bool) -> (int, bool) { return 8, ok }
check :: proc(ok: bool) -> bool {
    op := Op{increment, proc(self: ^Op, n: ^Integer) -> int {return 1}}
    n := Integer(7)
'''
        for middle, expected in (
            ('k := 2 // or_return and &n are just text', []),
            ('k := 2 /* or_break */', []),
            ('// comment before the next declaration\n    k := 2', []),
            ('k := op->apply(8)', []),
            ('k := op->apply(gate(ok) or_return)', [7]),
            ('k := op->inspect(&n)', [7]),
            ('k := op->apply(8)\n    if !ok { return false }', [7]),
            ('k := op->apply(8)\n    borrowed := &n\n    _ = borrowed', [7]),
        ):
            with self.subTest(middle=middle):
                body = prefix + '    ' + middle + '''
    defer delete(n)
    return k > 0
}
main :: proc(){ _ = check(false) }'''
                self.source.write_text(body)
                run = self.invoke('rust', 'vet', ['--unverified', '-json-errors', '-no-bounds-check'])
                self.assertEqual(run.returncode, 0, run.stderr)
                packet = json.loads(run.stderr)
                self.assertEqual(packet['memory_safety']['verdict'], 'undetermined', packet)
                notices = [e['pos']['line'] for e in packet['errors'] if 'leak' in e['code']]
                self.assertEqual(notices, expected, packet)

    def test_number_registration_matches_each_owner_across_comments_and_methods(self):
        source = '''package main
Op :: struct { apply: proc(self: ^Op, n: int) -> int }
increment :: proc(self: ^Op, n: int) -> int { return n+1 }
main :: proc() {
    origin := Integer(9)
    defer delete(origin)
    copy := origin
    op := Op{increment} // Independent declaration
    sum := copy + 2
    value := op->apply(3)
    defer delete(copy)
    defer delete(sum)
    _ = value
}'''
        for remove, expected in (('', []), ('copy', [7]), ('sum', [9])):
            with self.subTest(remove=remove):
                packet = self.packet(source.replace(f'defer delete({remove})', ''))
                notices = [e['pos']['line'] for e in packet['errors'] if 'leak' in e['code']]
                self.assertEqual(notices, expected, packet)
