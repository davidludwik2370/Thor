"""Core 8.7. Layout, name binding, specialization, constraints and dispatch."""
import itertools
import json
import unittest

from tests import test_rust_compiler as base, test_translation_places as places
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel


def layouts():
    """Byte and cell expectations for the same 500 records in Lean, Thor and Odin."""
    types = {'octet': (1, 1, 1), 'u16': (2, 2, 1), 'i64': (8, 8, 1),
             '(.wrap "[3]" u16)': (6, 2, 3), '(.wrap "^" node)': (8, 8, 5)}
    for fields in itertools.product(types, repeat=3):
        for packed, overlap, minimum in [(False, False, 1), (True, False, 1),
                                          (False, True, 1), (False, False, 16)]:
            size = cells = 0
            alignment = minimum
            offsets = []
            for f in fields:
                width, natural, count = types[f]
                a = 1 if packed else natural
                alignment = max(a, alignment)
                start = 0 if overlap else -(-size // a) * a
                index = 0 if overlap else cells
                offsets.append((start, index))
                size = max(size, start + width)
                cells = max(cells, index + count)
            size = -(-size // alignment) * alignment
            yield fields, packed, overlap, minimum, size, alignment, cells, offsets


def native_layouts():
    names = {'octet': 'u8', 'u16': 'u16', 'i64': 'i64',
             '(.wrap "[3]" u16)': '[3]u16', '(.wrap "^" node)': '^int'}
    lines = ['package main']
    checks = []
    for fields, packed, overlap, minimum, size, align, _, offsets in layouts():
        name = f'Row{len(checks)}'
        modifier = '#packed' if packed else '#raw_union' if overlap else ''
        if minimum > 1:
            modifier = f'#align({minimum})'
        members = ', '.join(f'{n}: {names[t]}' for n, t in zip('abc', fields))
        lines.append(f'{name} :: struct {modifier} {{ {members} }}')
        failures = [f'offset_of({name}, {n}) != {byte}' for n, (byte, _) in zip('abc', offsets)]
        failures.extend([f'size_of({name}) != {size}', f'align_of({name}) != {align}'])
        checks.append(f'    if {" || ".join(failures)} {{ panic("{name}") }}')
    return '\n'.join([*lines, 'main :: proc() {', *checks, '}', ''])


def cases():
    """Compute expected layouts and choices independently of the Lean compiler."""
    yield 'open ElabTests\nopen ThorCompositionPilot (word)\nset_option synthInstance.maxSize 1024'
    yield 'set_option maxHeartbeats 40000000\nset_option maxRecDepth 60000'
    for fields, packed, overlap, minimum, size, alignment, cells, starts in layouts():
        offsets = [f'({byte},{cell})' for byte, cell in starts]
        fmt = f'⟨{str(packed).lower()},{str(overlap).lower()},{minimum}⟩'
        yield (f'example : layout {fmt} [{",".join(fields)}] = '
               f'(⟨{size},{alignment},{cells}⟩,[{",".join(offsets)}]) := by decide +kernel')
    for n in [-1, 0, 1, 3, 4, 255, 256, 257]:
        expected = (f'some [("M",numTag {n+2}),("N",numTag {n})]'
                    if 0 <= n <= 255 else 'none')
        yield (f'example : ThorElabGeneric.fill true [("N",numTag ({n}))] [] [] '
               f'[count,later] = {expected} := by decide +kernel')
    for actual in ['word', 'alt', 'flag', 'octet']:
        for indices in itertools.permutations(range(4)):
            forms = ['generic', 'concrete 2 word', 'concrete 3 alt', 'concrete 4 word']
            group = ','.join(forms[i] for i in indices)
            exact = [i+1 for i in indices if i and ['_', 'word', 'alt', 'word'][i] == actual]
            winners = ','.join(f'({i},5)' for i in exact) or '(1,1)'
            yield (f'example : matchesFor {actual} [{group}] = [{winners}] := by decide +kernel')
    for selectors in itertools.product([0, 1, 2], repeat=4):
        variants = ['generic', 'fixed', 'concrete 3 word', '{generic with family := 3}']
        families = [1, 2, 3, 3]
        scores = [1, 5, 5, 1]
        # Absent, inactive conditional alternative, active candidate.
        group = ','.join('{' + form + ' with enabled := false}' if state == 1 else form
                         for state, form in zip(selectors, variants) if state)
        best = max((score for state, score in zip(selectors, scores) if state), default=0)
        kept = {families[i] for i, s in enumerate(selectors) if s and scores[i] == best}
        winners = ','.join(f'({[1, 2, 3, 1][i]},{scores[i]})'
                           for i, s in enumerate(selectors) if s == 2 and families[i] in kept)
        yield f'example : matchesFor word [{group}] = [{winners}] := by decide +kernel'


class Kernel(unittest.TestCase):
    def test_cumulative_elaboration(self):
        main = base.ROOT/'tests/translation_elaboration.lean'
        with kernel(tuple(modules('ThorElabClient'))) as (lean, script):
            script.write_text('\n'.join([main.read_text(encoding='utf8'), *cases()])+'\n',
                              encoding='utf8')
            lean(str(script))


PADDING = '''package main
import "core:fmt"
Row :: struct {a: u8, _: [3]u8, b: i64, c: u16}
main :: proc() {
    x := Row{a=1,b=2,c=3}
    fmt.println(size_of(Row), align_of(Row), offset_of(Row, b), offset_of(Row, c))
    a,_,b,c := **x
    fmt.println(a,b,c)
}
'''
PADDING_OUT = "24 8 8 16\n1 2 3"

PACKED = '''package main
import "core:fmt"
Packed :: struct #packed { a: u8, b: i64, c: u16 }
Shared :: struct #raw_union { a: u8, b: i64, c: u16 }
Aligned :: struct #align(16) { x: u32, y: u8 }
main :: proc(){
    fmt.println(size_of(Packed), align_of(Packed), offset_of(Packed,b), offset_of(Packed,c))
    fmt.println(size_of(Shared), align_of(Shared), offset_of(Shared,b), offset_of(Shared,c))
    fmt.println(size_of(Aligned), align_of(Aligned), offset_of(Aligned,y))
}
'''
PACKED_OUT = "11 1 1 9\n8 8 0 0\n16 16 4"

NESTED = '''package main
import "core:fmt"
Box :: struct($T: typeid) { pair: [2]T, tail: u8 }
Node :: struct { data: [2]Box(i32), next: ^Node }
main :: proc() {
    a: Node
    a.next = &a
    a.data[1].pair[0] = 40
    a.next.data[1].pair[0] += 2
    fmt.println(size_of(Box(i32)), offset_of(Node,next), size_of(Node), a.data[1].pair[0])
    fmt.println(typeid_of(Box(byte)) == typeid_of(Box(u8)), typeid_of(Box(i32)) == typeid_of(Box(u32)))
}
'''
NESTED_OUT = "12 24 32 42\ntrue false"

RANK = '''package main
import "core:fmt"
Alt :: distinct int
a :: proc(x:int) -> int {return x+10}
b :: proc(x:Alt) -> int {return int(x)+20}
g :: proc(x:$T) -> int {return int(x)+30}
f :: proc{g,b,a}
rev :: proc{a,b,g}
main :: proc(){
    fmt.println(f(int(1)), f(Alt(2)), f(i32(3)))
    fmt.println(rev(int(1)), rev(Alt(2)), rev(i32(3)))
}
'''
RANK_OUT = "11 22 33\n11 22 33"

WHERE = '''package main
import "core:fmt"
f :: proc(x:$T, $N:int) -> int where T in [u8,int], N in 1..=4 {
    return int(x)*N
}
main :: proc() {
    y := byte(5)
    fmt.println(f(y,1), f(7,4), f(byte(3),2))
}
'''
WHERE_OUT = "5 28 6"

DEFAULT = '''package main
import "core:fmt"
import ti "thor:intrinsics"
Job :: struct {a,b:int}
hits: int
pair :: proc(a,b:int) -> (sum,product:int){hits+=1;return a+b,a*b}
same :: proc(a,b:int) -> (int,int){hits+=1;return a-b,a+b}
first :: proc(jobs: []$J, callback: $F,
    $Result: typeid = ti.result_type_of(callback(**J{})),
) -> Result {return compress_values(callback(**jobs[0]))}
main :: proc(){
    data := []Job{{9,2}}
    a := first(data,pair)
    b := first(data,same)
    fmt.println(a.sum,a.product,b.v0,b.v1,hits)
}
'''
DEFAULT_OUT = "11 18 7 11 2"

SPREAD = '''package main
import "core:fmt"
f :: proc(ys: ..int) -> int {return len(ys)}
main :: proc(){
    xs := []int{1,2}
    fmt.println(f(), f(1), f(3,4,5), f(..xs), f(ys=xs))
}
'''
SPREAD_OUT = "0 1 3 2 2"

SCOPE = '''package main
import "core:fmt"
T :: i64
get :: proc(x:$A)->A{return x}
main :: proc() {
    x := get(T(10))
    {
        T :: i16
        y := get(T(7))
        fmt.println(y, size_of(y), size_of(x))
    }
    fmt.println(x,size_of(T))
}
'''
SCOPE_OUT = "7 2 8\n10 8"

CALLBACK = '''package main
import "core:fmt"
Cb :: #type proc(item:int, step:int=5) -> int
f :: proc(a:int,b:int=8) -> int {return a+b}
g :: proc(p:int,q:int=9) -> int {return p-q}
main :: proc(){
    h: Cb = f
    x := h(item=12)
    h = g
    fmt.println(x, h(item=12),h(step=2,item=12),g(12))
}
'''
CALLBACK_OUT = "17 7 10 3"

REFLECT = '''package main
import "core:fmt"
import "core:reflect"
Box :: struct($T:typeid, $N:int) { data:[N]T }
main :: proc(){
    x : Box(byte,2)
    y : Box(u8,3)
    fmt.println(typeid_of(type_of(x)),typeid_of(type_of(y)))
    fmt.println(reflect.struct_field_names(type_of(x))[0], size_of(x), size_of(y))
}
'''
REFLECT_OUT = "Box($T=u8, $N=2) Box($T=u8, $N=3)\ndata 2 3"

NAMED = '''package main
import "core:fmt"
Rec :: struct {v:int}
runs: int
pair :: proc(x:$T) -> (saved: T, ok: bool) {
    defer runs += 1
    ok = true
    saved = x
    return
}
main :: proc(){
    a,b := pair(Rec{42})
    x,y := pair([2]u8{4,5})
    fmt.println(a.v,b,x[0],x[1],y,runs)
}
'''
NAMED_OUT = "42 true 4 5 true 2"

COND = '''package main
import "core:fmt"
base :: proc(x: $T) -> int { return int(x)+10 }
when true {
    selected :: proc(x: int) -> int { return x+100 }
} else {
    selected :: proc(x: int) -> int { return x+200 }
}
f :: proc{base,selected}
main :: proc(){ fmt.println(f(int(1)),f(i32(1))) }
'''
COND_OUT = "101 11"

INVALID = (
    ('''package main
import "core:fmt"
f :: proc(x,y:int)->int{return x+y}
main :: proc(){ fmt.println(f(x=1,2)) }

''', 'main.thor(4:35)', "Non-named parameter is not allowed"),
    ('''package main
import "core:fmt"
f :: proc(ys: ..int) -> int {return len(ys)}
main :: proc(){
    xs := []int{1,2}
    fmt.println(f(), f(1), f(3,4,5), f(1,..xs), f(ys=xs))
}
''', 'main.thor(6:44)', "can only have one variadic argument"),
    ('''package main
import "core:fmt"
f :: proc(x:$T, $N:int) -> int where T in [u8,int], N in 1..=4 {
    return int(x)*N
}
main :: proc() {
    y := byte(5)
    fmt.println(f(y,0), f(7,4), f(byte(3),2))
}
''', 'main.thor(3:53)', "'where' clause evaluated to false"),
    ('''package main
import "core:fmt"
f :: proc(x:$T, $N:int) -> int where T in [u8,int], N in 1..=4 {
    return int(x)*N
}
main :: proc() {
    y := i16(5)
    fmt.println(f(y,1), f(7,4), f(byte(3),2))
}
''', 'main.thor(3:38)', "'where' clause evaluated to false"),
    ('''package main
import "core:fmt"
Cb :: #type proc(item:int, step:int=5) -> int
f :: proc(a:int,b:int=8) -> int {return a+b}
g :: proc(p:int,q:int=9) -> int {return p-q}
main :: proc(){
    h: Cb = f
    x := h(a=12)
    h = g
    fmt.println(x, h(item=12),h(step=2,item=12),g(12))
}
''', 'main.thor(8:12)', "No parameter named 'a'"),
    ('''package main
f :: proc(x:i32) -> int {return 1}
g :: proc(x:u32) -> int {return 2}
pick :: proc{f,g}
main :: proc(){ _ = pick(4) }
''', 'main.thor(5:21)', "Ambiguous procedure group call"),
    ('''package main
Bad :: struct { x: [2]Bad }
main :: proc(){_ = size_of(Bad)}
''', 'main.thor(2:23)', "Recursive value layout has no finite size"),
)


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = places.Native.setUp
    invoke = places.Native.invoke
    profile = places.Native.profile
    delivered = places.Native.delivered
    programs = places.Native.programs

    def test_native_64_bit_layout_matrix(self):
        self.programs(native_layouts(), "", odin=True)

    def test_explicit_padding_is_expanded(self):
        self.programs(PADDING, PADDING_OUT)

    def test_packed_aligned_and_overlapping_layouts(self):
        self.programs(PACKED, PACKED_OUT, odin=True)

    def test_recursive_pointer_and_nested_array_stride(self):
        self.programs(NESTED, NESTED_OUT, odin=True)

    def test_exact_generic_and_nominal_candidates(self):
        self.programs(RANK, RANK_OUT, odin=True)

    def test_type_and_value_constraints(self):
        self.programs(WHERE, WHERE_OUT)

    def test_callback_dependent_results(self):
        self.programs(DEFAULT, DEFAULT_OUT)

    def test_variadic_element_and_whole_slice(self):
        self.programs(SPREAD, SPREAD_OUT, odin=True)

    def test_lexical_alias_shadowing(self):
        self.programs(SCOPE, SCOPE_OUT, odin=True)

    def test_reassigned_callback_preserves_interface(self):
        self.programs(CALLBACK, CALLBACK_OUT, odin=True)

    def test_reflected_generic_names_and_constants(self):
        self.programs(REFLECT, REFLECT_OUT, odin=True)

    def test_generic_named_returns_and_cleanup(self):
        self.programs(NAMED, NAMED_OUT, odin=True)

    def test_conditional_overload_selection(self):
        self.programs(COND, COND_OUT, odin=True)

    def test_invalid_calls_constraints_and_layouts(self):
        for code, location, message in INVALID:
            self.source.write_text(code, encoding='utf8')
            for flags in MODES:
                with self.subTest(location=location, flags=flags):
                    result = self.invoke('rust', 'build', flags=flags, directory=True)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(location, result.stderr)
                    self.assertIn(message, result.stderr)
                    self.assertNotIn('Thor expression', result.stderr)

    def test_failed_where_restores_whole_interval_and_call_site(self):
        for predicate, value in [('N in 1..=4', '0'), ('N in 1..<4', '4'),
                                 ('N not_in 1..=4', '3')]:
            code = ('package main\n' +
                    f'check :: proc($N:int) where {predicate} {{}}\n' +
                    f'main :: proc(){{check({value})}}\n')
            self.source.write_text(code, encoding='utf8')
            for flags in MODES:
                with self.subTest(predicate=predicate, flags=flags):
                    proc = self.invoke('rust', 'build', flags=[*flags, '-json-errors'], directory=True)
                    self.assertEqual(proc.returncode, 1, proc.stderr)
                    error, = json.loads(proc.stderr)['errors']
                    pos = error['pos']
                    self.assertEqual(code[pos['offset']:pos['end_offset']], predicate)
                    lines = [m.strip() for m in error['msgs']]
                    self.assertIn(predicate, lines)
                    text = '\n'.join(lines)
                    self.assertIn('main.thor(3:', text)
                    self.assertNotIn('Thor expression', text)
                    self.assertNotIn('__thor_', text)

    def test_similar_expansions_keep_original_spelling(self):
        source = '''package main
first :: proc($N:int) where N in 1..=4 {}
second :: proc($N:int) where N in 1 ..= 4 {}
main :: proc(){first(0); second(0)}
'''
        self.source.write_text(source, encoding='utf8')
        result = self.invoke('rust', 'build', flags=['-json-errors'], directory=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        errors = json.loads(result.stderr)['errors']
        self.assertEqual(sorted(e['pos']['line'] for e in errors), [2, 3])
        for e in errors:
            pos = e['pos']
            original = source[pos['offset']:pos['end_offset']]
            self.assertIn(original, [m.strip() for m in e['msgs']])
