"""The project proof must preserve storage identity across language compositions.

Only vet the invalid examples. Runtime checks use the original bundled examples.
"""
from pathlib import Path
import unittest

from tests import test_project_memory_verdict as verdict
from tests import test_vet_more_contracts as contracts


EXAMPLES = Path(__file__).parents[1] / 'examples'


class CompositionProofs(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk
    reviewed_raylib = verdict.ProjectMemoryVerdictTests.reviewed_raylib
    check = contracts.EntryContracts.check
    packet = contracts.EntryContracts.packet
    rejected = contracts.EntryContracts.rejected

    def clean(self, packet):
        result = packet['memory_safety']
        self.assertEqual(result['verdict'], 'safe', result)
        self.assertEqual(result['leaks'], {'definite': 0, 'unverified': 0}, packet['errors'])
        self.assertFalse([e for e in packet['errors'] if 'lifetime' in e['code']])

    def test_bundled_compositions(self):
        self.reviewed_sdk()
        for name in ('comprehensions', 'rust_migration'):
            with self.subTest(example=name):
                packet = self.packet((EXAMPLES/name/'demo.thor').read_text(), directory=True)
                self.clean(packet)
                self.assertNotIn("'x' declared but not used", str(packet['errors']))

    def test_map_key_is_an_operand(self):
        packet = self.packet('''package main
main :: proc(){
    items := [3, 4, 5]
    lookup := map[int]int{key=index for key,index in items}
    defer delete(lookup)
    if lookup[4]!=1 { panic("index") }
}''')
        self.clean(packet)
        self.assertNotIn("'key' declared but not used", str(packet['errors']))

    def test_unused_apply_preserves_an_outer_key(self):
        source = """package main
main :: proc(){
    salt := 2
    lookup := map[int]int{salt=n for n in 0..<4}
    defer delete(lookup)
}"""
        self.source.write_text(source)
        result = self.invoke('rust', 'vet', ['--vet=unused', '--apply'])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.source.read_text(), source)

    def test_scalar_projection_without_unrolling(self):
        self.check('''
items := [2,4,6]
step := 1
filtered := [twice(items)+step for items in items if items>2]
defer delete(filtered)
more := [optional(x) or_else 7 for x in 1..<100000]
defer delete(more)
if filtered[0]!=9 || more[0]!=7 {panic("projection")}
''', 'safe', declarations='''
twice :: proc(n:int)->int {return n+n}
optional :: proc(n:int)->(int,bool){return n,n>10}
''')

    def test_projection_needs_live_source_and_checked_effects(self):
        for operation in ('[n for n in a]', '[n for n in a if n > 0]',
                          '[dynamic]int{n for n in a}', 'set[int]{n for n in a}',
                          'map[int]int{n=i for n,i in a}'):
            with self.subTest(projection=operation):
                self.rejected('package main\nmain :: proc(){a:=make([]int,2); delete(a); '
                              'b:='+operation+'; defer delete(b)}')
        prefix = '''package main
hidden: []int
read :: proc(n:int)->int {return hidden[n]}
main :: proc(){
    hidden=make([]int,3)
    delete(hidden)
    values:=[0,1]
'''
        for op in ('[read(n) for n in values]', '[n for n in values if read(n)>0]',
                   'map[int]int{read(n)=n for n in values}'):
            with self.subTest(op=op):
                self.rejected(prefix+'    result:='+op+'; defer delete(result) }')

    def test_flat_and_shallow_rows_have_different_ownership(self):
        self.check('''
grid:=[][]int{{4,5},{},{6}}
refs:=[r for r in grid]
defer delete(refs)
flat:=[..r for r in refs if len(r)>0]
defer delete(flat)
if raw_data(refs[0])!=raw_data(grid[0]) || flat[2]!=6 {panic("headers")}
''', 'safe')
        self.rejected('''package main
main :: proc(){
    item:=make([]int,1)
    grid:=[][]int{item}
    views:=[row for row in grid]
    defer delete(views)
    delete(item)
    _=views[0][0]
}''')

    def test_map_headers_stay_pinned(self):
        src = '''package main
main :: proc(){
    a: map[int]string
    b: map[int]string
    a[1]="old"
    b[1]="new"
    defer delete(a)
    defer delete(b)
    maps:=[a,b]
    combined:=map[int]string{..m for m in maps}
    defer delete(combined)
    if combined[1]!="new" {panic("merge")}
}'''
        self.clean(self.packet(src))
        for mutation in ('delete(a)', 'a[3]="new"', 'delete(b)'):
            with self.subTest(mutation=mutation):
                self.rejected(src.replace('    combined:=','    '+mutation+'\n    combined:='))
        self.rejected(src.replace('a[1]="old"', 'v:=f"owned {2}"; a[1]=v; delete(v)'))

    def test_every_retained_string_needs_exactly_one_release(self):
        src = '''package main
main :: proc(){
    parts:=[f"{k} units" for k in 1..<5]
    for part in parts { delete(part) }
    delete(parts)
}'''
        self.clean(self.packet(src))
        outer_deferred = src.replace('    delete(parts)', '').replace(
            '    for part', '    defer delete(parts)\n    for part')
        self.clean(self.packet(outer_deferred))
        self.rejected(outer_deferred.replace('    for part', '    delete(parts)\n    for part'))
        for inner in ('delete(part); delete(part)', 'delete(part); _=part[0]',
                      'if len(part)>0 {continue}; delete(part)', 'delete(part); break'):
            with self.subTest(body=inner):
                self.rejected(src.replace('delete(part)',inner))
        for missing in ('', 'if len(parts)>1 {return}'):
            with self.subTest(omission=missing):
                code = src.replace('    for part', '    '+missing+'\n    for part') if missing else src.replace(
                    '    for part in parts { delete(part) }','')
                packet = self.packet(code)
                self.assertGreater(sum(packet['memory_safety']['leaks'].values()), 0, packet)

    def test_record_fields_and_generic_clone_are_distinct_owners(self):
        self.reviewed_sdk()
        src = '''package main
import p "thor:pure"
Bundle :: struct {title:string, codes:[]int}
pack :: fn(n:int)->Bundle {
    out:=make([]int,1)
    out[0]=n
    return {f"n = {n}",out}
}
detach :: fn(x:$A)->A {return p.clone(x)}
main :: proc(){
    item:=pack(9)
    defer delete(item.codes)
    defer delete(item.title)
    tmp:=detach(item.codes)
    defer delete(tmp)
    tmp[0]=1
    if item.title!="n = 9" || item.codes[0]!=9 {panic("independent")}
}'''
        self.clean(self.packet(src))
        for mutation in ('defer delete(item.title)', 'delete(item.codes)',
                         'item.codes=tmp', 'delete(tmp)', 'alias:=item.codes; delete(alias)'):
            with self.subTest(mutation=mutation):
                self.rejected(src.replace('tmp[0]=1',mutation+'; tmp[0]=1'))
        packet = self.packet(src.replace('defer delete(tmp)',''))
        self.assertGreater(sum(packet['memory_safety']['leaks'].values()),0,packet)

    def test_field_cleanup_order_is_independent_of_field_order(self):
        self.reviewed_sdk()
        src = '''package main
Parts :: struct {lhs, rhs: []int}
split :: fn(n:int)->Parts {
    a:=make([]int,n)
    b:=make([]int,n)
    return {a,b}
}
main :: proc(){
    data:=split(3)
    CLEANUP
    if data.lhs[0]!=data.rhs[0] {panic("different")}
}'''
        for first in ('lhs', 'rhs'):
            for second in ('lhs', 'rhs'):
                with self.subTest(first=first, second=second):
                    cleanup = f'defer delete(data.{first}); defer delete(data.{second})'
                    code = src.replace('CLEANUP', cleanup)
                    if first == second:
                        self.rejected(code)
                    else:
                        self.clean(self.packet(code))

    def test_numeric_sdk_calls_still_require_live_inputs(self):
        self.reviewed_sdk()
        prefix = '''package main
import p "thor:pure"
import s "core:slice"
copy_of :: fn(data:$T)->T {return p.clone(data)}
main :: proc(){
    src:=make([]int,3)
    view:=src[:]
    delete(src)
'''
        for use in ('s.reverse(view)', 'dst:=copy_of(view); delete(dst)'):
            with self.subTest(use=use):
                self.rejected(prefix+use+'}')

    def test_explicit_and_captured_parameters_and_optional_call(self):
        self.check('''
i:=4
if convert(f64,i)!=4 || convert(i32,i)!=4 {panic("type")}
if identity(int,i)!=4 {panic("explicit")}
calls:=0
v:=answer(&calls) or_panic
if calls!=1 || v!=3 {panic("count")}
''', 'safe', declarations='''
identity :: fn($A:typeid, x:A)->A {return x}
convert :: proc($U:typeid, x:int)->int {
    cast_it :: fn(v:int)->int {return int(U(v))}
    return cast_it(x)
}
answer :: proc(n:^int)->(int,bool) {n^+=1; return 3,true}
''')
        self.rejected('''package main
bad :: proc(a:[]int)->(int,bool){delete(a); return a[0],true}
main :: proc(){x:=make([]int,2); y:=bad(x) or_panic; _=y}
''')

    def test_switch_preserves_ascii_window_title_contract(self):
        expected = 'safe' if self.reviewed_raylib() else 'undetermined'
        imports = 'import rl "vendor:raylib"\nimport "core:fmt"'
        body = '''
using rl
InitWindow(200,200,"score")
if !IsWindowReady() {return}
buf: [32]byte
for !WindowShouldClose() {
    mode :> switch {
        case IsKeyPressed(.R): "Record"
        case: "Play"
    }
    title :> fmt.bprintf(buf[:len(buf)-1], "%s %d", mode, 3)
    buf[len(title)] = 0
    SetWindowTitle(cstring(&buf[0]))
}
CloseWindow()
'''
        self.check(body, expected, declarations=imports)
        # A zero-initialized last byte still terminates a short write.
        # A full-width write into a five-byte buffer can consume every byte.
        full = body.replace('[32]byte', '[5]byte').replace('buf[:len(buf)-1]', 'buf[:]')
        full = full.replace('buf[len(title)] = 0', '')
        self.check(full, 'undetermined', declarations=imports)
