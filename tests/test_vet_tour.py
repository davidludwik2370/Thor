"""Compositional walkthrough proofs. Negative fixtures are vetted only."""
import json
from pathlib import Path
import unittest

from tests import test_vet_more_contracts as contracts


SAMPLE = Path(__file__).parents[1] / 'examples/demo'
BASIC = 'package main\nimport lib "thor:basic"\n'
TEXT = '''package main
put :: proc(dst:^string, data:string) { dst^ = data }
dispose :: proc(data:string) { delete(data) }
main :: proc(){
    saved: string
    put(&saved, f!"row {4}")
    defer delete(saved)
    dispose(f!"temporary {5}")
    items: [dynamic]string
    append(&items, f!"{6}")
    append(&items, f!"{7}")
    assert(len(items) == 2)
    assert(items[0] == "6")
    delete(items[0])
    delete(items[1])
    delete(items)
    assert(saved == "row 4")
}'''


class WalkthroughProofs(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk
    packet = contracts.EntryContracts.packet
    rejected = contracts.EntryContracts.rejected
    check = contracts.EntryContracts.check

    def clean(self, code):
        packet = self.packet(code, directory=True)
        m = packet['memory_safety']
        self.assertEqual(m['verdict'], 'safe', m)
        self.assertEqual(m['leaks'], {'unverified': 0, 'definite': 0}, packet['errors'])
        self.assertFalse([e for e in packet['errors'] if 'lifetime' in e['code']])

    def stage_tour(self):
        for name in ('demo_test.odin', 'guide/guide.thor', 'guide/native.odin', 'guide/clone_big.odin', 'assets/notice.txt'):
            target = self.app / name
            target.parent.mkdir(exist_ok=True)
            target.write_bytes((SAMPLE / name).read_bytes())

    def test_first_seventeen_sections_together(self):
        self.reviewed_sdk()
        # Use the actual examples with their imports, not reduced stand-ins.
        # Leave out declarations unrelated to these calls, including the
        # much more expensive #run examples. No modification to examples.
        src = (SAMPLE / 'demo.thor').read_text()
        first = src[:src.index('\nexpression_interactions ::')]
        last = src[src.index('\nconstant_concatenation ::'):src.index('\n    expression_interactions()')]
        source = first + last + '\n}\n'
        self.stage_tour()
        for mode in (1, 2, 3):
            with self.subTest(mode=mode):
                # Vary the source default. An explicit -define can also
                # change SDK startup and intentionally requires more evidence.
                self.source.write_text(source.replace('#config(TOUR_MODE, 2)', f'#config(TOUR_MODE, {mode})'))
                test = self.invoke('rust', 'vet', ['--unverified', '-json-errors'], directory=True)
                self.assertEqual(test.returncode, 0, test.stderr)
                report = json.loads(test.stderr)
                self.assertEqual(report['memory_safety']['verdict'], 'safe', report['memory_safety'])
                self.assertFalse([e for e in report['errors'] if e['code'].startswith(('thor/leak', 'thor/lifetime'))])

    def test_testing_import_does_not_exempt_initializers(self):
        self.reviewed_sdk()
        self.check('', 'safe', files={'suite_test.odin': (SAMPLE/'demo_test.odin').read_text()})
        self.check('', 'undetermined', files={'extra.odin':
                   'package main\n@(init) start :: proc "contextless" () {}'})

    def test_aliases_groups_and_non_elidable_operands(self):
        self.reviewed_sdk()
        group = '''package main
twice :: proc(n:int)->int { return n*2 }
half :: proc(n:f64)->f64 { return n/2 }
convert :: proc{twice, half}
main :: proc(){ assert(convert(int(4))==8) }'''
        self.clean(group)
        self.rejected(group.replace('return n*2', 'q:^int; return q^'))
        self.rejected(group.replace('return n/2', 'q:^f64; return q^'))
        self.rejected(group.replace('int(4)', 'extra()').replace(
            'twice ::', 'extra :: proc()->int {q:^int; return q^}\ntwice ::'))

    def test_ordinary_names_do_not_grant_library_contracts(self):
        for fn in ('sqrt', 'try_hash', 'group_integer', 'format'):
            with self.subTest(fn=fn):
                self.rejected(f'''package main
{fn} :: proc(x:int)->int {{p:^int; return p^}}
main :: proc() {{ assert({fn}(9)==3) }}''')

    def test_status_and_text_slots(self):
        self.reviewed_sdk()
        code = '''package main
pair :: proc()->(int,string,bool){return 5,"ok",true}
main :: proc(){ n,s:=pair() or_panic; assert(n==5 && s=="ok") }'''
        self.clean(code)
        self.rejected(code.replace('return 5,', 'q:^int; return q^,'))
        self.rejected(code.replace('return 5,"ok",', 's:=f"{4}"; delete(s); return 5,s,'))

    def test_arena_borrows_end_in_their_block(self):
        self.reviewed_sdk()
        code = BASIC + '''work :: proc(){
            a:=context.allocator
            {
                context.allocator=lib.scoped_arena()
                xs:=lib.range(3)
                { context.allocator=lib.scoped_arena(); ys:=lib.to_set([2,3,3]); lib.print(len(ys)) }
                text:=f"size {len(xs)}"
                lib.print(text)
                lib.print(xs[0])
            }
            if context.allocator != a {panic("arena")}
        }
        main :: proc(){work()}'''
        self.clean(code)
        self.rejected(code.replace('a:=context', 'kept: []int; a:=context').replace(
            'lib.print(xs[0])', 'kept=xs').replace('if context', 'lib.print(kept); if context'))

    def test_self_edges_require_one_region(self):
        self.reviewed_sdk()
        code = BASIC + '''main :: proc(){
            Entry :: struct { tail: []Entry, rank:int }
            chain:=make([]Entry,2)
            defer delete(chain)
            chain[1].tail=chain
            _,err:=lib.try_hash(chain[1])
            if err != .Cyclic_Data {panic("cycle")}
        }'''
        self.clean(code)
        self.rejected(code.replace('defer delete(chain)', 'delete(chain)'))
        self.rejected(code.replace('chain[1].tail=chain',
                                   'other:=make([]Entry,1); chain[1].tail=other; delete(other)'))
        self.rejected(code.replace('chain[1].tail=chain', 'chain[1].tail=chain; delete(chain[1].tail)'))

    def test_string_list_ownership_through_teardown(self):
        self.reviewed_sdk()
        # Vary the owner, the slot count and the point at which we consume
        # storage. An unchecked append can still have a separate leak notice.
        for count, owner in enumerate(('one', 'two', 'three', 'four'), 1):
            writes = [f'append(&{owner}, f!"item {{{i}}}")' for i in range(count)]
            cleanups = [f'delete({owner}[{i}])' for i in range(count)]
            cases = {
                'ok': (writes, cleanups),
                'double': (writes, cleanups + [cleanups[-1]]),
                'read after delete': (writes, cleanups + [f'assert({owner}[0]=="old")']),
                'borrow': (writes[:-1] + [f's:=f"item {{3}}"; append(&{owner},s); delete(s)'], cleanups),
            }
            for mode, (insert, release) in cases.items():
                with self.subTest(owner=owner, mode=mode):
                    code = '\n'.join([
                        'package main', 'main :: proc(){', f'{owner}: [dynamic]string',
                        *insert, f'assert(len({owner})=={count})', *release, f'delete({owner})', '}',
                    ])
                    if mode == 'ok':
                        result = self.packet(code)
                        self.assertEqual(result['memory_safety']['verdict'], 'safe', result)
                    else:
                        self.rejected(code)

    def test_only_static_map_keys(self):
        self.reviewed_sdk()
        code = '''package main
main :: proc(){
    prices: map[string]int
    prices["tea"]=5
    defer delete(prices)
    cost:=prices["tea"] or_panic
    assert(cost==5 && "tea" in prices)
}'''
        self.clean(code)
        self.rejected(code.replace('prices["tea"]=5','key:=f"tea"; prices[key]=5; delete(key)'))
        self.rejected(code.replace('defer delete(prices)', 'delete(prices)'))

    def test_formatting_consumption_and_manual_ownership(self):
        self.reviewed_sdk()
        packet = self.packet(TEXT)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
        # Unchecked append status can leave a manual source unclaimed.
        # The access proof does not discharge these separate obligations.
        for issue in packet['errors']:
            if issue['code']=='thor/leak-unknown':
                self.assertIn('append(&items', TEXT.splitlines()[issue['pos']['line']-1])
        for change in ('delete(items[0]); delete(items[0])', 'delete(items[1])',
                       'delete(items); delete(items[0])', 'delete(items[0]); assert(items[0]=="6")'):
            with self.subTest(change=change):
                self.rejected(TEXT.replace('delete(items[0])', change))
        self.rejected(TEXT.replace('dst^ = data', 'dst^ = data; delete(data)'))
        self.rejected(TEXT.replace('dispose(f!"temporary {5}")', 'dispose(saved)'))

    def test_automatic_temporary_does_not_release_borrowed_arm(self):
        self.reviewed_sdk()
        code = '''package main
import "core:fmt"
main :: proc(){
    text:=f"kept {5}"
    defer delete(text)
    for flag in [true,false] {
        line:=f"[{(flag ? f"new {3}" : text)}]"
        defer delete(line)
        fmt.println(line)
    }
    fmt.println(text)
}'''
        self.clean(code)
        self.rejected(code.replace('defer delete(text)', 'delete(text)'))
        missed = self.packet(code.replace('defer delete(text)', ''))
        self.assertTrue(any('leak' in e['code'] for e in missed['errors']), missed)

    def test_named_numbers_and_formatter_results_still_require_cleanup(self):
        self.reviewed_sdk()
        code = '''package main
import f "thor:format"
main :: proc(){
    assert(Integer(3)**2 == 9)
    n:=Integer(3)+1
    defer delete(n)
    digits:=f.group_integer(1000)
    defer delete(digits)
    assert(n==4 && digits=="1,000")
}'''
        self.clean(code)
        for name in ('digits','n'):
            with self.subTest(name=name):
                missing = self.packet(code.replace(f'defer delete({name})', ''))
                self.assertTrue(any('leak' in e['code'] for e in missing['errors']), missing)
                self.rejected(code.replace(f'defer delete({name})', f'delete({name})'))

    def verified(self, code):
        packet = self.packet(code, directory=True)
        result = packet['memory_safety']
        self.assertEqual(result['verdict'], 'safe', result['undetermined'][:2])
        return packet

    def test_through_big_number_construction_and_copy_helpers(self):
        self.reviewed_sdk()
        src = (SAMPLE / 'demo.thor').read_text()
        # Exercise the prefix separately so failures in the later number
        # contracts do not obscure a regression here.
        last_block = src.index('\n    {', src.index('native := guide.clone_big(a)'))
        source = (src[:last_block] + '\n}\n'
                  + src[src.index('\nconstant_concatenation ::'):src.index('\n    big_arithmetic_and_control_flow()')]
                  + '\n}\n')
        self.stage_tour()
        self.verified(source)

    def test_temporary_set_is_destroyed_on_loop_exits(self):
        self.reviewed_sdk()
        code = '''package main
main :: proc(){
    visits := 0
    for key in set[int]{1,2,3} {
        visits += 1
        if key == 2 { continue }
    }
    assert(visits==3)
}'''
        for action in ('continue', 'break', 'return'):
            with self.subTest(action=action):
                program = code.replace('continue', action).replace('visits==3', 'visits>=1')
                self.clean(program)
        # Iterating over a named table never transfers it to the loop.
        named = code.replace('for key in set[int]{1,2,3}', 'table:=set[int]{1,2,3}; for key in table')
        missed = self.packet(named)
        self.assertTrue(any('leak' in e['code'] for e in missed['errors']), missed)
        self.rejected(code.replace('for key in set[int]{1,2,3}', 's:=f"key {visits}"; delete(s); for key in set[string]{s}')
                      .replace('key == 2', 'key=="x"'))

    def test_selected_text_and_elidable_slice_read(self):
        self.reviewed_sdk()
        code = '''package main
main :: proc(){
    last :: proc "c"(data: []int)->int {return data[-1] ** 2}
    a:=[1,3]
    msg:=f"answer {switch a[-1] {case 3: "yes"; case: "no"}}"
    defer delete(msg)
    assert(msg=="answer yes")
    assert(last(a[:])==9)
}'''
        self.verified(code)
        self.rejected(code.replace('return data', 'p:^int; return p^ + data'))
        self.rejected(code.replace('a[:]', 'a[start():]').replace(
            'main ::', 'start :: proc()->int {p:^int; return p^}\nmain ::'))
        self.rejected(code.replace('msg:=', 'stale:=f"{a[0]}"; delete(stale); msg:=')
                      .replace('case 3: "yes"', 'case 3: stale'))

    def test_specialized_local_array_and_constant_arm(self):
        self.reviewed_sdk()
        code = '''package main
width :: fn($T:typeid)->int {return size_of(T)}
twice :: fn(n:int)->int {return 2*n}
N :: twice(3)
bytes :: proc(arg:$T,$size:int)->int {
    count :: twice(size)
    step :: #run width(T)
    cells: [count]T
    return len(cells)*step
}
main :: proc(){
    selected :: #switch {case N==6: twice(4); case: 0}
    x:i16=2
    assert(bytes(x,2)==selected)
}'''
        self.verified(code)
        self.rejected(code.replace('cells: [count]T', 'cells: [count]T; p:^int; _=p^'))
        self.rejected(code.replace('return len(cells)*step', 'p:^int; return p^'))

    def test_deep_clone_and_borrowed_header(self):
        self.reviewed_sdk()
        code = '''package main
import "thor:pure"
Row :: struct { tags:[]string, ids:[]int }
create :: fn(tag:string)->Row {
    tags:=make([]string,2)
    tags[0]=pure.clone(tag)
    tags[1]=pure.clone(tag)
    ids:=make([]int,1)
    return {tags=tags,ids=ids}
}
main :: proc(){
    title:="entry"
    row:=create(title)
    defer pure.destroy(row)
    view:=row
    other:=pure.clone(row)
    defer pure.destroy(other)
    other.ids[0]=9
    assert(view.ids[0]==0)
    assert(raw_data(view.tags[0])!=raw_data(other.tags[0]))
}'''
        self.verified(code)
        self.verified(code.replace('create(title)', '#run create("a")'))
        # A plain element store through the view keeps its owner's header
        # and cleanup rights intact. Replacing that header is different.
        via_view = code.replace('other.ids[0]=9', 'view.ids[0]=1').replace('view.ids[0]==0', 'row.ids[0]==1')
        self.verified(via_view)
        for change in ('defer pure.destroy(view)', 'pure.destroy(row)', 'delete(view.ids)',
                       'defer pure.destroy(row)', 'view.ids=other.ids', 'view.tags[0]=title'):
            with self.subTest(change=change):
                self.rejected(code.replace('other.ids[0]=9', change))
        self.rejected(code.replace('pure.clone(row)', 'row'))

    def test_run_sequence_is_a_fresh_owner(self):
        self.reviewed_sdk()
        code = '''package main
import "thor:pure"
fresh :: fn()->[]int {return pure.clone([]int{1,3})}
main :: proc(){
    a:=#run fresh()
    b:=#run fresh()
    defer pure.destroy(a)
    defer pure.destroy(b)
    a[0]=4
    assert(b[0]==1)
}'''
        self.verified(code)
        self.rejected(code.replace('defer pure.destroy(a)', 'delete(a)'))
        self.rejected(code.replace('a[0]=4', 'defer delete(a)'))
        self.rejected(code.replace('b:=#run fresh()', 'b:=a'))

    def test_number_views_parse_and_local_type_alias(self):
        self.reviewed_sdk()
        code = '''package main
import "thor:big"
main :: proc(){
    Quantity :: Integer
    n:=Quantity(5)
    defer delete(n)
    x,ok:=Rational("5","3")
    defer delete(x)
    ref:=&x
    copy:=ref.denominator
    defer delete(copy)
    big.set_fraction(&x,numerator=1,denominator=7)
    assert(ok && copy==3 && n==5)
}'''
        self.verified(code)
        self.rejected(code.replace('defer delete(x)', 'delete(x)'))
        self.rejected(code.replace('defer delete(copy)', 'delete(copy)'))
        self.rejected(code.replace('x,ok:=', 's:=f"{n}"; delete(s); x,ok:=')
                      .replace('"5","3"', '"5",s'))

    def test_allocator_snapshot_restore_is_not_a_blanket_exemption(self):
        self.reviewed_sdk()
        code = '''package main
import mem "core:mem"
import "thor:big"
main :: proc(){
    {
        old:=context.allocator
        context.allocator=mem.nil_allocator()
        defer context.allocator=old
        x: Integer
        assert(big.is_zero(x))
        delete(x)
    }
}'''
        self.verified(code)
        for change in ('delete(x); delete(x)', 'delete(x); assert(big.is_zero(x))',
                       'ys:=make([]int,1); delete(ys); delete(x)'):
            with self.subTest(change=change):
                self.rejected(code.replace('delete(x)', change))
        self.rejected(code.replace('defer context.allocator=old', '_=old'))

    def test_native_number_helper_must_actually_clone(self):
        self.reviewed_sdk()
        helper = self.app / 'copy.odin'
        native = '''package main
import "thor:big"
replicate :: proc(n: big.Integer)->big.Integer { return big.clone(n) }
'''
        code = '''package main
next :: proc(n:Integer)->Integer { value:=n; defer delete(value); value+=1; return value }
main :: proc(){
    n:=Integer(3)
    defer delete(n)
    a:=next(n)
    defer delete(a)
    b:=replicate(n)
    defer delete(b)
    assert(a==4 && b==3)
}'''
        helper.write_text(native)
        checked = self.verified(code)
        self.assertFalse([e for e in checked['errors'] if 'copy.odin' in e['pos']['file']
                          and e['code'] in ('thor/leak-unknown', 'thor/lifetime-unknown')])
        missing = self.verified(code.replace('defer delete(b)', ''))
        self.assertTrue(any(e['code'] == 'thor/leak-unknown' and e['pos']['line'] == 8
                            for e in missing['errors']), missing['errors'])
        for label, body, program in (
            ('borrowed result', native.replace('big.clone(n)', 'n'), code),
            ('other effects', native.replace('return big.clone(n)', 'q:^int; _=q^; return big.clone(n)'), code),
            ('early release', native, code.replace('defer delete(b)', 'delete(b)')),
        ):
            with self.subTest(label=label):
                helper.write_text(body)
                packet = self.packet(program, directory=True)
                self.assertNotEqual(packet['memory_safety']['verdict'], 'safe', packet['memory_safety'])
