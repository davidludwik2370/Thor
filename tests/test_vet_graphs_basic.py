"""The project proof must preserve storage identity across language compositions.

Only vet the invalid examples. Runtime checks use the original bundled examples.
"""
from pathlib import Path
import unittest

from tests import test_vet_more_contracts as contracts


EXAMPLES = Path(__file__).parents[1] / 'examples'


class GraphAndBasicProofs(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk
    packet = contracts.EntryContracts.packet
    rejected = contracts.EntryContracts.rejected

    def clean(self, packet):
        result = packet['memory_safety']
        self.assertEqual(result['verdict'], 'safe', result)
        self.assertEqual(result['leaks'], {'definite': 0, 'unverified': 0}, packet['errors'])
        self.assertFalse([e for e in packet['errors'] if 'lifetime' in e['code']])

    def test_bundled(self):
        self.reviewed_sdk()
        for name in ("deepclone", "basic"):
            with self.subTest(name=name):
                self.clean(self.packet((EXAMPLES / name / 'demo.thor').read_text(), directory=True))

    def test_regions_are_distinct(self):
        self.reviewed_sdk()
        self.clean(self.packet(GRAPH.replace("    // inspect", """
    second, failure := basic.deepclone(&left)
    if failure != .None {panic("copy")}
    link := second.peer
    other := basic.deepfree(second)
    if other != .None {panic("free")}
    basic.print(snapshot.peer.name, left.name)
""")))

    def test_graph_boundaries(self):
        cases = {
            'early read': GRAPH.replace("    if err", "    basic.print(snapshot.name)\n    if err"),
            'failed check': GRAPH.replace('err != .None', 'err == .None'),
            'nonterminating check': GRAPH.replace('panic("copy")', 'basic.print("failed")'),
            'wrong status': GRAPH.replace("failed != .None", "err != .None"),
            'alias': GRAPH.replace("// inspect", "alias := snapshot.peer").replace("// after", "basic.print(alias.name)"),
            'double release': GRAPH.replace("// after", "again := basic.deepfree(snapshot)\n    basic.print(again)"),
            'reattach': GRAPH.replace("// inspect", "snapshot.peer = &right"),
            'cycle rewrite': GRAPH.replace("// inspect", "right.peer = nil"),
            'partial release': GRAPH.replace('deepfree(snapshot)', 'deepfree(snapshot.peer)'),
            'stack free': GRAPH.replace('deepfree(snapshot)', 'deepfree(&left)'),
            'nil edge': GRAPH.replace("left.peer = &right", ""),
            'missing check': GRAPH.replace('if err != .None {panic("copy")}', ''),
            'unchecked error': GRAPH.replace('if failed != .None {panic("free")}', ''),
        }
        for label, code in cases.items():
            with self.subTest(label=label):
                self.rejected(code)

    def test_interior_alias(self):
        code = (EXAMPLES / 'deepclone' / 'demo.thor').read_text()
        for alias,read in [('copy.selected','ptr^'),('copy.tail','ptr[0]'),('copy.first.next','ptr.name')]:
            with self.subTest(alias=alias):
                altered = code.replace('free_err :=', f'ptr := {alias}\n    free_err :=')
                self.rejected(altered.replace('copy = nil', f'print({read})'))

    def test_pipelines(self):
        self.reviewed_sdk()
        code = '''package main
import "thor:basic" / range, filter, fmap, sorted, split, join, to_set, to_slice, print
main :: proc(){
    indexes := range(2, 11, 2)
    defer delete(indexes)
    kept := filter(indexes, proc(x:int)->bool {return x<9})
    defer delete(kept)
    mapped := fmap(kept, proc(x:int)->int {return 2*x})
    defer delete(mapped)
    keys := to_set(mapped)
    defer delete(keys)
    back := to_slice(keys)
    defer delete(back)
    out := sorted(back, less=proc(i,j:int)->bool {return i<j})
    defer delete(out)
    words := split("this/that","/")
    defer delete(words)
    line := join(words,",")
    defer delete(line)
    print(out,line)
}'''
        self.clean(self.packet(code))
        for name in ['indexes', 'keys', 'mapped', 'words', 'out', 'line']:
            with self.subTest(name=name):
                self.rejected(code.replace(f'defer delete({name})', f'delete({name})'))
        self.rejected(code.replace('return 2*x', 'value:^int; return value^'))
        self.rejected(code.replace('return i<j', 'value:^int; return value^ < j'))

    def test_leak_is_separate(self):
        self.reviewed_sdk()
        for expr in ['basic.range(5,0,-2)', 'basic.range(8)', 'basic.range(2, 7)',
                     'basic.to_set([]int{2,4})', 'basic._string(123) or_panic',
                     'basic.fmap([]int{5}, proc(n:int)->int {return n+4})']:
            with self.subTest(expr=expr):
                packet = self.packet(f'''package main
import "thor:basic"
main :: proc(){{
    unclaimed := {expr}
    _ = unclaimed
}}''')
                self.assertGreater(sum(packet['memory_safety']['leaks'].values()), 0, packet)
        for args in ('0', '1,1', '3,2', '4,7,-1', '1,2,0'):
            with self.subTest(args=args):
                packet = self.packet(f'''package main
import "thor:basic"
main :: proc(){{ empty := basic.range({args}); basic.print(empty) }}''')
                self.clean(packet)

    def test_shallow_copy_never_gains_ownership(self):
        self.reviewed_sdk()
        code = """package main
import "thor:basic"
main :: proc(){
    a := []int{1, 2}
    copy := basic.clone(a)
    basic.print(copy[0])
}"""
        self.clean(self.packet(code))
        for attempt in (code.replace("copy :=", "copy ~:="),
                        code.replace("basic.print", "defer delete(copy); basic.print")):
            with self.subTest(cleanup=attempt):
                result = self.packet(attempt)
                self.assertNotEqual(result["memory_safety"]["verdict"], "safe")
                self.assertTrue(any(e["code"] == "thor/lifetime" and e.get("certainty") == "definite"
                                    for e in result["errors"]), result)

    def test_scoped_allocator_is_lexical(self):
        self.reviewed_sdk()
        code = """package main
import "thor:basic"
main :: proc(){
    {
        context.allocator = basic.scoped_arena()
        temporary := make([]int, 7)
        count := f"size {len(temporary)}"
        basic.print(count)
    }
    normal := basic.range(1, 10, 3)
    defer delete(normal)
    basic.print(normal)
}"""
        self.clean(self.packet(code))
        leaking = self.packet(code.replace('    defer delete(normal)\n', ''))
        self.assertGreater(sum(leaking['memory_safety']['leaks'].values()), 0)

    def test_region_permutations(self):
        self.reviewed_sdk()
        for origin in ("snapshot", "snapshot.peer", "snapshot.peer.peer"):
            for cleanup in ("snapshot", "same"):
                with self.subTest(origin=origin, cleanup=cleanup):
                    code = GRAPH.replace("// inspect", f"same := snapshot; saved := {origin}; basic.print(saved.name)")
                    code = code.replace("deepfree(snapshot)", f"deepfree({cleanup})")
                    self.clean(self.packet(code))
                    self.rejected(code.replace("// after", "basic.print(saved.name)"))

    def test_invalid_inputs_and_cleanup(self):
        for snippet in (
            'a := make([]int, 3); delete(a); basic.print(basic.hash(a))',
            's := make([]int,2); alias := basic.clone(s); delete(s); basic.print(alias[0])',
            'items := basic.range(3); alias := basic.clone(items); defer delete(items); defer delete(alias)',
            'data := basic.range(4); defer delete(data); append_to := make([dynamic]int); defer delete(append_to); append(&append_to,..append_to[:])',
            'x := basic.split("one two"," "); delete(x); out := basic.join(x,","); defer delete(out)',
            's := basic._string(123) or_panic; xs := basic.split(s,"2"); defer delete(xs); delete(s); basic.print(xs[0])',
            's := basic._string(false); defer delete(s); defer delete(s)',
            'text := basic._string(true); delete(text); _, ok := basic._bool(text); basic.print(ok)',
            'values := basic.range(3); defer delete(values); f:proc(x:int)->int; res := basic.fmap(values,f); defer delete(res)',
            'data: []int; { context.allocator = basic.scoped_arena(); data = make([]int,1) }; basic.print(data)',
        ):
            with self.subTest(snippet=snippet):
                self.rejected('package main\nimport "thor:basic"\nmain :: proc(){\n    ' + snippet + '\n}')

    def test_cloned_storage_is_independent(self):
        self.reviewed_sdk()
        src = GRAPH.replace('    // inspect', '    alias := snapshot\n    basic.print(alias.peer.name)')
        self.clean(self.packet(src.replace('basic.deepfree(snapshot)', 'basic.deepfree(alias)')))
        self.rejected(src.replace('// after', 'basic.print(alias.name)'))

    def test_graph_guard_and_map_edges(self):
        code = (EXAMPLES / 'deepclone' / 'demo.thor').read_text()
        for anchor, change in [
            ('copy.selected^ = 99', 'copy.selected = &values[1]'),
            ('copy.selected^ = 99', 'copy.lookup["missing"].name = "changed"'),
            ('copy.selected^ = 99', 'copy.first.next = nil'),
            ('copy.selected^ = 99', 'delete(copy.lookup)'),
            ('copy, err :=', 'lookup["after"] = &a\n    copy, err :='),
            ('copy, err :=', 'delete(lookup)\n    copy, err :='),
            ('copy, err :=', 'defer delete(lookup)\n    copy, err :='),
            ('if bad_copy != nil || ', 'if '),
        ]:
            with self.subTest(change=change):
                self.rejected(code.replace(anchor, change))


GRAPH = '''package main
import "thor:basic"
Cell :: struct { name: string, peer: ^Cell }
main :: proc() {
    left := Cell{name="L"}
    right := Cell{name="R"}
    left.peer = &right
    right.peer = &left
    snapshot, err := basic.deepclone(&left)
    if err != .None {panic("copy")}
    // inspect
    basic.print(snapshot.peer.name)
    failed := basic.deepfree(snapshot)
    if failed != .None {panic("free")}
    // after
    basic.print(left.name)
}
'''
