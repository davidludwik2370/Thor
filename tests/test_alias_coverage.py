"""Stage 2. Only execute programs whose projected reads have live owners."""
from copy import deepcopy
from itertools import product
import json
import unittest

from tests import test_rust_compiler as base
from verification.practical import alias_cases as gen, alias_replay as replay


def native_programs():
    cases = [t for t in gen.trials() if not t.rejected]
    for start in range(0, len(cases), 48):
        body, checks = ['package main'], ['main :: proc() {']
        for i, t in enumerate(cases[start:start+48],start):
            body.append(t.source(f'sample{i}'))
            checks += [f'v{i} := sample{i}()',
                       f'if v{i} != {11 if t.leaf == "x" else 23} {{ panic("{t.name}") }}']
        yield '\n'.join(body+checks+['}', ''])


# A saved slice retains its own bounds after a shrink. Regrowth clears
# exposed entries. Replacing the parent slot does not change a copied child.
SLOTS = """package main
main :: proc() {
    rows := make([dynamic][]int, 2, 4)
    a := make([]int, 3)
    b := make([]int, 3)
    a[2] = 51
    b[2] = 83
    rows[0] = a
    rows[1] = a
    prior := rows[1:]
    child := prior[0][1:]
    resize(&rows, 1)
    if prior[0][2] != 51 { panic("retained slot") }
    resize(&rows, 2)
    if len(prior[0]) != 0 { panic("cleared slot") }
    rows[1] = b
    if prior[0][2] != 83 || child[1] != 51 { panic("reloaded slot") }
    delete(rows)
    if child[1] != 51 { panic("detached child") }
    delete(a)
    delete(b)
}
"""


DEEP = """package main
read :: fn() -> int {
    parent := make([dynamic][][]int,2,2)
    rows := make([][]int,2)
    a := make([]int,3)
    b := make([]int,3)
    a[2] = 55
    b[2] = 89
    rows[1] = a
    parent[1] = rows
    old := parent[:]
    child := old[1]
    saved := child[1][1:]
    reserve(&parent,5)
    rows[1] = b
    n := saved[1] + child[1][2] + parent[1][1][2]
    delete(parent)
    delete(rows)
    delete(a)
    delete(b)
    return n
}
main :: proc() {
    answer := read()
    if answer != 233 { panic("rebind") }
}
"""


GENERIC = """package main
first :: fn(item:$T) -> T {
   buf := make([dynamic]T,1,1)
   buf[0] = item
   reserve(&buf,5)
   old := buf[:]
   resize(&buf,2)
   append(&buf,item)
   n := old[0]
   delete(buf)
   return n
}
main :: proc(){
   a := first(int(18))
   b := first(i32(7))
   if a != 18 || b != 7 { panic("bad values") }
}
"""


BORROWED = """package main
take_first :: fn(xs:[]int) -> int {
    rows := make([dynamic][]int,1,1)
    rows[0] = xs
    reserve(&rows, 3)
    result := rows[0][0]
    delete(rows)
    return result
}
main :: proc() {
    owned := make([]int,2)
    n := take_first(owned)
    _ = n
    delete(owned)
}
"""


def joined(left, right, count, capacity=5):
    work = '\n'.join('    append(&buf, 42)' for _ in range(count))
    return f"""package main
choose :: fn(flag: bool) -> int {{
    buf := make([dynamic]int, 2, {capacity})
    buf[1] = 7
    view := buf[1:]
    if flag {{ resize(&buf, {left}) }} else {{ resize(&buf, {right}) }}
{work}
    n := view[0]
    delete(buf)
    return n
}}
main :: proc() {{
    a := choose(false)
    b := choose(true)
    if a != 7 || b != 7 {{ panic("bad values") }}
}}
"""


class AliasCompilerTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    command_timeout = 120

    def test_join_retains_only_the_room_guaranteed_on_every_path(self):
        for left,right,count in product(range(2,6),range(2,6),range(1,4)):
            src = joined(left,right,count)
            fits = left+count <= 5 and right+count <= 5
            with self.subTest(sizes=(left,right), count=count):
                packet = self.vet(src,0 if fits else 1)
                if fits:
                    self.assertEqual(packet['errors'],[])
                    self.assertEqual(packet['memory_safety']['verdict'],'safe')
                else:
                    e = packet['errors'][0]
                    self.assertEqual(e['code'],'thor/fn-safety')
                    self.assertEqual(e['pos']['offset'], src.index('view[0]'))

    def test_merged_append_and_reserve_preserve_views_only_with_room(self):
        joined_case = joined(3,2,1,4).replace('resize(&buf, 2)', 'reserve(&buf, 4)')
        sequence = GENERIC.replace('   resize(&buf,2)\n','')
        for code in (GENERIC, sequence, joined_case, joined(2,3,2)):
            with self.subTest(source=code):
                result = self.vet(code, 0)
                self.assertEqual(result['errors'],[])
                self.assertEqual(result['memory_safety']['verdict'],'safe')
                for flags in ([], ['-disable-assert'], base.UNCHECKED):
                    native = self.invoke('rust', flags=flags)
                    self.assertEqual(native.returncode, 0, native.stderr[:900])
        for code in (GENERIC.replace('resize(&buf,2)','resize(&buf,6)'),
                     sequence.replace('reserve(&buf,5)','reserve(&buf,1)'),
                     joined_case.replace('resize(&buf, 3)','resize(&buf, 4)'),
                     joined(2,3,1).replace('append(&buf, 42)','append(&buf, 1, 2, 3)')):
            with self.subTest(source=code):
                packet = self.vet(code,1)
                self.assertEqual(packet['errors'][0]['code'],'thor/fn-safety')

    def test_offsets_and_rebinding_through_three_levels(self):
        result = self.vet(DEEP,0)
        self.assertEqual(result['errors'],[])
        self.assertEqual(result['memory_safety']['verdict'],'safe')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags)
                self.assertEqual(result.returncode,0,result.stderr[:900])
        stale = DEEP.replace('parent[1][1][2]','old[1][1][2]')
        variants = [(stale, ['old[1]'])]
        for owner, reads in [('a',['saved[1]']), ('b',['child[1][2]','parent[1][1][2]']),
                             ('rows',['child[1]','parent[1][1]'])]:
            release = f'    delete({owner})\n'
            changed = DEEP.replace(release,'').replace('    n :=',release+'    n :=')
            variants.append((changed,reads))
        for src, expected in variants:
            with self.subTest(expected=expected):
                errors = self.vet(src,1)['errors']
                self.assertTrue(all(e['code']=='thor/fn-safety' for e in errors))
                highlights = [src[e['pos']['offset']:e['pos']['end_offset']] for e in errors]
                self.assertCountEqual(highlights,expected)

    def test_caller_storage_is_outside_the_private_proof(self):
        packet = self.vet(BORROWED,0)
        self.assertEqual(packet['memory_safety']['verdict'],'safe')
        self.assertTrue(any(e['code']=='thor/lifetime-unknown' and
                            e['pos']['offset']==BORROWED.index('reserve(') for e in packet['errors']))
        bad = BORROWED.replace('    delete(owned)','').replace('    n :=','    delete(owned)\n    n :=')
        result = self.vet(bad,0)
        self.assertNotEqual(result['memory_safety']['verdict'],'safe')
        self.assertTrue(any(e['code']=='thor/lifetime' and 'argument' in e['msgs'][0]
                            for e in result['errors']))

    def test_native_nested_aliases(self):
        count = 0
        for batch, src in enumerate(native_programs()):
            count += src.count(' :: fn()')
            self.source.write_text(src, newline='')
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(batch=batch, flags=flags):
                    result = self.invoke('rust', flags=flags)
                    self.assertEqual(result.returncode, 0, result.stderr[:900])
        self.assertEqual(count, 402)

    def test_native_shrink_reexpand_rebind(self):
        self.source.write_text(SLOTS, newline='')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags)
                self.assertEqual(result.returncode, 0, result.stderr[:900])

    def vet(self, src, code):
        self.source.write_text(src, newline='')
        p = self.invoke('rust','vet',flags=['--unverified','--vet=lifetime,leak','-json-errors'])
        self.assertEqual(p.returncode,code,p.stderr[:900])
        return json.loads(p.stderr)

    def test_private_view_proof_and_two_invalid_origins(self):
        for op in gen.OPS:
            for outer in (True, False):
                with self.subTest(op=op, outer=outer):
                    live = 'saved' if outer else 'parent'
                    stale = 'parent' if outer else 'saved'
                    good = gen.Nested(outer,op,False,1,live,False).program()
                    result = self.vet(good,0)
                    self.assertEqual(result['errors'],[])
                    self.assertEqual(result['memory_safety']['verdict'],'safe')
                    t = gen.Nested(outer,op,False,1,stale,True,True)
                    src = t.program()
                    errors = self.vet(src,1)['errors']
                    self.assertEqual(len(errors),2 if outer else 1)
                    for e in errors:
                        self.assertEqual(e['code'],'thor/fn-safety')
                        self.assertEqual(e['pos']['offset'],src.index(t.expression,src.index('answer :=')))

    def test_ordinary_procedures_still_report_independent_views(self):
        for op in gen.OPS:
            with self.subTest(op=op):
                src = gen.Scalar(op,False,'old').program()
                result = self.vet(src,3)
                report = result['memory_safety']
                self.assertEqual(report['verdict'],'unsafe')
                self.assertEqual(report['trace'][-1]['pos']['offset'],src.index('old[0]'))
                self.assertTrue(any(e['code'] == 'thor/lifetime-unknown' and
                                    e['pos']['offset'] == src.index(op+'(') for e in result['errors']))


class AliasReplayTests(unittest.TestCase):
    def test_inventory_predictions_and_challenges(self):
        cases = replay.schedule()
        rows = list(map(replay.predict, cases))
        audit = replay.audit(rows)
        self.assertEqual((audit['programs'],audit['commands'],len(audit['refused'])),(594,1764,20))
        self.assertEqual(audit['counts'],dict(unsafe=3,path=81,end=81,buffer=63,slice=75,resize=24,
            index=30,accepted=417,retained=6,**{'thor/fn-safety':174},analysis=978,grow=978,
            read=1824,cleanup=2934,exit=978))
        for bad in (rows[:-1], rows+rows[:1], rows[::-1], [rows[1],*rows[1:]]):
            with self.assertRaises(ValueError):
                replay.audit(bad)

    def test_liveness_provenance_and_order_are_mandatory(self):
        for t in (gen.Nested(True,'append',False,1,'refresh',True,True),
                  gen.Nested(False,'resize',False,1,'parent',False),
                  gen.Nested(False,'reserve',True,1,'saved',False,True)):
            row = replay.predict(t)
            for i,event in enumerate(row[3]):
                with self.subTest(name=t.name, index=i, kind=event[0]):
                    changed = deepcopy(row)
                    changed[3].pop(i)
                    with self.assertRaises(ValueError):
                        replay.validate(t,changed)
                    changed = deepcopy(row)
                    changed[3][i][-1] = None
                    with self.assertRaises(ValueError):
                        replay.validate(t,changed)
            swapped = deepcopy(row)
            a,b = [i for i,e in enumerate(row[3]) if e[0]=='cleanup'][:2]
            swapped[3][a],swapped[3][b] = swapped[3][b],swapped[3][a]
            with self.assertRaises(ValueError):
                replay.validate(t,swapped)

    def test_moving_parent_and_moving_child_have_opposite_effects(self):
        for outer in (False,True):
            for op in gen.OPS:
                for slot in range(2):
                    for read in gen.READS:
                        t = gen.Nested(outer,op,False,slot,read,False)
                        self.assertEqual(t.rejected,read in (('parent','other') if outer else ('saved',)))
                        self.assertFalse(gen.Nested(outer,op,True,slot,read,False).rejected)
                        renewed = gen.Nested(outer,op,True,slot,read,True,True)
                        self.assertEqual(renewed.rejected,read == 'saved')
