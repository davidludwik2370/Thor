"""Only execute positive controls. Rejected examples go through check and Lean."""
from dataclasses import replace
import json
import re
import shutil
import unittest

from tests import test_rust_compiler as base
from tools import check_vet_source as proof
from tools.fn_certificate import Function


PROGRAM = b'''package main
Reader :: fn([]int) -> int
first :: fn(a: []$T) -> T { a[0] }
grab :: fn(a: []int) -> int { a[0] }
clone_one :: fn(x: []$T) -> []T { y:=make([]T,1); y[0]=first(x); return y }
apply :: fn(a: []$T, cb: fn([]T)->T) -> T { cb(a) }
pass :: fn(a: []int, cb: Reader) -> int { cb(a) }
relay :: fn(a: []int) -> int { owned ~:= clone_one(a); apply(owned, grab) }
main :: proc() { x:=[]int{1}; y:=[]u8{2}; _=relay(x); _=first(y); _=pass(x,grab) }
'''

OWNERS = b'''package main
one :: fn(x: []int) -> []int {
    temp ~:= make([]int,1)
    temp[0]=x[0]
    out:=make([]int,1)
    out[0]=temp[0]
    return out
}
two :: fn(x: []int) -> []int { out:=make([]int,2); out[0]=x[0]; return out }
route :: fn(xs: []int, cb: fn([]int)->[]int) -> []int { v:=xs[1:]; cb(v) }
twice :: fn(xs: []int, cb: fn([]int)->[]int) -> int {
    a:=route(xs,cb)
    defer delete(a)
    b ~:= route(xs,cb)
    i:=a[0]; j:=b[0]; return i+j
}
main :: proc() {
    x:=[]int{3,7}
    a:=twice(x,one)
    b:=twice(x,two)
    if a!=14 || b!=14 || x[1]!=7 { panic("call") }
}
'''

SCALARS = b'''package main
quad :: fn(x: int) -> int { 4*x }
square :: fn(x: int) -> int { x*x }
apply :: fn(x: $T, cb: fn(T)->T) -> T { cb(x) }
chain :: fn(x:int) -> int { apply(apply(x,quad),square) }
main :: proc() { out:=chain(3); if out!=144 {panic("scalar")} }
'''


class Composition(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def case(self, raw, name, **options):
        return proof.extract(base.RUST.resolve(), raw, function=name, **options)

    def test_guide(self):
        doc = (base.ROOT/'docs/validation/vet-checked-functions.md').read_text(encoding='utf-8')
        raw = re.findall(r'^```thor\n(.*?)^```$', doc, re.M | re.S)[1].encode('ascii')
        closed = self.case(raw, 'relay')
        conditional = self.case(raw, 'apply', types={'T':'int'}, callbacks={'cb':['first','second']})
        self.assertNotEqual(closed.entries[1].key, conditional.entries[0].key)
        if shutil.which('lean'):
            _, accepted = proof.prove_functions([closed, conditional])
            self.assertEqual(accepted, [True, True])

    def test_closed_specializations(self):
        relay = self.case(PROGRAM, 'relay')
        self.assertEqual([e.identity['name'] for e in relay.entries],
                         ['relay', 'apply', 'grab', 'clone_one', 'first'])
        self.assertEqual(relay.entries[-1].identity['types'], {'T':'int'})
        byte = self.case(PROGRAM, 'first', types={'T':'u8'})
        self.assertNotEqual(byte.entries[0].key, relay.entries[-1].key)
        higher = self.case(PROGRAM, 'apply', types={'T':'int'}, callbacks={'cb':['first','grab']})
        typed = self.case(PROGRAM, 'pass', callbacks={'cb':['grab']})
        twice = self.case(OWNERS, 'twice', callbacks={'cb':['one','two']})
        self.assertEqual([e.identity['name'] for e in twice.entries].count('route'), 1)
        chain = self.case(SCALARS, 'chain')
        # Same T, different callback environments. Both applications need evidence.
        self.assertEqual([e.identity['name'] for e in chain.entries].count('apply'), 2)
        if shutil.which('lean'):
            cert, accepted = proof.prove_functions([relay, byte, higher, typed, twice, chain])
            self.assertEqual(accepted, [True]*6)
            self.assertEqual(cert.count('theorem verified'), 6)

    def test_missing_contracts(self):
        for label, opts in [
            ('first', {}), ('first', dict(types={'T':'u16'})),
            ('first', dict(types={'U':'int'})),
            ('clone_one', dict(types={'T':'u8'})),  # only first has the u8 instance
            ('apply', dict(types={'T':'int'})),
            ('apply', dict(types={'T':'u8'}, callbacks={'cb':['grab']})),
            ('pass', dict(callbacks={'cb':['grab','clone_one']})),
            ('pass', dict(callbacks={'cb':['grab','missing']})),
            ('pass', dict(callbacks={'cb':['grab','grab']})),
            ('grab', dict(callbacks={'cb':['grab']})),
        ]:
            with self.subTest(label=label, opts=opts), self.assertRaises(proof.OutsideFloor):
                self.case(PROGRAM, label, **opts)
        for body in ('f(x)', 'g(x)', 'missing(x)'):
            raw = f'package main\nf::fn(x:int)->int{{{body}}}\ng::fn(x:int)->int{{f(x)}}\nmain::proc(){{}}'
            with self.subTest(body=body), self.assertRaises(proof.OutsideFloor):
                self.case(raw.encode(), 'f')

    def test_closed_runtime(self):
        for raw in (OWNERS, SCALARS):
            self.source.write_bytes(raw)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(flags=flags):
                    run = self.invoke('rust', flags=flags)
                    self.assertEqual(run.returncode, 0, run.stderr)

    def test_unsafe_call_boundaries(self):
        # Normalize separately so all the controls reach Lean even if the
        # production compiler reports its ownership error first.
        controls = [
            OWNERS.replace(b'out:=make([]int,2); out[0]=x[0]; return out', b'return x'),
            OWNERS.replace(b'return out', b'defer delete(out); return out', 1),
            OWNERS.replace(b'v:=xs[1:]; cb(v)', b'v:=xs[1:]; delete(v); cb(v)'),
            OWNERS.replace(b'v:=xs[1:]; cb(v)', b'v:=xs[1:]; z ~:= cb(v); return z'),
            OWNERS.replace(b'defer delete(a)', b'delete(a)'),
            OWNERS.replace(b'defer delete(a)', b'_ = len(a)'),
            OWNERS.replace(b'b ~:= route(xs,cb)', b'alias:=a; delete(a); b ~:=route(alias,cb)'),
        ]
        cases = []
        for raw in controls:
            with self.subTest(raw=raw):
                self.source.write_bytes(raw)
                ast = self.invoke('rust', 'ast')
                self.assertEqual(ast.returncode, 0, ast.stderr)
                f = Function(raw, json.loads(ast.stdout))
                term = f.normalize('twice', callbacks={'cb':['one','two']})
                cases.append(proof.CheckedFn(f.identity, term, '0'*64, f.entries))
                checked = self.invoke('rust', 'check', ['-json-errors'])
                self.assertNotEqual(checked.returncode, 0, raw)
                self.assertGreater(json.loads(checked.stderr)['error_count'], 0)
        self.assertEqual(len(cases), len(controls))
        if shutil.which('lean'):
            cert, answers = proof.prove_functions(cases)
            self.assertEqual(answers, [False]*len(controls))
            self.assertNotIn('theorem verified', cert)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean to check the altered graphs')
    def test_replay_rejects_incomplete_or_mismatched_graphs(self):
        case = self.case(PROGRAM, 'apply', types={'T':'int'}, callbacks={'cb':['first','grab']})
        root, grab, first = case.entries
        changed = root.term.replace(first.key+', ', '')
        self.assertNotEqual(changed, root.term)
        wrong_type = first.key.replace('("T", .word)', '("T", .byte)')
        self.assertNotEqual(wrong_type, first.key)
        # Leave all alternatives in the ambient environment but drop one at
        # dispatch. Conversely leave the call unchanged and drop its proof.
        controls = [
            (replace(root, term=changed), grab, first),
            (root, grab), (root, first),
            (root, grab, replace(first, key=wrong_type)),
            (root, first, grab, first),
            (replace(root, term=root.term.replace('(some 0)', '(some 1)')), grab, first),
            (root, grab, replace(first, term='(.path .done (.give (.input 0)))')),
            (replace(root, term=root.term.replace('[(.input 0)]', '[]')), grab, first),
        ]
        for nodes in controls:
            self.assertNotEqual(nodes, case.entries)
        # Both variants of route are independently valid. Substituting the
        # narrower one while forwarding the original cb would lose a target.
        wide = self.case(OWNERS, 'twice', callbacks={'cb':['one','two']})
        narrow = self.case(OWNERS, 'twice', callbacks={'cb':['one']})
        one_route = narrow.entries[1]
        self.assertEqual(one_route.identity['name'], 'route')
        forged = replace(wide.entries[0], term=narrow.term)
        smaller = replace(wide, entries=(forged, one_route, *wide.entries[1:]))
        _, answers = proof.prove_functions([case]+[replace(case, entries=x) for x in controls]
                                            +[wide, narrow, smaller])
        self.assertEqual(answers, [True]+[False]*len(controls)+[True, True, False])

    def test_callback_binding_and_specialization_replay(self):
        case = self.case(PROGRAM, 'relay')
        evidence = [e.identity for e in case.entries]
        for wrong in (evidence[:-1], evidence[:-1]+[dict(evidence[-1], types={'T':'u8'})]):
            packet = dict(proof_input=dict(version=1, sha256=case.digest, checked_functions=wrong))
            with self.assertRaisesRegex(proof.OutsideFloor, 'specialization for first'):
                proof.validate_function(PROGRAM, packet, case.identity, case.term, case.entries)
        with self.assertRaises(proof.OutsideFloor):
            proof.bindings(['T=int','T=u8'])

    def test_multiple_type_parameters_and_aliases(self):
        code = b'''package main
select_one :: fn(a: []$A, b: []$B) -> B { _=a[0]; return b[0] }
read :: fn(a: []int, cb:fn([]int)->int) -> int { copy:=cb; copy(a) }
pick :: fn(a: []int, b: []u8) -> u8 { select_one(a[:], b) }
value :: fn(a: []int) -> int { a[0] }
main :: proc() { a:=[]int{3}; b:=[]u8{2}; _=pick(a,b); _=read(a,value) }
'''
        pick = self.case(code, 'pick')
        self.assertEqual(pick.entries[-1].identity['types'], {'A':'int','B':'u8'})
        self.assertIn('(.part (.input 0))', pick.term)
        read = self.case(code, 'read', callbacks={'cb':['value']})
        self.assertIn('(.call ⟨(some 0)', read.term)

    def test_forwarding_keeps_each_callback_slot(self):
        raw = b'''package main
Op :: fn(n: int) -> int
inc :: fn(x: int) -> int { x+1 }
quad :: fn(x: int) -> int { 4*x }
order :: fn(x: int, a: Op, b: Op) -> int { a(b(x)) }
swap :: fn(x: int, a: Op, b: Op) -> int {
    f := b
    order(x, f, a)
}
main :: proc() {
    out := swap(2, inc, quad)
    if out != 12 { panic("order") }
}
'''
        self.source.write_bytes(raw)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', flags=flags)
                self.assertEqual(run.returncode, 0, run.stderr)
        case = self.case(raw, 'swap', callbacks={'a':['inc'], 'b':['quad']})
        root, *deps = case.entries
        changed = root.term.replace('[(some 1), (some 0)]', '[(some 0), (some 1)]')
        self.assertNotEqual(changed, root.term)
        if shutil.which('lean'):
            bad = replace(case, entries=(replace(root, term=changed), *deps))
            _, answers = proof.prove_functions([case, bad])
            self.assertEqual(answers, [True, False])
