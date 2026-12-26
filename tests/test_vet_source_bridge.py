"""Check source-to-model agreement independently of the proposed verdict."""
from copy import deepcopy
from dataclasses import replace
import hashlib
import json
import os
import shutil
import unittest

from tests import test_rust_compiler as base
from tests.test_fn_composition import PROGRAM, SCALARS
from tests.test_vet_ownership_replay import VIEW
from tools import check_vet_source as proof


def program(body):
    return ('package main\nmain :: proc() {\n' + body + '\n}\n').encode('ascii')


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


class Bridge(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def packet(self, raw):
        self.source.write_bytes(raw)
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'],
                          env=dict(os.environ, THOR_VET_PROOF='1'))
        self.assertEqual(run.returncode, 0, run.stderr)
        return json.loads(run.stderr)['memory_safety']

    def test_do_not_drop_computation_in_headers(self):
        prefix = (b'package main\ncount :: proc(x:[]int)->int {return x[0]}\n'
                  b'main :: proc(){ a ~:= make([]int, 2) or_panic; ')
        for header in (
            'if a[0] == count(a) {}', 'for i in 0..<count(a) {_=a[i]}',
            'switch a[0] { case count(a): _=a[1] }',
            'if n:=count(a); a[0] == 0 { _=a[1] }',
            'switch n:=count(a); a[0] {case 1: _=a[1]}',
        ):
            with self.subTest(header=header):
                packet = self.packet(prefix + header.encode() + b'}\n')
                self.assertEqual(packet['verdict'], 'safe')
                self.assertIsNone(packet['proof_input']['code'])
        for header, effect in (
            (b'if a[0] == 0 { _=a[1] }', '(fork '),
            (b'for i in 0..<len(a) {_=a[i]}', '(loop (indexed 0))'),
            (b'switch a[0] { case 0, 1: _=a[1] }', '(.touch 0 1)'),
        ):
            with self.subTest(header=header):
                packet = self.packet(prefix + header + b'}\n')
                self.assertIn(effect, packet['proof_input']['code'])

    def test_invalid_binding_offsets_and_specializations(self):
        case = proof.extract(base.RUST.resolve(), PROGRAM, function='relay')
        packet = self.packet(PROGRAM)
        data = packet['proof_input']
        start = case.identity['start']
        expected = next(x for x in data['function_bindings'] if x['start'] == start)
        pairs = expected['uses']
        self.assertGreater(len(pairs), 1)
        for records in ([], [expected]*2, [dict(expected, uses=[[True, 0]])],
                        [dict(expected, uses=[[pairs[0][0], len(PROGRAM)]])],
                        [dict(expected, uses=pairs[::-1])], [dict(expected, uses=pairs*2)]):
            with self.subTest(records=records):
                altered = dict(data, function_bindings=records)
                with self.assertRaises(proof.OutsideFloor):
                    proof.validate_function(PROGRAM, dict(packet, proof_input=altered),
                                            case.identity, case.term, case.entries)
        # The same body can have several type instances, but one resolution map.
        first = PROGRAM.index(b'fn(a: []$T)')
        self.assertEqual(sum(x['start'] == first for x in data['function_bindings']), 1)
        self.assertEqual({x['types']['T'] for x in data['checked_functions'] if x['start'] == first},
                         {'u8', 'int'})

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean')
    def test_kernel_rejects_unmodeled_source_even_without_the_adapters(self):
        # Run the independent grammar alone. A certificate may overapproximate
        # a range's trip count but may never drop the work computing its end.
        before = 'a ~:= make([]int, 4) or_panic; '
        omitted = [
            'if a[0] == a[1] {}', 'if x:=a[1]; a[0]==0 {}',
            'switch a[1] { case a[0]: return }',
            'switch x:=a[0]; a[1] { case 0: return }',
            'for i in 0..<a[0] { _=a[i] }', 'for i in 0..<len(a[1:]) { _=a[i] }',
            'if false { _=a[1] } else { a[0]=a[1] }',
            'if false { _=a[a[1]] }', 'defer {delete(a)}', 'delete(a[:])',
            '{ b:=a }; _=b[0]', '{ a:=a }; _=a[0]', 'b:=a; delete(b); unknown(a)',
            '_=a[0]; /* ignored? */ delete(a)', 'a[1]=1; trailing',
        ]
        lines = ['import ThorSource']
        for i, body in enumerate(omitted):
            raw = program(before + body)
            lines.append(f'def src{i} : List Nat := {list(raw)}')
            lines.append(f'example : ThorSource.translate src{i} = none := by decide +kernel')
            lines.append(f'example : ¬ ThorSource.Checked src{i} := '
                         f'(ThorSource.no_certificate_on_gap (by decide +kernel)).1')
        valid = program(before + 'for i in 0..<len(a) { _=a[i] }')
        lines.append(f'example : (ThorSource.translate {list(valid)}).isSome = true := by decide +kernel')
        with proof.kernel(proof.OWNERSHIP) as (lean, script):
            script.write_text('\n'.join(lines), encoding='utf-8')
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean')
    def test_source_program_scope_and_return(self):
        nested = program('a ~:= make([]int, 3) or_panic\n'
                         'switch a[1] { case 1: { b:=a[1:]; _=b[0] }; '
                         'case 2: b:=a[:]; _=b[1]; case: return }\n_=a[0]')
        named = (b'package main\n@(contract={.read(x), .return_view(x)})\ncut :: proc(x:[]$T) -> (y:[]T) { y=x[1:]; return\n}\n'
                 b'main :: proc(){ a ~:= make([]u8,3) or_panic; b:=cut(a); _=b[0] }\n')
        inputs = [VIEW.encode('ascii'), nested, named, named.replace(b'\n', b'\r\n')]
        cases = [proof.extract(base.RUST.resolve(), x, ownership=True) for x in inputs]
        self.assertEqual(cases[2].expanded, cases[3].expanded)
        self.assertNotEqual(cases[2].digest, cases[3].digest)
        text, answers = proof.prove_ownership(cases)
        self.assertEqual(answers, [True]*len(inputs))
        self.assertEqual(text.count('theorem checkedSource'), len(inputs))
        self.assertNotIn('native_decide', text)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean')
    def test_agreement_between_adapters_is_not_sufficient(self):
        raw = program('a:=make([]int,2) or_panic; b:=make([]int,2) or_panic; '
                      'delete(a); _=b[0]; delete(b)')
        correct = proof.extract(base.RUST.resolve(), raw, ownership=True)
        wrong = raw.replace(b'_=b[0]', b'_=a[0]')
        # Simulate two adapters agreeing on a safe term for different source.
        # Even recomputing the digest cannot make the kernel equality hold.
        verdict = deepcopy(correct.verdict)
        verdict['proof_input']['sha256'] = digest(wrong)
        case = replace(correct, raw=wrong, digest=digest(wrong), verdict=verdict)
        self.assertEqual(case.expanded, case.verdict['proof_input']['code'])
        with self.assertRaisesRegex(RuntimeError, 'decide|translation'):
            proof.prove_ownership([case])
        with self.assertRaisesRegex(proof.OutsideFloor, 'bytes changed'):
            proof.source_bytes(replace(correct, raw=wrong), 0)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean')
    def test_graph_must_describe_the_selected_source(self):
        # All altered graphs below would pass the abstract access/cleanup
        # check on their own. No altered source is compiled or executed.
        source = (b'package main\nf :: fn(a,b: []int) -> int { x ~:= make([]int,2); '
                  b'x[0]=a[0]; if b[0]>0 { return x[0] }; return b[1] }\nmain :: proc() {}')
        case = proof.extract(base.RUST.resolve(), source, function='f')
        entry, = case.entries
        start, end, uses = case.records[0]
        bad = [replace(case, records=((start, end, uses[1:]),)),
               replace(case, records=((start, end+1, uses),)),
               replace(case, records=((start, end, ((uses[0][0], uses[-1][1]), *uses[1:])),))]
        for changed in (entry.term.replace('(.input 0)', '(.input 1)'),
                        entry.term.replace(' true ', ' false ')):
            self.assertNotEqual(changed, entry.term)
            bad.append(replace(case, entries=(replace(entry, term=changed),)))
        other = source.replace(b'x ~:=', b'x  :=')
        bad.append(replace(case, raw=other, digest=digest(other)))
        chain = proof.extract(base.RUST.resolve(), SCALARS, function='chain')
        # Removing an otherwise well-formed nested call must not leave a proof.
        no_calls = replace(chain.entries[0], term='(.path (.block .done .done) .scalar)')
        dropped = replace(chain, entries=(no_calls, *chain.entries[1:]))
        # Both specializations have the same arity and slice shape. Switching
        # their calls preserves the graph's ownership topology but is wrong.
        mixed_source = b'''package main
first :: fn(xs: []$T) -> T { xs[0] }
both :: fn(a:[]int,b:[]u8)->int { _=first(b); first(a) }
main :: proc(){ x:=[]int{1}; y:=[]u8{2}; _=both(x,y) }
'''
        mixed = proof.extract(base.RUST.resolve(), mixed_source, function='both')
        caller, left, right = mixed.entries
        self.assertNotEqual(left.key, right.key)
        swapped = caller.term.replace('.byte', '.tmp').replace('.word', '.byte').replace('.tmp', '.word')
        self.assertNotEqual(swapped, caller.term)
        crossed = replace(mixed, entries=(replace(caller, term=swapped), left, right))
        text, ok = proof.prove_functions([case, *bad, chain, dropped, mixed, crossed])
        self.assertEqual(ok, [True, *([False]*len(bad)), True, False, True, False])
        self.assertEqual(text.count('theorem fromFn'), 3)
        self.assertEqual(text.count('theorem resolved'), 3)
