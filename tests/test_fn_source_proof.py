"""Compare independent source readers using checked examples and altered witnesses."""
from dataclasses import replace
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path
import shutil
import unittest

from tests import test_rust_compiler as base
from tests.test_fn_composition import PROGRAM
from tools import check_vet_source as proof
from tools.fn_certificate import Function


CLOSED = b'''package main
Reader :: fn([]int) -> int
first :: fn(a: []int) -> int { a[0] }
other :: fn(a: []int) -> int { a[1] }
apply :: fn(cb: Reader, a: []int) -> int { cb(a) }
main :: proc(){ x:=[]int{2,3}; _=apply(first,x); _=apply(other,x); _=apply(first,x) }
'''


def source(case, raw):
    # Rehash changed bytes to test the independent reader, beyond the digest guard.
    return replace(case, raw=raw, digest=hashlib.sha256(raw).hexdigest())


class SourceProof(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)

    def case(self, raw, label='f', **opts):
        return proof.extract(base.RUST.resolve(), raw, function=label, **opts)

    def check(self, good, bad):
        if not shutil.which('lean'):
            self.skipTest('Lean unavailable')
        text, statuses = proof.prove_functions(good + bad)
        self.assertEqual(statuses, [True]*len(good) + [False]*len(bad))
        return text

    def test_documented_replays(self):
        guide = (base.ROOT/'docs/validation/vet-checked-functions.md').read_text(encoding='utf-8')
        direct, leaf = re.findall(r'^```thor\n(.*?)^```$', guide, re.M | re.S)[2:4]
        inferred = self.case(direct.encode('ascii'), 'apply', infer_callbacks=True)
        lowered = self.case(leaf.encode('ascii'), check_odin=True)
        cert = self.check([inferred, lowered], [])
        self.assertIn('theorem targets0', cert)
        self.assertIn('theorem promoted1', cert)

    def test_closed_targets(self):
        closed = self.case(CLOSED, 'apply', infer_callbacks=True)
        generic = self.case(PROGRAM, 'apply', types={'T':'int'}, callbacks={'cb':['first']})
        partial = self.case(CLOSED, 'apply', callbacks={'cb':['first']})
        self.assertEqual(len(closed.entries), 3)
        cert = self.check([closed, generic, partial], [
            replace(partial, inferred=True),
            source(closed, CLOSED.replace(b'apply(other,x)', b'apply(first,x)')),
            source(closed, CLOSED.replace(b'fn([]int)', b'fn(  int)')),
            source(generic, PROGRAM.replace(b'fn([]T)->T', b'fn(  T)->T')),
            source(generic, PROGRAM.replace(b'a: []$T,', b'a: [] T,')),
        ])
        self.assertIn('theorem targets0', cert)

    def test_inference_refuses_opaque_targets(self):
        for raw in [CLOSED.replace(b'_=apply(other,x)', b'a:=other; _=apply(a,x)'),
                    CLOSED.replace(b'_=apply(other,x)', b'_=apply'),
                    CLOSED.replace(b'apply(first,x)', b'apply(first,x[:])'),
                    CLOSED.replace(b'_=apply(other,x)', b'_=first(x)')]:
            with self.subTest(raw=raw), self.assertRaises(proof.OutsideFloor):
                self.case(raw, 'apply', infer_callbacks=True)

    def test_inference_preserves_target_sets_per_position(self):
        raw = (CLOSED.replace(b'cb: Reader, a: []int', b'cb: Reader, a: []int, extra: Reader')
               .replace(b'cb(a)', b'extra(a)')
               .replace(b'apply(first,x)', b'apply(first,x,other)')
               .replace(b'apply(other,x)', b'apply(first,x,first)'))
        case = self.case(raw, 'apply', infer_callbacks=True)
        # Keep both the global set and the count of each target unchanged.
        # Even the unused first callback has to match its declared choices.
        swapped = raw.replace(b'apply(first,x,other)', b'apply(other,x,first)')
        self.check([case], [source(case, swapped)])

    def test_stable_loops_tail_recursion_and_named_results(self):
        copy = self.case(fn('out:=make([]int,3); for i in 0..<len(a) { out[i]=a[i] }; '
                            'result=out; return', result='(result:[]int)'))
        read = self.case(fn('for i in 0..<len(a) { _=a[i] }; return 1'))
        named = self.case(fn('if a[0]>0 { r=a[1]; return }; r=0; return', result='(r:int)'))
        tail = self.case(fn('if n>0 { return f(a,n-1) }; return a[0]', count=True))
        self.check([copy, read, named, tail], [
            source(tail, tail.raw.replace(b'n-1', b'n+1')),
            source(read, read.raw.replace(b'a[i]', b'a[1]')),
            source(named, named.raw.replace(b'r=0', b'_=0')),
            altered(copy, '(.owned 0) true', '(.input 0) true'),
            altered(tail, '.block (.use (.input 0) false .done)', '.block .done')])

    def test_changing_loop_state_and_recursive_arguments_declined(self):
        for raw in [fn('for i in 0..<len(a) { return a[i] }; return 0'),
                    fn('for i in 0..<len(a) { _=a[i]; _=a[0] }; return 0'),
                    fn('if n>0 { return f(a[1:],n-1) }; return a[0]', count=True),
                    fn('if n>0 { return f(a,n+1) }; return a[0]', count=True),
                    fn('r=0; r=a[0]; return', result='(r:int)')]:
            with self.subTest(raw=raw), self.assertRaises(proof.OutsideFloor):
                self.case(raw)


def altered(case, old, new):
    root, *others = case.entries
    if old not in root.term:
        raise ValueError('mutation did not match')
    return replace(case, entries=(replace(root, term=root.term.replace(old, new, 1)), *others))


def fn(body, result='int', count=False):
    param, arg = (',n:int', ',2') if count else ('', '')
    return ('package main\nf :: fn(a:[]int'+param+')->'+result+' { '+body+' }\n'
            'main :: proc(){ x:=[]int{1,2,3}; _=f(x'+arg+') }\n').encode()


class Storage(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    case = SourceProof.case
    check = SourceProof.check

    def test_collections(self):
        dynamic = self.case(fn('xs:=make([dynamic]int,0,2); append(&xs,a[0]); '
                               'append(&xs,2); x:=xs[0]; delete(xs); return x'))
        nested = self.case(fn('rows:=make([][]int,2); rows[0]=make([]int,1); '
                              'r:=rows[0]; r[0]=a[0]; x:=rows[0][0]; '
                              'delete(rows[0]); delete(rows); return x'))
        string = self.case(b'package main\nf :: fn(x:string)->u8 { x[0] }\n'
                           b'main :: proc(){ _=f("Thor") }')
        self.check([dynamic, nested, string], [
            altered(dynamic, '.free (.owned 1)', '.free (.owned 0)'),
            altered(dynamic, '.use (.owned 2) false', '.use (.owned 1) false'),
            altered(nested, '.free (.owned 1)', '.free (.owned 0)'),
            source(nested, nested.raw.replace(b'rows[0][0]', b'rows[1][0]')),
            source(string, string.raw.replace(b'string', b'[]u8  '))])

    def test_model_rejects_stale_generations_without_source_comparison(self):
        controls = []
        with tempfile.TemporaryDirectory() as d:
            main = Path(d, 'main.thor')
            for body in (
                'x:=make([dynamic]int,1,1); a1:=x[:]; append(&x,1); y:=a1[0]; delete(x); return y',
                'x:=make([dynamic]int,1,1); defer delete(x); append(&x,1); return 0',
                'x:=make([][]int,1); x[0]=make([]int,1); delete(x[0]); y:=x[0][0]; delete(x); return y',
                'x:=make([][]int,1); x[0]=make([]int,1); x[0]=make([]int,1); delete(x[0]); delete(x); return 1',
                'x:=make([][]int,1); x[0]=make([]int,1); y:=x; delete(y); delete(x[0]); return 0',
            ):
                raw = fn(body)
                main.write_bytes(raw)
                ast = subprocess.run([base.RUST.resolve(), 'ast', main], capture_output=True,
                                     cwd=d, check=True)
                reader = Function(raw, json.loads(ast.stdout))
                term = reader.normalize('f')
                controls.append(proof.CheckedFn(reader.identity, term, '0'*64))
        self.check([], controls)

    def test_logical_map_owner(self):
        raw = b'package main\nmain :: proc(){ x:=make(map[int]int); x[5]=1; _=x[9]; delete(x) }'
        case = proof.extract(base.RUST.resolve(), raw, ownership=True)
        self.assertEqual(case.expanded.count('.touch 0 0'), 2)
        for mod in [b'y:=x; _=y[5]', b'x=make(map[int]int)']:
            with self.subTest(mod=mod), self.assertRaises(proof.OutsideFloor):
                proof.extract(base.RUST.resolve(), raw.replace(b'_=x[9]', mod), ownership=True)
        if shutil.which('lean'):
            _, answers = proof.prove_ownership([case])
            self.assertEqual(answers, [True])


class Lowering(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)

    def lower(self, text):
        return proof.extract(base.RUST.resolve(), text.encode(), ownership=True, check_odin=True)

    def test_actual_odin_and_changed_cleanup(self):
        from tests.test_vet_ownership_replay import VIEW, OWN, program
        first = self.lower(VIEW)
        second = self.lower(OWN)
        plain = self.lower(program('a:=make([]int, 2) or_panic; defer delete(a); _=a[1]'))
        simple = self.lower(program('x:=make(map[int]int); x[5]=1; _=x[9]; delete(x)'))
        self.assertEqual(first.emitted, self.lower(VIEW).emitted)
        good = [first, second, plain, simple]
        bad = []
        for case, old, new in [(first, b'cleanup(&a,', b'cleanup(&b,'),
                               (first, b'context.allocator', b'context.temp_allocator'),
                               (second, b'cleanup(&b,', b'cleanup(&a,'),
                               (plain, b'defer delete(a)', b'delete(a)'),
                               (plain, b'__make([]int, 2)', b'__make([]int, 1)'),
                               (simple, b'delete(x)', b'')]:
            self.assertIn(old, case.emitted)
            bad.append(replace(case, emitted=case.emitted.replace(old,new,1)))
        if shutil.which('lean'):
            cert, checks = proof.prove_ownership(good+bad)
            self.assertEqual(checks, [True]*len(good) + [False]*len(bad))
            self.assertEqual(cert.count('theorem preserved'), len(good))

    def test_explicit_transfer_and_release(self):
        forward = self.lower(HANDOFF)
        deferred = self.lower(HANDOFF.replace('release(b)', 'defer release(b)'))
        inner = self.lower(HANDOFF.replace('delete(data)', 'defer delete(data)'))
        chain = self.lower(HANDOFF.replace('b:=forward(a)', 'tmp:=forward(a); b:=forward(tmp)'))
        self.assertIn('(transfer 1 0)', forward.expanded)
        self.assertIn('(unwind 1 done)', deferred.expanded)
        for bad in [HANDOFF.replace('release(b)', 'release(a)'),
                    HANDOFF.replace('b:=forward(a)', 'old:=a; b:=forward(a)').replace('b[0]', 'old[0]'),
                    HANDOFF.replace('a:=make', 'a ~:= make'),
                    HANDOFF.replace('delete(data)', '_=data[0]'),
                    HANDOFF.replace('return data', 'return data[1:]')]:
            with self.subTest(source=bad), self.assertRaises(proof.OutsideFloor):
                self.lower(bad)
        if shutil.which('lean'):
            _, passed = proof.prove_ownership([forward, deferred, inner, chain,
                replace(forward, emitted=forward.emitted.replace(b'return data', b'return data[:]')),
                replace(forward, emitted=forward.emitted.replace(b'delete(data)', b'_=data[0]'))])
            self.assertEqual(passed, [True]*4+[False,False])

    def test_independent_flow_retires_old_aliases(self):
        # Exercise ownership in isolation as well as compiler rejection. No
        # invalid example is run, nor does it depend on a production verdict.
        if not shutil.which('lean'):
            self.skipTest('Lean unavailable')
        with proof.kernel(proof.OWNERSHIP) as (lean, script):
            text = 'import VetReplay\nopen VetReplay VetReplay.Program\n'
            for j, src in enumerate(['(act (.copy 1 0))', '(act (.slice 1 0 0 none))']):
                text += (f'def use{j} (slot : Nat) := seq (act (.make 0 2)) (seq {src} '
                         '(seq (transfer 2 0) (seq (act (.touch slot 0)) (act (.free 2)))))\n')
                for slot in range(3):
                    text += (f'example : checks (use{j} {slot}) = '
                             f'{"true" if slot == 2 else "false"} := by decide +kernel\n')
            text += ('example : checks (seq (act (.make 0 2)) (seq (act (.slice 1 0 0 none)) '
                     '(seq (transfer 2 1) (act (.free 2))))) = false := by decide +kernel\n')
            script.write_text(text)
            lean(str(script))


HANDOFF = """package main
@(contract={.take(data), .return_owned})
forward :: proc(data:[]int) -> []int { return data }
@(contract={.consume(data)})
release :: proc(data:[]int) { delete(data) }
main :: proc() {
    a:=make([]int,2) or_panic
    b:=forward(a)
    _=b[0]
    release(b)
}
"""


LEAF = b"""package main
f :: fn(a:[]int)->[]int { t~:=make([]int,2); t[0]=a[0]; x:=make([]int,1); x[0]=t[0]; return x }
main::proc(){a:=[]int{1}; x:=f(a); delete(x)}
"""


class Promotion(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    check = SourceProof.check

    def test_scratch_and_result(self):
        from tools.odin_certificate import pure
        case = proof.extract(base.RUST.resolve(), LEAF, function='f', check_odin=True)
        self.assertIn(b'return x', case.emitted)
        with tempfile.TemporaryDirectory() as d:
            main = Path(d, 'main.thor')
            main.write_bytes(LEAF)
            emitted = subprocess.run([base.RUST.resolve(), 'transpile', main], capture_output=True,
                                     text=True, cwd=d, check=True)
            odin = Path(emitted.stdout.strip()).read_text()
            for before, after in [('scratch_destroy', 'scratch_init'), ('.promote(', '.copy('),
                                  ('slot_0_value,#procedure', 'other,#procedure')]:
                self.assertIn(before, odin)
                with self.subTest(before=before), self.assertRaises(proof.OutsideFloor):
                    pure(odin.replace(before, after), 'f', case.identity['start'])
        text = self.check([case], [replace(case, emitted=case.emitted.replace(b'return x', b'return t')),
                                  replace(case, emitted=case.emitted.replace(b'cleanup(&t', b'cleanup(&x'))])
        self.assertIn('theorem promoted0', text)


COMBINED = HANDOFF.split('main ::')[0] + """
copy_rows :: fn(a:[]int)->(r:[]int) {
    b:=make([]int,3)
    for i in 0..<len(a) { b[i]=a[i] }
    r=b
    return
}
read :: fn(a:[]int,n:int)->int {
    if n>0 { return read(a,n-1) }
    return a[0]
}
main :: proc() {
    a:=[]int{7,8,9}
    b:=copy_rows(a)
    moved:=forward(b)
    defer release(moved)
    n:=read(moved,7)
    if n!=7 || moved[2]!=9 { panic("transfer") }
}
"""

COLLECTIONS = """package main
pick :: fn(a:string)->u8 { a[0] }
stage :: fn(a:[]int)->int {
    xs:=make([dynamic]int,0,2)
    append(&xs,a[0])
    y:=xs[0]
    delete(xs)
    rows:=make([][]int,1)
    rows[0]=make([]int,1)
    r:=rows[0]
    r[0]=y
    x:=rows[0][0]
    delete(rows[0])
    delete(rows)
    return x
}
main :: proc() {
    a:=[]int{7,8,9}
    s:=stage(a)
    b0:=pick("Thor")
    m:=make(map[int]int)
    m[5]=s
    got:=m[5]
    delete(m)
    if got!=7 || b0!=84 { panic("collections") }
}
"""


class Native(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def test_checked_and_unchecked_positive_controls(self):
        for code in (COMBINED, COLLECTIONS):
            self.source.write_text(code)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(flags=flags, program=code[:40]):
                    run = self.invoke('rust', 'run', flags)
                    self.assertEqual(run.returncode, 0, run.stdout+run.stderr)

    def test_explicit_caller_checks_checked_fn_arguments(self):
        for old, new, reason, site in [
            ('n:=read(moved,7)', 'n:=read(b,7)', 'requires a live owner', 'read(b,7)'),
            ('defer release(moved)', 'release(moved)', 'requires a live owner', 'read(moved,7)'),
            ('b:=copy_rows(a)', 'b:=copy_rows(a); delete(b)', 'requires a live owner', 'forward(b)'),
            ('defer release(moved)', '', 'needs cleanup or transfer', 'forward(b)'),
            ('defer release(moved)', 'defer release(moved); defer release(moved)',
             'requires a live whole owner', 'release(moved)'),
        ]:
            self.source.write_text(COMBINED.replace(old, new))
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(new=new, flags=flags):
                    run = self.invoke('rust', 'build', flags)
                    self.assertEqual(run.returncode, 1, run.stdout+run.stderr)
                    self.assertIn('contract:', run.stderr)
                    self.assertIn(reason, run.stderr)
                    self.assertIn(site, run.stderr)

    def test_no_caller_proof_from_an_invalid_or_unsupported_fn(self):
        # The caller's gap must not swallow the actual error in the callee.
        bad = COMBINED.replace('return a[0]', 'delete(a); return a[0]')
        line = next(i for i, s in enumerate(bad.splitlines(), 1) if 'delete(a)' in s)
        self.source.write_text(bad)
        for command in ('check', 'build', 'vet'):
            with self.subTest(command=command):
                run = self.invoke('rust', command, ['-json-errors'])
                self.assertEqual(run.returncode, 1, run.stderr)
                errors = json.loads(run.stderr)['errors']
                self.assertTrue(any(e['msgs'][0].startswith('contract:') for e in errors), errors)
                self.assertTrue(any(e.get('code') == 'thor/fn-safety' and
                                    e['pos']['line'] == line and 'released' in e['msgs'][0]
                                    for e in errors), errors)

        # Default arguments are outside this direct-call translation, even
        # when every use happens to supply the argument explicitly.
        self.source.write_text(COMBINED.replace('n:int)->int', 'n:int=3)->int'))
        run = self.invoke('rust', 'check')
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn('Cannot reuse this fn proof', run.stderr)
