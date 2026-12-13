"""Replay checked fn effects. Rejected controls are analyzed only."""
import json
import re
import shutil
import subprocess
import sys
import unittest

from tests import test_rust_compiler as base
from tools import check_vet_source as proof
from tools.fn_certificate import Function


def source(body, result='int', params='a: []int'):
    return (f'package main\nf :: fn({params}) -> {result} {{ {body} }}\nmain :: proc() {{}}\n'
            .encode('ascii'))


class Functions(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def normalize(self, raw):
        self.source.write_bytes(raw)
        ast = self.invoke('rust', 'ast', [])
        self.assertEqual(ast.returncode, 0, ast.stderr)
        reader = Function(raw, json.loads(ast.stdout))
        term = reader.normalize('f')
        return proof.CheckedFn(reader.identity, term, '0'*64)

    def test_bounds_of_source_adapter(self):
        for raw in (source('a[0]+1'), source('a[0]', params='a: [3]int'),
                    source('a[0]', params='a: []$T'), source('a[0]').replace(b'fn(', b'proc('),
                    source('v:=a; v=a; return v[0]'), source('a[0]', params='a: []int, n: ^int'),
                    source('x:=make([]int,0); delete(x); return 0'),
                    source('for x in a { return x }; return 0'),
                    source('if a[0]==0 { _=a[1] }; '*6+'return 0'),
                    source('a[0]')+b'delete :: proc() {}\n'):
            with self.subTest(raw=raw), self.assertRaises(proof.OutsideFloor):
                proof.extract(base.RUST.resolve(), raw, function='f')

    def test_nonmember_cli(self):
        self.source.write_bytes(source('a[0]+1'))
        run = subprocess.run([sys.executable, str(base.ROOT/'tools/check_vet_source.py'),
                              str(self.source), '--fn', 'f', '--compiler', str(base.RUST)],
                             capture_output=True, text=True, timeout=90)
        self.assertEqual(run.returncode, 2)
        self.assertIn('expected scalar', run.stderr)
        self.assertNotIn('Traceback', run.stderr)

    def test_guide_and_checked_identity(self):
        doc = (base.ROOT/'docs/validation/vet-checked-functions.md').read_text(encoding='utf-8')
        raw = re.search(r'^```thor\n(.*?)^```$', doc, re.M | re.S)[1].encode('ascii')
        case = proof.extract(base.RUST.resolve(), raw, function='choose_copy')
        self.assertIn('.later (.owned 0)', case.term)
        self.assertIn('.give (.owned 1)', case.term)
        ident = case.identity
        self.assertTrue(raw[ident['start']:ident['end']].startswith(b'fn('))
        self.assertIn('.input 1', case.term)
        for entries in ([], [ident, ident], [dict(ident, name='main')],
                        [dict(ident, start=ident['start']+1)], [dict(ident, end=ident['end']-1)]):
            packet = dict(proof_input=dict(version=1, sha256=case.digest, checked_functions=entries))
            with self.subTest(entries=entries), self.assertRaises(proof.OutsideFloor):
                proof.validate_function(raw, packet, ident, case.term)
        if shutil.which('lean'):
            cert, status = proof.prove_functions([case])
            self.assertEqual(status, [True])
            self.assertIn(case.digest, cert)
            self.assertIn('graph_floor', cert)

    def test_grouped_parameter_names_and_nested_views(self):
        raw = source('v:=hint[1:]; w:=v[1:]; if x[0]>2 { return w[0] }; return y[0]',
                     params='hint,x: []int, y: []int')
        case = proof.extract(base.RUST.resolve(), raw, function='f')
        self.assertIn('(.part (.part (.input 0)))', case.term)
        self.assertIn('(.input 1)', case.term)
        self.assertIn('(.input 2)', case.term)

    def test_checked_functions_and_rejected_controls(self):
        examples = [
            source('if n>0 { return a[0] }; return n', params='a: []int, n: int'),
            source('a[0]'), source('v:=a[1:]; w:=v; return w[0]'),
            source('return make([]int,2)', '[]int'),
            source('x ~:= make([]int,1); x[0]=a[0]; x[0]'),
            source('x:=make([]int,2); defer delete(x); v:=x[1:]; v[0]=a[1]; v[0]'),
            source('x:=make([]int,2); y:=make([]int,3); if a[0]==1 {delete(x); return y}; '
                   'delete(y); return x', '[]int'),
            source('x:=make([]int,2); alias:=x; return alias', '[]int'),
            source('x:=make([]int,2); delete(x); return len(x)'),
            source('x:=make([]int,2); defer delete(x); if a[0]>0 {return x[0]}; return a[1]'),
            source('if a[0]==0 {return 0} else {return a[0]}'),
            source('t:=make([]int,4); defer delete(t); x:=make([]int,1); '
                   'if a[0]>0 { x[0]=b[0]; return x }; x[0]=a[0]; return x', '[]int', 'a,b: []int'),
            source('x:=make([]u8,2); x[0]=a[0]; return x', '[]u8', 'a: []u8'),
            source('t ~:= make([]int,3); if a[0]>0 { x:=make([]int,2); defer delete(x); '
                   'return x[0] }; return t[1]'),
            source('x:=make([]int,2); if a[0]==1 {defer delete(x)} else {delete(x)}; return 1'),
            source('x:=make([]int,1); y ~:=make([]int,2); defer delete(x); return y[1]'),
        ]
        controls = [
            source('return a', '[]int'), source('v:=a[1:]; return v', '[]int'),
            source('v:=a; v[0]=2; return 1'),
            source('delete(a); return 0'),
            source('x:=make([]int,1); return 0'),
            source('x:=make([]int,1); delete(x); return x[0]'),
            source('x:=make([]int,1); v:=x[:]; delete(x); return v[0]'),
            source('x:=make([]int,1); y:=x; delete(y); return x', '[]int'),
            source('x:=make([]int,1); defer delete(x); delete(x); return 0'),
            source('x:=make([]int,1); defer delete(x); return x', '[]int'),
            source('x:=make([]int,2); if a[0]==0 {return 0}; delete(x); return 1'),
            source('x:=make([]int,2); if a[0]==0 {delete(x)}; return x', '[]int'),
            source('x:=make([]int,2); if a[0]==1 {defer delete(x)}; return x', '[]int'),
            source('x:=make([]int,2); if a[0]==1 {defer delete(x)}; return x[0]'),
            source('x ~:=make([]int,2); if a[0]==1 {return x}; return make([]int,1)', '[]int'),
        ]
        cases = []
        for raw in examples:
            with self.subTest(raw=raw):
                cases.append(proof.extract(base.RUST.resolve(), raw, function='f'))
        for raw in controls:
            with self.subTest(raw=raw):
                # Exercise Lean independently even when the compiler declines.
                cases.append(self.normalize(raw))
                checked = self.invoke('rust', 'check', ['-json-errors'])
                self.assertNotEqual(checked.returncode, 0, raw)
                self.assertGreater(json.loads(checked.stderr)['error_count'], 0)
                with self.assertRaises(proof.OutsideFloor):
                    proof.extract(base.RUST.resolve(), raw, function='f')
        self.assertEqual(len(cases), len(examples)+len(controls))
        if shutil.which('lean'):
            cert, answers = proof.prove_functions(cases)
            self.assertEqual(answers, [True]*len(examples)+[False]*len(controls))
            self.assertEqual(cert.count('theorem verified'), len(examples))
