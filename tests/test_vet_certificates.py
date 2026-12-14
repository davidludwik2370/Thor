"""Proof input is untrusted. Bind it to independently parsed code and its source."""
import json
import os
import shutil
import subprocess
import sys
import unittest

from tests import test_rust_compiler as base
from tests import test_vet_capabilities as guide
from tools import check_vet_source as proof
from tools import check_vet_proof as model


class Certificates(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean to check generated tables')
    def test_kernel_dependencies_and_tables(self):
        run = subprocess.run([sys.executable, str(base.ROOT/'tools/check_vet_proof.py')],
                             capture_output=True, text=True, timeout=240)
        self.assertEqual(run.returncode, 0, run.stdout+run.stderr)
        self.assertIn('All four generated Rust tables match', run.stdout)
        self.assertIn('Generated Odin guards match', run.stdout)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean for ownership comparisons')
    def test_normalized_loans_and_deferred_cleanup(self):
        model.check_ownership(base.RUST.resolve())
        model.check_cleanup(base.RUST.resolve())
        model.check_composition(base.RUST.resolve())

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean for worker comparisons')
    def test_worker_projections_and_pending_jobs(self):
        model.check_workers(base.RUST.resolve())

    def test_project_evidence_and_tampering(self):
        raw = guide.example('stable-loop').encode('ascii')
        self.source.write_bytes(raw)
        plain = self.invoke('rust', 'vet', ['-json-errors'])
        self.assertEqual(plain.returncode, 0, plain.stderr)
        self.assertNotIn('proof_input', json.loads(plain.stderr)['memory_safety'])
        ast = self.invoke('rust', 'ast', [])
        self.assertEqual(ast.returncode, 0, ast.stderr)
        tree = json.loads(ast.stdout)
        case = proof.extract(base.RUST.resolve(), raw)
        data = case.verdict['proof_input']
        self.assertEqual(data['decision'], [True, False, False, True])
        self.assertIn('(call ', case.expanded)
        self.assertIn('(borrow ', case.term)
        for edit in (dict(sha256='0'*64), dict(code='done'), dict(version=0), dict(version=True),
                     dict(code=data['code'].replace('indexed 1', 'indexed 0')),
                     dict(decision=[True, False, False, False]),
                     dict(decision=[True, True, True, False]),
                     dict(decision=[1, False, False, True])):
            with self.subTest(edit=edit):
                packet = dict(case.verdict, proof_input=dict(data, **edit))
                with self.assertRaises(proof.OutsideFloor):
                    proof.validate(raw, tree, packet)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean for kernel replay')
    def test_saved_certificate_is_bound_to_source_and_cannot_be_overwritten(self):
        self.source.write_text(guide.example('stable-loop'), encoding='ascii')
        out = self.app / 'Replay.lean'
        command = [sys.executable, str(base.ROOT/'tools/check_vet_source.py'), str(self.source),
                   '--require-clean', '--compiler', str(base.RUST)]
        def check(flag, status):
            run = subprocess.run([*command, flag, str(out)], capture_output=True, text=True, timeout=200)
            self.assertEqual(run.returncode, status, run.stdout+run.stderr)
        check('--certificate', 0)
        original = out.read_bytes()
        check('--verify', 0)
        self.source.write_bytes(self.source.read_bytes()+b'\n')
        check('--verify', 2)
        check('--certificate', 2)
        self.assertEqual(out.read_bytes(), original)
