"""Proof input is untrusted. Bind it to independently parsed code and its source."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from tests import test_rust_compiler as base
from tests import test_vet_capabilities as guide
from tools import check_vet_source as proof
from tools import check_vet_proof as model


class ProofAudit(unittest.TestCase):
    def test_clean_build_requires_imports_before_dependents(self):
        order = ['ThorSemanticArithmetic', 'ThorParsedPure', 'ThorSemanticEffects']
        paths = [model.MODEL.with_name(name + '.lean') for name in order]
        model.check_inventory(order, reversed(paths))
        with self.assertRaisesRegex(SystemExit, 'ThorSemanticEffects requires ThorParsedPure'):
            model.check_inventory([order[0], order[2], order[1]], paths)

    def test_inventory_rejects_unchecked_and_deleted_modules(self):
        first = model.MODEL
        extra = first.with_name('Extra.lean')
        for paths in ([], [first, extra]):
            with self.subTest(paths=paths), self.assertRaisesRegex(SystemExit, 'inventory mismatch'):
                model.check_inventory(['VetAccess'], paths)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean to check dependencies')
    def test_unlisted_assumption_in_an_unrelated_namespace_is_rejected(self):
        with proof.kernel(()) as (run, script):
            source = script.with_name('Control.lean')
            source.write_text('import Std\nnamespace Other\n'
                              'theorem valid : True := True.intro\n'
                              'axiom unproved : False\nend Other\n')
            run('--root='+str(source.parent), '-o', str(source.with_suffix('.olean')), str(source))
            script.write_text(model.audit_script(['Control'], ['Other.valid']))
            with self.assertRaisesRegex(RuntimeError, 'depends on Other.unproved'):
                run(str(script))

    def test_open_and_fault_are_not_interchangeable(self):
        for expected, actual in [('unsafe', 'undetermined'), ('undetermined', 'unsafe')]:
            cases = '\n'.join(f'{expected}\tplan{i}' for i in range(40))
            sample = mock.Mock(verdict={'verdict': actual})
            with self.subTest(actual=actual), mock.patch.object(model, 'lean', return_value=cases), \
                    mock.patch.object(proof, 'extract', return_value=sample), \
                    self.assertRaisesRegex(SystemExit, f'predicted={expected}, vet={actual}'):
                model.check_programs(None)

    def test_unrelated_diagnostic_does_not_confirm_rejection(self):
        program = 'use(x)\ncleanup(x)\n'
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp, 'main.thor')
            pos = dict(file=str(source), line=1, offset=4, end_offset=5)
            correct = dict(type='error', pos=pos, msgs=['contract: needs live owner'])
            for status, issue in (
                (2, correct),
                (1, dict(correct, pos=dict(pos, line=2, offset=15, end_offset=16))),
                (1, dict(correct, pos=dict(pos, offset=0, end_offset=3))),
                (1, dict(correct, msgs=['contract: different issue', 'needs live owner'])),
                (1, dict(correct, type='info')),
            ):
                packet = json.dumps({'errors': [issue, correct]})
                result = subprocess.CompletedProcess([], status, '', packet)
                with self.subTest(issue=issue, status=status), mock.patch.object(
                    model.subprocess, 'run', return_value=result
                ), self.assertRaises(SystemExit):
                    model.check_contract('thor', source, program, 'test false', 'use(x)',
                                         reason=('live owner',), highlight='x')


class Certificates(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean to check generated tables')
    def test_kernel_dependencies_and_tables(self):
        # This is a clean, serial rebuild of the entire proof inventory.
        # Allow for its size in addition to the final audit and table checks.
        # The kernel still enforces its own deadline for each invocation.
        models = sum(1 for _ in (base.ROOT / 'proofs').glob('*.lean'))
        with tempfile.TemporaryDirectory(prefix='thor-proof-audit-') as scratch:
            run = subprocess.run([sys.executable, str(base.ROOT/'tools/check_vet_proof.py')],
                                 env=dict(os.environ, TMPDIR=scratch, TEMP=scratch, TMP=scratch),
                                 capture_output=True, text=True, timeout=240 + 6 * models)
        self.assertEqual(run.returncode, 0, run.stdout+run.stderr)
        self.assertRegex(run.stdout, r'Audited \d+ declarations including \d+ theorems')
        self.assertIn('All four generated Rust tables match', run.stdout)
        self.assertIn('Generated Odin guards match', run.stdout)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean for exact verdict comparisons')
    def test_all_three_buffer_verdicts(self):
        model.check_programs(base.RUST.resolve())

    def test_cleanup_at_one_site_in_both_iteration_orders(self):
        for condition, missing in [('i == 0', 1), ('i == 1', 1), ('i < 2', 0), ('i < 0', 1)]:
            with self.subTest(condition=condition):
                self.source.write_text('''package main
main :: proc() {
    for i in 0..<2 {
        a := make([]int, 2) or_panic
        a[0] = i
        if '''+condition+''' { delete(a) }
    }
}
''', newline='')
                result = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified', '-json-errors'])
                self.assertEqual(result.returncode, 0, result.stderr)
                packet = json.loads(result.stderr)
                safety = packet['memory_safety']
                self.assertEqual(safety['verdict'], 'safe', packet)
                self.assertEqual(safety['leaks'], {'definite': 0, 'unverified': missing}, packet)
                self.assertEqual([(item['code'], item['pos']['line']) for item in packet['errors']],
                                 [('thor/leak-unknown', 4)] * missing)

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
