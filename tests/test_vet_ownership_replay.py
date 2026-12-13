"""Ownership certificates recheck the source and use the kernel for positive claims."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from tests import test_rust_compiler as base
from tools import check_vet_source as proof

VIEW = """package main

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []int) -> []int {
    return xs[1:]
}

main :: proc() {
    a ~:= make([]int, 4) or_panic
    b := tail(a)
    for i in 0..<len(b) { _ = b[i] }
    if b[0] == 0 { return }
    _ = a[2]
}
"""
OWN = (VIEW.replace('.return_view(xs)', '.return_owned')
       .replace('return xs[1:]', '_ = xs[0]; return make([]int, 4) or_panic')
       .replace('b := tail', 'b ~:= tail'))
ALLOC = 'a := make([]int, 4) or_panic; '
TWO = ALLOC + 'b := make([]int, 4) or_panic; '


def program(body):
    return 'package main\nmain :: proc() {\n' + body + '\n}\n'


def replay(text):
    return proof.extract(base.RUST.resolve(), text.encode('ascii'), ownership=True)


class OwnershipReplay(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)

    def test_match_resolved_contract_and_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, 'main.thor')
            path.write_text(VIEW)
            data = subprocess.check_output([base.RUST.resolve(), 'ast', str(path)], cwd=tmp)
        packet = json.loads(data)
        raw = VIEW.encode('ascii')
        case = replay(VIEW)
        self.assertIn('(callView ', case.expanded)
        owner = replay(OWN)
        self.assertIn('(callOwner ', owner.expanded)
        for field, value in (
                ('code', case.expanded.replace('callView ', 'callOwner ')),
                ('code', case.expanded.replace('callView ', 'call ')),
                ('code', case.expanded.replace('indexed 1', 'indexed 0')),
                ('sha256', '0' * 64), ('decision', [True, True, True, False]),
                ('decision', [True, False, 1, False]), ('decision', [False] * 4)):
            with self.subTest(field=field, value=value):
                verdict = deepcopy(case.verdict)
                verdict['proof_input'][field] = value
                with self.assertRaises(proof.OutsideFloor):
                    proof.validate(raw, packet, verdict, ownership=True)

    def test_outside_the_language_is_inconclusive(self):
        for text in (
            VIEW.replace('.read(xs)', '.write(xs)'),
            VIEW.replace('.read(xs)', '.consume(xs)'),
            VIEW.replace('return xs[1:]', 'xs[0]=1; return xs[1:]'),
            VIEW.replace('return xs[1:]', 'return tail(xs)'),
            VIEW.replace('main ::', '@(unused) main ::'),
            VIEW.replace('for i', '#no_bounds_check for i'),
            VIEW.replace('tail(a)', 'tail(a[:])'),
            VIEW.replace('tail(a)', 'other(a)'),
            VIEW.replace('for i in 0..<len(b) { _ = b[i] }', 'defer {delete(a)}'),
            program(ALLOC + 'if a[0]==0 {return}; '*6 + 'delete(a)'),
        ):
            with self.subTest(text=text), self.assertRaises(proof.OutsideFloor):
                replay(text)
        with self.assertRaises(proof.OutsideFloor):
            proof.extract(base.RUST.resolve(), VIEW.encode())
        with self.assertRaises(proof.OutsideFloor):
            proof.extract(base.RUST.resolve(), VIEW.encode(), function='tail', ownership=True)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean 4')
    def test_joint_kernel_proof_controls(self):
        cases = [
            (VIEW, True), (OWN, True),
            (VIEW.replace('xs: []int) -> []int', 'xs: []$T) -> []T'), True),
            (VIEW.replace('xs: []int) -> []int', 'xs: []$T) -> []T').replace('[]int', '[]u8'), True),
            (VIEW.replace('main ::', 'via :: proc(y:[]int) -> []int {return tail(y)}\nmain ::')
                 .replace('b := tail', 'b := via'), True),
            (program(TWO + 'defer delete(a); delete(a); a=b'), True),
            (program(TWO + 'if b[0]==0 {delete(a); a=b} else {delete(b)}; _=a[1]; delete(a)'), True),
            (program(ALLOC + 'defer delete(a); if a[0]==0 {return}; _=a[1]'), True),
            (program(ALLOC + 'if a[0]==0 {return}; defer delete(a)'), False),
            (program(ALLOC + 'b:=a; delete(a); a=make([]int, 2) or_panic; _=b[1]; delete(a)'), False),
            (program(ALLOC + 'b:=a; defer delete(b); delete(a)'), False),
            (program(ALLOC + '_=a[0]'), False),
            (program(ALLOC + 'b:=a[:]; delete(b)'), False),
            (program(ALLOC + 'for i in 0..<4 {delete(a)}'), False),
        ]
        batch = [replay(text) for text, _ in cases]
        # A fabricated positive analyzer decision cannot certify a stale alias.
        stale = deepcopy(batch[9])
        stale.verdict['verdict'] = 'safe'
        stale.verdict['proof_input']['decision'] = [True, False, True, False]
        batch.append(stale)
        for bits in ([False, False, True, False], [True, True, False, False],
                     [True, False, False, False]):
            uncertain = deepcopy(batch[0])
            uncertain.verdict['proof_input']['decision'] = bits
            batch.append(uncertain)
        text, answers = proof.prove_ownership(batch)
        self.assertEqual(answers, [expected for _, expected in cases] + [False] * 4)
        for i, case in enumerate(batch):
            self.assertIn(case.digest, text)
            self.assertEqual(f'theorem ownership{i} :' in text, answers[i])
        self.assertNotIn('native_decide', text)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean 4')
    def test_cli_certificate_replay_and_tamper(self):
        with tempfile.TemporaryDirectory() as tmp:
            path, cert = Path(tmp, 'main.thor'), Path(tmp, 'ownership.lean')
            path.write_text(VIEW)
            cmd = [sys.executable, str(base.ROOT/'tools/check_vet_source.py'),
                   str(path), '--compiler', str(base.RUST.resolve()), '--ownership']
            def run(flag):
                return subprocess.run([*cmd, flag, str(cert)], cwd=tmp, capture_output=True,
                                      text=True, timeout=360)
            created = run('--certificate')
            self.assertEqual(created.returncode, 0, created)
            checked = run('--verify')
            self.assertEqual(checked.returncode, 0, checked)
            cert.write_text(cert.read_text() + '\n-- altered\n')
            altered = run('--verify')
            self.assertNotEqual(altered.returncode, 0, altered)
            self.assertIn('differs from fresh replay', altered.stderr)
            cert.unlink()
            path.write_text(program(ALLOC + '_=a[0]'))
            inconclusive = run('--certificate')
            self.assertEqual(inconclusive.returncode, 1, inconclusive)
            self.assertFalse(cert.exists())
