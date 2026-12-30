"""End-to-end checks for the release-only workers and program partitions."""
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from verification import replay_worker
from verification.practical import checks as ch, packing, validate, witness


class GeneratedGroups(unittest.TestCase):
    def test_exact_coverage_and_order(self):
        for name, module in validate.SUITES.items():
            def observations(jobs):
                rows = defaultdict(list)
                errors, other = Counter(), {}
                for j in jobs:
                    config = (j.command, j.profile, j.policy, tuple(j.flags))
                    case = j.case
                    if case.lines:
                        rows[config].extend(case.lines)
                    elif isinstance(case.error, ch.Locations):
                        # Compare every error relative to its own function,
                        # independent of the current size of its package.
                        source = case.source.splitlines()
                        errors[config, case.family, 'probes'] += j.units
                        for line, code, msg in case.error.expected:
                            start = max(k for k in range(line) if ' :: fn(flag:' in source[k])
                            errors[config, case.family, source[start], line-start, code, msg] += 1
                    else:
                        self.assertNotIn(j.label, other)
                        other[j.label] = j
                return rows, errors, other
            with self.subTest(suite=name):
                baseline = tuple(module.plan())
                large = tuple(packing.plan(name))
                self.assertLess(len(large), len(baseline))
                self.assertEqual(observations(large), observations(baseline))
                ch.identify(large)

    def test_reduction_reconstructs_each_batch_and_single_observation(self):
        for suite, label in [
                ('differential','pack-thor-48/transpile/unchecked/required'),
                ('differential','pack-odin-0/odin/debug/native'),
                ('rewrites','pack-rewrite-2/run/release/normal'),
                ('bounded','pack-good-2/run/checked/normal')]:
            with self.subTest(label=label):
                jobs, ids, width, render = witness.schedule(suite, False, label)
                original = next(j for j in jobs if j.label==label)
                self.assertEqual(render(ids), original)
                single = render(ids[-1:])
                self.assertEqual(single.case.lines, original.case.lines[-width:])
                self.assertEqual(single.flags, original.flags)
                with self.assertRaisesRegex(ValueError,'subset'):
                    render(ids[:1]*2)

    def test_duplicate_rows_and_missing_trailing_cases_cannot_pass(self):
        job = next(packing.plan('bounded'))
        with self.assertRaisesRegex(ValueError, 'duplicate label'):
            ch.identify([job,job])
        for delta in (job.case.lines[:-1],job.case.lines+job.case.lines[:1]):
            with self.assertRaisesRegex(ValueError,'row'):
                ch.check_output('\n'.join(delta)+'\n',job.case.lines)


@unittest.skipUnless(os.name=='posix' and shutil.which('lean'), 'requires POSIX Lean')
class ReplayWorker(unittest.TestCase):
    def test_default_is_fresh_and_opt_in_is_exclusive(self):
        slot = replay_worker.source.replay_worker
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, {
                'THOR_TEST_LEAN_IMPORTS': tmp, 'THOR_TEST_REUSE_LEAN': '',
                'THOR_TEST_FRESH_LEAN': ''}), patch.object(replay_worker, 'memory_ok', return_value=True):
            (Path(tmp)/'imports.json').write_text('{}')
            # Simulate independent test shards with separate context variables.
            from contextvars import Context
            def active():
                with replay_worker.session():
                    return slot.get() is not None
            self.assertFalse(Context().run(active))
            os.environ['THOR_TEST_REUSE_LEAN'] = '1'
            with replay_worker.session():
                self.assertIsNotNone(slot.get())
                self.assertFalse(Context().run(active))
            self.assertTrue(Context().run(active))
            os.environ['THOR_TEST_FRESH_LEAN'] = '1'
            self.assertFalse(Context().run(active))

    def test_compressed_memory_and_missing_measurements(self):
        def measure(pid, flavor, target):
            target._obj.resident = 1024
            target._obj.footprint = replay_worker.MEMORY_MIB * 1024**2
            return 0
        with patch.object(replay_worker.sys, 'platform', 'darwin'), patch.object(
                replay_worker.ctypes, 'CDLL') as lib:
            lib.return_value.proc_pid_rusage.side_effect = measure
            self.assertFalse(replay_worker.memory_ok(1))
        with patch.object(replay_worker.sys, 'platform', 'linux'), patch.object(
                Path, 'read_text', return_value='VmRSS: 2000 kB\nVmSwap: 1048576 kB\n'):
            self.assertFalse(replay_worker.memory_ok(1))
        with patch.object(replay_worker, '_memory_bytes', side_effect=OSError):
            self.assertFalse(replay_worker.memory_ok(1))

    def test_interrupted_replay_cannot_count_as_success(self):
        source = replay_worker.source
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, THOR_TEST_LEAN_IMPORTS=tmp):
            root = Path(tmp)
            (root/'imports.json').write_text(json.dumps({
                'root':str(source.ROOT), 'lean':shutil.which('lean'), 'modules':{}}))
            worker = replay_worker.Worker(root)
            token = source.replay_worker.set(worker)
            try:
                with source.kernel([]) as (lean, script):
                    script.write_text('import Init\ntheorem checkIt : True := by trivial\n')
                    lean(str(script))
                    lean(str(script))
                    script.write_text('import Init\ntheorem checkIt : False := by sorry\n')
                    # Force a pressure signal during the third request, before
                    # the worker can reply. The CLI must reject the bad proof.
                    with patch.object(replay_worker, 'memory_ok', return_value=False), patch.object(
                            replay_worker.select, 'select', return_value=([], [], [])):
                        with self.assertRaisesRegex(RuntimeError, 'sorry'):
                            lean(str(script))
                    self.assertIsNone(worker.process)
                    self.assertTrue(worker.disabled)
                    script.write_text('import Init\ntheorem checkIt : True := by trivial\n')
                    lean(str(script))
                    self.assertIsNone(worker.process)
            finally:
                source.replay_worker.reset(token)
                worker.close()

    def test_pressure_and_import_switches(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            worker = replay_worker.Worker(root)
            file = root/'Replay.lean'
            file.write_text('import Init\ntheorem a : True := by trivial\n')
            self.assertFalse(worker.eligible(tmp))
            self.assertFalse(worker.eligible(tmp))
            self.assertTrue(worker.eligible(tmp))
            for code in ['import Std\n','import Init\nimport Std\n','import Init\n-- t\nimport Std\n']:
                file.write_text(code)
                self.assertFalse(worker.eligible(tmp))
            file.write_text('import Init\ntheorem b : True := by trivial\n')
            self.assertTrue(worker.eligible(tmp))
            try:
                with patch.object(replay_worker,'memory_ok',return_value=False), patch.object(
                        replay_worker, 'POLL_SECONDS', 30):
                    msg = worker.check(tmp)
                    self.assertEqual(msg,'')
                self.assertIsNone(worker.process)
                self.assertFalse(worker.eligible(tmp))
            finally:
                worker.release(tmp)
            self.assertFalse(worker.hits)
            self.assertIsNone(worker.active)

    @patch.object(replay_worker,'memory_ok',return_value=True)
    def test_every_body_checked_and_imports_cannot_escape(self, _memory_ok):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            a, b = root/'one', root/'two'
            a.mkdir()
            b.mkdir()
            (a/'PrivateReplay.lean').write_text('def onlyHere : Nat := 4\n')
            subprocess.run(['lean','-o','PrivateReplay.olean','PrivateReplay.lean'],cwd=a,
                           check=True,capture_output=True,timeout=90)
            worker = replay_worker.Worker(root)
            with self.subTest('same file, different proof'):
                try:
                    file = a/'Replay.lean'
                    valid = ('import PrivateReplay\ntheorem sample : onlyHere = 4 := by decide +kernel\n'
                             '#print axioms sample\n')
                    file.write_text(valid)
                    msg = worker.check(str(a))
                    self.assertIn('does not depend on any axioms',msg)
                    process = worker.process
                    self.assertEqual(worker.check(str(a)),msg)
                    self.assertIs(worker.process,process)
                    file.write_text(valid.replace('= 4','= 5'))
                    with self.assertRaisesRegex(RuntimeError,'is false'):
                        worker.check(str(a))
                    self.assertIsNone(worker.process)
                    self.assertEqual(process.returncode,0)
                    file.write_text(valid)
                    self.assertEqual(worker.check(str(a)),msg)
                    file.write_text('import PrivateReplay\n#check sample\n')
                    with self.assertRaisesRegex(RuntimeError,'sample'):
                        worker.check(str(a))
                    file.write_text('theorem mistake : False := by sorry\n')
                    with self.assertRaisesRegex(RuntimeError,'sorry'):
                        worker.check(str(a))
                    file.write_text(valid)
                    self.assertEqual(worker.check(str(a)),msg)
                    process = worker.process
                    (b/'Replay.lean').write_text(valid)
                    with self.assertRaisesRegex(RuntimeError,'PrivateReplay'):
                        worker.check(str(b))
                    self.assertIsNone(worker.process)
                    self.assertEqual(process.returncode,0)
                    with patch.object(replay_worker,'LIMIT',1):
                        self.assertEqual(worker.check(str(a)),msg)
                        self.assertIsNone(worker.process)
                finally:
                    worker.close()
            self.assertIsNone(worker.process)
