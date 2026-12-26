"""Stage 10. Check source selection, cross-phase composition and the actual Odin inputs."""
import contextlib
import hashlib
import io
import json
import subprocess
import sys
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as native, test_translation_calls as calls
from tests import test_translation_phase as phase, test_translation_owners as owners
from tests import test_translation_static as static, test_translation_structured as control
from tests import test_translation_services as services
from tools import verify_translation as driver, translation_whole as whole
from tools.translation_sites import Mismatch


def mixed(src):
    return src.replace('result :=', 'x :=').replace(
        '_ = result', 's := f"answer {x}!"\n    defer delete(s)')


LEAF = 'package sub\ninc :: proc(x: int) -> int { return x+1 }\n'


class Whole(unittest.TestCase):
    setUp = native.RustCompilerTests.setUp

    @classmethod
    def setUpClass(cls):
        native.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(whole.MODELS)
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def cli(self, *opts, status='verified'):
        argv = ['verify-translation', '--project', '--compiler', str(native.RUST),
                str(self.app), '--whole', '--json', *map(str, opts)]
        out = io.StringIO()
        with patch.object(sys, 'argv', argv), contextlib.redirect_stdout(out), \
                patch.object(driver, 'kernel', return_value=contextlib.nullcontext(self.engine)):
            code = driver.main()
        report = json.loads(out.getvalue())
        expected = dict(verified=0, mismatch=1, unsupported=2, malformed=3, error=3, exhausted=4)
        self.assertEqual((code, report['scope'], report['status']),
                         (expected[status], 'whole', status), report.get('detail', '')[:1200])
        if status != 'verified':
            self.assertNotIn('theorem', report)
        else:
            self.assertEqual(report['theorem'], 'ThorWhole.sound')
        return report

    def emit(self):
        out = self.root/'out'
        run = subprocess.run([native.RUST, 'transpile', self.app, '--certificate', '--output-dir', out],
                             text=True, capture_output=True, timeout=90)
        self.assertEqual(run.returncode, 0, run.stderr)
        return out

    def chain(self):
        self.source.write_text(mixed(phase.ROOT))
        (self.app/'lib/sub').mkdir(parents=True)
        (self.app/'lib/lib.thor').write_text(phase.MODULE)
        (self.app/'lib/sub/sub.thor').write_text(LEAF)

    def test_families(self):
        for kind, src in [('control', control.program(control.SWITCH)),
                          ('calls', calls.program(calls.ID, calls.BOTH)),
                          ('owners', owners.COPY), ('owners', owners.FORMAT),
                          ('contracts', static.SINK), ('services', services.COLLECT),
                          ('services', services.BIG), ('comptime', phase.program()),
                          ('pipeline', mixed(phase.program()))]:
            with self.subTest(kind=kind, source=src[:46]):
                self.source.write_text(src)
                result = self.cli()
                self.assertEqual(result['family'], kind)
                self.assertEqual(len(result['context']), len(whole.RUNTIME)+4)
                self.assertEqual(len(result['tools']), 2)

    def test_linked(self):
        (self.app/'stuff').mkdir()
        (self.app/'stuff/a.thor').write_text('package useful\nfoo :: proc(k:int)->int{return k}\n')
        (self.app/'b.odin').write_text('package main\nextra :: proc(i:int)->int{return i}\n')
        off = 'linux' if sys.platform == 'win32' else 'windows'
        (self.app/f'off_{off}.thor').write_text('package main\nmain :: proc(){}\n')
        (self.app/'x.txt').write_text('hello')
        self.source.write_text('package main\nimport s "stuff"\nDATA :: #load("x.txt")\n'
                               'run :: proc(i:int) -> int {x :> i; return s.foo(extra(x))}\nmain :: proc(){x:=run(3); x=run(x)}\n')
        out = self.emit()/'input'
        result = self.cli('--odin', out)
        self.assertEqual(result['family'], 'linked')
        self.assertIn('core:fmt::println', result['interfaces']['bindings'])
        self.assertIn('print', result['interfaces']['helper_contracts'])
        self.assertFalse(result['files'][f'off_{off}.thor']['active'])
        self.assertEqual(len(result['files']), 4)
        self.assertEqual(result['files']['main.thor']['resources'][0]['op'], 'load')
        for path in ['b.odin', f'off_{off}.odin', 'stuff/a.odin']:
            with self.subTest(path=path):
                p = out/path
                body = p.read_bytes()
                p.write_bytes(body + b'\n')
                self.cli('--odin', out, status='mismatch')
                p.write_bytes(body)
        (out/'extra.odin').write_text('package main\n')
        self.cli('--odin', out, status='mismatch')

    def test_pipeline(self):
        self.chain()
        out = self.emit()/'input'
        checked = []
        original = whole.check_odin

        def observe(folder, env, files):
            checked.append((folder, files))
            original(folder, env, files)

        with patch.object(whole, 'check_odin', observe):
            result = self.cli('--odin', out)
        self.assertEqual(result['family'], 'pipeline')
        self.assertEqual(len(checked), 1)
        folder, files = checked[0]
        self.assertFalse(folder.exists())
        self.assertEqual(files, {p.relative_to(out).as_posix(): p.read_bytes() for p in out.rglob('*.odin')})
        self.assertEqual(len(files), 3)
        for key, old, new in [
                ('main.odin', ')(6)', ')(7)'), ('main.odin', '(&(x))', '(&(y))'),
                ('main.odin', 'answer ', 'result '), ('main.odin', 'defer delete(s)', 'delete(s)'),
                ('main.odin', 'precision=-1', 'precision=1'),
                ('main.odin', '__thor_runtime:format', '__thor_runtime:big'),
                ('lib/lib.odin', 'inc(x)+2', 'inc(x)+3'), ('lib/sub/sub.odin', 'x+1', 'x+2')]:
            with self.subTest(change=old):
                before = files[key]
                self.assertIn(old.encode(), before)
                (out/key).write_bytes(before.replace(old.encode(), new.encode(), 1))
                with patch.object(whole, 'check_odin') as command:
                    self.cli('--odin', out, status='mismatch')
                    command.assert_not_called()
                (out/key).write_bytes(before)
        (self.app/'lib/sub/sub.thor').write_text(LEAF.replace('x+1', 'x+2'))
        self.cli('--odin', out, status='mismatch')

    def test_mixed_modes(self):
        for mode, arg, body in [('normal', 0, 'return x*2+1'),
                                ('required', 13, 'return x*x'),
                                ('aggressive', 1234, 'return x+7'),
                                ('override', 5, 'return x')]:
            with self.subTest(mode=mode):
                src = phase.program(f'#run scale({arg})', body=body)
                self.source.write_text(mixed(src).replace('answer {x}!', '  item {x} %'))
                report = self.cli('--comptime='+mode)
                self.assertEqual((report['family'], report['comptime']), ('pipeline', mode))

    def test_observation_drift(self):
        self.source.write_text(phase.program())
        real = whole.prove

        def changed(*args):
            real(*args)
            self.source.write_text(phase.program('#run scale(8)'))

        with patch.object(whole, 'prove', changed), patch.object(whole, 'check_odin') as backend:
            result = self.cli(status='mismatch')
            backend.assert_not_called()
            self.assertIn('input changed', result['detail'])

    def test_certificate(self):
        self.source.write_text(control.program(control.SWITCH))
        out = self.emit()
        path = out/'thor-certificate.json'
        data = path.read_bytes()
        report = self.cli('--certificate', out)
        self.assertEqual(report['certificate_sha256'], hashlib.sha256(data).hexdigest())
        doc = json.loads(data)
        entry = doc['files'][0]
        self.assertTrue(entry['steps'])
        entry['steps'] = []
        path.write_text(json.dumps(doc))
        self.cli('--certificate', out, status='mismatch')
        path.write_text('{"files":[],"files":[]}')
        self.cli('--certificate', out, status='malformed')
        doc = json.loads(data)
        dst = out/'input/main.odin'
        altered = dst.read_bytes() + b'\n'
        dst.write_bytes(altered)
        doc['files'][0]['target'] = hashlib.sha256(altered).hexdigest()
        path.write_text(json.dumps(doc))
        report = self.cli('--certificate', out, status='mismatch')
        self.assertIn('source derivation', report['detail'])

    def test_kernel(self):
        self.source.write_text(phase.program())
        self.cli()
        lean, script = self.engine
        # Reuse an actual successful proof. Substitute a second observation
        # directly in Lean so the adapter cannot be the reason it fails.
        variants = ['{delivered with files := []}', '{delivered with project := []}',
                    '{delivered with files := delivered.files ++ delivered.files}',
                    '{delivered with files := delivered.files.map fun x => (x.1, x.2 ++ [32])}',
                    '{delivered with files := delivered.files.map fun x => ([], x.2)}']
        for field in ('home := []', 'sdk := []', 'assets := [([1],none)]', 'libraries := []',
                      'env := {AtCall.runEnv with tools := []}', 'env := {AtCall.runEnv with debug := true}'):
            variants.append('{delivered with context := {AtCall.ctx with ' + field + '}}')
        rows = [f'example : accepts request emitted evidence .comptime ({v}) = false := '
                'changed accepted (by decide +kernel)' for v in variants]
        rows.append('example : accepts request emitted evidence .services delivered = false := by decide +kernel')
        for field in ['libraries := []', 'env := {Before.runEnv with flags := [[1]]}',
                      'env := {Before.runEnv with tools := [[1],[2]]}']:
            rows.append('example : ThorDelivery.approved {request with context := {Before.ctx with '
                        + field + '}} = false := by decide +kernel')
        with script.open('a') as f:
            f.write('\n'.join(rows) + '\n')
        lean(str(script))

    def test_no_fallback(self):
        self.source.write_text('package main\nmain :: proc() { for i in 0..<3 { _ = i } }\n')
        self.cli(status='unsupported')
        for opts in [('--artifacts',), ('--structure',), ('--evaluation',), ('--profile', 'debug'),
                     ('--operands',), ('--certificate', self.root, '--odin', self.root)]:
            self.cli(*opts, status='unsupported')
        self.source.write_text(mixed(phase.program()).replace('answer {x}', 'answer {x+1}'))
        self.cli(status='unsupported')
        self.source.write_text(services.FMT)
        (self.app/'extra.thor').write_text('package main\nextra :: 42\n')
        self.cli(status='unsupported')

    def test_delivery(self):
        folder = self.app
        path = folder/'main.odin'
        files = {path.name: b'package main\n'}
        env = dict(odin=native.RUST, home=self.root, sdk=self.root)
        path.write_bytes(b'')
        with patch.object(whole, 'command') as fake:
            with self.assertRaises(Mismatch):
                whole.check_odin(folder, env, files)
            fake.assert_not_called()
        path.write_bytes(files[path.name])
        for other in (path, folder/'extra.odin'):
            with patch.object(whole, 'command', side_effect=lambda *args: other.write_bytes(b'changed')):
                with self.assertRaises(Mismatch):
                    whole.check_odin(folder, env, files)
            path.write_bytes(files[path.name])

    def test_status(self):
        for problem, status in [(MemoryError(), 'exhausted'), (RecursionError(), 'exhausted'),
                                (RuntimeError('maximum heartbeats reached'), 'exhausted'),
                                (subprocess.TimeoutExpired('lean', 1), 'exhausted'),
                                (whole.CommandFailure('invalid source\n    x := "out of memory"'), 'error'),
                                (RuntimeError('failure checking a proof'), 'error')]:
            with patch.object(whole, 'verify', side_effect=problem):
                self.cli(status=status)

    def test_help(self):
        run = subprocess.run([native.RUST, 'help', 'verify-translation'], text=True,
                             capture_output=True, timeout=20)
        self.assertEqual(run.returncode, 0, run.stderr)
        for option in ('--whole', '--certificate', '--odin', 'resource exhaustion returns 4'):
            self.assertIn(option, run.stdout)
