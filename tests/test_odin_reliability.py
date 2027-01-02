"""Keep direct native compiler exits observable, including during parallel generation."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
import io
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as native
from tests.native_paths import EXE_SUFFIX
from tools import build_odin_backend as backend, odin_failures as failures, test_compiler, test_tiers


class DirectBackendTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def test_range_snapshot_omits_disabled_procedures(self):
        # Exercise Odin directly. A fix specific to the name "assert" or
        # to a fallback after a failed native build would miss this case.
        source = """package main
@(disabled=true)
omit :: proc(x: int) { panic("disabled procedure ran") }
argument :: proc() -> int { panic("disabled argument ran") }
accumulate :: proc(n: ^int, x: int) { n^ += x }
main :: proc() {
    values := make([dynamic]int, 0, 3)
    defer delete(values)
    append(&values, 2, 3, 4)
    total := 0
    for value in values {
        omit(argument())
        accumulate(&total, value)
    }
    if total != 9 { panic("lost enabled call") }
}
"""
        with tempfile.TemporaryDirectory(prefix='thor-range-') as tmp:
            path = Path(tmp)/'main.odin'
            path.write_text(source)
            for flags in (['-o:speed'], native.UNCHECKED):
                with self.subTest(flags=flags):
                    result = subprocess.run(
                        [os.environ.get('THOR_ODIN', 'odin'), 'run', str(path), '-file', *flags],
                        cwd=tmp, capture_output=True, text=True, timeout=120)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)

    def test_parallel_and_serial_native_builds(self):
        # Preserve the original unused helper too. The optimizer need not
        # execute a procedure for Odin's checker to visit its body.
        fixtures = [
            ('index', 'package main\nlast :: proc(xs: []int) -> int { return xs[-1] }\nmain :: proc() {}\n', ''),
            ('extrema', 'package main\nimport "core:fmt"\n'
                        'main::proc(){a,b:=max(..[]int{1,2});fmt.println(a,b)}\n', '2 true\n'),
            ('byref', (native.ROOT/'verification/phase3/fixtures/byref-guard/main.thor').read_text(), '9 0\n'),
            ('places', (native.ROOT/'verification/phase3/fixtures/places/main.thor').read_text(),
             '-2\n0\n2\n6\n7\n5\n7\n5\n3\n1\n2\n1\n32\n'),
        ]
        compiler = os.environ.get('THOR_ODIN', 'odin')
        with tempfile.TemporaryDirectory(prefix='thor-direct-') as temp:
            root = Path(temp).resolve()
            work = []
            for name, source, output in fixtures:
                app = root/name
                app.mkdir()
                entry = app/'main.thor'
                entry.write_text(source)
                for profile, flags in enumerate([['-debug'] if name == 'extrema' else [],
                                                 ['-disable-assert'], native.UNCHECKED]):
                    out = root/f'{name}-{profile}'
                    result = subprocess.run([native.RUST, 'transpile', entry, '--output-dir', out, *flags],
                                            cwd=app, capture_output=True, text=True, timeout=120)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    manifest = json.loads((out/'thor-manifest.json').read_bytes())
                    files = [out/x for x in manifest['generated'] if x.endswith('.odin')]
                    self.assertEqual(len(files), 1)
                    self.assertTrue(set(flags) <= set(manifest['odin_flags']))
                    for mode in ([], ['-thread-count:1'], ['-use-single-module']):
                        work.append((files[0], manifest, mode, output))

            def build(item):
                number, (file, manifest, mode, expected) = item
                scratch = root/str(number)
                scratch.mkdir()
                binary = scratch/('program'+EXE_SUFFIX)
                command = [compiler, 'build', file, '-file', *manifest['odin_flags'], *mode, '-out:'+str(binary)]
                # Bypass Thor's serial retry and the paired-image test cache.
                native_build = subprocess.run(command, cwd=scratch, env=dict(os.environ, **manifest['odin_environment']),
                                              capture_output=True, text=True, timeout=120)
                if native_build.returncode:
                    return f'{command} exited {native_build.returncode}\n{native_build.stdout}{native_build.stderr}'
                program = subprocess.run([binary], cwd=scratch, capture_output=True, text=True, timeout=20)
                if program.returncode or program.stdout != expected:
                    return f'{command} expected {expected!r}, got {program!r}'
                return None

            with ThreadPoolExecutor(max_workers=3) as pool:
                results = list(pool.map(build, enumerate(work)))
            self.assertEqual(len(results), 36)
            self.assertEqual([r for r in results if r], [])


class ReportingTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()

    def incident(self, folder, name='odin-1', recovered=True):
        folder.mkdir(exist_ok=True, parents=True)
        rows = [{'attempt': 1, 'phase': 'native', 'signal': 11, 'retry_planned': recovered is not None}]
        if recovered is not None:
            rows.append({'attempt': 2, 'recovered': recovered})
        (folder/(name+'.jsonl')).write_text(''.join(json.dumps(r)+'\n' for r in rows))

    def test_incident_accounting_handles_interruption_and_bad_reports(self):
        folder = self.root/'journal'
        stats = failures.summarize(folder)
        self.assertEqual(stats, dict(incidents=0, retries=0, recovered=0, incomplete=0))
        self.assertFalse(folder.exists())
        self.incident(folder)
        self.incident(folder/'batch', recovered=False)
        self.incident(folder, 'odin-2', recovered=None)
        for i, data in enumerate(['', '{', '[]', '{"attempt":1,"retry_planned":true}\n',
                                  '{"attempt":1,"retry_planned":true}\n{"attempt":2,"recovered":"false"}']):
            (folder/f'odin-bad-{i}.jsonl').write_text(data)
        (folder/'other.jsonl').write_text('unrelated')
        stats = failures.summarize(folder)
        self.assertEqual(stats, dict(incidents=8, retries=2, recovered=1, incomplete=5, directory=str(folder)))

    def test_recovered_compiler_exit_fails_native_run_and_retains_test_name(self):
        output = self.root/'tests.json'
        seen = []
        def child():
            seen.append(os.environ['THOR_TEST_CASE'])
            self.incident(Path(os.environ[failures.JOURNAL]))
        case = unittest.FunctionTestCase(child)
        options = SimpleNamespace(output=output)
        with patch.dict(os.environ, {failures.JOURNAL: str(self.root), 'THOR_TEST_CASE': 'parent'}), \
                patch('tools.storage.prune', return_value={'removed': []}), \
                redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
            with failures.native_run(self.root, output) as journal:
                failed = test_compiler.run(options, [case], [], journal)
            self.assertEqual(os.environ[failures.JOURNAL], str(self.root))
            self.assertEqual(os.environ['THOR_TEST_CASE'], 'parent')
            with failures.native_run(self.root, output) as fresh:
                clean = failures.summarize(fresh)
            self.assertEqual(clean['incidents'], 0)
        packet = json.loads(output.read_bytes())
        self.assertTrue(failed)
        self.assertEqual(seen, [case.id()])
        self.assertFalse(packet['success'])
        self.assertEqual(packet['failures'], [])
        self.assertEqual(packet['odin_failures']['recovered'], 1)

    def test_tier_cannot_pass_after_recovery_even_if_all_tests_pass(self):
        run = test_tiers.Run(test_tiers.arguments(['quick']), self.root)
        self.incident(Path(run.env[failures.JOURNAL]))
        gate = test_tiers.gate
        run.summary['compiler'] = gate.digest((gate.ROOT/gate.COMPILER).read_bytes())
        with patch.object(run, 'prepare'), patch.object(test_tiers, 'plan', return_value={'native': []}), \
                patch.object(run, 'python_tests'), patch('tools.storage.prune'), \
                redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(ValueError, 'abnormal Odin exit'):
                run.run(self.root)
        packet = json.loads((self.root/'summary.json').read_bytes())
        self.assertEqual(packet['status'], 'failed')
        self.assertEqual(packet['odin_failures']['recovered'], 1)

    def test_backend_selection_respects_explicit_inputs(self):
        backend_dir = self.root/'odin'
        backend_dir.mkdir()
        (backend_dir/'odin').touch()
        env = {'PATH': 'normal'}
        failures.prefer_private(self.root, env)
        self.assertEqual(env['PATH'], 'normal')
        (backend_dir/backend.MARKER).touch()
        for key in ('THOR_ODIN', 'ODIN_ROOT'):
            override = {key: 'explicit', **env}
            failures.prefer_private(self.root, override)
            self.assertEqual(override['PATH'], 'normal')
        failures.prefer_private(self.root, env)
        failures.prefer_private(self.root, env)
        self.assertEqual(env['PATH'], str(backend_dir)+os.pathsep+'normal')

    def test_sdk_identity_checks_revision_and_all_reviewed_files(self):
        path = self.root/'core.odin'
        path.write_bytes(b'reviewed')
        refs = dict(revision=backend.BASE, sdk={path.name: hashlib.sha256(path.read_bytes()).hexdigest()})
        with patch.object(backend.json, 'loads', return_value=refs):
            backend.verify_sdk(self.root)
            path.write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError, 'core.odin'):
                backend.verify_sdk(self.root)
            refs['revision'] = 'other'
            with self.assertRaisesRegex(ValueError, 'SDK review'):
                backend.verify_sdk(self.root)

    def test_private_builder_requires_exact_vendor_assets_under_sdk(self):
        tree = self.root/'stage'
        name = Path('vendor')/'example.a'
        src, target = self.root/name, tree/name
        for path in (src, target):
            path.parent.mkdir(parents=True)
        data = b'library'
        pointer = ('version https://git-lfs.github.com/spec/v1\n'
                   'oid sha256:' + hashlib.sha256(data).hexdigest() + '\nsize 7\n')
        for invalid in (pointer.encode(), b'changed'):
            src.write_bytes(invalid)
            target.write_text(pointer)
            with self.assertRaisesRegex(ValueError, 'LFS'):
                backend.materialize_assets(tree, self.root)
        src.write_bytes(data)
        target.write_text(pointer)
        backend.materialize_assets(tree, self.root)
        src.write_bytes(b'rebuilt')
        self.assertEqual(target.read_bytes(), data)
        self.assertFalse(target.is_symlink())

    def test_private_builder_checks_reviewed_compiler_sources(self):
        (self.root/'src').mkdir()
        for name in backend.SOURCES:
            (self.root/name).write_text('unchanged')
        with self.assertRaisesRegex(ValueError, 'Unexpected compiler source'):
            backend.verify_sources(self.root)
        correct = hashlib.sha256(b'unchanged').hexdigest()
        with patch.object(backend, 'SOURCES', {
                **dict.fromkeys(backend.SOURCES, correct), 'src/llvm_backend_general.cpp': 'different'}):
            with self.assertRaisesRegex(ValueError, 'llvm_backend_general'):
                backend.verify_sources(self.root)
        if os.name == 'posix':
            with self.assertRaises(FileExistsError):
                backend.build(self.root, self.root)
        self.assertEqual(backend.VERSION, 'dev-2026-12:0cb00f889')

    def test_private_backend_fixes_check_both_inputs_and_outputs(self):
        general = 'src/llvm_backend_general.cpp'
        proc = 'src/llvm_backend_proc.cpp'
        escape = 'src/check_escape.cpp'
        original = {
            escape: '\t\t} else if (tv.mode != Addressing_Type && !escape_range_snapshot_call(s, ce->proc)) {\n'
                    '\t\t\treturn false;',
            general: 'LLVMValueRef val = LLVMBuildAlloca(p->builder, llvm_type, name);',
            proc: 'lb_add_attribute_to_proc(m, p->value, "sanitize_address");',
        }
        fixed = {
            escape: '\t\t} else if (tv.mode != Addressing_Type) {\n'
                    '\t\t\tEntity *callee = entity_of_node(unparen_expr(ce->proc));\n'
                    '\t\t\tif (callee != nullptr && (callee->flags & EntityFlag_Disabled)) {\n'
                    '\t\t\t\treturn true;\n'
                    '\t\t\t}\n'
                    '\t\t\tif (!escape_range_snapshot_call(s, ce->proc)) {\n'
                    '\t\t\t\treturn false;\n'
                    '\t\t\t}',
            general: original[general]+'\n\tif (build_context.ODIN_DEBUG) LLVMInstructionSetDebugLoc(val, nullptr);',
            proc: original[proc]+'\n\t\t\tlb_add_attribute_to_proc_with_string(m, p->value, str_lit("frame-pointer"), str_lit("all"));',
        }
        def hashes(files):
            return {k: hashlib.sha256(v.encode()).hexdigest() for k,v in files.items()}
        (self.root/'src').mkdir()
        for name, text in original.items():
            (self.root/name).write_text(text)
        with patch.object(backend, 'SOURCES', hashes(original)), patch.object(backend, 'PATCHED_SOURCES', hashes(fixed)):
            (self.root/proc).write_text('drift')
            with self.assertRaisesRegex(ValueError, 'llvm_backend_proc'):
                backend.apply_backend_fixes(self.root)
            self.assertEqual((self.root/general).read_text(),original[general])
            self.assertEqual((self.root/escape).read_text(),original[escape])
            (self.root/proc).write_text(original[proc])
            (self.root/escape).write_text('drift')
            with self.assertRaisesRegex(ValueError, 'check_escape'):
                backend.apply_backend_fixes(self.root)
            (self.root/escape).write_text(original[escape])
            backend.apply_backend_fixes(self.root)
            for name, text in fixed.items():
                self.assertEqual((self.root/name).read_text(),text)
            with self.assertRaisesRegex(ValueError, 'Unexpected compiler source'):
                backend.apply_backend_fixes(self.root)
            (self.root/general).write_text(original[general])
            with self.assertRaisesRegex(ValueError, 'llvm_backend_general'):
                backend.verify_sources(self.root,patched=True)
