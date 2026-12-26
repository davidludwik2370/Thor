"""Exercise the package reader with real output and independent changes to both sides."""

import json
import platform
import sys
import subprocess
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_input import REBIND
from tools import verify_translation as driver
from tools.translation_package import Package
from tools.translation_sites import Mismatch, Outside


class Packages(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(('ThorInput', 'ThorOrigins', 'ThorPackage'))
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def emit(self, body):
        self.source.write_text(body)
        package = Package(self.app)
        package.read()
        out = self.root/'out'
        run = subprocess.run([str(base.RUST), 'transpile', str(self.app), '--output-dir', str(out)],
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.folder = out/'input'
        package.bind(self.folder, container=out)
        return package

    def dependency(self, name='stuff'):
        folder = self.app/name
        folder.mkdir()
        path = folder/'a.thor'
        path.write_text('package useful\nfoo :: proc(k:int)->int {return k}\n'
                        'bar :: proc(x:int)->int {return x}\n')
        return path

    def kernel(self, package, goals):
        lean, script = self.engine
        script.write_text(package.definitions() + '\n'.join(
            f'example : {expr} := by decide +kernel' for expr in goals))
        lean(str(script))

    def test_members(self):
        self.dependency()
        (self.app/'b.odin').write_text('package main\nextra :: proc(i:int)->int{return i}\n')
        off = 'linux' if platform.system() == 'Windows' else 'windows'
        (self.app/f'off_{off}.thor').write_text('package main\nmain :: proc(){}\n')
        (self.app/'absent.thor').write_text(f'#+build {off}\npackage main\nmain :: proc(){{}}\n')
        (self.app/'x.txt').write_text('hello')
        pkg = self.emit('package main\nimport s "stuff"\nusing s\nDATA :: #load("x.txt")\n'
                        'run :: proc(i:int) -> int {x :> i; return foo(extra(x))}\nmain :: proc(){}\n')
        result = pkg.replay(*self.engine)
        entries = result['files']
        self.assertEqual(len(entries), 5)
        self.assertFalse(entries['absent.thor']['active'])
        self.assertFalse(entries[f'off_{off}.thor']['active'])
        self.assertTrue(entries['b.odin']['active'])
        self.assertEqual(entries['main.thor']['resources'][0]['op'], 'load')
        self.kernel(pkg, [
            'check config files emitted proposals [] = false',
            'check config (files.map fun f => {f with selected := true}) emitted proposals observations = false',
            'check config files emitted.reverse proposals observations = false',
            'check config files emitted.tail proposals observations = false',
            'check config files emitted proposals.tail observations = false',
        ])

    def test_selective(self):
        self.dependency()
        pkg = self.emit('package main\nimport "stuff" / foo, bar\n'
                        'run :: proc(i:int)->int{return foo(bar(i))}\nmain :: proc(){}\n')
        pkg.replay(*self.engine)
        self.mutate(pkg, b'.foo }', b'.bar }')
        self.mutate(pkg, b'import_0.bar(i)', b'import_0.foo(i)')

    def test_blank(self):
        self.dependency()
        pkg = self.emit('package main\nimport _ "stuff" / foo\n'
                        'run :: proc(i:int)->int{return foo(i)}\nmain :: proc(){}\n')
        pkg.replay(*self.engine)

    def test_wildcard(self):
        self.dependency()
        pkg = self.emit('package main\nimport * "stuff"\n'
                        'run :: proc(i:int)->int{return foo(i)}\nmain :: proc(){}\n')
        pkg.replay(*self.engine)

    def mutate(self, package, before, after, path=None):
        path = path or self.source
        old = package.output[path]
        changed = old.replace(before, after, 1)
        self.assertNotEqual(old, changed)
        package.output[path] = changed
        try:
            self.kernel(package, ['check config files emitted proposals observations = false'])
        finally:
            package.output[path] = old

    def test_identity(self):
        dep = self.dependency()
        self.dependency('other')
        pkg = self.emit('package main\nimport s "stuff"\nimport t "other"\n'
                        'run :: proc(i:int)->int{x := s.foo(i); return t.foo(x)}\nmain :: proc(){}\n')
        pkg.replay(*self.engine)
        self.mutate(pkg, b's.foo', b't.foo')
        self.mutate(pkg, b'stuff', b'other')
        self.mutate(pkg, b's.foo(i)', b'i')
        self.mutate(pkg, b'return k', b'return 3', dep)
        self.kernel(pkg, [
            '((read config files).bind fun b => b.plans.head?.bind fun p => '
            '(p.links.find? (fun l => l.spelling == ThorInput.word "s.foo")).map '
            '(fun l => (l.owner,l.decl.position))) = some (ThorInput.word "stuff/a.thor",15)'
        ])

    def test_helper_identity(self):
        self.dependency()
        pkg = self.emit('package main\nimport "stuff" / foo\n'
                        'pick :: proc(i:int, xs:[]int)->int {return xs[foo(i)]}\nmain :: proc(){}\n')
        result = pkg.replay(*self.engine)
        self.assertIn('__thor_runtime:sequence', result['dependencies'])
        self.mutate(pkg, b'.foo((', b'.bar((')
        self.mutate(pkg, b'"pick"', b'"main"')
        self.mutate(pkg, b'checked=true', b'checked=false')
        self.mutate(pkg, b'__thor_runtime:sequence', b'__thor_runtime:other')
        pkg.interfaces['__thor_runtime:sequence']['direct_sources_sha256'] = 'different'
        with self.assertRaisesRegex(Mismatch, 'support package'):
            pkg.check()

    def test_selection(self):
        pkg = self.emit('package main\nmain :: proc(){}\n')
        target, arch = pkg.target.system, pkg.target.arch
        off = 'linux' if target == 'windows' else 'windows'
        checks = [(target+' '+arch, 'true'), (target+' !'+arch, 'false'),
                  (off+', '+target+' '+arch, 'true'), (off+' '+arch, 'false'),
                  ('!'+off+' !'+arch, 'false')]
        self.kernel(pkg, [
            f'selector config (ThorInput.word "{tags}") = some {answer}'
            for tags, answer in checks
        ] + ['selector config (ThorInput.word "unknown") = none'])
        self.mutate(pkg, b'package main', b'#+ignore\npackage main')

    def test_qualified_helper(self):
        self.dependency()
        pkg = self.emit('package main\nimport s "stuff"\n'
                        'pick :: proc(i:int, xs:[]int)->int {return xs[s.foo(i)]}\nmain :: proc(){}\n')
        pkg.replay(*self.engine)
        self.mutate(pkg, b's.foo((', b's.bar((')

    def test_places(self):
        pkg = self.emit(REBIND.replace('s := values', 's := /*a /*inner*/ b*/ values // note'))
        pkg.replay(*self.engine)
        self.mutate(pkg, b'rebind(&s,b)', b'0')
        self.mutate(pkg, b'src^ = other', b'')

    def test_invalid_source(self):
        pkg = self.emit('package main\nget :: proc(#ro xs: []int, n: int)->int{return xs[n]}\n'
                        'main :: proc(){}\n')
        pkg.replay(*self.engine)
        raw = pkg.source[self.source]
        for bad in [raw.replace(b'return', b'xs[0] = 1; return'), raw + b'/*',
                    raw.replace(b'xs[n]', b'xs[x]'), raw.replace(b'n: int', b'n: []int'),
                    raw.replace(b'#ro', b'# ro'), raw.replace(b'xs[n]', b'xs[1x]'),
                    raw + b'main :: proc(){}\n']:
            with self.subTest(source=bad):
                pkg.source[self.source] = bad
                self.kernel(pkg, ['(read config files).isNone = true'])

    def test_storage(self):
        (self.app/'data.thor').write_text('package main\nvalues :> []int{1,2}\n')
        pkg = self.emit('package main\nread :: proc(i:int) -> int {\n'
                        '    local :> []int{4,5}\n    x := values[0]\n'
                        '    return local[i]\n}\nmain :: proc(){}\n')
        pkg.replay(*self.engine)
        self.mutate(pkg, b'static, rodata', b'rodata')
        self.mutate(pkg, b'@(rodata)\n', b'', self.app/'data.thor')
        self.mutate(pkg, b'{4,5}', b'{5,4}')
        raw = pkg.source[self.source]
        for stmt in [b'values[0] = 2', b'local[0] = 3', b'y := local', b'y :> local; y[0] = 1']:
            with self.subTest(stmt=stmt):
                pkg.source[self.source] = raw.replace(b'x := values[0]', stmt)
                self.kernel(pkg, ['(read config files).isNone = true'])

    def test_bad_imports(self):
        dep = self.dependency()
        pkg = self.emit('package main\nimport s "stuff"\n'
                        'run :: proc(i:int)->int{return s.foo(i)}\nmain :: proc(){}\n')
        raw = pkg.source[self.source]
        for bad in [raw.replace(b's.foo', b'foo'), raw.replace(b's.foo', b's.missing'),
                    raw.replace(b's.foo', b'q.foo'), raw.replace(b's.foo(i)', b's.foo(i,i)'),
                    raw.replace(b'return', b's := 4; return'),
                    raw.replace(b'"stuff"', b'"stuff" / foo, foo'),
                    raw.replace(b'"stuff"', b'"stuff" / missing'),
                    raw.replace(b'"stuff"', b'"stuff"\nusing typo'),
                    raw.replace(b'"stuff"', b'"../stuff"')]:
            with self.subTest(source=bad):
                pkg.source[self.source] = bad
                self.kernel(pkg, ['(read config files).isNone = true'])
        pkg.source[self.source] = raw
        pkg.source[dep] += b'foo :: proc(i:int)->int{return i}\n'
        self.kernel(pkg, ['(read config files).isNone = true'])

    def test_artifact_inputs(self):
        from tools import translation_artifacts as files
        asset = self.app/'example.txt'
        asset.write_bytes(b'abc')
        absent = self.app/'missing'
        self.source.write_text('package main\nX :: #load("example.txt")\n'
                               'Y :: #exists("missing")\nmain :: proc(){}\n')
        observed = files.ArtifactInputs()
        files.collect(base.RUST, self.app, guard=observed)
        observed.check()
        for path in (asset, absent, self.source, self.app/'new.odin'):
            old = path.read_bytes() if path.exists() else None
            path.write_bytes(b'changed')
            with self.subTest(path=path), self.assertRaises(Mismatch):
                observed.check()
            if old is None:
                path.unlink()
            else:
                path.write_bytes(old)
        observed.check()

    def test_missing_or_duplicate_storage(self):
        from tools.translation_artifacts import readonly_literals
        raw = b'values :> []int{3, 4}'
        attr = b'@(rodata)\n'
        data = attr + raw.replace(b':>', b':=')
        segment = (0, len(attr), 'input', 0, len(raw), 'readonly-data', False)
        nodes = [('Declaration', 0, len(raw), -1)]
        record = readonly_literals(raw, data, [segment], nodes)
        self.assertEqual(len(record['checked']), 1)
        for segments in ([], [segment, segment]):
            with self.assertRaises(Mismatch):
                readonly_literals(raw, data, segments, nodes)

    def test_resource_forms(self):
        folder = self.app/'assets'
        folder.mkdir()
        (folder/'file.txt').write_bytes(b'hello')
        pkg = self.emit('package main\nH :: #load_hash("assets/file.txt", "fnv64a")\n'
                        'D :: #load_directory("assets")\nX :: #exists("absent")\nmain :: proc(){}\n')
        result = pkg.replay(*self.engine)
        self.assertEqual([r['op'] for r in result['files']['main.thor']['resources']],
                         ['load_hash', 'load_directory', 'exists'])
        self.mutate(pkg, b'fnv64a', b'crc32')
        self.mutate(pkg, b'/assets/file.txt', b'/assets/new.txt')
        self.mutate(pkg, b'#exists', b'#load')
        (folder/'added').write_bytes(b'')
        with self.assertRaisesRegex(Mismatch, 'resource changed'):
            pkg.check()
        (folder/'added').unlink()
        (self.app/'absent').write_text('')
        with self.assertRaisesRegex(Mismatch, 'resource changed'):
            pkg.check()

    def test_driver(self):
        pkg = self.emit('package main\nmain :: proc(){ x := 1; { x := 2; x = 3 }; x = 4 }\n')
        argv = [sys.executable, str(base.ROOT/'tools/verify_translation.py'), '--compiler', str(base.RUST),
                '--project', '--operands', '--json', str(self.app)]
        for label, options, expected in [('fresh', [], (0, 'accounted')),
                                         ('saved', ['--odin', str(self.folder)], (0, 'accounted')),
                                         ('wrong', ['--odin', str(self.folder)], (1, 'mismatch'))]:
            if label == 'wrong':
                (self.folder/'main.odin').write_bytes(pkg.output[self.source].replace(b'x = 4', b'x = 5'))
            run = subprocess.run(argv + options, capture_output=True, text=True, timeout=180)
            with self.subTest(mode=label):
                row = json.loads(run.stdout)
                self.assertEqual((run.returncode, row['status']), expected, row)
                if not run.returncode:
                    self.assertEqual(row['theorem'], 'ThorPackage.package_checked')
                    self.assertTrue(row['files']['main.thor']['active'])

    def test_snapshot(self):
        dep = self.dependency()
        asset = self.app/'x.txt'
        asset.write_text('data')
        pkg = self.emit('package main\nimport s "stuff"\nDATA :: #load("x.txt")\n'
                        'run :: proc(i:int)->int{return s.foo(i)}\nmain :: proc(){}\n')
        for path in (dep, asset, self.folder/'stuff/a.odin'):
            original = path.read_bytes()
            path.write_bytes(original+b' ')
            with self.assertRaises(Mismatch):
                pkg.check()
            path.write_bytes(original)
        for path in (self.app/'new.odin', self.folder/'new.odin'):
            path.write_bytes(b'package main\n')
            with self.assertRaises(Mismatch):
                pkg.check()
            path.unlink()
        lean, script = self.engine

        def changed_after_kernel(name):
            result = lean(name)
            if 'theorem admitted' in script.read_text():
                dep.write_text('package useful\n')
            return result

        with self.assertRaisesRegex(Mismatch, 'input changed'):
            pkg.replay(changed_after_kernel, script)

    def test_candidate_inventory(self):
        pkg = self.emit('package main\nmain :: proc(){}\n')
        path = self.folder/'main.odin'
        saved = path.read_bytes()
        path.unlink()
        with self.assertRaises(Mismatch):
            pkg.bind(self.folder)
        path.write_bytes(saved)
        (self.folder/'unlisted.odin').write_bytes(saved)
        with self.assertRaises(Mismatch):
            pkg.bind(self.folder)
        (self.app/'collision.thor').write_bytes(saved)
        (self.app/'collision.odin').write_bytes(saved)
        with self.assertRaises(Outside):
            Package(self.app).read()
