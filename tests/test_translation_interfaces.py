"""Runtime trust, foreign call sites and worker scheduling on the translation boundary."""

from pathlib import Path
import os
import shutil
import subprocess
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as base
from tests.test_translation_program import CLASSIFY, SIGN
from tools import translation_interfaces as api, translation_structure, verify_translation as verify
from tools.translation_flow import EXPOSED
from tools.translation_pair import QUALIFIED
from tools.translation_program import verify_program
from tools.translation_sites import Outside

FIX = Path(__file__).parent / 'fixtures/composition'
WINDOW = '''package main
import r "vendor:raylib"
main :: proc() {
    r.InitWindow(800, 600, "title")
    if !r.IsWindowReady() {return}
    r.BeginDrawing()
    r.DrawText("ok", 3, 5, 12, r.RED)
    r.EndDrawing()
    r.CloseWindow()
}
'''

NATIVE = '''package main
import "thor:basic"
twice :: proc(x:int) -> int {return 2*x}
pair :: proc(x:int) -> (value, neg:int) {return x,-x}
label :: fn(x:int) -> string {return f"{x}:{x+1}"}
main :: proc() {
    values := []int{4,2,2,1}
    small := []int{9,8}
    rows := basic.zip(left=values,right=small)
    if len(rows)!=2 || rows[1].left!=2 || rows[1].right!=8 {panic("zip")}
    small[0] = 7
    if rows[0].right!=7 {panic("borrow")}
    ordered ~:= basic.sorted(values)
    if ordered[0]!=1 || ordered[1]!=2 || ordered[2]!=2 || ordered[3]!=4 ||
        values[0]!=4 {panic("permutation")}
    doubled := basic.fmap(values, twice)
    defer delete(doubled)
    if doubled[-1]!=2 || doubled[-4]!=8 || len(doubled[4:])!=0 {panic("bounds")}
    take ~:= [n for n in doubled if n>3]
    if len(take)!=3 || take[0]!=8 || take[2]!=4 || basic.sum(take)!=16 {panic("builder")}
    if !basic.and() || basic.or() {panic("identity")}
    v,good := basic._u8("255")
    _,bad := basic._u8("256")
    if v!=255 || !good || bad {panic("status")}
    tag ~:= label(4)
    if tag!="4:5" {panic("promotion")}
    {
        context.allocator = basic.scoped_arena()
        a := make([]int, 2)
        a[0]=3
        h := basic.hash(a)
        if h!=basic.hash([]int{3,0}) {panic("hash")}
    }
    counts := []int{0,1,3,11}
    for w in counts {
        mapped := basic.pmap(values, pair, workers=w)
        defer delete(mapped)
        if len(mapped)!=len(values) {panic("size")}
        for x,i in mapped {
            if x.value!=values[i] || x.neg != -values[i] {panic("order")}
        }
    }
    basic.print("checked",tag)
}
'''


class Interfaces(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp

    def test_native(self):
        self.source.write_text(NATIVE)
        for path, expected in [(self.app, 'checked 4:5'), (base.ROOT/'examples/deepclone', 'deepclone demo passed')]:
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(project=path.name, flags=flags):
                    result = subprocess.run([str(base.RUST), 'run', str(path), '--output-dir', str(self.root/'out'),
                                             '--cache-dir', str(self.root/'cache'), *flags],
                                            cwd=self.root, capture_output=True, text=True, timeout=180)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn(expected, result.stdout.splitlines())

    def sites(self, text):
        self.source.write_text(text)
        record = translation_structure.collect(base.RUST, self.app)
        return record['files'][self.source.name]['external_calls']

    def test_window(self):
        sites = self.sites(WINDOW)
        self.assertEqual([x['protocol']['step'] for x in sites], list(range(6)))
        self.assertEqual({x['protocol']['order'] for x in sites}, {'matched'})
        self.assertEqual({x['status'] for x in sites}, {'contract-required'})
        self.assertEqual(sites[0]['protocol']['parameters'][-1], 'retain-static')
        self.assertEqual(sites[3]['protocol']['parameters'][0], 'borrow-text')
        for old, new in [('800', '0'), ('600', '4097'), ('"title"', 'dynamic_title'),
                         ('"title"', '"a\\x00b"'), ('"ok", 3', '3, "ok"'), ('12, r.RED', '12'),
                         ('r.RED', 'r.UNKNOWN'), ('r.EndDrawing()', ''), ('r.CloseWindow()', ''),
                         ('r.BeginDrawing()', 'r.EndDrawing()'),
                         ('if !r.IsWindowReady() {return}', ''),
                         ('if !r.IsWindowReady() {return}', 'r.IsWindowReady()'),
                         ('!r.IsWindowReady()', 'r.IsWindowReady()'),
                         ('{return}', '{}'), ('{return}', '{return} else {}'),
                         ('r.BeginDrawing()', 'if true {r.BeginDrawing()}'),
                         ('r.CloseWindow()', 'other()\n    r.CloseWindow()')]:
            with self.subTest(change=(old, new)):
                changed = self.sites(WINDOW.replace(old, new))
                self.assertNotIn('matched', [s.get('protocol', {}).get('order') for s in changed])

    def test_unknown(self):
        for old, new in [('vendor:raylib', 'vendor:other'), ('vendor:raylib', 'core:unknown')]:
            sites = self.sites(WINDOW.replace(old, new))
            self.assertEqual(len(sites), 6)
            self.assertEqual({s['status'] for s in sites}, {'contract-required'})
            self.assertFalse(any('protocol' in s for s in sites))
        text = WINDOW.replace('r.BeginDrawing()', 'r.Other()\n    r.BeginDrawing()')
        changed = self.sites(text)
        self.assertEqual([s['protocol']['order'] for s in changed if 'protocol' in s], ['needs-path']*6)

    def test_sources(self):
        folder = self.root/'runtime/sample'
        folder.mkdir(parents=True)
        src = folder/'a.odin'
        src.write_text('package sample')
        before = api.tree_identity(folder.parent)
        src.rename(folder/'b.odin')
        moved = api.tree_identity(folder.parent)
        self.assertNotEqual(before, moved)
        src.write_text('package sample\nA :: 1')
        after = api.tree_identity(folder.parent)
        self.assertNotEqual(moved, after)
        # If this system permits symbolic links, no partial digest is accepted.
        try:
            (folder/'linked.odin').symlink_to(src)
        except OSError:
            return
        self.assertIsNone(api.package_id(folder))
        with self.assertRaises(Outside):
            api.tree_identity(folder.parent)

    def test_declarations(self):
        public = {label+'::'+member for label, names in EXPOSED.items() for member in names}
        self.assertFalse((public | QUALIFIED) - api.OPERATIONS.keys())
        for label, role, binding in [('vendor:abc', None, None), ('thor:absent', None, None),
                                     (None, 'mystery', None), (None, None, 'builtin/missing'),
                                     (None, None, 'core:fmt::missing')]:
            with self.subTest(label=label, role=role, binding=binding), self.assertRaises(Outside):
                api.complete(base.ROOT, {label} if label else set(), {role} if role else set(),
                             [binding] if binding else [], 'normal')
        data = b'// import "core:missing"\nimport alias "core:fmt"\nx :: "import"'
        self.assertEqual(api.support_imports(data, False), ['core:fmt'])
        with self.assertRaises(Outside):
            api.support_imports(b'import thing "relative"', False)

    def test_worker_source(self):
        # Bind the scheduler model to reviewed successful and fallback
        # paths. This guards drift in source shape, not native scheduling.
        data = (base.ROOT/'runtime/parallel/native/workers.odin').read_bytes()
        tokens = [t.text for t in api.scan_source(data, thor=False) if not t.trivia]
        text = ' '.join(tokens)

        def shape(raw):
            order = ('rows , err := make', 'if err == nil && len ( rows ) != count',
                     'tasks , err := allocate_rows', 'if err != nil { for & item in work { run ( & item ) } return }',
                     'defer delete ( tasks , allocator )', 'task . thread = thread . create ( entry )',
                     'if task . thread != nil { task . thread . data = & task ; thread . start ( task . thread ) }',
                     'run ( & work [ 0 ] )', 'if task . thread == nil { run ( task . work ) }',
                     'if task . thread != nil { thread . join ( task . thread )',
                     'thread . destroy ( task . thread )')
            start = 0
            for pattern in order:
                i = raw.find(pattern, start)
                if i < 0:
                    return False
                start = i + len(pattern)
            return all(raw.count(x) == n for x,n in (
                ('work , work_error := allocate_rows', 1),
                ('work , err := allocate_rows', 1),
                ('result , err := allocate_rows', 1),
                ('task . run ( task . work )', 1),
                ('work . result [ i ] = call_value ( work . calculate , work . jobs [ i ]', 1),
                ('result [ i ] = call_value ( calculate , job', 1),
                ('run_chunks ( work , run , allocator , worker_allocator )', 2),
                ('base , extra := len ( jobs ) / workers , len ( jobs ) % workers', 2),
                ('end := start + base + int ( i < extra )', 2),
                ('inherited . temp_allocator = context . temp_allocator', 1),
                ('thread . join ( task . thread )', 1)))

        self.assertTrue(shape(text))
        for old,new in [('allocate_rows','make'), ('!= count','== count'),
                        ('thread . join','thread . destroy'), ('thread == nil','thread != nil'),
                        ('i < extra','i <= extra'), ('result [ i ]','result [ 0 ]'),
                        ('work . jobs [ i ]','work . jobs [ 0 ]'), ('run ( & work [ 0 ] )',''),
                        ('inherited . temp_allocator = context . temp_allocator','')]:
            with self.subTest(old=old):
                self.assertFalse(shape(text.replace(old,new)))

    def test_sdk(self):
        sdk = self.root/'sdk'
        for name in ('core/fmt', 'base/builtin'):
            folder = sdk/name
            folder.mkdir(parents=True)
            (folder/'a.odin').write_text('package '+folder.name)
        with patch.dict(os.environ, ODIN_ROOT=str(sdk)):
            first = api.complete(base.ROOT, set(), set(), ['core:fmt::println'], 'normal')
            (sdk/'core/other.odin').write_text('package other')
            second = api.complete(base.ROOT, set(), set(), ['core:fmt::println'], 'normal')
            self.assertEqual(first['packages'], second['packages'])
            self.assertNotEqual(first['trees']['core'], second['trees']['core'])
            (sdk/'core/fmt/a.odin').unlink()
            with self.assertRaises(Outside):
                api.complete(base.ROOT, set(), set(), ['core:fmt::println'], 'normal')

    def test_runtime_closure(self):
        from tools.translation_project import collect
        project = collect(base.RUST, base.ROOT/'examples/imports', verify.Unit, cache=self.root/'cache')
        # Exercise the actual generated imports independently of the
        # application ledger. The kernel replay below also checks that ledger.
        record = api.dependency_report([], 'normal', support=project.trusted)
        packages = record['packages']
        for label in ('core:thread', 'core:mem/virtual', 'thor:graph', 'thor:hash', 'thor:parallel/native',
                      '__thor_runtime:sequence', 'thor:intrinsics', 'thor:basic'):
            self.assertEqual(packages[label]['status'], 'trusted')
        self.assertIn(['parallel/native/workers.odin','core:thread'], record['runtime_imports'])
        pair = project.trusted['parallel/pmap.thor']
        pair['imports']['target'].append('__thor_project:wrong/runtime/parallel')
        with self.assertRaises(Outside):
            api.dependency_report([], 'normal', support=project.trusted)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_certificates(self):
        from tools.check_vet_source import FUNCTIONS
        from tools.translation_project import collect
        models = tuple(dict.fromkeys((*FUNCTIONS, *verify.PROJECT_MODELS, 'VetWorkers', 'ThorRegions', 'ThorContracts',
                                     'ThorHelpers', 'ThorCollections', 'ThorForeign', 'ThorWorkers')))
        self.source.write_text(CLASSIFY)
        unit = verify.extract(base.RUST.resolve(), self.source, cache=self.root/'cache')
        with verify.kernel(models) as (lean, script):
            from contextlib import nullcontext
            lean(str(FIX/'interfaces.lean'))
            parts = verify_program(unit, lambda _: nullcontext((lean,script)), models)
            report = api.program_manifest(unit, parts)
            self.assertEqual(report['ledger'], 'ThorInterfaces.uses')
            self.assertIn('type-library', report['helpers'])
            self.source.write_text(SIGN)
            printed = verify.extract(base.RUST.resolve(), self.source, cache=self.root/'cache')
            parts = verify_program(printed, lambda _: nullcontext((lean,script)), models)
            report = api.program_manifest(printed, parts)
            self.assertIn('core:fmt::println', report['bindings'])
            self.assertEqual(report['packages']['core:fmt']['status'], 'trusted')
            # Feed actual positional witnesses back to the independent
            # transition and argument specifications. An unrecognized mode
            # must fail here instead of disappearing from the projection.
            events = dict(InitWindow='init', IsWindowReady='guardReady', BeginDrawing='beginFrame',
                          DrawText='text', EndDrawing='endFrame', CloseWindow='close')
            path = []
            replay = ['import ThorForeign', 'open ThorForeign']
            for site in self.sites(WINDOW):
                op = '.' + events[site['binding'].split('::')[1]]
                path.append(op)
                args = []
                for i, v in enumerate(site['protocol']['arguments']):
                    evidence = dict(static='.literal', literal='.scalar', constant='.scalar')[v]
                    args.append(f'⟨{i},{evidence}⟩')
                replay.append(f"example : validate [] (signature {op}) [{','.join(args)}] := by decide +kernel")
            replay.append(f"example : run .cold [{','.join(path)}] = some .closed := by decide +kernel")
            script.write_text('\n'.join(replay))
            lean(str(script))
            project = collect(base.RUST, base.ROOT/'examples/imports', verify.Unit, cache=self.root/'cache')
            project.replay(lean, script)
            actual = api.project_manifest(project, ['thor:basic::sorted'])
            self.assertIn('core:thread', actual['packages'])
            self.assertTrue(actual['imports'])
            self.assertEqual(actual.pop('evidence_sha256'), api.identity(actual))
