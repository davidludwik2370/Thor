"""Source and Odin references are resolved separately before comparison."""

from pathlib import Path
import json
import shutil
import subprocess
import unittest

from tests import test_rust_compiler as base
from tools.translation_flow import EXPOSED
from tools.translation_names import Workspace, paired, array
from tools.translation_sites import Outside, Mismatch
from tools.translation_structure import Tree
from tools.verify_translation import kernel

SCOPE = """package main
import "core:fmt"
main :: proc() {
    k := 3
    {
        k := k+1
        fmt.println(left(k))
    }
    fmt.println(right(k))
}
left :: proc(k:int) -> int { return k+1 }
right :: proc(k:int) -> int { return k-1 }
"""

HEADER = """package main
import "core:fmt"
choose :: proc(x:$T, $R:typeid = T) -> R { return R(x) }
main :: proc(){ fmt.println(choose(3)) }
"""


class Resolution(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def units(self, files):
        home = self.root / ('p' + str(len(list(self.root.iterdir()))))
        home.mkdir()
        for p, text in files.items():
            path = home / p
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(text, encoding='utf8')
        proc = subprocess.run(
            [str(base.RUST), 'ast', str(home), '--cache-dir', str(self.root / 'cache')],
            cwd=self.root,
            capture_output=True,
            timeout=45,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        trees = {}
        for s in json.loads(proc.stdout)['sources']:
            path = Path(s['path'])
            if not path.is_relative_to(home) or s['frontend']['excluded']:
                continue
            trees[path.relative_to(home).as_posix()] = Tree(path, path.read_bytes(), s['frontend']).check()
        return Workspace(trees, EXPOSED).units

    def unit(self, text, filename='main.thor'):
        return self.units({filename: text})[filename]

    def test_parameters(self):
        unit = self.unit(HEADER).resolve()
        self.assertEqual(unit.pending, {})
        words = [unit.t.spelling((n['start'], n['end'])) for n in unit.ns if n['kind'] == 'TypeidType']
        self.assertEqual(words, ['typeid'])
        self.assertEqual(len({u.resolve() for u in unit.references.values() if u.name == 'R'}), 1)
        for name in ('T', 'R'):
            self.assertIn(name, [u.name for u in unit.references.values()])

    def test_scope(self):
        u = self.unit(SCOPE).resolve()
        self.assertEqual(u.pending, {})
        keys = [v.resolve() for v in u.references.values() if v.name == 'k']
        self.assertEqual(keys[0], keys[2])
        self.assertNotEqual(keys[0], keys[1])
        self.assertEqual(len(set(keys)), 4)
        self.assertIn('.::left', [v.resolve() for v in u.references.values()])
        self.source.write_text(SCOPE)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            proc = self.invoke('rust', flags=flags, directory=True)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(proc.stdout.splitlines(), ['5', '2'])

    def test_imports(self):
        lib = 'package lib\nvalue :: 3\n@(private="file") hidden :: 4\n'
        other = 'package main\nother :: proc(){ _=value }\n'
        for imp in ('* "lib"', '_ "lib" / value', '"lib" / value'):
            main = f'package main\nimport {imp}\nmain :: proc(){{ x:=value; {{ value:=x; _=value }} }}\n'
            files = {'main.thor': main, 'lib/api.odin': lib, 'other.thor': other}
            units = self.units(files)
            u = units['main.thor']
            values = [q.resolve() for q in u.uses() if q.name == 'value']
            self.assertEqual(values[0], 'lib::value')
            self.assertNotEqual(values[1], values[0])
            with self.assertRaisesRegex(Outside, 'unknown declaration'):
                units['other.thor'].uses()
            qualified = main.replace(imp, 'alias "lib"').replace('x:=value', 'x:=alias.value')
            files['main.thor'] = qualified
            native = self.units(files)['main.thor']
            paired(u.uses(), native.uses())
            files['main.thor'] = qualified.replace('alias.value', 'alias.hidden')
            hidden = self.units(files)['main.thor']
            with self.assertRaisesRegex(Outside, 'unknown declaration'):
                hidden.uses()

    def test_using(self):
        text = """package main
Row :: struct { item: int }
run :: proc(using a:Row) -> int { return item }
take :: proc(a:Row) -> int { using a; return item }
main :: proc() {}
"""
        unit = self.unit(text)
        items = [q.resolve() for q in unit.uses() if q.name == 'item']
        self.assertEqual(len(items), 2)
        self.assertNotEqual(*items)
        self.assertTrue(all(k.endswith('.item') for k in items))
        both = text.replace('using a:Row', 'using a:Row, using b:Row')
        with self.assertRaisesRegex(Outside, 'ambiguous'):
            self.unit(both).uses()

    def test_collection_before_binding(self):
        text = """package main
main :: proc() {
    xs := [2]int{1,2}
    for &xs in xs { xs += 1 }
}
"""
        unit = self.unit(text)
        uses = [q for q in unit.uses() if q.name == 'xs']
        self.assertEqual(len(uses), 2)
        self.assertNotEqual(uses[0].resolve(), uses[1].resolve())
        self.assertTrue(uses[0].resolve().endswith('xs@1'))
        self.assertTrue(uses[1].resolve().endswith('xs@2'))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_identity_replay(self):
        self.source.write_text(SCOPE)
        built = self.invoke('rust', 'transpile', directory=True)
        self.assertEqual(built.returncode, 0, built.stderr)
        (generated,) = list((self.root / 'rust').rglob('main.odin'))
        emitted = generated.read_text()
        src = self.unit(SCOPE).uses()
        dst = self.unit(emitted, 'main.odin').uses()
        valid = paired(src, dst)
        # Same number of references, same signature, another procedure.
        changed = emitted.replace('left(k)', 'right(k)')
        wrong = self.unit(changed, 'main.odin').uses()
        with self.assertRaisesRegex(Mismatch, 'left became .*right'):
            paired(src, wrong)
        # Demonstrate the mutation is valid Odin with different behavior.
        path = self.root / 'mutated'
        path.mkdir()
        (path / 'main.odin').write_text(changed)
        run = subprocess.run(
            [
                str(base.RUST),
                'run',
                str(path),
                '--output-dir',
                str(self.root / 'bad'),
                '--cache-dir',
                str(self.root / 'cache'),
            ],
            cwd=self.root,
            text=True,
            capture_output=True,
            timeout=90,
        )
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.splitlines(), ['3', '2'])
        false = f'checks {array(q.lean() for q in src)} {array(q.lean() for q in wrong)}'
        with kernel(('ThorNames',)) as (lean, script):
            script.write_text(
                'import ThorNames\nopen ThorNames\n'
                + f'example : {valid} = true := by decide +kernel\n'
                + f'example : {false} = false := by decide +kernel\n'
            )
            lean(str(script))

    def test_layout_and_identity(self):
        from tools.translation_identity import Types

        decls = """package main
import "core:fmt"
A :: struct { a,b:u8, c:i32 }
B :: struct($T:typeid) { v:T, ok:bool }
C :: B(u32)
D :: distinct i32
E :: distinct i32
F :: proc(x:int)->(sum:int, ok:bool)
Z :: []i32
Alias :: A
Nested :: struct { s: string, more: [2]C, callback: F }
Buffer :: [dynamic]u8
Index :: map[int]string
"""
        keys = ['A', 'C', 'D', 'E', 'F', 'Z', 'Alias', 'Nested', 'Buffer', 'Index']
        self.source.write_text(
            decls
            + 'main :: proc(){\n'
            + ''.join(f'fmt.println(size_of({key}),align_of({key}))\n' for key in keys)
            + '}\n'
        )
        unit = self.unit(self.source.read_text())
        table = Types(unit.work, 'arm64')
        ts = [table.named('.::' + k) for k in keys]
        expected = [t.layout(table.word) for t in ts]
        self.assertEqual(
            expected,
            [(8, 4), (8, 4), (4, 4), (4, 4), (8, 8), (16, 8), (8, 4), (40, 8), (40, 8), (32, 8)],
        )
        self.assertNotEqual(ts[2].subst({}), ts[3].subst({}))
        self.assertEqual(ts[0].subst({}), ts[6].subst({}))
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            run = self.invoke('rust', flags=flags, directory=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual([tuple(map(int, line.split())) for line in run.stdout.splitlines()], expected)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_indexed_layouts(self):
        from tools.translation_identity import Types

        decls = """package main
import "core:fmt"
Ordinal :: enum i16 { First=-1, Second, Last }
Disk :: enum u16 { A=1, B, C=9 }
Alias :: Disk
Num :: #sparse /* gap */ [Alias]int
Table :: [Ordinal]u32
Bits :: bit_set[Disk; u32]
Small :: bit_set[Ordinal]
Holes :: bit_set[Disk]
Interval :: bit_set[1..=16]
Open :: bit_set[1..<17]
Inline :: [dynamic;3]u128
Odd :: [dynamic;7]u8
Zero :: [0]u16
More :: union { [9]u8, u64, u128 }
Tiny :: union { [9]u8, u32 }
Ptr :: union { ^u32 }
One :: union { u32 }
Rec :: union { ^Rec, i32 }
Names :: [4]cstring
"""
        keys = 'Num Table Bits Small Holes Interval Open Inline Odd Zero More Tiny Ptr One Rec Names'.split()
        self.source.write_text(
            decls
            + 'main :: proc(){\n'
            + ''.join(f'fmt.println(size_of({k}),align_of({k}))\n' for k in keys)
            + '}\n'
        )
        u = self.unit(self.source.read_text())
        table = Types(u.work, 'arm64')
        types = [table.named('.::' + k) for k in keys]
        expected = [t.layout(table.word) for t in types]
        self.assertEqual(
            expected,
            [
                (72, 8),
                (12, 4),
                (4, 4),
                (1, 1),
                (2, 2),
                (2, 2),
                (2, 2),
                (64, 16),
                (16, 8),
                (0, 2),
                (32, 16),
                (16, 4),
                (8, 8),
                (8, 4),
                (16, 8),
                (32, 8),
            ],
        )
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            run = self.invoke('rust', flags=flags, directory=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual([tuple(map(int, line.split())) for line in run.stdout.splitlines()], expected)
        proof = ['import ThorIdentity', 'open ThorIdentity', 'def env : Env := fun _ => none']
        for t, (w, a) in zip(types, expected):
            proof.append(f'example : layout 8 {t.lean()} = some ⟨{w},{a}⟩ := by decide +kernel')
        for key, old, new in [
            ('Num', 'B, C', 'B=4, C'),
            ('Odd', ';7]', ';6]'),
            ('Tiny', '[9]u8, u32', 'u32, [9]u8'),
            ('Table', '-1', '0'),
        ]:
            other = self.unit(decls.replace(old, new), 'main.odin')
            changed = Types(other.work, 'arm64').named('.::' + key)
            orig = types[keys.index(key)]
            self.assertEqual(orig.layout(8), changed.layout(8))
            proof.append(
                f'example : equal env env {orig.lean()} {changed.lean()} = false := by decide +kernel'
            )
        with kernel(('ThorIdentity',)) as (lean, file):
            file.write_text('\n'.join(proof) + '\n')
            lean(str(file))

    def test_prefix_tag(self):
        u = self.unit('package main\nKey :: enum {A, B=4}\nX :: #sparse [Key]int\n')
        i = next(i for i, n in enumerate(u.ns) if n['kind'] == 'Directive')

        def altered():
            return Tree(u.t.path, u.t.data, {'nodes': nodes}).check()

        for change in ({'name': 'simd'}, {'end': u.ns[i]['start'] + 1}):
            nodes = [dict(n) for n in u.ns]
            nodes[i].update(change)
            with self.assertRaises(Mismatch):
                altered()
        nodes = [dict(n) for n in u.ns]
        nodes[nodes[i]['parent']]['op'] = 'soa'
        with self.assertRaises(Mismatch):
            altered()

    def test_promoted_fields(self):
        from tools.translation_identity import Types
        from tests.test_translation_library import TREE

        unit = self.unit(TREE)
        table = Types(unit.work, 'arm64')
        node = table.named('.::Node')
        self.assertEqual(node.layout(8), (56, 8))
        self.assertEqual(node.layout(8), table.named('.::Node').layout(8))
        (n,) = table.member(node, 'n')
        self.assertEqual(n[0], ['entry', 'n'])
        self.assertEqual(n[1].layout(8), (8, 8))
        self.assertEqual(table.member(node, 'n', direct=True), [])
        self.assertEqual(table.member(node, 'entry')[0][0], ['entry'])
        self.assertEqual(table.member(table.member(node, 'next')[0][1], 'n'), [n])
        both = TREE.replace('using entry: Entry,', 'using entry: Entry, using other: Entry,')
        u = self.unit(both)
        other = Types(u.work, 'arm64')
        self.assertEqual(
            [path for path, _ in other.member(other.named('.::Node'), 'n')], [['entry', 'n'], ['other', 'n']]
        )
        for bad in ['next: Node', 'next: [1]Node']:
            u = self.unit(TREE.replace('next: ^Node', bad))
            with self.assertRaisesRegex(Outside, 'unguarded'):
                Types(u.work, 'arm64').named('.::Node')

    def test_using(self):
        from tools.translation_pair import Side

        text = """package main
Inner :: struct { n:int }
Outer :: struct { using a:Inner, m:int }
Alias :: Outer
read :: proc(using v: ^Alias) -> int { return n + m }
get :: proc(v: Alias) -> int { using v; return n }
main :: proc() {}
"""
        u = self.unit(text)
        side = Side(u.work, 'arm64')
        used = {use.resolve() for use in u.uses(side.contextual)}
        selected = {k: v for k, v in u.work.projections.items() if k in used}
        self.assertEqual(sorted(path for _, path in selected.values()), [('a', 'n'), ('a', 'n'), ('m',)])
        for key, (root, route) in selected.items():
            _, actual, result = side.calls.projected(key)
            self.assertEqual(actual, route)
            self.assertEqual(result.layout(8), (8, 8))
            self.assertEqual(side.types.indirect(side.binding_type(root), route), '::read/' in root)
        key = next(k for k, (_, path) in selected.items() if len(path) == 2)
        u.work.projections[key] = (u.work.projections[key][0], ('m', 'n'))
        with self.assertRaisesRegex(Outside, 'unproved promoted'):
            side.calls.projected(key)
        u = self.unit(text.replace('using a:Inner', 'using a:^Inner'))
        side = Side(u.work, 'arm64')
        self.assertTrue(side.types.indirect(side.types.named('.::Outer'), ['a', 'n']))
        self.assertFalse(side.types.indirect(side.types.named('.::Outer'), ['a']))

    def test_comparator_defaults(self):
        text = (base.ROOT / 'tests/fixtures/composition/comparators/main.thor').read_text()
        u = self.unit(text)
        first = self.dispatch(u, 'lower(data)')
        last = self.dispatch(u, 'higher(data)')
        self.assertIn('<', first.selected()[0].params[1].fallback)
        self.assertIn('>', last.selected()[0].params[1].fallback)
        self.assertEqual(first.selected()[1], ((0,), ()))
        supplied = self.dispatch(u, 'lower(data, proc(i, j: int) -> bool {return i > j})')
        self.assertEqual(supplied.selected()[1], ((0,), (1,)))
        runtime = self.dispatch(
            self.unit(text.replace('before(data[0], data[1])', 'before(data[1], data[0])', 1)),
            'before(data[0], data[1])',
        )
        self.assertIn('/arg/before', runtime.selected()[0].key)
        self.assertTrue(runtime.templates[0].endswith('true⟩'))

    def test_recursive_types(self):
        from tools.translation_pair import Side, judgment

        program = (Path(__file__).parent / 'fixtures/composition/recursive/main.thor').read_text()
        u = self.unit(program)
        types = Side(u.work, 'arm64').types
        integers = types.named('.::IntNode')
        floats = types.named('.::RealNode')
        self.assertEqual(integers.layout(8), (16, 8))
        self.assertEqual(integers.layout(8), floats.layout(8))
        self.assertNotEqual(integers.subst({}), floats.subst({}))
        for ty, expected in [(integers, 'int'), (floats, 'f64')]:
            _, pointer = types.member(ty, 'next')[0]
            self.assertEqual(types.receiver(pointer), ty.subst({}))
            self.assertEqual(types.member(pointer, 'value')[0][1].args[0], expected)
            self.assertEqual(types.member(pointer, 'next')[0][1], pointer)
        judgment(u.work, self.unit(program).work, 'arm64')
        with self.assertRaises(Mismatch):
            judgment(u.work, self.unit(program.replace('Node(int)', 'Node(f64)')).work, 'arm64')
        for replacement, reason in [
            ('Node(T)', 'unguarded'),
            ('^Node([]T)', 'expanding'),
            ('^Node(T,T)', 'excess'),
        ]:
            bad = self.unit(program.replace('^Node(T)', replacement))
            side = Side(bad.work, 'arm64')
            with self.assertRaisesRegex(Outside, reason):
                side.types.named('.::IntNode')
            self.assertFalse(side.types.busy)
            self.assertFalse(side.types.substitution)

    def test_extra_type_roles(self):
        text = """package main
Aligned :: struct #align(16) { x: int }
Bits :: bit_set[0..=3;u16]
Flags :: bit_field u16 { a: u16 | 2, b: u16 | 14 }
main :: proc() {}
"""
        unit = self.unit(text)
        roles = {n['kind']: n['roles'] for n in unit.ns}
        for k, r in [('StructType', 'align'), ('BitSetType', 'underlying'), ('Field', 'bit_size')]:
            self.assertGreater(roles[k][r][1], roles[k][r][0])
        from tools.translation_identity import Types

        types = Types(unit.work, 'amd64')
        self.assertEqual(types.named('.::Aligned').layout(8), (16, 16))
        self.assertEqual(types.named('.::Flags').layout(8), (2, 2))
        with self.assertRaisesRegex(Outside, 'exceed'):
            Types(self.unit(text.replace('| 14', '| 15')).work, 'amd64').named('.::Flags')
        with self.assertRaisesRegex(Outside, 'alignment'):
            Types(self.unit(text.replace('align(16)', 'align(3)')).work, 'amd64').named('.::Aligned')

    def test_layout_modifiers(self):
        from tools.translation_identity import Types
        from tools.translation_pair import judgment

        text = (base.ROOT / 'tests/fixtures/composition/representation/main.thor').read_text()
        u = self.unit(text)
        types = Types(u.work, 'arm64')
        for k, expected in [
            ('Plain', (24, 8)),
            ('Aligned', (16, 16)),
            ('Packed', (11, 1)),
            ('Choice', (8, 8)),
            ('Flags', (2, 2)),
        ]:
            t = types.named('.::' + k)
            self.assertEqual(t.layout(8), expected)
        self.assertEqual(types.member(types.named('.::Packed'), 'b')[0][1].args[0], 'i64')
        _, _, proofs = judgment(u.work, self.unit(text).work, 'arm64')
        self.assertEqual(sum('ThorIdentity.layout' in q for q in proofs), 5)
        for changed in [
            text.replace('packed', 'raw_union'),
            text.replace('align(16)', 'align(8)'),
            text.replace('| 2', '| 3').replace('| 14', '| 13'),
        ]:
            with self.assertRaises(Mismatch):
                judgment(u.work, self.unit(changed).work, 'arm64')

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_type_kernel(self):
        from tools.translation_identity import Types

        text = """package main
Row :: struct($T:typeid) { a:T, b:u8 }
Entry :: Row(u32)
Copy :: Entry
Other :: distinct u32
Code :: distinct u32
main :: proc(){}
"""
        good = self.unit(text)
        a = Types(good.work, 'amd64')
        source = a.named('.::Entry')
        alias = a.named('.::Copy')
        native = self.unit(text.replace('Row(u32)', 'Row(i32)'), 'main.odin')
        signed = Types(native.work, 'amd64').named('.::Entry')
        fields = self.unit(text.replace('b:u8', 'c:u8'), 'main.odin')
        renamed = Types(fields.work, 'amd64').named('.::Entry')
        self.assertEqual(source.layout(8), signed.layout(8))
        self.assertEqual(source.layout(8), renamed.layout(8))
        script = """import ThorIdentity
open ThorIdentity
def env : Env := fun _ => none
"""
        for i, (lhs, rhs, answer) in enumerate(
            (
                (source, alias, True),
                (source, signed, False),
                (source, renamed, False),
                (a.named('.::Other'), a.named('.::Code'), False),
            )
        ):
            script += f'def a{i} : TypeTerm := {lhs.lean()}\ndef b{i} : TypeTerm := {rhs.lean()}\n'
            script += f'example : equal env env a{i} b{i} = {str(answer).lower()} := by decide +kernel\n'
            w, align = lhs.layout(8)
            script += f'example : layout 8 a{i} = some ⟨{w},{align}⟩ := by decide +kernel\n'
        with kernel(('ThorIdentity',)) as (lean, file):
            file.write_text(script)
            lean(str(file))

    def dispatch(self, unit, spelling):
        from tools.translation_dispatch import Calls
        from tools.translation_identity import Types

        sites = [
            i
            for i, n in enumerate(unit.ns)
            if n['kind'] == 'Call' and unit.t.spelling((n['start'], n['end'])) == spelling
        ]
        self.assertEqual(len(sites), 1, spelling)
        return Calls(Types(unit.work, 'amd64')).dispatch(unit, sites[0])

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_caller_metadata(self):
        from tools.translation_access import Permissions
        from tools.translation_pair import Side

        text = (base.ROOT / 'tests/fixtures/composition/metadata/main.thor').read_text()
        u = self.unit(text)
        given = self.dispatch(u, 'describe(num, expression="x")')
        self.assertEqual(given.selected()[1], ((0,), (1,), (), ()))
        self.assertEqual(self.dispatch(u, 'describe()').selected()[1], ((),) * 4)
        changed = self.dispatch(self.unit(text.replace('call :>', 'call :=')), 'describe()')
        auto = self.dispatch(u, 'describe()')
        variants = []
        for site in ('describe(2, "x", "bad")', 'describe(call="bad")'):
            other = self.dispatch(self.unit(text.replace('describe()', site)), site)
            with self.assertRaises(Outside):
                other.selected()
            variants.append(other)
        for lhs in ['location.line = 0', 'call = "other"']:
            replaced = self.unit(text.replace('fmt.println', lhs + '\n    fmt.println'))
            side = Side(replaced.work, 'arm64')
            replaced.uses(side.contextual)
            with self.assertRaisesRegex(Outside, 'write permission'):
                Permissions(side).evidence()
        with kernel(('ThorIdentity', 'ThorDispatch')) as (lean, script):
            script.write_text(
                'import ThorDispatch\nopen ThorDispatch\nset_option maxRecDepth 4096\n'
                + f'example : {given.compare(given)} = true := by decide +kernel\n'
                + f'example : {auto.judgment(changed)} = false := by decide +kernel\n'
                + ''.join(f'example : {x.judgment(x)} = false := by decide +kernel\n' for x in variants)
            )
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_permission_paths(self):
        from tools.translation_access import Permissions
        from tools.translation_pair import Side

        def derive(text):
            u = self.unit('package main\n' + text + '\n')
            side = Side(u.work, 'arm64')
            u.uses(side.contextual)
            g = Permissions(side)
            proof = g.evidence()
            self.assertEqual(len(proof), 1)
            return proof[0]

        generic = (
            (base.ROOT / 'tests/fixtures/composition/generic_access/main.thor').read_text().split('\n', 1)[1]
        )
        derive(generic)
        for old, new in [
            ('replace(dst, a)', 'replace(src,a)'),
            ('#mut xs', '#ro xs'),
            ('return xs[0] }\nmain', 'xs[0]=4; return xs[0] }\nmain'),
            ('fmt.println(left, dst, right)', 'right = 5'),
            ('fmt.println(left, dst, right)', '_ = &left'),
            ('fmt.println(left, dst, right)', '_ = &src[1]'),
            ('fmt.println(left, dst, right)', 'w: []int; w=src'),
        ]:
            with self.subTest(new=new), self.assertRaisesRegex(Outside, 'write permission'):
                derive(generic.replace(old, new))
        projection = """
Inner :: struct { xs: []int }
Container :: struct { using inner: Inner }
main :: proc(){
    source :> []int{2,3}
    row := Container{Inner{source}}
    using row
    BODY
}
"""
        derive(projection.replace('BODY', '_ = xs[0]'))
        for operation in ['xs[0] = 7', 'copy := xs; copy[0] = 7', 'row.xs[0] = 7']:
            with self.subTest(operation=operation), self.assertRaisesRegex(Outside, 'write permission'):
                derive(projection.replace('BODY', operation))

        procs = """
take_tail :: proc(input: []int) -> []int {return input[1:]}
copy_to :: proc(src, dst: []int) {copy(dst,src)}
via :: proc(xs: []int) {copy_to(xs,xs)}
read :: proc(#ro input: []int) -> int {return len(input)}
needs :: proc(#mut first, second: []int) {_ = len(first)}
"""
        start = (
            procs
            + """
main :: proc() {
    storage := make([]int, 3)
    defer delete(storage)
    view :> storage
    another :> take_tail(view)
"""
        )
        good = derive(
            start
            + """
    storage[1] = 5
    needs(second=view,first=storage)
    copy_to(another,storage)
    saved := view[1]
    saved = 9
    original :> [1,2]
    fresh := original
    fresh[1] = saved
    if read(view) != 3 {panic("size")}
}"""
        )
        self.assertIn('/result/0', good)
        for tail in (
            'view[0]=9',
            'another[0]=8',
            'via(view)',
            'copy_to(storage,another)',
            'needs(view,storage)',
            'needs(second=storage,first=view)',
            'hidden := take_tail(view)',
            'defer via(view)',
            'for &x in view {x = 7}',
            'x :> 3; x=0',
        ):
            with self.subTest(tail=tail), self.assertRaisesRegex(Outside, 'write permission'):
                derive(start + tail + '\n}')
        with self.assertRaisesRegex(Outside, 'write permission'):
            derive('never_called :: proc(#ro input: []int) {input[0]=3}\nmain :: proc() {}')

        from tools.verify_translation import PROJECT_MODELS

        with kernel(PROJECT_MODELS) as (lean, file):
            file.write_text(
                'import ThorDispatch\n'
                + f'example : {good} = true := by decide +kernel\n'
                + """
open ThorAccess
def g : Graph := ⟨["root"],[("root","arg"),("arg","copy"),("copy","arg")],["independent"]⟩
example : check g ["root","arg","copy"] = true := by decide +kernel
example : check g ["root"] = false := by decide +kernel
example : check g ["root","arg"] = false := by decide +kernel
example : check {g with writes := ["copy"]} ["root","arg","copy"] = false := by decide +kernel
"""
            )
            lean(str(file))

    def test_text_shadow(self):
        from tools.translation_pair import Side

        for binding, valid in [('N :: 2', True), ('N := 2', False), ('N :: "!"', False)]:
            u = self.unit('package main\nN :: 5\nmain :: proc(){' + binding + '; text := "a"*N; _ = text}\n')
            side = Side(u.work, 'arm64')
            u.uses(side.contextual)
            positions = {(n['start'], n['end']): False for n in u.ns if n['kind'] == 'Binary'}
            self.assertEqual(len(positions), 1)
            if valid:
                side.constant_text(u, positions)
            else:
                with self.assertRaises(Outside):
                    side.constant_text(u, positions)

    def test_checked_specializations(self):
        from dataclasses import replace

        src = (base.ROOT / 'examples/pure_callbacks/demo.thor').read_text()
        fresh = self.dispatch(self.unit(src), 'apply(7, square)')
        self.assertEqual(fresh.selected()[0].key, '.::apply')
        self.assertIn('.::square/arg/T', fresh.actuals[1])
        # The outer argument and the callback's own parameter are distinct
        # type variables even though both are printed as $T.
        self.assertIn('.::apply/arg/T', fresh.templates[0])
        dependent = (base.ROOT / 'tests/fixtures/composition/dependent/main.thor').read_text()
        query = self.dispatch(self.unit(dependent), 'apply(n,up)')
        code = ['import ThorDispatch', 'open ThorDispatch', 'set_option maxRecDepth 4096']
        for d in (fresh, query):
            code.append(f'example : {d.compare(d)} = true := by decide +kernel')

            def wrong(text):
                self.assertIn('(.atom "int" 8 8)', text)
                return text.replace('(.atom "int" 8 8)', '(.atom "bool" 1 1)', 1)

            # Preserve the claimed selected procedures and slots. Corrupt
            # only their derivation, on both sides in exactly the same way.
            changed = replace(d, templates=(wrong(d.templates[0]),))
            code.append(f'example : {changed.judgment(changed)} = false := by decide +kernel')
            false_actual = replace(d, actuals=(d.actuals[0], wrong(d.actuals[1])))
            code.append(f'example : {false_actual.judgment(false_actual)} = false := by decide +kernel')
        witness = query.templates[0]
        alternate = witness.replace(', 1, [(false, (.variable', ', 0, [(false, (.variable')
        self.assertNotEqual(alternate, witness)
        broken = replace(query, templates=(alternate,))
        code.append(f'example : {broken.judgment(broken)} = false := by decide +kernel')
        with kernel(('ThorIdentity', 'ThorDispatch')) as (lean, file):
            file.write_text('\n'.join(code) + '\n')
            lean(str(file))
        changed = src.replace('square :: fn(value: $T) -> T', 'square :: fn(value: $T) -> bool')
        with self.assertRaisesRegex(Outside, 'incompatible generic callback'):
            self.dispatch(self.unit(changed), 'apply(7, square)')

    def test_dependent_result(self):
        source = (base.ROOT / 'tests/fixtures/composition/dependent/main.thor').read_text()
        unit = self.unit(source)
        choice, slots = self.dispatch(unit, 'apply(n,up)').selected()
        self.assertEqual(slots, ((0,), (1,)))
        self.assertEqual(list(choice.results.fields())[0][1].args, ('int', 8, 8))
        updated = source.replace('-> int {return n+1}', '-> bool {return n==4}')
        boolean = self.dispatch(self.unit(updated), 'apply(n,up)')
        self.assertEqual(list(boolean.selected()[0].results.fields())[0][1].args, ('bool', 1, 1))
        with self.assertRaisesRegex(Outside, 'argument type differs'):
            self.dispatch(self.unit(source.replace('f(T{})', 'f(bool{})')), 'apply(n,up)')
        # An ordinary unqualified function of this name is not an intrinsic.
        with self.assertRaisesRegex(Outside, 'unknown type query'):
            self.dispatch(self.unit(source.replace('ti.result_type_of', 'result_type_of')), 'apply(n,up)')
        callbacks = self.unit((base.ROOT / 'examples/default_callbacks/demo.thor').read_text())
        call = self.dispatch(callbacks, 'sorted(numbers)')
        sig, places = call.selected()
        self.assertEqual(places, ((0,), ()))
        self.assertTrue(sig.params[1].fallback.startswith('proc'))
        self.assertEqual(list(sig.results.fields())[0][1].args[2].args, ('int', 8, 8))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_inferred_callback(self):
        from dataclasses import replace

        text = (base.ROOT / 'tests/fixtures/composition/generic_pack/main.thor').read_text()
        site = 'first([]Job{{2, 3}}, calculate)'
        d = self.dispatch(self.unit(text), site)
        out = list(d.selected()[0].results.fields())[0][1]
        self.assertEqual([k for k, _ in out.args[0].fields()], ['right', 'left'])
        for alternative in [
            text.replace('left, right: int', 'left: int, right: bool'),
            text.replace('a, b: $T', 'a, b: $T, c: int'),
            text.replace('right, left: T', 'right, left: $Unbound'),
        ]:
            with self.assertRaises(Outside):
                self.dispatch(self.unit(alternative), site)
        # The same callback input and output widths cannot license a
        # substitution for an unrelated variable that occurs only in a result.
        changed = d.actuals[1].replace('(.atom "int" 8 8)', '(.atom "i64" 8 8)')
        self.assertNotEqual(d.actuals[1], changed)
        bad = replace(d, actuals=(d.actuals[0], changed))
        with kernel(('ThorIdentity', 'ThorDispatch')) as (lean, script):
            script.write_text(
                'import ThorDispatch\nopen ThorDispatch\nset_option maxRecDepth 4096\n'
                + f'example : {d.compare(d)} = true := by decide +kernel\n'
                + f'example : {bad.judgment(bad)} = false := by decide +kernel\n'
                + """
def invalid : Callback := ⟨.header "proc/" 1 (.field "params" .empty
    (.field "results" (.field "v" (.variable "R") .empty) .empty)), [("R",.atom "int" 8 8)]⟩
example : invalid.valid ⟨none, .header "proc/" 1 (.field "params" .empty
    (.field "results" (.field "v" (.atom "int" 8 8) .empty) .empty))⟩ = false := by decide +kernel
"""
            )
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_type_predicates(self):
        from dataclasses import replace

        text = (base.ROOT / 'tests/fixtures/composition/type_filter/main.thor').read_text()
        u = self.unit(text)
        yes = self.dispatch(u, 'pick(a)')
        no = self.dispatch(u, 'pick(b)')
        self.assertEqual(yes.selected()[0].key, '.::numeric')
        self.assertEqual(no.selected()[0].key, '.::other')
        both = self.dispatch(self.unit(text.replace('T not_in', 'T in')), 'pick(a)')
        neither = self.dispatch(self.unit(text.replace('T not_in', 'T in')), 'pick(b)')
        left = self.dispatch(self.unit(text.replace('[int,', '[Alias,')), 'pick(a)')
        self.assertEqual(left.selected(), yes.selected())
        forged = replace(yes, filters=(yes.filters[0], ()))
        missing = replace(yes, filters=yes.filters[:1])
        invented = replace(
            yes, filters=tuple((('not_a_parameter', neg, values),) for ((_, neg, values),) in yes.filters)
        )
        check = ['import ThorDispatch', 'open ThorDispatch']
        for x in [yes, no, left]:
            check.append(f'example : {x.compare(x)} = true := by decide +kernel')
        for x in [both, neither, forged, missing, invented]:
            check.append(f'example : {x.judgment(x)} = false := by decide +kernel')
        check.append(f'example : {yes.judgment(no)} = false := by decide +kernel')
        for x in [both, neither]:
            with self.assertRaisesRegex(Outside, 'no unique'):
                x.selected()
        with kernel(('ThorIdentity', 'ThorDispatch')) as (lean, script):
            script.write_text('\n'.join(check) + '\n')
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_dependent_fields(self):
        from dataclasses import replace

        src = (base.ROOT / 'tests/fixtures/composition/packed/main.thor').read_text()
        call = 'first([]Job{{2, 3}}, calculate)'
        u = self.unit(src)
        full = self.dispatch(u, call)
        proof = ['import ThorDispatch', 'open ThorDispatch', 'set_option maxRecDepth 4096']

        def labels(d):
            result = list(d.selected()[0].results.fields())[0][1]
            return [k for k, _ in result.args[0].fields()]

        self.assertEqual(labels(full), ['sum', 'product'])
        proof.append(f'example : {full.compare(full)} = true := by decide +kernel')
        for label, names in [('int, int', ['v0', 'v1']), ('product, sum: int', ['product', 'sum'])]:
            d = self.dispatch(self.unit(src.replace('sum, product: int', label)), call)
            self.assertEqual(labels(d), names)
            proof.append(f'example : {d.compare(d)} = true := by decide +kernel')
            proof.append(f'example : {full.judgment(d)} = false := by decide +kernel')
        for old, new in [
            ('left, right: int', 'left: int, right: bool'),
            ('**J', 'J'),
            ('sum, product: int', ''),
        ]:
            with self.assertRaisesRegex(Outside, 'argument type differs|needs a result'):
                self.dispatch(self.unit(src.replace(old, new)), call)
        altered = full.templates[0].replace('(true, (.variable', '(false, (.variable')
        self.assertNotEqual(altered, full.templates[0])
        forged = replace(full, templates=(altered,))
        proof.append(f'example : {forged.judgment(forged)} = false := by decide +kernel')
        with kernel(('ThorIdentity', 'ThorDispatch')) as (lean, script):
            script.write_text('\n'.join(proof) + '\n')
            lean(str(script))

    def test_unnamed_result(self):
        from tools.translation_identity import Types

        ts = []
        for result in ('int', 'bool', ''):
            annotation = ('->' + result) if result else ''
            u = self.unit(f'package main\nCallback :: proc(x:int){annotation}\nmain :: proc() {{}}\n')
            ts.append(Types(u.work, 'amd64').named('.::Callback').subst({}))
        self.assertEqual(len(set(ts)), 3)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_literal_ranking(self):
        from dataclasses import replace
        from tools.translation_identity import primitive

        src = (base.ROOT / 'tests/fixtures/composition/ranks/main.thor').read_text()
        u = self.unit(src)
        proof = ['import ThorDispatch', 'open ThorDispatch', 'set_option maxRecDepth 4096']
        for call, chosen in [
            ('default_size(7)', 'native'),
            ('bounded(-1)', 'short'),
            ('bounded(200)', 'natural'),
            ('polymorphic(n)', 'native'),
        ]:
            d = self.dispatch(u, call)
            self.assertEqual(d.selected()[0].key, '.::' + chosen)
            proof.append(f'example : {d.compare(d)} = true := by decide +kernel')
        # Make the losing generic candidate impossible by fabricating an i8
        # input and its matching substitution on both sides. Even though the
        # apparent winner stays the same this must not count as evidence.
        d = self.dispatch(u, 'polymorphic(n)')
        first, slots = d.candidates[0]
        template = d.templates[0].replace('(.atom "int" 8 8)', '(.atom "i8" 1 1)', 1)
        self.assertNotEqual(template, d.templates[0])
        altered = replace(first, params=(replace(first.params[0], ty=primitive('i8', 8)),))
        forged = replace(
            d, candidates=((altered, None), d.candidates[1]), templates=(template, d.templates[1])
        )
        self.assertEqual(forged.selected(), d.selected())
        proof.append(f'example : {forged.judgment(forged)} = false := by decide +kernel')
        for n, answer in [
            ('-129', None),
            ('-128', 'short'),
            ('0', None),
            ('127', None),
            ('128', 'natural'),
            ('255', 'natural'),
            ('256', None),
        ]:
            call = f'bounded({n})'
            d = self.dispatch(self.unit(src.replace('bounded(200)', call)), call)
            if answer:
                self.assertEqual(d.selected()[0].key, '.::' + answer)
            else:
                with self.assertRaises(Outside):
                    d.selected()
            expect = str(bool(answer)).lower()
            proof.append(f'example : {d.judgment(d)} = {expect} := by decide +kernel')
        with kernel(('ThorIdentity', 'ThorDispatch')) as (lean, script):
            script.write_text('\n'.join(proof) + '\n')
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_dispatch_replay(self):
        example = (base.ROOT / 'tests/fixtures/composition/types/main.thor').read_text()
        self.source.write_text(example)
        proc = self.invoke('rust', 'transpile', directory=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        (file,) = list((self.root / 'rust').rglob('main.odin'))
        original = self.unit(example)
        target = self.unit(file.read_text(), 'main.odin')
        proof = ['import ThorDispatch', 'open ThorDispatch', 'set_option maxRecDepth 4096']
        for site, name in [('over(n)', 'up'), ('lift(n)', 'lift'), ('add(n)', 'add')]:
            a = self.dispatch(original, site)
            b = self.dispatch(target, site)
            self.assertEqual(a.selected()[0].key, '.::' + name)
            proof.append(f'example : {a.compare(b)} = true := by decide +kernel')
        modified = example.replace(
            'over :: proc{up,flip}',
            'alt :: proc(x:Number) -> Number {return x+2}\nover :: proc{alt,flip}',
        )
        wrong = self.dispatch(self.unit(modified, 'main.odin'), 'over(n)')
        good = self.dispatch(original, 'over(n)')
        with self.assertRaisesRegex(Mismatch, 'up.*alt'):
            good.compare(wrong)
        proof.append(f'example : {good.judgment(wrong)} = false := by decide +kernel')
        ambiguous = modified.replace('proc{alt,flip}', 'proc{alt,up}')
        both = self.dispatch(self.unit(ambiguous), 'over(n)')
        with self.assertRaisesRegex(Outside, 'unique exact'):
            both.selected()
        proof.append(f'example : {both.judgment(both)} = false := by decide +kernel')
        text = """package main
add :: proc(x:int,y:int=7) -> int {return x+y}
sum :: proc(xs:..int) -> int {return len(xs)}
main :: proc(){ n:=3; _=add(y=n,x=n); _=add(n); _=sum(n,n,n); _=sum() }
"""
        u = self.unit(text)
        for site, expected in [
            ('add(y=n,x=n)', ((1,), (0,))),
            ('add(n)', ((0,), ())),
            ('sum(n,n,n)', ((0, 1, 2),)),
            ('sum()', ((),)),
        ]:
            d = self.dispatch(u, site)
            self.assertEqual(d.selected()[1], expected)
            proof.append(f'example : {d.compare(d)} = true := by decide +kernel')
        for a, b in [
            ('add(y=n,x=n)', 'add(x=n,y=n)'),
            ('add(n)', 'add(n,n)'),
            ('sum(n,n,n)', 'sum(n,n)'),
        ]:
            s = self.dispatch(u, a)
            t = self.dispatch(self.unit(text.replace(a, b)), b)
            proof.append(f'example : {s.judgment(t)} = false := by decide +kernel')
        with kernel(('ThorIdentity', 'ThorDispatch')) as (lean, script):
            script.write_text('\n'.join(proof) + '\n')
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_project_identity(self):
        from tools.translation_project import collect
        from tools.translation_pair import read_pair, judgment, replay
        from tools.verify_translation import Unit

        source = base.ROOT / 'tests/fixtures/composition/types'
        project = collect(base.RUST, source, Unit)
        with kernel(('ThorNames', 'ThorIdentity', 'ThorDispatch')) as (lean, file):
            report = replay(base.RUST, project, lean, file)
        self.assertEqual(report['status'], 'checked')
        counts = report['files']['main.thor']
        self.assertEqual(counts, dict(references=37, typed_bindings=16, calls=6))
        path, raw, front, odin = project.pairs['main.thor']
        changed = odin.replace('Number :: int', 'Number :: u64')
        self.assertNotEqual(changed, odin)
        left, right = read_pair(base.RUST, {'main.thor': (path, raw, front, changed)})
        with self.assertRaisesRegex(Mismatch, 'identity|became'):
            judgment(left, right, 'amd64')

    def test_nested_recursion(self):
        u = self.unit("""package main
main :: proc() {
    factorial :: fn(n:int) -> int {
        if n < 2 { return 1 }
        return n * factorial(n-1)
    }
    _ = factorial(4)
}
""").resolve()
        self.assertEqual(u.pending, {})
        ids = [r.resolve() for r in u.references.values() if r.name == 'factorial']
        self.assertEqual(len(ids), 2)
        self.assertEqual(ids[0], ids[1])

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_project_projection(self):
        from tools.translation_project import collect
        from tools.translation_pair import phase_call, projection, replay
        from tools.verify_translation import Unit, PROJECT_MODELS

        witness = 'SIZE :: __meta . type_proc_return_type ( type_of ( __meta . procedure_of ( length ( 3 ) ) ) , 0 ) ( 9 ) ;'
        self.assertEqual(phase_call(witness.split()), ('SIZE :: length ( 3 ) ;'.split(), 9))
        for changed in (
            witness.replace('0', '1'),
            witness.replace('9', 'N'),
            witness.replace('procedure_of', 'other'),
        ):
            with self.assertRaisesRegex(Outside, 'phase witness'):
                phase_call(changed.split())
        self.source.write_text('package main\nimport * "thor:basic"\nmain :: proc() { print("example") }\n')
        with kernel(PROJECT_MODELS) as (lean, file):
            for root, key in [
                ('tests/fixtures/composition/project', 'extra.thor'),
                ('examples/no_alloc', 'demo.thor'),
                ('examples/comptime_modes', 'demo.thor'),
                ('examples/implicit_returns', 'demo.thor'),
                (self.app, self.source.name),
            ]:
                with self.subTest(root=root):
                    p = collect(base.RUST, base.ROOT / root, Unit)
                    with self.assertRaisesRegex(Outside, 'accounting'):
                        projection(p, key)
                    p.replay(lean, file)
                    report = replay(base.RUST, p, lean, file)
                    self.assertEqual(report['status'], 'checked', report)
                    self.assertIn(key, report['projected'])
                    if root == self.app:
                        self.assertEqual(report['external'], ['thor:basic::print'])
                        self.assertEqual(report['files'][key]['references'], 1)
                    else:
                        self.assertGreater(sum(d['calls'] for d in report['files'].values()), 0)
                    if root == 'examples/implicit_returns':
                        self.assertEqual(report['files'][key]['calls'], 7)
                    if root == 'examples/comptime_modes':
                        self.assertEqual(report['files'][key]['calls'], 6)
                        self.assertEqual(projection(p, key)[2], {'SIZE': 9, 'EXPLICIT': 16})
                    parts = p.evidence[key]['accounting']['target']
                    part = next(d for d in parts if d['kind'] == 'rewrite')
                    part['role'] = 'unaccounted-helper'
                    report = replay(base.RUST, p, lean, file)
                    self.assertEqual(report['status'], 'pending')
                    self.assertIn('unaccounted-helper', report['detail'])
            file.write_text("""import ThorIdentity
open ThorIdentity
def e : Env := fun _ => none
def a : TypeTerm := .header "fn/" 1 (.header "fn/" 1 .empty)
example : equal e e (eraseOuter a) (.header "proc/" 1 (.header "fn/" 1 .empty)) = true := by decide +kernel
example : equal e e (eraseOuter a) (.header "proc/" 1 (.header "proc/" 1 .empty)) = false := by decide +kernel
example : equal e e (eraseOuter a) (.header "proc/c" 1 (.header "fn/" 1 .empty)) = false := by decide +kernel
""")
            lean(str(file))
