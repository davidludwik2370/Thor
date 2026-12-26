"""Independent observations for source grammar and project selection."""

from copy import deepcopy
from pathlib import Path
import json
import shutil
import subprocess
import unittest

from tests import test_rust_compiler as base
from tools import translation_structure as syntax, verify_translation as verify
from tools.program_accounting import project_words
from tools.translation_sites import Mismatch, Outside
from tools.translation_project import collect
from tools.translation_lex import line_column, scan_source, significant


class Lexical(unittest.TestCase):
    def test_utf8(self):
        text = (
            '\ufeff// #+ignore\r\n/* nested /* ✨ */ */ π٢'
            + ' := f"{{{f`{变量}`:{width}}}}"\r\n'
            + "λ := 'λ'\nraw := `a\nβ`\n"
            + 's := """one\ntwo"""'
        )
        raw = text.encode()
        ts = scan_source(raw)
        self.assertEqual([t.text for t in ts if t.kind == 'comment'][0], '// #+ignore')
        self.assertEqual(''.join(t.text for t in ts), text)
        self.assertEqual([raw[t.start : t.end].decode() for t in ts], [t.text for t in ts])
        self.assertEqual([t.text for t in ts if t.kind == 'word'], ['π٢', '变量', 'width', 'λ', 'raw', 's'])
        self.assertEqual([t.kind for t in ts].count('field-start'), 2)
        self.assertEqual([t.kind for t in ts].count('width-start'), 1)
        self.assertEqual(line_column(raw, raw.index(b':=')), (2, len('/* nested /* ✨ */ */ π٢ ') + 1))
        self.assertEqual(line_column(raw, raw.index(b'raw')), (4, 1))
        self.assertEqual(len(syntax.grouped(ts)), 3)
        self.assertEqual([t.text for t in ts if t.kind == 'string'], ['`a\nβ`', '"""one\ntwo"""'])

    def test_statement_boundaries(self):
        ts = scan_source(b'a := ---\nb^=0x4a // comment\nreturn \\\n b\n')
        self.assertEqual(
            [t.text for t in significant(ts)],
            ['a', ':=', '---', ';', 'b', '^', '=', '0x4a', ';', 'return', 'b', ';'],
        )
        for thor, expected in ((True, ['x', '++', 'y', ';']), (False, ['x', '++', ';', 'y', ';'])):
            ts = scan_source(b'x++\ny', thor=thor)
            self.assertEqual([t.text for t in significant(ts, thor=thor)], expected)
        for value in ('0b11', '0o17', '0zA5', '0h0FAE', '1.2e-5i', '.125', '1_000'):
            self.assertEqual([t.kind for t in scan_source(value.encode())], ['number'])
        self.assertEqual([t.text for t in scan_source(b'2..<5')], ['2', '..<', '5'])

    def test_refusals(self):
        for bad in (b'\x00', b'a\xff', b'/*/* */', b'"oops', b'f"{x"', b'f"}}" }', b'f"{x:{y}"'):
            with self.subTest(bad=bad), self.assertRaises((Outside, Mismatch)):
                syntax.grouped(scan_source(bad))
        with self.assertRaisesRegex(Outside, 'byte 2'):
            scan_source('π'.encode() + b'\xff')
        for raw in ('#+ignore\n', '// +build windows\n'):
            with self.assertRaises(Outside):
                project_words(raw + 'package main', False, None, False)
        ts = project_words('// #+ignore\npackage main', False, None, False)
        self.assertEqual([t.text for t in ts], ['package', 'main', ';'])

    def test_selector_truth_table(self):
        for system in ('windows', 'linux', 'darwin'):
            for arch in ('arm64', 'amd64'):
                t = syntax.Target(system, arch, 'app')
                for name in ('app_LINUX_amd64.thor', 'app_AMD64_linux.odin'):
                    self.assertEqual(t.filename(Path(name).stem), system == 'linux' and arch == 'amd64')
                for selectors, active in (
                    (
                        '#+build windows darwin arm64, linux amd64',
                        (arch == 'arm64') != (system == 'linux'),
                    ),
                    ('#+build windows linux\n#+build !arm64', system != 'darwin' and arch != 'arm64'),
                    ('#+build linux !linux', False),
                    ('#+ignore', False),
                    ('#+test', False),
                    ('#+build-project-name app !other, lib', True),
                    ('#+build-project-name !app', False),
                    ('// #+ignore', True),
                ):
                    with self.subTest(system=system, arch=arch, selectors=selectors):
                        data = (selectors + '\npackage main\n').encode()
                        self.assertEqual(t.select(Path('file_test.thor'), data) is None, active)
        self.assertIsNone(
            syntax.Target('linux', 'arm64', 'app', True).select(
                Path('file_test.thor'), b'#+test\npackage main\n'
            )
        )
        with self.assertRaisesRegex(Outside, 'unknown build selector'):
            t.select(Path('file.thor'), b'#+build imaginary\npackage main\n')


CODE = """package main
import "core:fmt"
Kind :: enum { A, B }
Bits :: bit_set[Kind]
Either :: union { int, bool }
Grid :: [Kind][2]^int
Callback :: proc(x:int) -> (y:int, ok:bool)
Box :: struct($T:typeid) { values: [dynamic][]T }
Alias :: Box(int)
global: int = 5
main :: proc() {
    π :> 2 ** 3 ** 2
    data := [?]int{2,3}
    vals := map[int]int{x*x=i for x,i in data}
    defer delete(vals)
    if vals[9]!=1 || π!=512 || -2**2 != -4 { panic("bad result") }
    fmt.println("λ", π, vals[9], global)
}
"""


class Grammar(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def ast(self, text=CODE):
        self.source.write_bytes(text.encode())
        r = self.invoke('rust', 'ast', directory=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        return json.loads(r.stdout)['sources'][0]['frontend']

    def checked(self, data, front):
        return syntax.Tree(self.source, data, front).check().evidence()

    def test_native(self):
        self.source.write_text(CODE, encoding='utf8')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                r = self.invoke('rust', flags=flags, directory=True)
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertEqual(r.stdout.strip(), 'λ 512 1 5')

    def test_anonymous_fields(self):
        text = ('package main\nT :: distinct int\n'
                'Callback :: proc(T, int, ^T) -> (int, bool)\nmain :: proc() {}\n')
        raw = text.encode()
        front = self.ast(text)
        checked = self.checked(raw, front)
        blanks = [i for i,n in enumerate(front['nodes']) if n['kind']=='Ident' and n['name']=='_']
        self.assertEqual(len(blanks), 5)
        self.assertEqual(checked['synthetic_names'], len(blanks))
        for i in blanks:
            n = front['nodes'][i]
            a = n['start']
            parent = n['parent']
            self.assertEqual(n['end'], a)
            self.assertEqual(front['nodes'][parent]['roles']['type'][0], a)
            for lo,hi in [(a,a+1), (a+1,a+1)]:
                with self.subTest(slot=i, span=(lo,hi)):
                    bad = deepcopy(front)
                    bad['nodes'][i].update(start=lo,end=hi)
                    bad['nodes'][parent]['lists']['names'] = [[lo,hi]]
                    with self.assertRaises(Mismatch):
                        self.checked(raw,bad)
        bad = deepcopy(front)
        bad['nodes'][blanks[-1]]['name'] = 'x'
        with self.assertRaises(Mismatch):
            self.checked(raw,bad)

    def test_shapes(self):
        front = self.ast()
        data = CODE.encode()
        record = self.checked(data, front)
        for kind in (
            'ArrayType',
            'EnumType',
            'BitSetType',
            'PointerType',
            'DynamicArrayType',
            'MapType',
            'StructType',
            'Field',
            'PolyType',
            'ProcedureType',
            'UnionType',
            'Compound',
            'Unary',
        ):
            self.assertGreater(record['kinds'].get(kind, 0), 0, kind)
        returns = [n for n in front['nodes'] if n['kind'] == 'Return' and len(n['lists']['values']) == 2]
        self.assertEqual(len(returns), 1)
        key, value = returns[0]['lists']['values']
        self.assertEqual(returns[0]['start'], key[0])
        self.assertEqual(data[key[0] : value[1]], b'x*x=i')
        self.assertEqual(record['bytes'], len(data))

    def test_reject_incomplete_tree(self):
        front = self.ast()
        data = CODE.encode()
        for kind, err, alter in (
            ('Ident', 'wrong identifier', lambda n: n.update(name='wrong')),
            ('Binary', 'wrong operator', lambda n: n.update(op='/')),
            ('Call', 'unclaimed', lambda n: n['lists'].update(args=[])),
            ('Return', 'out-of-order', lambda n: n['lists']['values'].reverse()),
            ('Declaration', 'declaration mode', lambda n: n.update(mutable=not n['mutable'])),
            (
                'Declaration',
                'unlinked',
                lambda n: n['lists']['names'].__setitem__(0, [n['start'], n['end']]),
            ),
            ('ArrayType', 'unclassified', lambda n: n.update(kind='NewType')),
            ('Field', 'invalid source tree', lambda n: n.update(parent=-1)),
        ):
            bad = deepcopy(front)
            node = next(
                n for n in bad['nodes'] if n['kind'] == kind and (kind != 'Call' or n['lists']['args'])
            )
            alter(node)
            with self.subTest(kind=kind, err=err), self.assertRaisesRegex((Outside, Mismatch), err):
                self.checked(data, bad)
        bad = deepcopy(front)
        bad['nodes'] = bad['nodes'][:1]
        with self.assertRaisesRegex(Mismatch, 'unaccounted top-level'):
            self.checked(data, bad)

    def test_optional_branch_labels(self):
        text = """package main
maybe :: proc() -> (int, bool) { return 1, true }
main :: proc() {
    outer: for {
        _ = maybe() or_break outer
        _ = maybe() or_continue outer
        break
    }
}
"""
        tree = self.ast(text)
        self.checked(text.encode(), tree)
        altered = text.replace('or_break outer', 'or_break other')
        wrong = self.ast(altered)
        with self.assertRaisesRegex(Mismatch, 'unresolved branch label'):
            self.checked(altered.encode(), wrong)

    def test_statement_inventory(self):
        text = 'package main\nmain :: proc(){return; return}\n'
        tree = self.ast(text)
        self.checked(text.encode(), tree)
        for mutation, reason in [('drop', 'unaccounted statement'), ('repeat', 'duplicate operation'),
                                 ('swap', 'out-of-order statement')]:
            front = deepcopy(tree)
            nodes = front['nodes']
            a,b = [i for i,n in enumerate(nodes) if n['kind'] == 'Return']
            if mutation == 'drop':
                nodes.pop(b)
            elif mutation == 'swap':
                nodes[a],nodes[b] = nodes[b],nodes[a]
            else:
                nodes.append(deepcopy(nodes[b]))
            with self.subTest(mutation=mutation), self.assertRaisesRegex(Mismatch, reason):
                syntax.Tree(self.source, text.encode(), front).check()

    def test_operands(self):
        text = """package main
f :: fn(a: int) -> int { a }
q :: proc(x:int) -> (int,bool) {return x, false}
t :: proc(a: []int, #ro b: []int) -> (int,bool) {
    x :: 2
    y :> q(2) or_return
    values :> #partial [3]int{y}
    a[1], a[2] = b[:y][0], x
    return x, true
}
main :: proc() {}
"""
        front = self.ast(text)
        data = text.encode()
        self.checked(data, front)
        for kind, select, mutate in (
            ('OrReturn', None, lambda n: n.update(kind='OrPanic')),
            ('Assignment', None, lambda n: n['lists']['lhs'].pop(0)),
            ('Assignment', None, lambda n: n['lists']['rhs'].pop()),
            ('Slice', None, lambda n: n['roles'].update(high=[-1, -1])),
            ('Index', None, lambda n: n['roles'].update(index=n['roles']['expr'])),
            ('Procedure', 'pure', lambda n: n.update(pure=False)),
            ('Return', 'implicit_return', lambda n: n.update(implicit_return=False)),
            ('Declaration', 'immutable', lambda n: n.update(immutable=False)),
        ):
            bad = deepcopy(front)
            node = next(n for n in bad['nodes'] if n['kind'] == kind and (not select or n.get(select)))
            mutate(node)
            with self.subTest(kind=kind), self.assertRaises((Mismatch, Outside)):
                self.checked(data, bad)

    def test_grouping(self):
        text = 'package main\nmain :: proc(){ x := 2 ** 3 ** 2 }\n'
        front = self.ast(text)
        data = text.encode()
        self.checked(data, front)
        outer, inner = [n for n in front['nodes'] if n['kind'] == 'Binary']
        self.assertEqual(data[inner['start'] : inner['end']], b'3 ** 2')
        # Same bytes and a coherent left-grouped tree, different answer.
        wrong = self.ast(text.replace('**', '+ '))
        for n in wrong['nodes']:
            if n['kind'] == 'Binary':
                n['op'] = '**'
        with self.assertRaisesRegex(Mismatch, 'associativity'):
            self.checked(data, wrong)

    def test_mixed_selection(self):
        self.source.write_text('package main\nimport dep "dep"\nmain :: proc(){ dep.f() }\n')
        dep = self.app / 'dep'
        dep.mkdir()
        (dep / 'a.odin').write_text('package dep\nf :: proc(){}\n')
        (dep / 'b_test.thor').write_text('package dep\ng :: proc(){}\n')
        (dep / 'c.odin').write_text('#+test\npackage dep\n')
        (dep / 'd.thor').write_text('#+ignore\npackage dep\n')
        p = subprocess.run(
            [str(base.RUST), 'verify-translation', '--structure', '--json', str(self.app)],
            cwd=self.root,
            text=True,
            capture_output=True,
            timeout=60,
        )
        self.assertEqual(p.returncode, 0, p.stderr + p.stdout[:200])
        r = json.loads(p.stdout)
        self.assertEqual((r['scope'], r['status']), ('structure', 'accounted'))
        self.assertEqual({Path(k).name for k in r['files']}, {'main.thor', 'a.odin', 'b_test.thor'})
        self.assertEqual({Path(k).name for k in r['excluded']}, {'c.odin', 'd.thor'})
        self.assertNotIn('theorem', r)
        project = collect(base.RUST, self.app, verify.Unit)
        self.assertEqual(set(project.plans), {'main.thor', 'dep/a.odin', 'dep/b_test.thor'})
        self.assertEqual(
            {k: v['reason'] for k, v in project.excluded.items()},
            {'dep/c.odin': 'test', 'dep/d.thor': 'ignore'},
        )
        candidate = self.root / 'candidate'
        for key, (_, _, _, odin) in project.pairs.items():
            dest = (candidate / key).with_suffix('.odin')
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(odin.encode())
        for key in project.excluded:
            (candidate / key).with_suffix('.odin').write_bytes((self.app / key).read_bytes())
        again = collect(base.RUST, self.app, verify.Unit, candidate=candidate)
        self.assertEqual(again.excluded, project.excluded)
        (candidate / 'dep/d.odin').write_text('package dep\n')
        with self.assertRaisesRegex(Mismatch, 'changed excluded file'):
            collect(base.RUST, self.app, verify.Unit, candidate=candidate)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_lexeme_kernel(self):
        text = 'package main\nmain :: proc() { /* λ */ π := 3 }\n'
        front = self.ast(text)
        data = text.encode()
        tree = syntax.Tree(self.source, data, front).check()
        owners = iter(tree.ledger())
        terms = []
        for t in tree.tokens:
            node = 'none' if t.trivia else f'some {next(owners)}'
            terms.append(f'⟨{t.start},{t.end},{list(t.text.encode())},{node}⟩')
        code = f"""import ThorSyntax
open ThorSyntax
def raw : List Nat := {list(data)}
def ps : List Piece := [{','.join(terms)}]
def n := {len(tree.nodes)}
example : accepts raw n ps = true := by decide +kernel
example : accepts raw n ps.tail = false := by decide +kernel
example : accepts raw n (ps ++ ps) = false := by decide +kernel
example : accepts raw n (ps.map (fun p => {{p with start := p.start+1}})) = false := by decide +kernel
example : accepts (raw.set 0 0) n ps = false := by decide +kernel
example : edge .power .power false = false := by decide +kernel
example : edge .power .power true = true := by decide +kernel
example : edge .membership .interval true = true := by decide +kernel
example : edge .multiplicative .additive false = false := by decide +kernel
"""
        with verify.kernel(('ThorSyntax',)) as (lean, script):
            script.write_text(code)
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_unicode_translation(self):
        self.source.write_text(
            'package main\nimport "core:fmt"\nmain :: proc() { /* Ω */ π := 3; fmt.println("Ω", π) }\n',
            encoding='utf8',
        )
        project = collect(base.RUST, self.app, verify.Unit)
        with verify.kernel(verify.PROJECT_MODELS) as (lean, script):
            project.replay(lean, script)
            self.assertIn('accounting', project.evidence['main.thor'])
            p = project.plans['main.thor']
            i = next(i for i, t in enumerate(p.target) if t.text == '"Ω"')
            from dataclasses import replace

            p.target[i] = replace(p.target[i], text='"α"')
            with self.assertRaisesRegex(Mismatch, 'target byte'):
                project.replay(lean, script)
