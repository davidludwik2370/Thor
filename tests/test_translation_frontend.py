"""Cross-check real parser packets and native links against source-derived facts."""
import json
import subprocess
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_input import REBIND
from tools.check_vet_source import kernel


def modules(*roots):
    seen = set()

    def visit(name):
        if name in seen or not (base.ROOT/'proofs'/f'{name}.lean').is_file():
            return
        seen.add(name)
        for line in (base.ROOT/'proofs'/f'{name}.lean').read_text().splitlines():
            if line.startswith('import '):
                yield from visit(line.split()[1])
        yield name

    for root in roots:
        yield from visit(root)


SWITCH = '''package main
import "core:fmt"
Box :: union { int, []int }
get :: proc(x: Box) -> int {
    switch x in x {
    case int: return x
    case []int: return x[-1]
    }
    return 0
}
main :: proc() {
    data := []int{4,9}
    fmt.println(get(6), get(data))
}
'''


class Frontend(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        subprocess.run(['cargo', 'build', '--quiet', '--locked', '--release', '--offline',
                        '--manifest-path', base.ROOT/'rust/Cargo.toml', '--example', 'frontend_observer'],
                       cwd=base.ROOT, check=True, timeout=600)
        cls.observer = base.rust_binary('frontend_observer', example=True)

    def observe(self, text, *, calls=False):
        self.source.write_bytes(text.encode())
        packets = []
        for _ in range(2):
            result = self.invoke('rust', 'ast', directory=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            units = json.loads(result.stdout)['sources']
            packet = next(x['frontend'] for x in units if x['path'].endswith('main.thor'))
            packets.append(packet)
        self.assertEqual(*packets)
        dump = self.root/'packet.json'
        dump.write_text(json.dumps(packets[0]))
        options = ['--calls'] if calls else []
        raw = subprocess.check_output([self.observer, *options, self.source, dump], timeout=30)
        return json.loads(raw)

    def test_type_switch(self):
        for text in (SWITCH, SWITCH.replace('x: Box', 'x: []Box').replace('in x {', 'in x[-1] {')
                     .replace('get(6), get(data)', 'get([]Box{6}), get([]Box{data})')):
            refs = [(pos, symbol[0], ty) for pos, name, symbol, ty in self.observe(text) if name == 'x']
            parameter, alias = text.index('x:'), text.index('x in')
            self.assertEqual([b for _, b, _ in refs], [parameter, alias, parameter, alias, alias])
            self.assertEqual(refs[0][2], refs[2][2])
            self.assertIn('Union', refs[2][2])
            self.assertEqual([r[2] for r in refs[-2:]], ['int', '[]int'])
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                run = self.invoke('rust', flags=flags, directory=True)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), '6 9')

    def test_subject_counts_as_a_use(self):
        self.source.write_text(SWITCH.replace('data :=', 'data :>'))
        for flags in ([], ['--apply']):
            result = self.invoke('rust', 'vet', flags=flags, directory=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotIn("'x' declared but not used", result.stderr + result.stdout)
            self.assertNotIn('unused', self.source.read_text())
        self.source.write_text(SWITCH.replace('x: Box', 'x: Box, ignored: int')
                               .replace('get(6)', 'get(6, 0)').replace('get(data)', 'get(data, 0)'))
        result = self.invoke('rust', 'vet', directory=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("'ignored' declared but not used", result.stderr + result.stdout)
        self.assertNotIn("'x' declared but not used", result.stderr + result.stdout)

    def test_nested_and_case_label(self):
        text = '''package main
Item :: distinct int
Box :: union { Item, []int }
take :: proc(a, b: Box) -> int {
    switch Item in a {
    case Item:
        switch v in b {
        case []int: return int(Item) + v[-1]
        }
        return int(Item)
    }
    return 0
}
main :: proc() {}
'''
        links = [(p, s[0]) for p, name, s, _ in self.observe(text) if name == 'Item']
        outer, inner = text.index('Item'), text.index('Item in')
        self.assertEqual([b for _, b in links], [outer, outer, inner, outer, inner, inner])
        nested = SWITCH.replace('case []int: return x[-1]', '''case []int:
        switch x in Box(x[0]) {
        case int: return x
        }
        return x[-1]''')
        ids = [s[0] for _, name, s, _ in self.observe(nested) if name == 'x']
        p, a, b = nested.index('x:'), nested.index('x in'), nested.rindex('x in')
        self.assertEqual(ids, [p, a, p, a, b, a, b, a])

    def test_lexical_order(self):
        code = '''package main
run :: proc(xs: []int, n: int) -> int {
    for xs in xs {
        { n := n; n += xs }
    }
    return xs[n]
}
main :: proc() {}
'''
        for text in (code, code.replace('n += xs', 'n += /* ü */ xs').replace('\n', '\r\n')):
            uses = self.observe(text)
            for name in ('xs', 'n'):
                links = [(pos, s[0]) for pos, spelling, s, _ in uses if spelling == name]
                outer, inner = links[0][0], links[1][0]
                self.assertEqual([s for _, s in links], [outer, inner, outer, inner, outer])

    def test_specializations(self):
        text = """package main
from_int :: proc(n: int) -> int { return n }
from_float :: proc(n: f64) -> f64 { return n }
pick :: proc{from_float,from_int}
ident :: proc(n: $T) -> T { return n }
run :: proc(i:int, f:f64) {
    _ = pick(i)
    _ = pick(f)
    _ = ident(i)
    _ = ident(f)
}
main :: proc() {}
"""
        for code in (text, text.replace('from_float,from_int', 'from_int,from_float')):
            calls = dict(self.observe(code, calls=True))
            self.assertEqual(set(calls), {'pick(i)', 'pick(f)', 'ident(i)', 'ident(f)'})
            for call, (cold, warm) in calls.items():
                self.assertEqual(cold, warm)
                self.assertEqual(len(cold), 1, call)
                pos, bindings = cold[0]
                ty = 'int' if call.endswith('(i)') else 'f64'
                if call.startswith('pick'):
                    name = 'from_int' if ty == 'int' else 'from_float'
                    self.assertEqual(pos, code.index('proc', code.index(name + ' ::')))
                else:
                    self.assertEqual(pos, code.index('proc', code.index('ident ::')))
                    self.assertIn(ty, dict(bindings)['T'])
            compiled = self.invoke('rust', 'check', directory=True)
            self.assertEqual(compiled.returncode, 0, compiled.stderr)

    def test_active_imports(self):
        dep = self.app/'maths'
        dep.mkdir()
        left, right = dep/'left.thor', dep/'right.thor'
        self.source.write_text('package main\nimport "core:fmt"\nimport "maths" / f, g\n'
                               'main :: proc() { fmt.println(f(4), maths.g(5), g(6)) }\n')
        for selected, delta in ((left, 1), (right, 2), (left, 3)):
            for path in (left, right):
                active = path == selected
                amount = delta if active else 8
                path.write_text(('' if active else '#+ignore\n') + 'package maths\n'
                                f'f :: proc(i:int)->int {{return i+{amount}}}\n'
                                f'g :: proc(i:int)->int {{return i-{amount}}}\n')
            for _ in range(2):
                result = self.invoke('rust', directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), f'{4+delta} {5-delta} {6-delta}')

    def test_source_links(self):
        cases = [
            's := xs\n{ n := n; s[n] = s[s[n]] }\nreturn xs[n]',
            's :> xs\nreturn s[-n]',
            'if n == 0 { return xs[n] }\nreturn xs[one(n)]',
            '/* nested /* comment */ here */ k := n\nreturn xs[k]',
            's := xs[1:2]\nreturn s[n]',
        ]
        checks = ['import ThorFrontReplay', 'open ThorInput ThorFrontReplay',
                  'set_option maxRecDepth 8192', 'set_option maxHeartbeats 5000000']
        sources = [('package main\none :: proc(a:int)->int { return a }\n'
                    'run :: proc(xs: []int, n:int)->int {\n' + body + '\n}\nmain :: proc() {}\n')
                   for body in cases]
        tags = {'int': '.int', '[]int': '.slice', '^[]int': '.cell'}
        for i, text in enumerate([*sources, REBIND]):
            uses = self.observe(text)
            rows = []
            for pos, name, symbol, ty in uses:
                # Every non-package use counts. Never select a subset by spelling.
                if symbol is None:
                    self.assertIn(name, ['int', 'main'])
                elif symbol[1] != 0 and symbol[0] != pos:
                    self.assertIn(ty, tags)
                    rows.append((pos, symbol[0], tags[ty]))
            rows.sort()
            self.assertGreaterEqual(len(rows), 3)

            def literal(items):
                return '[' + ','.join(f'⟨{p},{q},{ty}⟩' for p, q, ty in items) + ']'

            checks.append(f'def src{i} := word {json.dumps(text)}')
            checks.append(f'example : accepts src{i} {literal(rows)} = true := by decide +kernel')
            pos, binder, ty = rows[-1]
            for bad in (rows[:-1], rows + rows[-1:], rows[::-1],
                        rows[:-1]+[(pos+1,binder,ty)], rows[:-1]+[(pos,rows[0][1],ty)],
                        rows[:-1]+[(pos,binder,'.slice' if ty == '.int' else '.int')]):
                checks.append(f'#guard !accepts src{i} {literal(bad)}')
        with kernel(modules('ThorFrontReplay')) as (run, path):
            path.write_text('\n'.join(checks) + '\n')
            run(str(path))


    def test_bundled_roles(self):
        checked = set()
        dump = self.root/'roles.json'
        for folder in sorted((base.ROOT/'examples').iterdir()):
            if not folder.is_dir() or not any(folder.glob('*.thor')):
                continue
            with self.subTest(example=folder.name):
                result = subprocess.run([base.RUST, 'ast', folder, '--cache-dir', self.root/'cache',
                                         '--output-dir', self.root/'out'], text=True,
                                        capture_output=True, timeout=60)
                self.assertEqual(result.returncode, 0, result.stderr)
                count = 0
                for unit in json.loads(result.stdout)['sources']:
                    if not unit['path'].endswith('.thor'):
                        continue
                    packet = unit['frontend']
                    dump.write_text(json.dumps(packet))
                    seen = subprocess.check_output([self.observer, '--roles', unit['path'], dump],
                                                   timeout=60, text=True)
                    self.assertEqual(int(seen), len(packet['nodes']))
                    count += len(packet['nodes'])
                self.assertGreater(count, 0)
                checked.add(folder.name)
        self.assertTrue({'demo', 'slice_access', 'imports'}.issubset(checked))
