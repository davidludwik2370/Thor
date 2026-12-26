"""Core 8.1f. Check the raw parser, Rust symbols and final file together in Lean."""
import hashlib
import json
import os
import subprocess
import unittest

from tests import test_rust_compiler as base, test_translation_frames as frames
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import ALLOC, MODES, SUMMARY, TRACKER, program
from tools.check_vet_proof import audit_script
from tools.check_vet_source import kernel


def string(s):
    return json.dumps(s, ensure_ascii=False)


def tuples(items):
    return frames.seq('(' + ','.join(map(string, xs)) + ')' for xs in items)


def declarations():
    for sep in ('=', '>'):
        for hint in ('', ' i16 '):
            for names, rhs in (('x', '1'), ('a, _, b', '1, 2, 3')):
                yield f'{names} :{hint}{sep} {rhs}', '', '', '[]', '[]', ''
    for decl in ('a, b: i16', 'x /* > ~ */ :> (5 > 4)', 'x := "π :> ~"', 'x :> 7;',
                 'x: [3]int', 'x :> 3.75', 'x :> (2 + 3) * 4'):
        yield decl, '', '', '[]', '[]', ''
    yield 'x, y :> 2, x', '', ' x := 1\n { ', '[("x",localSymbol unit $x int)]', '[]', ''
    pair = 'pair :: proc() -> (int, int) { return 2, 3 }\n'
    for decl in ('_, a, b :> 1, pair()', 'a, b, c := pair(), 1'):
        yield decl, pair, '', '[("pair",(unit,$pair),.function [] [int,int])]', '[]', ''
    factory = ('import "core:mem"\n'
               'both :: proc(allocator: mem.Allocator) -> ([]int, []int) {\n'
               ' return make([]int,1,allocator), make([]int,1,allocator)\n}\n')
    suffix = '\nimport @meta "base:intrinsics"\n\nimport @scoped "__thor_runtime:scoped"\n'
    for decl in ('a~, b~, _ :> both(alloc), 1', '_, a ~, b~ := 2, both(alloc)',
                 'a~, b~ := both(alloc)', 'a~, b~, c~, d~ := both(alloc), both(alloc)'):
        pre = ' // Σ @stemx_\n' if 'd~' in decl else ''
        yield (decl, factory, pre + ' alloc := context.allocator\n ',
               '[("both",(unit,$both),.function [alloc] [slice,slice]),'
               '("alloc",localSymbol unit $alloc alloc)]', '[((unit,$both),0)]', suffix)
    for left, right in [('slice', 'dyn'), ('dyn', 'slice'), ('dyn', 'dyn')]:
        x, y = ['[]int' if slot == 'slice' else '[dynamic]int' for slot in (left, right)]
        shapes = ('import "core:mem"\n'
                  f'both :: proc(allocator: mem.Allocator) -> ({x}, {y}) {{\n'
                  f' return make({x},1,allocator), make({y},1,allocator)\n}}\n')
        yield ('a~, b~, _ := both(alloc), 1', shapes, ' alloc := context.allocator\n ',
               f'[("both",(unit,$both),.function [alloc] [{left},{right}]),'
               '("alloc",localSymbol unit $alloc alloc)]', '[((unit,$both),0)]', suffix)


def mutations(check, actual, file):
    # Keep everything except one native fact unchanged, including source
    # and selected site. Evaluate the same checker used for the good file.
    yield f'def received : Evidence := {actual}'
    yield f'def matchesFile := {check}'
    for field, change in [
            ('packet', 'rows := received.packet.rows.reverse'),
            ('packet', 'ownerRows := received.packet.ownerRows.reverse'),
            ('packet', 'separators := []'), ('packet', 'edits := received.packet.edits.tail'),
            ('packet', 'immutables := []'), ('packet', 'frozen := false'),
            ('packet', 'mutableName := false'),
            ('resolver', 'bindings := received.resolver.bindings.reverse'),
            ('resolver', 'reads := []'),
            ('resolver', 'reads := received.resolver.reads.map (fun (a,b) => (a,b+1))'),
            ('resolver', 'bindings := received.resolver.bindings.map '
                         '(fun (a,b,c,d,t) => (a,b,c,d+1,t))'),
            ('resolver', 'bindings := received.resolver.bindings.map '
                         '(fun (a,b,c,d,_) => (a,b,c,d,"int"))')]:
        bad = f'{{received with {field} := {{received.{field} with {change}}}}}'
        yield f'example : matchesFile {bad} = false := by decide +kernel'
    setup, first, last = file.split('; defer ')
    for changed in (file.replace('cleanup(&a,', 'cleanup(&b,'),
                    file.replace('capture_allocator(', 'capture_other(', 1),
                    file.replace('a, b, _ :=', 'b, a, _ :='),
                    file.replace('a, b, _ :=', 'a, b, _ :>'),
                    setup + '; defer ' + last,
                    setup + '; defer ' + first + '; defer ' + first + '; defer ' + last,
                    file.replace('package main', 'package other'),
                    file.rstrip()):
        if changed == file:
            raise ValueError('mutation did not change the output')
        bad = f'{{received with file := bytes {string(changed)}}}'
        yield f'example : matchesFile {bad} = false := by decide +kernel'


class Inventory(unittest.TestCase):
    def test_module_batch_tail_is_audited(self):
        # A long list of imports alone used to exhaust the code generator.
        # The only required theorem is in the very last module.
        with kernel(()) as (lean, script):
            for name in ('First', 'Last'):
                local = script.with_name(name + '.lean')
                local.write_text(f'def {name}.value := 1\ntheorem {name}.checked : True := True.intro\n',
                                 encoding='utf8')
                lean('-R', str(script.parent), '-o', str(local.with_suffix('.olean')), str(local))
            models = ['First'] * 240 + ['Last']
            for missing in (False, True):
                text = audit_script(models, ['First.checked'] * 3200 + ['Last.checked'],
                                    ['First.value'] * 2400 + ['Last.value'])
                if missing:
                    text = text.replace('import Last\n', '')
                script.write_text(text, encoding='utf8')
                if missing:
                    with self.assertRaisesRegex(RuntimeError, 'missing module Last'):
                        lean(str(script))
                else:
                    result = lean(str(script))
                    self.assertIn('241 theorems', result)


class Native(unittest.TestCase):
    setUpClass = classmethod(frames.Frames.setUpClass.__func__)
    setUp = frames.Frames.setUp
    invoke = frames.Frames.invoke

    def observe(self, decl, header, before, extra, factories, suffix):
        digest = hashlib.sha256(str(self.source).encode()).hexdigest()
        seed = '__thor_' + digest[:12] + '_'
        expected = seed + ('x_x_' if '@stemx_' in before else '')
        before = before.replace('@stem', seed)
        start = 'package main\n' + header + 'main :: proc() {\n' + (before or ' ')
        end = (' }' if before.endswith('{ ') else '') + '\n}\n'
        if decl == 'x :> 7;':
            start = start.replace('\n', '\r\n')
            end = end.replace('\n', '\r\n')
        raw = (start + decl + end).encode()
        pos = len(start.encode())
        for name, tag in (('x', 'x :='), ('pair', 'pair ::'), ('alloc', 'alloc :='),
                          ('both', 'both ::')):
            if tag in start:
                site = str(raw.index(tag.encode()))
                extra = extra.replace('$'+name, site)
                factories = factories.replace('$'+name, site)
        self.source.write_bytes(raw)
        packet = subprocess.check_output([self.parser, self.source], timeout=60)
        data = json.loads(packet)
        self.assertEqual(data['diagnostics'], [])
        dump = self.root/'raw.json'
        dump.write_bytes(packet)
        observed = subprocess.check_output([self.observer, '--locals', self.source, dump], timeout=60)
        stem, ids, decls = json.loads(observed)
        self.assertEqual(stem, expected)
        rows = data['nodes']
        base_id, n = next((i, n) for i, n in enumerate(rows)
                          if n['kind'] == 'Declaration' and n['start'] == pos)
        stop = next((i for i in range(base_id+1, len(rows))
                     if rows[i]['parent'] < base_id), len(rows))
        wire = frames.project({'nodes': rows[base_id:stop], 'features': []})
        bound = n['end']

        def within(a):
            return pos <= a < bound

        def table(key):
            return tuples(r for r in data[key] if within(r[0]))

        edits = tuples((e['start'], e['end'], e['text']) for e in data['edits'] if within(e['start']))
        parser = (f'⟨({wire} : ThorFrontResolve.Input).raw,{table("declaration_separators")},'
                  f'{edits},{table("scoped")},{table("immutables")},{string(n["mutable"])},'
                  f'{string(dict(decls)[base_id])}⟩')
        names = {a for a, _ in n['lists']['names']}
        bindings, reads = [], []
        for i, a, name, target, ty in ids:
            if not within(a):
                continue
            if a in names:
                if name == '_':
                    self.assertIsNone(target)
                else:
                    self.assertEqual(target[0], a)
                    bindings.append((a, name, target[1], target[2], ty))
            elif target is not None:
                reads.append((a, target[0]))
        compiler = self.invoke('rust', 'transpile', directory=True)
        self.assertEqual(compiler.returncode, 0, compiler.stderr)
        files = list((self.root/'rust').rglob('main.odin'))
        self.assertEqual(len(files), 1)
        emitted = files[0].read_bytes()
        self.assertEqual(self.source.read_bytes(), raw)
        # Read the delivered file in Odin mode, including allocator setup,
        # wrappers, cleanup and imports. Compare the whole destination group
        # rather than locating an individual spelling in the pretty print.
        parsed = subprocess.check_output([self.parser, files[0], '--odin'], timeout=60)
        odin = json.loads(parsed)
        self.assertFalse(odin['diagnostics'])
        self.assertFalse(odin['immutables'] or odin['scoped'] or odin['edits'])
        group = [raw[a:b] for a, b in n['lists']['names']]
        delivered = [row for row in odin['nodes'] if row['kind'] == 'Declaration'
                     and [emitted[a:b] for a, b in row['lists']['names']] == group]
        self.assertEqual(len(delivered), 1, decl)
        self.assertTrue(delivered[0]['mutable'])
        self.assertEqual(len(delivered[0]['lists']['values']), len(n['lists']['values']))
        ctx = f'⟨{base_id},some {n["parent"]},{string(stem)}⟩'
        check = (f'check (bytes {string(raw.decode())}) {pos} {ctx} {extra} {factories} '
                 f'{string(suffix.replace("@", stem))}')
        evidence = f'⟨{parser},⟨{tuples(bindings)},{tuples(reads)}⟩,bytes {string(emitted.decode())}⟩'
        return check, evidence, emitted.decode()

    def test_native_replay(self):
        source = (base.ROOT/'tests/translation_local_native.lean').read_text(encoding='utf8')
        cases = [source]
        for case in declarations():
            check, actual, file = self.observe(*case)
            cases.append(f'-- {case[0]}\nexample : {check} {actual} = true := by decide +kernel')
            if case[0] == 'a~, b~, _ :> both(alloc), 1':
                cases.extend(mutations(check, actual, file))
        with kernel(tuple(modules('ThorLocalNative'))) as (lean, script):
            script.write_text('\n'.join(cases)+'\n', encoding='utf8')
            lean(str(script))

    def test_parser_modes(self):
        text = '''package main
main :: proc() {
    size :: 1
    left ~, _, right~ :> make([]int, size), 1, make([]int, size)
    a, b: int = 1, 2
    item: int
}
'''
        self.source.write_bytes(text.encode())
        expected = json.loads(subprocess.check_output([self.parser, self.source], timeout=60))
        self.assertFalse(expected['diagnostics'])
        self.assertEqual(len(expected['scoped']), 2)
        self.assertEqual(len(expected['immutables']), 1)
        self.assertEqual([text[i:j] for _, i, j in expected['declaration_separators']], [':', ':', '>', '='])
        for flags in MODES[1:]:
            with self.subTest(flags=flags):
                parser = self.root/self.parser.name
                subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'build', base.ROOT/'frontend',
                                '-custom-attribute:synchronizes', '-out:'+str(parser), *flags],
                               cwd=base.ROOT, check=True, timeout=180)
                actual = subprocess.check_output([parser, self.source], timeout=60)
                self.assertEqual(json.loads(actual), expected)

    def test_repeated_capture_and_slots(self):
        self.source.write_text(program(TRACKER + '''{
    a~, b~, _, c~, d~ :> both(pick(alloc)), mark(3), both(pick(alloc))
    if len(a) != 1 || len(b) != 2 || len(c) != 1 || len(d) != 2 {
        panic("wrong mixed slot")
    }
}
''' + SUMMARY, ALLOC), encoding='utf8')
        for flags in MODES:
            with self.subTest(flags=flags):
                run = self.invoke('rust', directory=True, flags=flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), '232 4')

    def test_allocator_capture_by_result_type(self):
        for left in ('[]int', '[dynamic]int'):
            for right in ('[]int', '[dynamic]int'):
                factory = f'''pick :: proc(a: mem.Allocator) -> mem.Allocator {{ _ = mark(2); return a }}
both :: proc(allocator: mem.Allocator) -> ({left}, {right}) {{
    return make({left}, 1, allocator), make({right}, 2, allocator)
}}
'''
                self.source.write_text(program(TRACKER + '''{
    _, a~, b~, _ := mark(1), both(pick(alloc)), mark(3)
    if len(a) != 1 || len(b) != 2 { panic("wrong lengths") }
}
''' + SUMMARY, factory), encoding='utf8')
                for flags in MODES:
                    with self.subTest(left=left, right=right, flags=flags):
                        run = self.invoke('rust', directory=True, flags=flags)
                        self.assertEqual(run.returncode, 0, run.stderr)
                        self.assertEqual(run.stdout.strip(), '123 2')
                        path = next((self.root/'rust').rglob('main.odin'))
                        file = path.read_text(encoding='utf8')
                        self.assertEqual(file.count('.capture_allocator('), (left, right).count('[]int'))
                        self.assertEqual(file.count('.cleanup(&'), 2)
