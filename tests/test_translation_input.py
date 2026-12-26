"""Positive derivations and adversarial edits at the actual byte boundary."""
import json
import re
import subprocess
import unittest

from tests import test_rust_compiler as base
from tools import translation_input as reader, verify_translation as driver
from tools.translation_certificate import Certificate
from tools.translation_project import collect
from tools.translation_sites import Mismatch, Outside

DIRECT = """package main
work :: proc(#mut arr: []int, #ro base: []int, i, j: int) -> int {
    tmp := i
    c :> 8
    arr[0], tmp = base[1], j
    return tmp
}
main :: proc() {}
"""

COMPUTED = """package main
pick :: proc(i: int) -> int { return i }
apply :: proc(values: []int, i, x: int) -> int {
    other := 0
    values[pick(i)], other = x, values[i]
    return other
}
main :: proc() {}
"""


REBIND = """package main
rebind :: proc(src: ^[]int, other: []int) -> int {
    src^ = other
    return 0
}
apply :: proc(values: []int, b: []int, i: int) -> int {
    s := values
    other := 0
    s[i], other = rebind(&s,b), s[i]
    return other
}
main :: proc() {}
"""


class Operands(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(('ThorInput', 'ThorOrigins'))
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def emit(self, source):
        self.source.write_bytes(source.encode())
        unit = driver.extract(base.RUST, self.source)
        return unit.odin

    def replay(self, source, target):
        return reader.replay(source.encode(), target.encode(), self.source, *self.engine)

    def test_direct(self):
        target = self.emit(DIRECT)
        result = self.replay(DIRECT, target)
        self.assertEqual(result['theorem'], 'ThorInput.paired')
        for old, new in (
            ('i, j:', 'j, i:'), ('tmp := i', 'tmp := j'), ('base[1]', 'arr[1]'),
            ('base[1], j', 'j, base[1]'), ('arr[0], tmp', 'tmp, arr[0]'),
            ('arr[0], tmp = base[1], j', 'tmp = j'), ('arr[0]', 'arr[-1]'),
            ('return tmp', 'return i'), ('tmp := i', 'tmp := i; tmp = i'),
            ('c := 8', 'c := 8; c = 1'), ('j: int', 'j: []int'),
            ('tmp := i', 'tmp : = i'), ('main ::', 'main : :'),
        ):
            altered = target.replace(old, new)
            self.assertNotEqual(altered, target)
            with self.subTest(old=old, new=new), self.assertRaises(Mismatch):
                self.replay(DIRECT, altered)

    def test_generated(self):
        target = self.emit(COMPUTED)
        result = self.replay(COMPUTED, target)
        self.assertEqual(result['theorem'], 'ThorInput.reconstructed')
        prefix = re.search('__thor_[0-9a-f]{12}_', target)[0]
        for old, new in (
            ('(values, i, ^', '(values, x, ^'), ('(values, i, type_of', '(values, x, type_of'),
            ('checked=true', 'checked=false'), ('normalize(len(', 'normalize(1+len('),
            ('5,12,"apply"', '5,13,"apply"'), ('return &(', 'return ('),
            ('pick((', '(('), ('pick((', 'pick(pick(('), ('capture_1))', 'capture_0))'),
            ('__thor_runtime:sequence', 'other:sequence'), ('^, other =', '^, i ='),
            ('return other', 'return i'), (prefix + 'Result', prefix + 'value'),
        ):
            altered = target.replace(old, new, 1)
            self.assertNotEqual(altered, target)
            with self.subTest(old=old, new=new), self.assertRaises(Mismatch):
                self.replay(COMPUTED, altered)
        with self.assertRaises(Mismatch):
            self.replay(COMPUTED, COMPUTED)
        # Eliminate a call on both sides. New helper names and locations
        # must be derived again, with no reliance on the originals.
        fresh = COMPUTED.replace('pick(i)', 'x').replace('values[i]', 'values[x]')
        emitted = self.emit(fresh)
        result = self.replay(fresh, emitted)
        self.assertEqual(result['production'], 'generated')

    def test_captured_header(self):
        original = self.emit(REBIND)
        result = self.replay(REBIND, original)
        self.assertEqual(result['production'], 'generated')
        for old, new in (
            ('src^ = other', 'src^ = src^'), ('&(s)', '&(b)'),
            ('capture_0^)', 'capture_0)'), ('rebind(&s,b)', 'rebind(&s,values)'),
            ('rebind(&s,b)', 'i'), ('s := values', 's := b'),
            ('return other', 'return i'), ('9,7,"apply"', '9,8,"apply"'),
        ):
            bad = original.replace(old, new, 1)
            self.assertNotEqual(original, bad)
            with self.subTest(new=new), self.assertRaises(Mismatch):
                self.replay(REBIND, bad)
        for bad in (
            REBIND.replace('s := values', 's :> values'),
            REBIND.replace('rebind(&s,b)', 'rebind(&i,b)'),
            REBIND.replace('src^ = other', 'other^ = other'),
            REBIND.replace('s := values', 's := values; rebind := i'),
        ):
            with self.subTest(bad=bad), self.assertRaises(Outside):
                self.replay(bad, original)
        # A mutable local index is passed by reference, and an immediate
        # negative bound needs no extra capture. Their helper arities differ.
        for index in ('i', '-i', '-1'):
            source = REBIND.replace('i: int', 'n: int').replace('s := values', 's := values; i := n')
            source = source.replace('s[i],', f's[{index}],')
            native = self.emit(source)
            with self.subTest(index=index):
                result = self.replay(source, native)
                self.assertEqual(result['production'], 'generated')

    def test_trivia(self):
        text = COMPUTED.replace('package main', 'package main // __thor_000000000000_')
        text = text.replace('pick ::', 'pick /* outer /* inner */ end */ ::')
        target = self.emit(text)
        result = self.replay(text, target)
        self.assertEqual(result['production'], 'generated')
        for bad in [text+'/*', text+' /* /* */',
                    text.replace('proc', 'pr/**/oc'), text.replace('return i', 'return i0')]:
            with self.subTest(bad=bad), self.assertRaises(Outside):
                self.replay(bad, target)

    def test_local_storage(self):
        text = 'package main\nget :: proc()->int{x :> []int{5,8}; return x[1]}\nmain :: proc(){}\n'
        target = self.emit(text)
        result = self.replay(text, target)
        self.assertEqual(result['production'], 'generated')
        with self.assertRaises(Mismatch):
            self.replay(text, target.replace('@(static, rodata)', '@(rodata)'))
        with self.assertRaises(Outside):
            self.replay(text.replace('return x', 'w := x; return x'), target)

    def test_kernel_rejects_mutations(self):
        # Check the negative answers by kernel reduction too. An error
        # in the driver's preliminary classifier must not mask acceptance.
        lean, script = self.engine
        for source, old, new in (
            (DIRECT, 'tmp := i', 'tmp := j'),
            (DIRECT, 'arr[0], tmp = base[1], j', 'tmp = j'),
            (REBIND, 'rebind(&s,b)', 'i'),
            (REBIND, 'capture_0^)', 'capture_0)'),
            (COMPUTED, 'checked=true', 'checked=false'),
        ):
            target = self.emit(source)
            bad = target.replace(old, new, 1)
            self.assertNotEqual(bad, target)
            code = reader.definitions(source.encode(), bad.encode(), self.source)
            script.write_text(code + """
example : (derive false src).isSome = true := by decide +kernel
example : accepts src dst = false := by decide +kernel
example : generated src dst filePath salt = false := by decide +kernel
""", encoding='ascii')
            with self.subTest(old=old):
                lean(str(script))

    def test_permissions_and_scopes(self):
        shadow = DIRECT.replace('    c :> 8', '    { tmp := j; arr[0] = tmp }')
        native = self.emit(shadow)
        result = self.replay(shadow, native)
        self.assertEqual(result['production'], 'direct')
        with self.assertRaises(Mismatch):
            self.replay(shadow, native.replace('arr[0] = tmp', 'arr[0] = i'))
        for bad in (
            DIRECT.replace('#mut', '#ro'), DIRECT.replace('tmp :=', 'tmp :>'),
            DIRECT.replace('tmp := i', 'tmp := tmp'), DIRECT.replace('tmp := i', 'tmp := base'),
            DIRECT.replace('return tmp', 'return undefined'), DIRECT.replace('j: int', 'i: int'),
            DIRECT.replace('arr[0], tmp', 'arr[0], i'), DIRECT.replace('base[1], j', 'base[1]'),
            DIRECT.replace('tmp := i', '{ tmp := i }'), DIRECT.replace('c :> 8', 'tmp := 8'),
            DIRECT.replace('arr[0]', 'i[0]'), DIRECT.replace('i, j', 'i j'),
            DIRECT.replace('c :> 8', 'c : > 8'), DIRECT.replace('tmp', '__thor_private'),
            DIRECT + 'main :: proc() {}', DIRECT + 'unread',
        ):
            with self.subTest(bad=bad), self.assertRaises(Outside):
                self.replay(bad, native)

    def check_origins(self, row, *, reject=False):
        from tools.translation_artifacts import origin_goals
        lean, script = self.engine
        goals = list(origin_goals(row))
        self.assertTrue(goals)
        text = 'import ThorOrigins\nset_option maxRecDepth 8192\n' + ''.join(goals)
        if reject:
            # Demand reduction to false. A malformed proposition, elaboration
            # error or timeout cannot count as a correctly rejected mutation.
            self.assertEqual(len(goals), 1)
            text = text.replace(' = true := by decide', ' = false := by decide')
        script.write_text(text, encoding='utf8')
        lean(str(script))

    def test_sdk_rebase(self):
        from tools.translation_artifacts import collect as inventory
        actual = inventory(base.RUST, base.ROOT/'examples/demo')
        choices = {k:v for k,v in actual['support'].items() if 'overlay' in v}
        self.assertTrue(choices)
        self.check_origins(actual)
        path, first = next(iter(choices.items()))
        for name in ('other.odin', 'different/folder.odin'):
            moved = path.rsplit('/',1)[0]+'/'+name
            self.check_origins(dict(support={moved:first}, files={}), reject=True)

    def test_readonly_origins(self):
        from tools import translation_artifacts as files
        self.source.write_text('''package main
global :> []int{1, 2}
main :: proc() {
    values :> []int{2, 7}
    existing :> values
    mutable := []int{1, 9}
    _ = existing
    _ = mutable
}
''')
        row = files.collect(base.RUST, self.app)
        literals = row['files'][self.source.name]['readonly']['checked']
        self.assertEqual([d['top'] for d in literals], [True, False])
        self.check_origins(row)
        local = literals[1]
        for changed in (
            dict(local, top=True),
            dict(local, target=local['target'].replace('7', '8')),
            dict(local, source=local['source'].replace(':>', ':=')),
            dict(local, source='values :> xs', target='@(static, rodata)\nvalues := xs'),
            dict(local, source='values :> []int{x}', target='@(static, rodata)\nvalues := []int{x}'),
        ):
            self.check_origins(dict(files={'a':dict(readonly=dict(checked=[changed]))}), reject=True)

    def test_resources(self):
        from tools import translation_artifacts as files
        asset = self.app / 'asset.txt'
        asset.write_bytes(b'one')
        self.source.write_bytes(b'''package main
// #load("a comment")
A :: string(#load("asset.txt"))
B :: #exists("other.txt")
main :: proc() {}
''')
        row = files.collect(base.RUST, self.app)
        self.check_origins(row)
        records = row['files'][self.source.name]['resources']
        bad = dict(records[0], emitted=(self.app/'other.txt').as_posix())
        self.check_origins(dict(files={'a':dict(resources=[bad])}), reject=True)
        bad = dict(records[0], target_op='exists')
        self.check_origins(dict(files={'a':dict(resources=[bad])}), reject=True)
        self.assertEqual([r['op'] for r in records], ['load', 'exists'])
        self.assertEqual(records[0]['observation']['sha256'], files.sha(b'one'))
        self.assertEqual(records[1]['observation']['kind'], 'missing')
        out = self.root / 'out'
        subprocess.run([str(base.RUST), 'transpile', str(self.app), '--source-maps',
                        '--output-dir', str(out)], check=True, capture_output=True)
        target = out / self.app.name / 'main.odin'
        segments = json.loads(target.with_name('main.odin.map.json').read_bytes())['segments']
        raw = self.source.read_bytes()
        before = files.resource_inputs(self.source, raw)
        data = target.read_bytes()
        for altered in (data.replace(b'asset.txt', b'other.txt'),
                        data.replace(b'#exists', b'#load'), data.replace(b'#load', b'#unrelated')):
            with self.assertRaises(Mismatch):
                files.check_resources(self.source, raw, altered, segments, before)
        with self.assertRaisesRegex(Mismatch, 'origin'):
            files.check_resources(self.source, raw, data, [], before)
        asset.write_bytes(b'two')
        with self.assertRaisesRegex(Mismatch, 'input changed'):
            files.check_resources(self.source, raw, data, segments, before)
        asset.write_bytes(b'one')
        (self.app/'other.txt').write_bytes(b'')
        with self.assertRaisesRegex(Mismatch, 'input changed'):
            files.check_resources(self.source, raw, data, segments, before)
        for bad in (b'#load(path)', b'#load("../data")', b'#load("other:data")',
                    b'#load("foo" + suffix)', b'#exists("/absolute")'):
            with self.assertRaises(Outside):
                files.resource_inputs(self.source, bad)

    def test_dependencies(self):
        self.source.write_text('package main\nimport dep "dep"\nmain :: proc(){ dep.f() }\n')
        dep = self.app / 'dep'
        dep.mkdir()
        active, excluded = dep/'a.odin', dep/'b.thor'
        active.write_text('package dep\nf :: proc(){}\n')
        excluded.write_text('#+ignore\npackage dep\n')
        out = self.root/'saved'
        subprocess.run([str(base.RUST), 'transpile', str(self.app), '--certificate',
                        '--output-dir', str(out)], check=True, capture_output=True)
        cert = Certificate(out, self.app, 'normal')
        project = collect(base.RUST, self.app, driver.Unit, certificate=cert)
        project.snapshot.check()
        for path in (active, excluded, self.source, out/'thor-certificate.json', *out.rglob('*.odin')):
            data = path.read_bytes()
            path.write_bytes(data + b' ')
            with self.subTest(path=path), self.assertRaisesRegex(Mismatch, 'changed'):
                project.snapshot.check()
            path.write_bytes(data)
        for new in (dep/'later.thor', out/'later.odin'):
            new.write_bytes(b'')
            with self.subTest(path=new), self.assertRaisesRegex(Mismatch, 'membership'):
                project.snapshot.check()
            new.unlink()
        project.snapshot.check()
