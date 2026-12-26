"""Compare real resolution schedules with source-derived binding identities."""
from contextlib import ExitStack
import json
import subprocess
import unittest

from tests import test_translation_frames as frames
from tests.test_translation_parser import packet_literal
from tools.check_vet_source import kernel


def trace_literal(rows):
    def target(t):
        return 'none' if t is None else f'some ({t[0]},{t[1]})'
    return '[' + ','.join(f'({k},{target(t)})' for k, t in rows) + ']'


class Memo(unittest.TestCase):
    setUp = frames.Frames.setUp
    read = frames.Frames.read

    @classmethod
    def setUpClass(cls):
        frames.Frames.setUpClass.__func__(cls)
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.audit = stack.enter_context(kernel(frames.prior.modules('ThorFrontCache')))

    def observe(self, source):
        self.source.write_bytes(source.encode())
        packet, table = self.read(self.source)
        self.assertFalse(packet['diagnostics'])
        raw = subprocess.check_output(
            [self.observer, '--memo', self.source, self.root/'original.json'], timeout=60)
        trace = json.loads(raw)
        ids = [i for i, row in enumerate(table) if row[0] == 'Ident']
        self.assertEqual([i for i, _ in trace], ids + ids[::-1] + ids[::2])
        return packet, table, trace

    def check(self, text, mutations=False):
        source = 'package main\n' + text
        packet, table, trace = self.observe(source)
        ids = [i for i, _ in trace]
        code = ['import ThorFrontCache', 'open ThorFrontCache',
                'set_option maxRecDepth 16000', 'set_option maxHeartbeats 16000000',
                f'def src : List Nat := {list(source.encode())}',
                f'def parsed : ThorFrontParse.Packet := {packet_literal(packet)}',
                f'def obs : List ThorFrontResolve.Observation := {frames.observations(table)}',
                f'def ids : List Nat := {ids}', f'def out : Trace := {trace_literal(trace)}',
                'example : validate src parsed obs ids out = true := by decide +kernel']
        if mutations:
            # Redirect only a repeated hit to a different binding of the same
            # type, invent a binding for a miss, or lose an answer altogether.
            hits = [(j, link) for j, (_, link) in enumerate(trace) if link is not None]
            j, link = hits[-1]
            other = next(t for _, t in hits if t != link)
            absent = next(j for j, (_, link) in enumerate(trace) if link is None)
            for index, bad in [(j, other), (j, None), (absent, link)]:
                changed = list(trace)
                changed[index] = [trace[index][0], bad]
                code.append('example : validate src parsed obs ids '
                            f'{trace_literal(changed)} = false := by decide +kernel')
            code += ['example : validate src parsed obs ids.tail out.tail = false := by decide +kernel',
                     'example : validate src parsed obs ids.reverse out.reverse = false := by decide +kernel',
                     'example : validate (32::src) parsed obs ids out = false := by decide +kernel']
        run, script = self.audit
        script.write_text('\n'.join(code) + '\n', encoding='utf-8')
        run(str(script))

    def test_source_batches(self):
        for text in ['x :: 1\ny :: x + x\n', 'x :: y + 1\ny :: 2\n',
                     'x :: a[b[-1]] + a[b[i]]\n', 'x :: missing + missing\n',
                     'f :: fn(x: int)->int { x + 1 }\ny :: f(f(1))\n',
                     'f :: proc(n: int)->int { return n + n }\n',
                     'x :: 4\nf :: fn(x: int)->int { x + 1 }\ny :: x + f(x)\n']:
            with self.subTest(text=text):
                self.check(text)

    def test_mutations(self):
        self.check('a :: 1\nb :: 2\nz :: a + b + missing\n', mutations=True)

    def test_nested_scopes(self):
        # Broader than the current byte reader. Compare native cached and
        # direct results, then check the declarations' source positions.
        text = '''package main
n :: 7
f :: proc(n: int) -> int {
    total := n
    {
        n := n + 1
        total += n
    }
    return total + n
}
'''
        packet, _, trace = self.observe(text)
        nodes = packet['nodes']
        uses = [(text.index('n\n', text.index('total :=')), text.index('n: int')),
                (text.index('n + 1'), text.index('n: int')),
                (text.index('n\n    }'), text.index('n :=')),
                (text.index('n\n}'), text.index('n: int'))]
        for pos, expected in uses:
            answers = [t for k, t in trace if nodes[k]['start'] == pos]
            self.assertGreaterEqual(len(answers), 2)
            for target in answers:
                self.assertIsNotNone(target)
                self.assertEqual(nodes[target[1]]['start'], expected)

    def test_bundled_identifier_batches(self):
        # Run per file, including unbound SDK names. This checks cache
        # equivalence only. The separate project tests load actual imports.
        root = frames.base.ROOT
        dump = self.root/'packet.json'
        for directory in ('demo', 'examples', 'runtime'):
            files = sorted(p for p in (root/directory).rglob('*')
                           if p.suffix in {'.thor', '.odin'} and p.is_file()
                           and not any(s.startswith('.') for s in p.relative_to(root).parts))
            self.assertTrue(files, directory)
            for path in files:
                with self.subTest(path=path.relative_to(root)):
                    raw = subprocess.check_output([self.parser, path], timeout=60)
                    dump.write_bytes(raw)
                    nodes = json.loads(raw)['nodes']
                    ids = [i for i, row in enumerate(nodes) if row['kind'] == 'Ident']
                    result = subprocess.check_output([self.observer, '--memo', path, dump], timeout=60)
                    trace = json.loads(result)
                    self.assertEqual([k for k, _ in trace], ids + ids[::-1] + ids[::2])
                    first = dict(trace[:len(ids)])
                    for k, value in trace[len(ids):]:
                        self.assertEqual(value, first[k])

    def test_unrelated_packets(self):
        for body in ['x :: 1\ny :: x\n', 'z :: 1\ny :: x\n', 'x :: 1\ny :: x\n']:
            packet, _, trace = self.observe('package main\n' + body)
            use = max(i for i, _ in trace)
            expected = body.startswith('x')
            answers = [link for i, link in trace if i == use]
            self.assertGreaterEqual(len(answers), 2)
            for link in answers:
                self.assertEqual(link is not None, expected)
                if link:
                    self.assertEqual(packet['nodes'][link[1]]['start'], len('package main\n'))


class ProjectReuse(unittest.TestCase):
    setUp = frames.Frames.setUp

    @classmethod
    def setUpClass(cls):
        frames.prior.Frontend.setUpClass.__func__(cls)
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.audit = stack.enter_context(kernel(frames.prior.modules('ThorFrontReuse')))

    def project(self, disk, *, wide=False, overlay=None, reject=None):
        from tests import test_translation_composed as composed
        for name, src in disk.items():
            path = self.root/name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(src.encode())
        overlay = overlay or {}
        request = self.root/'project.json'
        setting = str(wide).lower()
        request.write_text(json.dumps([
            str(self.root), str(self.app), str(self.root/'cache'),
            ['-target:darwin_arm64', f'-define:WIDE={setting}'],
            {str(self.root/k): v for k, v in overlay.items()},
        ]))
        data = subprocess.check_output([self.observer, '--composed', request], timeout=90)
        runs = json.loads(data)
        self.assertEqual(len(runs), 2)
        reports = [(paths, rows) for paths, rounds in runs for rows in rounds]
        self.assertEqual(len(reports), 4)
        code = ['import ThorFrontReuse', 'open ThorFrontReuse ThorFrontCompose ThorFrontDiscovery',
                'set_option maxRecDepth 24000', 'set_option maxHeartbeats 36000000',
                f'def image : Image := ⟨{composed.graph.entries(disk)},'
                f'{composed.graph.entries(overlay)},[],"darwin","arm64",false⟩',
                f'def options : ThorFrontFiles.Flags := [("WIDE",{setting})]']
        for i, value in enumerate(reports):
            code.append(f'def r{i} : Report := {composed.report(value)}')
        query = 'rounds image "input" options'
        code += [f'theorem matchesAll : {query} r0 r1 r2 r3 = true := by decide +kernel',
                 'example := passes matchesAll']
        if reject is not None:
            self.assertNotEqual(reject, reports[-1])
            code += [f'def wrong : Report := {composed.report(reject)}',
                     f'example : {query} r0 wrong r2 r3 = false := by decide +kernel',
                     f'example : {query} r0 r1 wrong r3 = false := by decide +kernel',
                     f'example : {query} r0 r1 r2 wrong = false := by decide +kernel']
        run, script = self.audit
        script.write_text('\n'.join(code)+'\n', encoding='utf-8')
        run(str(script))
        return reports[-1]

    def test_configured_import(self):
        lib = 'input/lib/model.thor'
        files = {'input/main.thor': '''package main
import "lib" / id
probe :: proc(p:lib.Point) { _=id(p.value) }
main :: proc(){}
''', lib: '''package lib
when #config(WIDE,true) {
 Point :: struct {value:int}
} else {
 Point :: struct {value:i32}
}
id :: proc(x:$T)->T{return x}
'''}
        narrow = self.project(files)
        wide = self.project(files, wide=True, reject=narrow)
        self.project(files, wide=True, overlay={lib: '\n'+files[lib]}, reject=wide)

    def test_callback_target(self):
        # Keep signatures, result types, source lengths and spans identical.
        src = '''package main
plus :: fn(a,b:int)->int{return a+b}
diff :: fn(a,b:int)->int{return a-b}
apply :: fn(x:$T,y:T,f:fn(T,T)->T)->T{return f(x,y)}
work :: proc(x:int)->int{return apply(x,x+1,plus)}
main :: proc(){}
'''
        earlier = self.project({'input/main.thor': src})
        self.project({'input/main.thor': src.replace(',plus)', ',diff)')}, reject=earlier)



if __name__ == '__main__':
    unittest.main()
