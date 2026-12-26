"""Regression gates for whole-program translation and its trusted boundaries."""
from dataclasses import replace
from pathlib import Path
import json
import operator
import os
import shutil
import subprocess
import sys
import unittest

from tests import test_rust_compiler as base
from tools import verify_translation as verify
from tools.program_accounting import scan
from tools.translation_program import PREAMBLE, Program, preflight, propose
from tools.translation_sites import Mismatch, Outside, PREFIX

FIXTURES = Path(__file__).parent / 'fixtures/program'
CLASSIFY = (FIXTURES/'classify.thor').read_text()
SIGN = (FIXTURES/'sign.thor').read_text()


def namespace(n, body):
    return f'namespace Sample{n}\n{body}\nend Sample{n}\n'


def swap_overlapping_cases(text):
    before, after = text.split('return 2\ncase ', 1)
    first, second = before.rsplit('case ', 1)
    third, rest = after.split('return 3\n', 1)
    return first+'case '+third+'return 3\ncase '+second+'return 2\n'+rest


class WholeProgram(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def extract(self, source, mode='normal'):
        self.source.write_bytes(source.encode())
        return verify.extract(base.RUST.resolve(), self.source, mode=mode, cache=self.root/'cache')

    def test_no_fallback(self):
        native = 'package main\nmain :: proc() {}\n'
        for raw in [native, CLASSIFY + 'unused :: proc() {}\n',
                    CLASSIFY.replace('switch x', 'switch 15'),
                    CLASSIFY.replace('case < 10', 'case 10'),
                    CLASSIFY.replace('classify(15)', 'classify(1+14)'),
                    CLASSIFY.replace('classify(15)', 'another(15)'),
                    CLASSIFY.replace('== 2', '== result'),
                    CLASSIFY.replace('case: 3', 'case: 2147483648'),
                    CLASSIFY.replace('classify', '__switch_1_2'),
                    CLASSIFY.replace('result', 'x'),
                    CLASSIFY.replace('result :=', 'other :='),
                    CLASSIFY.replace('case: 3', 'case: 3; panic("extra")'),
                    CLASSIFY.replace('assert(result == 2)', 'assert(result == 2)\n    return'),
                    CLASSIFY.replace('x: int', 'x: uint'),
                    '//+build linux\n'+CLASSIFY, CLASSIFY+'\x00', CLASSIFY+'/* comment */']:
            with self.subTest(raw=raw), self.assertRaises(Outside):
                propose(scan(raw))
        self.source.write_text(CLASSIFY)
        selected = preflight(self.app)
        self.assertEqual(selected, self.source)
        (self.app/'sibling.odin').write_text(native)
        with self.assertRaises(Outside):
            preflight(self.app)
        cmd = [sys.executable, str(base.ROOT/'tools/verify_translation.py'), str(self.app),
               '--program', '--json']
        run = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        self.assertEqual(run.returncode, 2, run.stderr)
        report = json.loads(run.stdout)
        self.assertEqual(report['status'], 'unsupported')
        self.assertNotIn('theorem', report)

    def test_spans(self):
        raw = '// ordinary comment\r\n' + CLASSIFY.rstrip().replace('\n', '\r\n')
        words = scan(raw)
        plan, _ = propose(words)
        self.assertEqual(plan, propose(scan(CLASSIFY))[0])
        self.assertEqual(words[-1].start, len(raw))
        for word in words:
            actual = raw[word.start:word.end]
            if word.text == ';':
                self.assertIn(actual, ('', ';', '\n'))
            else:
                self.assertEqual(actual, word.text)
        for raw in ['a\nb', 'a // note\nb', 'a;b']:
            self.assertEqual([w.text for w in scan(raw)], ['a',';','b',';'])

    def test_native_modes_and_subview(self):
        view = '''package main
import "core:fmt"
import "thor:pure"
duplicate :: fn(xs: []int) -> []int { return pure.clone(xs) }
main :: proc() {
    a := [4]int{11,22,33,44}
    b := duplicate(a[1:3])
    defer delete(b)
    a[1] = 7
    fmt.println(b)
}
'''
        cases = [(CLASSIFY, '', 'normal'), (CLASSIFY, '', 'required'),
                 (view, '[22, 33]', 'normal')]
        # Independent oracle covers every comparison, a default and overlap.
        for value, answer in [(-1,-4), (0,0), (4,3), (5,2), (8,2), (9,1)]:
            cases.append((SIGN.replace('n := 6', f'n := {value}'), str(answer), 'normal'))
        for code, line, mode in cases:
            self.source.write_bytes(code.encode())
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(expected=line, mode=mode, flags=flags):
                    run = self.invoke('rust', flags=['--comptime='+mode, *flags])
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout.strip(), line)

    def test_run_from_program_directory(self):
        # Both the default run executable and the emitted package used to
        # occupy <output-dir>/program on systems without an .exe suffix.
        self.app = self.root/'program'
        self.app.mkdir()
        self.source = self.app/'main.thor'
        self.source.write_bytes(SIGN.encode())
        generated = self.root/'rust'/'program'/'main.odin'
        default = self.root/'rust'/('program.exe' if os.name == 'nt' else 'program-1')
        explicit = self.root/('custom.exe' if os.name == 'nt' else 'custom')
        for directory in (False, True):
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(directory=directory, flags=flags):
                    run = self.invoke('rust', flags=flags, directory=directory)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout.strip(), '2')
                    self.assertTrue(generated.is_file())
                    self.assertFalse(default.exists())
        for binary in (default, explicit):
            flags = ['-debug', '-keep-executable']
            if binary == explicit:
                flags.append('-out:'+str(binary))
            run = self.invoke('rust', flags=flags)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout.strip(), '2')
            self.assertTrue(generated.is_file())
            self.assertTrue(binary.is_file())
            manifest = json.loads((self.root/'rust'/'thor-manifest.json').read_text())
            self.assertEqual(Path(manifest['debug_program']['path']), binary)

    def test_observable_mutation(self):
        unit = self.extract(SIGN)
        # At x=6 both predicates hold. Changing their order changes the answer.
        changed = swap_overlapping_cases(unit.odin)
        path = self.root/'candidate.odin'
        out = self.root/('native.exe' if os.name == 'nt' else 'native')
        for text, expected in [(unit.odin, '2'), (changed, '3')]:
            path.write_bytes(text.encode())
            run = subprocess.run([os.environ.get('THOR_ODIN','odin'), 'run', str(path), '-file',
                                  '-collection:__thor_runtime='+str(base.ROOT/'runtime'),
                                  '-collection:thor='+str(base.ROOT/'runtime'),
                                  '-out:'+str(out)], cwd=self.root, capture_output=True, text=True,
                                 timeout=90)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout.strip(), expected)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_kernel_program(self):
        examples = [self.extract(CLASSIFY, m) for m in ('normal','required','aggressive','override')]
        examples += [self.extract(SIGN),
                     self.extract((FIXTURES.parent/'translation/tail_switch.thor').read_text()),
                     self.extract(CLASSIFY.replace('15)', '25)').replace('== 2','== 3')),
                     self.extract(CLASSIFY.replace('15)', '25)'))]
        # The last assertion would fail if executed. We prove the translation
        # preserves that outcome, not that the assertion is true.
        plans = list(map(Program.read, examples))
        for op, relation in [('<',operator.lt), ('<=',operator.le), ('>',operator.gt),
                             ('>=',operator.ge), ('!=',operator.ne)]:
            for x in (-1, 0, 1):
                code = f'''package main
import "core:fmt"
rating :: fn(item: int) -> int {{
    switch item {{
    case {op} 0: -7
    case >= -1: 29
    case: 2
    }}
}}
main :: proc() {{
    fmt.println(rating({x}))
}}
'''
                sample = self.extract(code)
                # Check the signed literal against an independent comparison
                # as well as certifying the full emitted unit below.
                expected = -7 if relation(x, 0) else 29
                self.assertIn(f'procedure_of(rating({x}))),0)({expected})', sample.odin)
                plans.append(Program.read(sample))
        with verify.kernel(verify.PROGRAM_MODELS) as (lean, script):
            script.write_text(PREAMBLE + ''.join(namespace(i, p.proof()) for i,p in enumerate(plans)))
            lean(str(script))
            lean(str(FIXTURES/'core.lean'))
            # Deliberate mismatches go to Lean as negative propositions too.
            # A parser error or a Lean elaboration failure cannot pass this gate.
            script.write_text(PREAMBLE+plans[0].description())
            description = lean(str(script))
            report = plans[0].account(description)
            for side, ledger in report.items():
                positions = [i for part in ledger for i in range(*part['tokens'])]
                self.assertEqual(positions, list(range(len(getattr(plans[0],side)))))
            self.assertEqual({part['kind'] for part in report['target']},
                             {'inherited','generated','trusted','rewrite'})
            unit = examples[0]
            name = PREFIX.search(unit.odin)[0]
            text = unit.odin
            cases = text[text.index('case (('):text.index('case :')]
            left,right = cases.split('return 1\n')
            variants = [
                ('< (10)', '<= (10)'), ('< (20)', '< (19)'),
                ('return 1', 'return 2'), ('return 3', 'return 2'),
                (cases, right+left+'return 1\n'),
                ('if false', 'if true'), ('return 2', 'return classify(1)'),
                (name+'capture_0)', name+'capture_0 + 1)'),
                ('(x, int)', '(0, int)'), ('(x, int)', '(x, i32)'),
                ('defer ', ''), ('scratch_init', 'scratch_destroy'),
                ('context.temp_allocator=context.allocator', ''),
                ('result :=', 'ignored := classify(15)\n    result :='),
                ('classify(15)', 'classify(16)'), ('0)(2)', '0)(3)'),
                ('assert(result == 2)', ''), ('result == 2', 'result == 1'),
                ('result == 2', 'x == 2'), ('result == 2', 'classify(15) == 2'),
                ('main :: proc() {', 'main :: proc() { panic("hidden")'),
                ('return 1', 'return\n1'), ('base:builtin', 'base:intrinsics'),
                ('package main', 'package other'),
            ]
            different = replace(examples[4], odin=swap_overlapping_cases(examples[4].odin))
            negatives = [Program.read(different)]
            for old,new in variants:
                with self.subTest(change=(old,new)):
                    self.assertIn(old,text)
                    p = Program.read(replace(unit, odin=text.replace(old,new,1)))
                    with self.assertRaises(Mismatch):
                        p.account(description)
                    negatives.append(p)
            negatives.append(Program.read(replace(unit, odin=text+'extra :: proc(){}\n')))
            negatives.append(replace(plans[0], mode='required'))
            # Deliberately stale plan with a newly observed source token.
            negatives.append(replace(plans[0], source=scan(CLASSIFY.replace('15)', '17)'))))
            negatives.append(replace(plans[0], source=scan(CLASSIFY+'other :: proc() {}\n')))
            negatives.append(replace(plans[0], source=plans[0].source[:-1]))
            for i in range(0,len(negatives),10):
                script.write_text(PREAMBLE + ''.join(namespace(j,p.proof(negative=True))
                                                       for j,p in enumerate(negatives[i:i+10])))
                lean(str(script))

    def test_pinned_support(self):
        u = self.extract(CLASSIFY)
        name = PREFIX.search(u.odin)[0]
        for old,new in [('when Mode==3','when Mode==2'), (name+'pure.Scratch','__pure.Scratch'),
                        (name+'pure_type_site_', '__pure_type_site_'),
                        ('scratch_init', 'scratch_init/*'), (name+'meta.', '__thor_123456789abc_meta.')]:
            self.assertIn(old,u.odin)
            with self.subTest(old=old), self.assertRaises(Mismatch):
                Program.read(replace(u,odin=u.odin.replace(old,new,1)))

