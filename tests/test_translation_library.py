"""Exercise library boundaries with real emitter output and kernel refusals."""

from dataclasses import replace
from pathlib import Path
import sys
import re
import shutil
import subprocess
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as base
from tests.test_translation_composition import bare_visits, corrupt
from tools import translation_project as driver, verify_translation as verify
from tools.translation_flow import HEADER
from tools.translation_sites import Mismatch, Outside

EXAMPLES = base.ROOT / 'examples'
TREE = """package main
import "core:fmt"
SIZE :: 4
Kind :: enum u8 { Red, Blue }
Entry :: struct { n:int, kind:Kind }
Node :: struct { using entry: Entry, children: [SIZE]^Node, next: ^Node }
main :: proc(){
    e := Entry{n=4, kind=.Blue}
    n := Node{entry=e}
    fmt.println(n.n,n.entry.n,n.kind)
}
"""
SELECT = """package main
import "core:fmt" / println, print
import _ "core:math" / sqrt
import * "core:strings"
main :: proc() {
    print(sqrt(f64(9)))
    println(has_prefix("Thor", "Th"))
}
"""
QUALIFIED = """package main
import ops "thor:basic"
main :: proc() {
    ns := []int{9,5,1}
    copy := ops.sorted(ns)
    defer delete(copy)
    ops.print(ns, copy)
}
"""
GUARD = """package main
import _ "core:strings" / has_prefix
import "core:fmt" / println

show :: proc(println: int) {
    fmt.println(println)
}
main :: proc() {
    if true && has_prefix("Thor", "T") {
        show(7)
        println("yes")
    }
}
"""
LOCATION = """package main
import "core:os"
import "core:fmt"
main :: proc() {
    file := "record.txt"
    data, err := os.read_entire_file(file, context.allocator)
    if err != nil { return }
    defer delete(data)
    answer := 42
    s := f"{string(data)} is {answer}."
    defer delete(s)
    fmt.println(s)
}
"""
FORMAT = """package main
import "core:fmt"
main :: proc() {
    x := 4
    y := 5
    s := f"value {x} {y}!"
    defer delete(s)
    fmt.println(s)
}
"""
CASES = {
    'tree': '4 4 Blue',
    'qualified': '[9, 5, 1] [1, 5, 9]',
    'imports': 'wildcard: [3, 5, 8]\na local variable\nselected: [2, 4, 6]',
    'no_alloc': '',
    'no_alloc_io': 'Enter a short line:\nRead 4 bytes: Thor\nDone true',
    'or-else-lists': 'Logical cores: N\nEvaluating the fallback\n7 default Options{mode = "Safe", attempts = 1}\n'
    'loaded\nreplacement\n7 fallback Options{mode = "Safe", attempts = 1}',
    'scoped_owners': '[1, 2, 3] [2, 4, 6] [0, 1, 4, 9, 16]',
    'publish': 'This text was loaded from the application resources.\nCompile-time answer: 42\n'
    'This file was included explicitly through thor.toml.',
    'select': '3true',
    'guard': '7\nyes',
    'location': 'Thor is 42.',
    'format': 'value 4 5!',
}

# Each mutation changes the actual emitted stream, keeping the exact original
# input and proof proposal. Rejection must be established inside Lean.
CHANGES = {
    'tree': [
        ('main.thor', 'SIZE', 'Kind'),
        ('main.thor', 'Blue', 'Red'),
        ('main.thor', 'using', ''),
        ('main.thor', 'children', 'descendants'),
    ],
    'qualified': [
        ('main.thor', '__checked_package_1', 'ops'),
        ('main.thor', '<basic-less>', 'different'),
        ('main.thor', 'sorted', 'sum'),
    ],
    'imports': [
        ('demo.thor', '<basic-less>', 'nil'),
        ('demo.thor', 'less', 'greater'),
        ('demo.thor', '"a local variable"', 'print'),
        ('selected.thor', '__import_1', '__import_0'),
        ('selected.thor', '"core:strings"', '"core:fmt"'),
        ('selected.thor', 'checked', ''),
    ],
    'guard': [('main.thor', 'has_prefix', 'has_suffix'), ('main.thor', '&&', '||')],
    'select': [('main.thor', 'sqrt', 'sin'), ('main.thor', '__import_2', '__import_1')],
    'no_alloc': [('demo.thor', '3', '2'), ('demo.thor', '&', ''), ('demo.thor', 'type_of', 'typeid_of')],
    'no_alloc_io': [
        ('demo.thor', 'normalize', 'len'),
        ('demo.thor', 'checked', 'unchecked'),
        ('demo.thor', '__capture_1', '__capture_0'),
        ('demo.thor', 'count', 'err'),
    ],
    'or-else-lists': [
        ('or_else_lists.thor', 'expand_values', 'type_of'),
        ('or_else_lists.thor', 'v1', 'v0'),
        ('or_else_lists.thor', '"replacement"', '"missing"'),
    ],
    'scoped_owners': [
        ('main.thor', 'cleanup', ''),
        ('main.thor', 'clone', 'borrow'),
        ('main.thor', 'append_one', 'drop'),
        ('main.thor', 'finish_slice', 'finish_array'),
        ('main.thor', '..<', '..='),
        ('main.thor', '*', '+'),
    ],
    'format': [
        ('main.thor', '__capture_0', '__capture_1'),
        ('main.thor', 'buffer_destroy', 'buffer_init'),
        ('main.thor', 'buffer_owned_text', 'buffer_text'),
        ('main.thor', 'write_spec', 'write'),
    ],
    'location': [
        ('main.thor', 'loc', 'ignored'),
        ('main.thor', '__owned_value_1', '__owned_value_2'),
        ('main.thor', '42', '43'),
    ],
}
# Exercise the same mutations again on the full publish example wherever
# we have reviewed the target SDK's generated record validator.
if sys.platform == 'darwin':
    CHANGES['publish'] = CHANGES['location']


class StandardProjects(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp

    def example(self, key):
        inline = {
            'tree': TREE,
            'qualified': QUALIFIED,
            'select': SELECT,
            'format': FORMAT,
            'guard': GUARD,
            'location': LOCATION,
        }
        if key in inline:
            self.source.write_text(inline[key])
            return self.app
        return EXAMPLES / key

    def collect(self, path, candidate=None):
        return driver.collect(base.RUST, path, verify.Unit, cache=self.root / 'cache', candidate=candidate)

    def test_native(self):
        (self.root / 'record.txt').write_text('Thor')
        for key, expected in CASES.items():
            path = self.example(key)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(key=key, flags=flags):
                    p = subprocess.run(
                        [
                            str(base.RUST),
                            'run',
                            str(path),
                            '--output-dir',
                            str(self.root / 'out'),
                            '--cache-dir',
                            str(self.root / 'cache'),
                            *flags,
                        ],
                        cwd=self.root,
                        text=True,
                        input='Thor',
                        capture_output=True,
                        timeout=150,
                    )
                    self.assertEqual(p.returncode, 0, p.stderr)
                    text = re.sub(r'^Logical cores: [0-9]+', 'Logical cores: N', p.stdout.strip())
                    self.assertEqual(text, expected)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_library_proofs(self):
        with verify.kernel(verify.PROJECT_MODELS) as (lean, script):
            lean(str(Path(__file__).parent / 'fixtures/composition/library.lean'))
            from tools.translation_pair import replay

            for key, mutations in CHANGES.items():
                with self.subTest(key=key):
                    project = self.collect(self.example(key))
                    project.replay(lean, script)
                    for name, plan in project.plans.items():
                        accounting = project.evidence[name]['accounting']
                        for side in ('source', 'target'):
                            self.assertEqual(accounting[side][-1]['tokens'][1], len(getattr(plan, side)))
                    resolution = replay(base.RUST, project, lean, script)
                    self.assertEqual(resolution['status'], 'checked', resolution)
                    if key in ('qualified', 'imports'):
                        self.assertIn('thor:basic::sorted', resolution['external'])
                    if key == 'imports':
                        self.assertEqual(set(project.trusted), set(driver.LIBRARY))
                    if key == 'scoped_owners':
                        for plan in bare_visits(project.plans['main.thor'], 2):
                            bad = replace(project, plans={**project.plans, 'main.thor': plan})
                            script.write_text(HEADER + bad.code(negative=True))
                            lean(str(script))
                    for index, (name, before, after) in enumerate(mutations):
                        with self.subTest(index=index, token=before):
                            plan = project.plans[name]
                            # Change a read or argument at its use site, not just
                            # the declaration of the corresponding helper.
                            if before in (
                                '__capture_0',
                                '__capture_1',
                                'count',
                                '__import_1',
                                '__import_2',
                                'has_prefix',
                            ):
                                target = list(plan.target)
                                j = max(i for i, w in enumerate(target) if w.text == before)
                                target[j] = replace(target[j], text=after)
                                plan = replace(plan, target=target)
                            else:
                                plan = corrupt(plan, before, after)
                            bad = replace(project, plans={**project.plans, name: plan})
                            script.write_text(HEADER + bad.code(negative=True))
                            lean(str(script))

    def test_boundaries(self):
        for raw in [
            'package main\nimport "vendor:raylib"\nmain :: proc(){}',
            'package main\nimport * "core:os"\nmain :: proc(){}',
            'package main\nimport "core:fmt" / sprint\nmain :: proc(){}',
            'package main\n/* unclosed',
            'package main\nimport "core:fmt" / println\nimport * "core:fmt"\nmain :: proc(){}',
            'package main\nmain :: proc(){ a := make([]int,2); a[0] += 1; }',
            'package main\nmain :: proc(){ a := make([]int,2); a[0],a[0] = 1,2; }',
            'package main\nmain :: proc(){ a := make([]int,2); a[0] = int(1); }',
            'package main\nimport "core:fmt"\nmain :: proc(){ n:=2; a: [3]int; fmt.println(effect(),a[:n]); }',
            'package main\nmain :: proc(){ numbers := [a()]; }',
            'package main\nmain :: proc(){ s:=f"{run()}"; }',
        ]:
            self.source.write_text(raw)
            with self.subTest(raw=raw), self.assertRaises(Outside):
                self.collect(self.app)

    def test_unsupported_location(self):
        self.source.write_text('package main\nLIMIT :: 7%2\nmain :: proc() {}\n')
        with self.assertRaisesRegex(Outside, r"main\.thor\(2:10\) unsupported declaration for 'LIMIT'"):
            self.collect(self.app)
        self.source.write_text(
            'package main\nHandler :: fn(cb: fn(x: int) -> int) -> int\nmain :: proc() {}\n'
        )
        with self.assertRaisesRegex(Outside, r"main\.thor\(2:12\) unsupported function type for 'Handler'"):
            self.collect(self.app)

    def test_library_identity(self):
        self.source.write_text('package main\nimport * "thor:basic"\nmain :: proc(){ print("hello") }')
        with (
            patch.dict(driver.LIBRARY, {'basic/basic.thor': '0' * 64}),
            self.assertRaisesRegex(Outside, 'unreviewed runtime'),
        ):
            self.collect(self.app)
        result = self.collect(self.app)
        self.assertEqual(set(result.trusted), set(driver.LIBRARY))
        # A candidate cannot inject replacement support files into the bundle.
        candidate = self.root / 'candidate'
        candidate.mkdir()
        (candidate / 'basic.odin').write_text('package basic')
        (candidate / 'main.odin').write_text('package main')
        with self.assertRaisesRegex(Mismatch, 'candidate file set'):
            self.collect(self.app, candidate)

    def test_evidence(self):
        from tools.translation_interfaces import manifest, package_id
        from tools.translation_structure import collect

        sample = self.root / 'runtime' / 'sequence'
        sample.mkdir(parents=True)
        src = sample / 'check.odin'
        src.write_text('package sequence\n')
        a = package_id(sample)
        src.write_text('package sequence\nX :: 2\n')
        b = package_id(sample)
        self.assertNotEqual(a, b)
        labels = ('vendor:raylib', '__thor_runtime:sequence', 'thor:missing', 'thor:parallel/native')
        bound = manifest(self.root, labels)['packages']
        self.assertEqual(bound['vendor:raylib']['status'], 'contract-required')
        self.assertEqual(bound['__thor_runtime:sequence']['direct_sources_sha256'], b)
        self.assertEqual(bound['thor:missing']['status'], 'unidentified')
        self.assertEqual(bound['thor:parallel/native']['model'], 'ThorParallel.cover')
        text = """package main
import r "vendor:raylib"
import "core:fmt" / println
main :: proc(){
    println(r.IsWindowReady())
    r.InitWindow(800, 600, "title")
}
"""
        self.source.write_text(text)
        report = collect(base.RUST, self.app)
        sites = report['files']['main.thor']['external_calls']
        keys = {x['binding']: x for x in sites}
        self.assertEqual(keys['core:fmt::println']['status'], 'trusted-interface')
        window = keys['vendor:raylib::InitWindow']
        self.assertEqual(window['status'], 'contract-required')
        self.assertEqual([text[a:b] for a, b in window['args']], ['800', '600', '"title"'])
        self.assertIn('vendor:raylib::IsWindowReady', keys)
