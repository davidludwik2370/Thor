"""Stage 15. Whole-application graphs and strict linked replay are distinct gates."""
from contextlib import nullcontext, redirect_stdout
from copy import deepcopy
import io
import json
import platform
from dataclasses import replace
from pathlib import Path
import shutil
import subprocess
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as base
from tests.test_translation_composition import corrupt, fixture
from tools import translation_artifacts as artifacts, translation_matrix as matrix, verify_translation as verify
from tools.translation_flow import HEADER
from tools.translation_matrix import Replay, one
from tools.translation_project import collect
from tools.translation_sites import Mismatch, Outside


class Workspace(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp

    def artifact(self, path, **options):
        return artifacts.collect(base.RUST, path, cache=self.root/'cache', **options)

    def test_native(self):
        # Two leaf directories named lib. Both functions are named result
        # and have identical types, so swapping their providers type checks.
        for flags in [(), ('-debug',), ('-disable-assert',), ('-o:speed',), base.UNCHECKED]:
            with self.subTest(flags=flags):
                result = subprocess.run(
                    [str(base.RUST), 'run', str(fixture('deep_diamond')), '--cache-dir', str(self.root/'cache'),
                     '--output-dir', str(self.root/'out'), *flags], cwd=self.root,
                    text=True, capture_output=True, timeout=180)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), '4 7')

    def check_program(self, app, output):
        for profile, flags in artifacts.PROFILES.items():
            with self.subTest(program=app.name, profile=profile):
                result = subprocess.run(
                    [str(base.RUST), 'run', str(app), '--output-dir', str(self.root/'out'),
                     '--cache-dir', str(self.root/'cache'), *flags], cwd=self.root,
                    text=True, capture_output=True, timeout=180)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, output)

    def check_mutations(self, engine, app, edits):
        project = collect(base.RUST, app, verify.Unit, cache=self.root/'cache')
        key, = project.plans
        plan = project.plans[key]
        tokens = [word.text for word in plan.target]
        goals = [HEADER]
        for i, (sequence, offset, changed) in enumerate(edits):
            # Match the intended occurrence, including its neighbors. Prove
            # rejection of the changed target in Lean, even if it parses.
            starts = [at for at in range(len(tokens)) if tokens[at:at+len(sequence)] == sequence]
            self.assertEqual(len(starts), 1, sequence)
            at = starts[0] + offset
            self.assertNotEqual(tokens[at], changed)
            target = list(plan.target)
            target[at:at+1] = [replace(target[at], text=changed)] if changed else []
            wrong = replace(project, plans={key: replace(plan, target=target)})
            goals.extend([f'namespace Mutation{i}\n', wrong.code(negative=True), f'end Mutation{i}\n'])
        lean, script = engine
        script.write_text(''.join(goals))
        lean(str(script))

    def test_iteration_native(self):
        self.check_program(fixture('iteration'), '7 4 3 2\n')
        self.check_program(fixture('member_iteration'), '63\n')

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_iteration(self):
        app = fixture('iteration')
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            row = one(Replay(engine), base.RUST, app, 'normal')
            self.assertEqual(row['status'], 'verified', row['detail'])
            self.assertIn('core:strings::fields_iterator', row['interfaces']['bindings'])
            self.check_mutations(engine, app, [
                (['KEY', '::', 'Kind', '.', 'B'], 4, 'A'),
                (['COPY', '::', 'RATE'], 2, 'KEY'),
                (['LIMIT', '::', '1_000'], 2, '100'),
                (['N', '::', '2'], 2, '3'),
                (['for', '&', 'value'], 1, ''),
                (['value', ',', 'index', 'in'], 2, 'position'),
                (['i', 'in', '0', '..<', 'N'], 3, '..='),
                (['in', 'values', '[', ':'], 1, 'large'),
                (['values', '[', 'i', ']', '='], 2, '0'),
                (['do', 'continue'], 1, 'break'),
                (['do', 'break', 'outer'], 2, ''),
                (['return', 'total', ';', '}', ';', '}', ';'], 1, 'LIMIT'),
                (['fields_iterator', '(', '&', 'rest'], 2, ''),
            ])

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_member_iteration(self):
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            app = fixture('member_iteration')
            row = one(Replay(engine), base.RUST, app, 'normal')
            self.assertEqual(row['status'], 'verified', row['detail'])
            self.check_mutations(engine, app, [
                (['xs', ':', '[', '3'], 3, '4'),
                (['NEG', '::', '-', '2'], 2, ''),
                (['&', 'x', ',', 'i', 'in', 'state', '.', 'xs'], 0, ''),
                (['val', 'in', 'state', '.', 'xs'], 4, 'ys'),
                (['a', '[', '1', ':', '3'], 2, '2'),
                (['0', '..<', 'len', '(', 'a'], 1, '..='),
            ])

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_unused_binders(self):
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            session = Replay(engine)
            for body, expected in [
                ('for _, i in xs { if i == 2 { break } }', 'verified'),
                ('for v in xs { }', 'verified'),
                ('for v in strings.fields_iterator(&xs) { }', 'error'),
                ('for v in raw { }', 'unsupported'),
                ('for v in xs[1:] { }', 'verified'),
                ('for v in xs[:-1] { }', 'unsupported'),
                ('C :: value()', 'unsupported'),
            ]:
                with self.subTest(body=body):
                    self.source.write_text('package main\nimport "core:strings"\n'
                                           'value :: proc() -> int { return 1 }\n'
                                           'main :: proc() { xs := []int{1,2,3}; raw := "test"; ' + body + ' }\n')
                    row = one(session, base.RUST, self.app, 'normal')
                    self.assertEqual(row['status'], expected, row['detail'])

    def test_snapshot_native(self):
        self.check_program(fixture('recurrence'), '1: 12.!2: 9.!3: 21.!')
        self.check_program(fixture('reversed_update'), '0=2.1=5.2=10.')

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_snapshot(self):
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            session = Replay(engine)
            for name in ('recurrence', 'reversed_update'):
                row = one(session, base.RUST, fixture(name), 'normal')
                self.assertEqual(row['status'], 'verified', row['detail'])
                self.assertIn('thor:big::Integer', row['interfaces']['bindings'])
                self.assertIn('thor:basic::print', row['interfaces']['bindings'])
            # Generated temporaries use source byte offsets. Keep these
            # negative cases valid if the lines above the update change.
            app = fixture('recurrence')
            position = (app / 'main.thor').read_bytes().index(b'x, y = ')
            target, rhs = f'__big_target_{position}_', f'__big_rhs_{position}_'
            self.check_mutations(engine, app, [
                (['literal_integer', '(', '"9"'], 2, '"8"'),
                (['compiler_delete', '(', '&', '(', 'x'], 4, 'y'),
                (['compiler_clone', '(', 'x'], 2, 'y'),
                (['grouping', '=', 'true'], 2, 'false'),
                (['end', '=', '"!"'], 2, '"?"'),
                (['j', ',', '&', '(', 'y'], 4, 'x'),
                (['__temporaries', '.', 'destroy'], 2, 'capture'),
                (['__big', '.', 'binary'], 2, 'compare'),
                (['"+"'], 0, '"-"'),
                ([target+'1', ':=', '&', '(', 'y'], 4, 'x'),
                ([target+'0', '^', '=', rhs+'0'], 3, rhs+'1'),
                (['compiler_destroy', '(', '&', '(', target+'0'], 4, target+'1'),
            ])

    def test_ordered_arms_native(self):
        self.check_program(fixture('ordered_arms'), '-2 low\nout\n2 middle\nin\n7 middle\nout\n8 high\nin\n')
        self.check_program(base.ROOT/'examples'/'switch_comparisons',
                           '-5 negative\n0 zero through ten\n10 zero through ten\n'
                           '12 above ten, except twenty\n20 twenty\nlarge\nmatched\n')
        self.check_program(fixture('directives'), '7\n')

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_ordered_arms(self):
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            session = Replay(engine)
            for app in (fixture('ordered_arms'), base.ROOT/'examples'/'switch_comparisons'):
                row = one(session, base.RUST, app, 'normal')
                self.assertEqual(row['status'], 'verified', row['detail'])
            self.check_mutations(engine, fixture('ordered_arms'), [
                (['"low"'], 0, '"high"'),
                (['__owned_switch_selector_1', ':=', 'x'], 2, '0'),
                (['__owned_switch_selector_1', ')', '>', '(', '7'], 2, '>='),
                (['__owned_switch_selector_1', ')', '>=', '(', '2'], 4, '3'),
                (['__pure', '.', 'promote'], 2, 'clone'),
                (['defer', '{', '__scoped', '.', 'cleanup'], 0, ''),
                (['text', ':=', 'bucket', '(', 'item'], 4, '7'),
                (['"in"', 'when'], 0, '"out"'),
                (['4', ')', '>', '(', '5'], 0, '6'),
                (['__default_value', '(', '-', '2'], 2, ''),
                (['-', '2', ',', '2', ',', '7'], 5, '8'),
                (['__owned_switch_selector_2', ':=', 'item'], 2, 'x'),
                (['2', '..<', '7'], 2, '6'),
                (['__owned_switch_selector_2', ')', '<', '(', '7'], 2, '<='),
                (['&&'], 0, '||'),
                (['println', '(', 'WORD'], 2, '"out"'),
                (['<pure-library>'], 0, '<number-library>'),
            ])

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_file_directives(self):
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            app = fixture('directives')
            row = one(Replay(engine), base.RUST, app, 'normal')
            self.assertEqual(row['status'], 'verified', row['detail'])
            self.source.write_text('package main\nmain :: proc(){ a:=1; a= a%2 }')
            scalar = one(Replay(engine), base.RUST, self.app, 'normal')
            self.assertEqual(scalar['status'], 'verified', scalar['detail'])
            self.check_mutations(engine, app, [
                (['<using-stmt>'], 0, ''),
                (['Hidden', '::', 'enum'], 0, 'Other'),
                (['double', '::', 'proc'], 0, 'other'),
                (['i', '%', '3'], 1, '/'),
                (['score', '+=', 'i', '/', '2'], 4, '3'),
                (['do', 'score', '=', '1'], 3, '0'),
            ])

    def test_named_results_native(self):
        # Native Odin takes a value snapshot before executing deferred writes.
        programs = {
            'array': '[4, 0, 0] [4, 1, 2]\n',
            'mixed': '12 true [0, 2] true\n',
            'index': '[0, 0, 6]\n',
            'group': '1 B\n',
            'bounds': '3 5\n',
            # All permutations of the three distinct positive integers agree.
            'selection': 'true High 0\n',
            'parts': '[4, 4, 4]\n[3, 3, 3, 3]\n',
            'empty': '[4, 4, 4]\n[]\n',
        }
        for key, output in programs.items():
            self.check_program(fixture('named_' + key), output)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_shadowed_result_slot(self):
        # A bare return in the inner block still refers to the outer slot.
        # No spelling-only proof for that block, even for a checked index.
        self.source.write_text("""package main
import "core:fmt"
Row :: [2]int
make_row :: proc(early: bool, index: int) -> (row: Row) {
    row[0] = 7
    {
        row: Row
        row[index] = 90
        if early do return
    }
    row[1] = 2
    return
}
main :: proc() {
    a := make_row(true, 0)
    b := make_row(false, 1)
    fmt.println(a,b)
}
""")
        self.check_program(self.app, '[7, 0] [7, 2]\n')
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            row = one(Replay(engine), base.RUST, self.app, 'normal')
        self.assertEqual(row['status'], 'unsupported', row['detail'])
        self.assertIn("shadowed result 'row'", row['detail'])

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_inline_result_copy(self):
        from tools import translation_results as results

        app = fixture('named_inline')
        self.check_program(app, '0 0 2 2 0 8 7\n')
        snapshots = {}
        artifact = self.artifact(app, snapshots=snapshots)
        arch = artifact['target']['arch']
        rows, goals = results.propose(base.RUST, snapshots, arch)
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            results.replay(rows, goals, engine)
            lean, script = engine
            script.write_text("""import ThorFlow
open ThorFlow ThorSemantics ThorFlow.InlineResult
def elem := ThorIdentity.TypeTerm.atom "int" 8 8
def shape := ThorIdentity.TypeTerm.field "a" (.inlineBuffer 2 (.inlineBuffer 3 elem)) .empty
def key (s : String) := match s with
  | "a.#len" => 1
  | "a.0.#len" => 2
  | "a.0.0" => 3
  | "a.1.#len" => 4
  | _ => 99
def input : World := {vars := [(1,.num 2),(2,.num 1),(3,.num 42),(4,.num 0),(99,.bit true)]}
example : places key input "" shape = some [("a.#len",.integer),("a.0.#len",.integer),
    ("a.0.0",.integer),("a.1.#len",.integer)] := by decide +kernel
example : (InlineResult.exit key shape true input).1 =
    .error (.returned [.num 2,.num 1,.num 42,.num 0]) := by rfl
example : places key {vars := [(1,.num 0)]} "" shape = some [("a.#len",.integer)] := by decide +kernel
example : places key {vars := [(1,.num 3)]} "" shape = none := by decide +kernel
example : places key {vars := [(1,.num (-1))]} "" shape = none := by decide +kernel
example : places key {vars := [(1,.num 1),(2,.num 4)]} "" shape = none := by decide +kernel
example : places key {vars := [(1,.num 1)]} "" shape = none := by decide +kernel
example : places key {vars := [(1,.bit false)]} "" shape = none := by decide +kernel
example : supported (.inlineBuffer 3 (.header "slice" 2 elem)) = false := by decide +kernel
example : valueType shape = false := by decide +kernel
""")
            lean(str(script))
        self.assertEqual([(r['procedure'], r['bare'], r['status'], r['copy']) for r in rows],
                         [('build', 2, 'boundary-checked', 'inline-prefix')])
        key, = snapshots
        path, source, ast, data, spans = snapshots[key]
        for old, new in [(b'dynamic; 3', b'dynamic; 4'), (b'dynamic; 2', b'dynamic; 1'),
                         (b'spare: Row', b'spare: int')]:
            with self.subTest(change=new):
                self.assertEqual(data.count(old), 1)
                altered = {key: (path, source, ast, data.replace(old, new), spans)}
                with self.assertRaises(Mismatch):
                    results.propose(base.RUST, altered, arch)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_named_results(self):
        mutations = {
            'array': [
                (['N', '::', '3'], 2, '2'),
                (['Board', '::', 'Row'], 2, 'int'),
                (['defer', 'board'], 0, ''),
                (['board', '[', '0', ']', '=', '4'], 2, '1'),
                (['if', 'early', 'do', 'return'], 3, 'break'),
                (['i', 'in', '1', '..<', 'N'], 3, '..='),
            ],
            'mixed': [
                (['p', ':', 'Pair'], 0, 'q'),
                (['row', ':', 'Row'], 2, 'Pair'),
                (['found', ':', 'bool'], 2, 'int'),
                (['p', '.', 'left', '='], 2, 'ok'),
                (['row', '[', '1'], 2, '0'),
                (['found', '=', 'true'], 2, 'false'),
            ],
            'group': [
                (['type_of', '(', 'xs'], 2, 'index'),
                (['Kind', ',', 'true'], 0, 'int'),
                (['kind', '=', '.', 'B'], 3, 'A'),
                (['index', '=', 'i'], 2, 'val'),
            ],
            'bounds': [
                (['type_of', '(', 'b'], 2, 'a'),
                (['lo', ',', 'hi', ':'], 2, 'lo'),
                (['hi', '=', 'b'], 2, 'a'),
            ],
            'index': [
                (['checked', '=', 'true', ')', ']', ';', '}', ';', 'assert'], 2, 'false'),
                (['return', '&', '('], 1, ''),
                (['&', '(', 'out', ')'], 2, 'row'),
                (['^', '=', '6'], 2, '7'),
                (['b', ',', '-', '1'], 2, ''),
            ],
            'parts': [
                (['or_else', '__builtin', '.', 'expand_values'], 1, 'other'),
                (['v1', '=', '4'], 2, '1'),
                (['Total', '/', '(', '__capture_0', '^'], 4, ''),
                (['&', '(', 'count', ')'], 2, 'rows'),
                (['cleanup', '(', '&', 'rows'], 3, 'count'),
            ],
            'empty': [
                (['for', '_', 'in'], 1, 'counter'),
                (['Total', '/', '(', '__capture_0'], 1, '*'),
                (['.', 'append_one', '('], 1, 'append_many'),
                (['.', 'finish_slice', '('], 1, 'finish_array'),
                (['defer', '{', '__scoped'], 0, ''),
            ],
            'selection': [
                (['pop', '(', 'deck'], 2, 'row'),
                (['rand', '.', 'shuffle'], 2, 'permute'),
                (['scratch_destroy', '('], 0, 'scratch_init'),
                (['.', 'High', ')', ':'], 1, 'Low'),
                (['cutoff', '<'], 1, '>'),
                (['cutoff', '>'], 1, '>='),
                (['append', '(', '&', 'deck'], 2, ''),
            ],
        }
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            session = Replay(engine)
            for key, changes in mutations.items():
                with self.subTest(key=key):
                    app = fixture('named_' + key)
                    row = one(session, base.RUST, app, 'normal')
                    self.assertEqual(row['status'], 'verified', row['detail'])
                    self.check_mutations(engine, app, changes)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_named_result_boundaries(self):
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            session = Replay(engine)
            for ty in ('[]int', '[dynamic]int', 'struct { xs: []int }', '[2]^int'):
                with self.subTest(ty=ty):
                    self.source.write_text('package main\nAlias :: ' + ty + '\n'
                                           'get :: proc() -> (xs: Alias) { return }\n'
                                           'main :: proc() { _ = get() }\n')
                    row = one(session, base.RUST, self.app, 'normal')
                    self.assertEqual(row['status'], 'unsupported', row['detail'])
            lean, script = engine
            script.write_text("""import ThorFlow
open ThorFlow ThorSemantics
def slots := resultSlots "" (.field "xs" (.alias "Row" (.fixed 2 (.atom "int" 8 8)))
                                   (.field "ok" (.atom "bool" 1 1) .empty))
example : slots = [("xs.0",.integer),("xs.1",.integer),("ok",.boolean)] := by decide +kernel
def key (s : String) := if s == "xs.0" then 1 else if s == "xs.1" then 2 else 3
def initial := (initResults key slots {vars := [(2,.num 9)]}).2
example : snapshot key initial slots = some [.num 0,.num 0,.bit false] := by decide +kernel
def live : World := {vars := [(3,.bit true),(2,.num 8),(1,.num 5)]}
example : snapshot key live slots = some [.num 5,.num 8,.bit true] := by decide +kernel
example : snapshot key live [("ok",.integer)] = none := by decide +kernel
example : snapshot key {} slots = none := by decide +kernel
example : valueType (.fixed 2 (.header "slice" 2 .empty)) = false := by decide +kernel
example : (scope (nativeExit key slots true) (stop .trap) live).1 = .error .trap := by rfl
example : elementIndex 3 (-3) true = some 0 := by decide +kernel
example : elementIndex 3 (-1) true = some 2 := by decide +kernel
example : elementIndex 3 (-4) true = none := by decide +kernel
example : elementIndex 3 3 false = none := by decide +kernel
example : elementIndex 0 0 true = none := by decide +kernel
""")
            lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_result_inventory(self):
        from tools import translation_results as results

        # The surrounding file can have both inline and reference-bearing
        # returns. A named result from a nested proc belongs to that proc.
        self.source.write_text("""package main
Row :: [3]int
load :: proc() -> (board: Row) {
    inner :: proc() -> (ok: bool) { ok = true; return }
    if inner() do return
    board[1] = 3
    return
}
borrow :: proc(xs: []int) -> (view: []int) { view = xs; return }
plain :: proc() -> (int, bool) { return 1, true }
main :: proc() { _ = load() }
""")
        snapshots = {}
        record = self.artifact(self.app, snapshots=snapshots)
        arch = record['target']['arch']
        rows, goals = results.propose(base.RUST, snapshots, arch)
        self.assertEqual([(r['procedure'], r['bare']) for r in rows],
                         [('load', 2), ('inner', 1), ('borrow', 1)])
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            results.replay(rows, goals, engine)
        self.assertEqual([r['status'] for r in rows], ['boundary-checked', 'boundary-checked', 'layout-only'])
        key, = snapshots
        path, source, ast, data, spans = snapshots[key]
        # Even if given a bad map proposal, the target must independently
        # introduce the same declaration, type, count and return site.
        for old, new in [
            (b'board: Row', b'board: int'),
            (b'board: Row', b'other: Row'),
            (b'[3]int', b'[4]int'),
            (b'do return', b'do return Row{}'),
            (b'load ::', b'read ::'),
        ]:
            with self.subTest(change=new):
                self.assertEqual(data.count(old), 1)
                changed = {key: (path, source, ast, data.replace(old, new), spans)}
                with self.assertRaises(Mismatch):
                    results.propose(base.RUST, changed, arch)
        ambiguous = {key: (path, source, ast, data, spans + spans)}
        rows, goals = results.propose(base.RUST, ambiguous, arch)
        self.assertFalse(goals)
        self.assertEqual({r['status'] for r in rows}, {'unsupported'})

    def test_native_interfaces(self):
        # The oracle must survive assertion elision in the program under test.
        expected = {
            'big_runtime': (
                'Integer: ' + '1234567890' * 6 + '\n'
                'Zero: 0/1\nFinite: 1/10\nRepeating: 1/6\nNormalized: -3/4\n'
                'Updated: 22/13\nIndependent copy: -3/4\nNumerator: 22\nDenominator: 13\n'
                'All big-number runtime examples passed.\n'
            ),
            'deepclone': 'first second [10, 20, 99, 40]\ndeepclone demo passed\n',
        }
        for app, output in expected.items():
            for profile, flags in artifacts.PROFILES.items():
                with self.subTest(app=app, profile=profile):
                    result = subprocess.run(
                        [str(base.RUST), 'run', str(base.ROOT/'examples'/app),
                         '--output-dir', str(self.root/'out'), '--cache-dir', str(self.root/'cache'), *flags],
                        text=True, capture_output=True, timeout=180, cwd=self.root)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, output)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_linked_interfaces(self):
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            session = Replay(engine)
            cases = {
                'big_runtime': (
                    'thor:big::Error.Division_by_Zero',
                    [('parse_integer', 'parse_rational'), ('denominator', 'numerator'),
                     ('Division_by_Zero', 'Invalid_Text'), ('"__thor_runtime:big"', '"__thor_runtime:pure"')],
                ),
                'deepclone': (
                    'thor:basic::Deep_Error.Unsupported_Type',
                    [('__import_0', '__import_1'), ('deepclone', 'deepfree'), ('&', ''),
                     ('Unsupported_Type', 'Invalid_Data'), ('99', '30')],
                ),
            }
            for name, (binding, changes) in cases.items():
                with self.subTest(example=name):
                    app = base.ROOT/'examples'/name
                    row = one(session, base.RUST, app, 'normal')
                    self.assertEqual(row['status'], 'verified', row['detail'])
                    self.assertIn(binding, row['interfaces']['bindings'])
                    self.assertIn('source', row['interfaces']['helpers'])
                    project = collect(base.RUST, app, verify.Unit, cache=self.root/'cache')
                    plan = project.plans['demo.thor']
                    xs = [t.text for t in plan.target]
                    site = xs.index('__source_runtime')
                    broken = [corrupt(plan, before, after) for before, after in changes]
                    # Change a particular argument, leaving its declaration
                    # and every later use in place.
                    callee, arg, other = ('destroy', 'large', 'zero') if name == 'big_runtime' else (
                        'deepclone', 'original', 'unsupported')
                    at = xs.index(callee)
                    self.assertEqual(xs[at+1:at+4], ['(', '&', arg])
                    target = list(plan.target)
                    target[at+3] = replace(target[at+3], text=other)
                    broken.append(replace(plan, target=target))
                    # Change only the path, line, column or procedure in a
                    # generated call site. Leave every source token alone.
                    for offset, bad in [(4, '"x.thor"'), (6, '0'), (8, '0'), (10, '"another"')]:
                        target = list(plan.target)
                        target[site+offset] = replace(target[site+offset], text=bad)
                        broken.append(replace(plan, target=target))
                    text = HEADER
                    for i, damaged in enumerate(broken):
                        wrong = replace(project, plans={'demo.thor': damaged})
                        text += f'namespace Bad{i}\n' + wrong.code(negative=True) + f'end Bad{i}\n'
                    lean, script = engine
                    script.write_text(text)
                    lean(str(script))

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_typed_tables(self):
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            session = Replay(engine)
            for source, before, after in [
                ('Kind :: enum { A, B }\nRATE :: [Kind]f64{.A=.125, .B=.875}', '.125', '.875'),
                ('Item :: struct { title: string, count: int }\n'
                 'ITEMS :: []Item{{"foo", 12}, {"bar", -1}}', '"bar"', '"foo"'),
                ('import number "thor:big"\nparse :: proc() {\n'
                 '    n, valid := number.parse_integer("123")\n    defer number.destroy(&n)\n'
                 '    if !valid { panic("bad input") }\n}', '"123"', '"456"'),
            ]:
                with self.subTest(token=before):
                    self.source.write_text('package main\n' + source + '\nmain :: proc() {}\n')
                    row = one(session, base.RUST, self.app, 'normal')
                    self.assertEqual(row['status'], 'verified', row['detail'])
                    project = collect(base.RUST, self.app, verify.Unit, cache=self.root/'cache')
                    key = self.source.name
                    bad = corrupt(project.plans[key], before, after)
                    wrong = replace(project, plans={key: bad})
                    lean, script = engine
                    script.write_text(HEADER + wrong.code(negative=True))
                    lean(str(script))

    def test_runtime_members(self):
        from tools.translation_interfaces import ENUM_MEMBERS, OPERATIONS
        from tools.translation_lex import scan_source
        for key, path in [('thor:big::Error', 'big/big.odin'), ('thor:basic::Deep_Error', 'graph/api.odin')]:
            raw = (base.ROOT/'runtime'/path).read_bytes()
            tokens = [t.text for t in scan_source(raw, thor=False) if not t.trivia]
            start = tokens.index('Error')
            self.assertEqual(tokens[start+1:start+3], ['::', 'enum'])
            members = tokens[tokens.index('{', start)+1:tokens.index('}', start)]
            self.assertEqual(ENUM_MEMBERS[key], set(members) - {','})
            for member in ENUM_MEMBERS[key]:
                self.assertEqual(OPERATIONS[key + '.' + member], OPERATIONS[key])
        self.assertNotIn('thor:big::Error.Unsupported_Type', OPERATIONS)
        self.assertNotIn('thor:basic::Deep_Error.Division_by_Zero', OPERATIONS)

    def test_literal_boundaries(self):
        from tools.translation_flow import canon, literal_table, record_fields
        for literal in ['[2]int{1, 2}', '[]Item{{"a,}", -2}, {"b", 1},}', 'Pair{x=1, y=2}']:
            words = [t.text for t in canon(literal)]
            self.assertEqual(words[-1], ';')
            self.assertTrue(literal_table(words[:-1]), literal)
        for text in ['[]int{f()}', '[]int{#run g()}', '[]int{1+2}', '[]int{a[0]}',
                     'Pair{1, y=2}', 'Pair{1, 2} + {3, 4}', '[]int{1} extra {}']:
            words = [t.text for t in canon(text)]
            self.assertEqual(words[-1], ';')
            self.assertFalse(literal_table(words[:-1]), text)
        for text in ['x = & xs [ - 1 ] ;', 'x = & f ( ) ;', 'x = & xs [ : ] ;', 'x = xs [ i ] ;']:
            self.assertFalse(record_fields(text.split()), text)

    def test_number_validator(self):
        from tools.translation_flow import canon
        project = collect(base.RUST, base.ROOT/'examples/switch_comparisons', verify.Unit, cache=self.root/'cache')
        raw = project.pairs['demo.thor'][-1]
        tokens = [token.text for token in canon(raw, True)]
        self.assertEqual(tokens.count('<number-library>'), 1)
        self.assertNotIn('<pure-library>', tokens)
        for before, after in [('big.Rational', 'big.Integer'), ('big.Integer ||', 'big.Integer &&'),
                              ('Depth+1', 'Depth+2')]:
            with self.subTest(mutation=after):
                changed = raw.replace(before, after, 1)
                self.assertNotEqual(changed, raw)
                with self.assertRaises(Mismatch):
                    canon(changed, True)

    def test_sdk_validator(self):
        from tools.program_accounting import SDK_VALIDATORS, VALIDATE, sdk_probes
        from tools.translation_flow import canon
        probe = '__thor_123456abcdef_' + VALIDATE[2:] + '_modepadding_type_13::struct{}'
        self.assertFalse(sdk_probes(f'package main\n// {probe}\ns :: "{probe}"\n'))
        self.assertTrue(sdk_probes(f'package main\n{probe}\n'))
        system = platform.system()
        if system not in SDK_VALIDATORS:
            self.skipTest('no reviewed SDK probe set for this host')
        project = collect(base.RUST, base.ROOT/'examples/publish', verify.Unit, cache=self.root/'cache')
        plan = project.plans['main.thor']
        raw = project.pairs['main.thor'][-1]
        self.assertTrue(plan.expanded)
        self.assertIn('<pure-library>', [x.text for x in plan.target])
        field = SDK_VALIDATORS[system][1][0]
        for change in [raw.replace(field, ',other:', 1), raw.replace('Depth+1', 'Depth+2', 1),
                       raw.replace('Depth+1,Site,4)', 'Depth+1,Site,3)', 1)]:
            self.assertNotEqual(raw, change)
            with self.assertRaises(Mismatch):
                canon(change, True, expanded=True)
        other = 'Linux' if system == 'Darwin' else 'Darwin'
        with patch('tools.program_accounting.platform.system', return_value=other):
            with self.assertRaises(Mismatch):
                canon(raw, True, expanded=True)

    def test_compare_hosts(self):
        from tools.translation_compare import compare
        from tools.translation_interfaces import identity
        api = dict(comptime='normal', schema=2, ledger='ThorInterfaces.uses', bindings={}, helpers=[],
                   helper_contracts={})
        api['evidence_sha256'] = identity(api)
        record = dict(file='/src/test', host='alpha', scope='project', comptime='normal', iteration=1,
                      status='verified', theorem='ThorLink.project', interfaces=api,
                      resolution=dict(status='checked', external=[]),
                      files={'x.thor': dict(source_sha256='a'*64, odin_sha256='b'*64)},
                      buffer_safety=dict(status='pending', vet_projection='pending'),
                      workspace=dict(inputs=['x.thor'], outputs=['x.odin'], theorem='ThorWorkspace.project'))
        rows = [record, dict(record, iteration=2)]
        other = deepcopy(rows)
        for r in other:
            r.update(host='beta', file='/another/test')
            r['files']['x.thor']['odin_sha256'] = 'c'*64
        result = compare([rows, other], 1, modes=['normal'])
        self.assertEqual(result['per_mode']['normal'], {'verified': 1})
        for label, change in [
            ('absent', lambda xs: xs.pop()),
            ('duplicate', lambda xs: xs.append(xs[0])),
            ('ambiguous', lambda xs: xs[0].update(file='/another/other/test')),
            ('wrong mode', lambda xs: xs[0].update(comptime='override')),
            ('different host', lambda xs: xs[0].update(host='alpha')),
            ('mismatch', lambda xs: xs[0].update(status='mismatch')),
            ('partial proof', lambda xs: xs[0]['resolution'].update(status='pending')),
            ('missing input', lambda xs: xs[0]['workspace'].update(inputs=[])),
            ('changed contract', lambda xs: xs[0]['interfaces'].update(bindings={'test': {}})),
            ('stale evidence', lambda xs: xs[0]['interfaces'].update(evidence_sha256='0'*64)),
            ('changed input', lambda xs: xs[0]['files']['x.thor'].update(source_sha256='0'*64)),
            ('different repeats', lambda xs: xs[1].update(files=record['files'])),
        ]:
            with self.subTest(change=label):
                changed = deepcopy(other)
                change(changed)
                with self.assertRaises(ValueError):
                    compare([rows, changed], 1, modes=['normal'])
        unsupported = [dict(r, status='unsupported') for r in other]
        with self.assertRaises(ValueError):
            compare([rows, unsupported], 1, modes=['normal'])
        with self.assertRaises(ValueError):
            compare([rows, other], 2, modes=['normal'])
        summary = compare([unsupported, unsupported], 1, modes=['normal'])
        self.assertEqual(summary['per_mode']['normal'], {'unsupported': 1})

    def configurations(self):
        self.source.write_text('package main\nimport "core:fmt"\nmain :: proc() { fmt.println(result(3)) }\n')
        for i, target in enumerate(artifacts.TARGETS):
            (self.app/f'choice_{target}.thor').write_text(
                f'package main\nresult :: proc(x:int) -> int {{ return x + {i} }}\n')
        for target in artifacts.TARGETS:
            for profile in artifacts.PROFILES:
                yield target, profile, self.artifact(self.app, profile=profile, target=target)

    def test_configuration_selection(self):
        for target, profile, row in self.configurations():
            with self.subTest(target=target, profile=profile):
                active = [k for k, f in row['files'].items() if 'operations' in f]
                self.assertEqual(set(active), {self.source.name, f'choice_{target}.thor'})
                self.assertEqual(len(row['files']), len(artifacts.TARGETS)+1)
                self.assertEqual(row['profile'], profile)
                self.assertIsNone(row['semantic_verdict'])
        for args in [dict(target='linux'), dict(profile='custom'), dict(mode='next')]:
            with self.assertRaises(Outside):
                self.artifact(self.app, **args)

    def test_overlays(self):
        row = self.artifact(base.ROOT/'examples/demo')
        self.assertGreater(row['files']['guide/native.odin']['native_insertions'], 0)
        self.assertGreater(row['files']['guide/clone_big.odin']['native_insertions'], 0)
        self.assertIn('guide', next(v for v in row['graph'] if v['source']=='demo.thor')['extra'])
        self.assertEqual(row['operations'], sum(sum(f.get('operations', {}).values()) for f in row['files'].values()))
        self.assertIsNone(row['semantic_verdict'])

    def test_partitions(self):
        raw = 'éabc'.encode()
        src = self.root/'x.thor'
        rows = [[0, 2, str(src), 0, 2, 'source', True], [2, 5, str(src), 2, 5, 'source', True]]
        mapping = dict(sources={str(src):raw.decode()}, version=1, encoding='utf-8',
                       generated_sha256=artifacts.sha(raw), segments=rows)
        checked = artifacts.partition(raw, mapping, src, raw)
        self.assertEqual(checked['copied'], len(raw))
        for field, value in [(0,1),(0,3),(1,6),(2,'other'),(3,-1),(3,1),(4,6),(4,4),(6,1)]:
            altered = deepcopy(mapping)
            altered['segments'][1][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(Mismatch):
                artifacts.partition(raw, altered, src, raw)
        for change in [dict(generated_sha256=''), dict(segments=rows[:1]), dict(sources={}),
                       dict(version=2), dict(version=True), dict(version=1.0)]:
            with self.assertRaises(Mismatch):
                artifacts.partition(raw, dict(mapping, **change), src, raw)
        for altered in (rows[:1], rows[1:], rows[::-1]):
            with self.assertRaises(Mismatch):
                artifacts.native_insertions(dict(mapping, segments=altered), len(raw))

    def test_artifact_mutations(self):
        audit = artifacts.audit

        def mutate(entry, out, target, flags, structure, runtime, **options):
            manifest = out/'thor-manifest.json'
            path = out/entry.name/'main.odin'
            mapping = path.with_name('main.odin.map.json')
            original = manifest.read_bytes()
            packet = json.loads(original)
            for delta in (dict(odin_flags=['-disable-assert', *packet['odin_flags']]),
                          dict(odin_flags=[*packet['odin_flags'], '-collection:__thor_project=other']),
                          dict(generated=packet['generated'][1:]),
                          dict(generated=packet['generated'] * 2)):
                manifest.write_text(json.dumps(dict(packet, **delta)))
                with self.assertRaises(Mismatch):
                    audit(entry, out, target, flags, structure, runtime, **options)
            manifest.write_bytes(original)
            extra = out/entry.name/'unexpected.odin'
            extra.write_bytes(path.read_bytes())
            with self.assertRaises(Mismatch):
                audit(entry, out, target, flags, structure, runtime, **options)
            extra.unlink()
            record = json.loads(mapping.read_bytes())
            saved = record['generated']
            record['generated'] = str(extra)
            mapping.write_text(json.dumps(record))
            with self.assertRaises(Mismatch):
                audit(entry, out, target, flags, structure, runtime, **options)
            record['generated'] = saved
            # Rebuild a coherent digest and interval so a damaged map
            # cannot be the reason for rejecting a changed graph.
            original_data = path.read_bytes()
            for changed, error, reason in [
                (b'#+ignore\n' + original_data, Mismatch, 'deselected output'),
                (original_data + b'\nimport extra "common"\n', Outside, 'relative target import'),
            ]:
                path.write_bytes(changed)
                segment = [0, len(changed), next(iter(record['sources'])), 0, 0, 'syntax', False]
                mapping.write_text(json.dumps(dict(record, generated_sha256=artifacts.sha(changed),
                                                   segments=[segment])))
                with self.assertRaisesRegex(error, reason):
                    audit(entry, out, target, flags, structure, runtime, **options)
            path.write_bytes(original_data)
            mapping.write_text(json.dumps(record))
            return audit(entry, out, target, flags, structure, runtime, **options)

        with patch.object(artifacts, 'audit', side_effect=mutate):
            result = self.artifact(fixture('deep_diamond'))
        self.assertEqual(result['active_files'], 5)

    def test_candidate_selection(self):
        self.source.write_text('package main\nmain :: proc() {}\n')
        candidate = self.root/'candidate.odin'
        for header in ['#+ignore', '#+build ignore', '#+test']:
            candidate.write_text(header + '\n' + self.source.read_text())
            with self.subTest(header=header), self.assertRaisesRegex(Mismatch, 'deselected candidate'):
                collect(base.RUST, self.app, verify.Unit, candidate=candidate, cache=self.root/'cache')

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_generated_layouts(self):
        # Vary the number of parent components, path and declaration
        # identities, native membership, import order and shadowed leaf.
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            session = Replay(engine)
            for i, mode in enumerate(artifacts.MODES):
                with self.subTest(mode=mode):
                    root = self.root / f'generated{i}'
                    common = root/'common'
                    common.mkdir(parents=True)
                    extension = 'thor' if i % 2 else 'odin'
                    (common/f'data.{extension}').write_text(
                        f'package shared_values\nplus :: proc(x: int) -> int {{ return x + {i} }}\n')
                    imports = []
                    for branch, alias in enumerate(['left', 'right']):
                        parts = [f'side{branch}', *(['inner'] * i), 'api']
                        sub = root.joinpath(*parts)
                        sub.mkdir(parents=True)
                        imports.append(f'import {alias} "{"/".join(parts)}"')
                        dep = '../' * len(parts) + 'common'
                        (sub/'main.thor').write_text(
                            f'package side_{branch}\nimport data "{dep}"\n'
                            f'apply :: proc(x: int) -> int {{ return data.plus(x + {branch}) }}\n')
                    if i % 2:
                        imports.reverse()
                    (root/'main.thor').write_text(
                        'package main\nimport "core:fmt"\n' + '\n'.join(imports)
                        + '\nmain :: proc() { fmt.println(left.apply(4), right.apply(9)) }\n')
                    (root/'omitted.thor').write_text('#+ignore\npackage main\nignored :: 1\n')
                    entry = one(session, base.RUST, root, mode)
                    self.assertEqual(entry['status'], 'verified', entry['detail'])
                    self.assertEqual(set(entry['excluded']), {'omitted.thor'})
                    self.assertEqual(len(entry['workspace']['outputs']), 5)
                    result = subprocess.run(
                        [str(base.RUST), 'run', str(root), '--cache-dir', str(self.root/'cache'),
                         '--output-dir', str(self.root/'out'), '--comptime=' + mode],
                        text=True, capture_output=True, cwd=self.root, timeout=180)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.strip(), f'{4+i} {10+i}')
                    if mode not in ('aggressive', 'override'):
                        continue
                    project = collect(base.RUST, root, verify.Unit, mode=mode, cache=self.root/'cache')
                    main = project.plans['main.thor']
                    self.assertIn('(.folded ', main.term)
                    leaf = f'common/data.{extension}'
                    path = root/leaf
                    # Both sides of the provider now agree on a new value.
                    # The old consumer still has its old, internally consistent
                    # witness. Only the cross-file obligation can reject it.
                    path.write_text(path.read_text().replace(f'x + {i}', f'x + {i+1}'))
                    newer = collect(base.RUST, root, verify.Unit, mode=mode, cache=self.root/'cache')
                    text = HEADER
                    for ns, key, changed in [
                        ('Result', 'main.thor', corrupt(main, str(4+i), str(5+i))),
                        ('Witness', 'main.thor', corrupt(main, '4', '5')),
                        ('Stale', leaf, newer.plans[leaf]),
                    ]:
                        wrong = replace(project, plans={**project.plans, key: changed})
                        text += f'namespace {ns}\n' + wrong.code(negative=True) + f'end {ns}\n'
                    lean, script = engine
                    script.write_text(text)
                    lean(str(script))

            # Direct providers cover operand order and the separate square
            # rule. Forcing all operations through addition would miss both.
            maths = self.app/'maths'
            maths.mkdir()
            formulas = ['3+x', 'x*3', '3*x', 'x*x']
            (maths/'formula.thor').write_text('package maths\n' + ''.join(
                f'expr{i} :: proc(x:int) -> int {{ return {op} }}\n' for i, op in enumerate(formulas)))
            calls = ', '.join(f'maths.expr{i}({i+2})' for i in range(len(formulas)))
            self.source.write_text('package main\nimport "maths"\nimport "core:fmt"\n'
                                   f'main :: proc() {{ fmt.println({calls}) }}\n')
            entry = one(session, base.RUST, self.app, 'aggressive')
            self.assertEqual(entry['status'], 'verified', entry['detail'])
            result = subprocess.run(
                [str(base.RUST), 'run', str(self.app), '--cache-dir', str(self.root/'cache'),
                 '--output-dir', str(self.root/'out'), '--comptime=aggressive'],
                text=True, capture_output=True, cwd=self.root, timeout=180)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), '5 9 12 25')
            # Do not use unbounded Nat arithmetic past the admitted
            # integer range, even when the final result would fit again.
            lean, script = engine
            script.write_text('''import ThorFlow
open ThorFlow
example : Route.small 2147483647 (some (.add 0)) = true := by decide +kernel
example : Route.small 2147483647 (some (.add 1)) = false := by decide +kernel
example : Route.small 2147483648 (some (.mul 0)) = false := by decide +kernel
example : Route.small 0 (some (.mul 2147483648)) = false := by decide +kernel
example : Route.small 46341 (some .square) = false := by decide +kernel
''')
            lean(str(script))

    def test_reuse(self):
        script = self.root/'batch.lean'
        seen = []

        def check(file):
            program = Path(file).read_text()
            seen.append(program)
            if 'bad' in program:
                raise RuntimeError('failed')

        batch = Replay((check, script))
        batch.check_terms('A', ['a','b','a'])
        batch.check_terms('A', ['a','c'])
        batch.check_terms('B', ['a'])
        self.assertEqual(seen, ['Aab', 'Ac', 'Ba'])
        for _ in range(2):
            with self.assertRaises(RuntimeError):
                batch.check_terms('B', ['a','d','bad'])
        batch.check_terms('B', ['d'])
        self.assertEqual(seen[-3:], ['Bdbad','Bdbad','Bd'])
        self.assertLessEqual(batch.size, batch.limit)

    def test_changed_input_during_replay(self):
        from tools import translation_results as results

        self.source.write_text('package main\nmain :: proc(){}\n')
        engine = (lambda _: '', self.root/'audit.lean')
        def changed(*_):
            self.source.write_text(self.source.read_text() + '// new revision\n')

        with patch.object(artifacts, 'replay_partitions', side_effect=changed):
            row = one(Replay(engine), base.RUST, self.app, 'normal', profile='checked')
        self.assertEqual(row['status'], 'mismatch', row)
        self.assertIn('input changed during replay', row['detail'])
        with patch.object(results, 'replay', side_effect=changed):
            with self.assertRaisesRegex(Mismatch, 'input changed during replay'):
                results.check(base.RUST, self.app, engine)

    def test_artifact_batch(self):
        # Use the actual native test below for the proof terms. Here the
        # batch must preserve failures, even after an identical success.
        log = self.root/'runs.jsonl'
        argv = ['translation_matrix', '--compiler', str(base.RUST), '--artifacts',
                '--target', 'linux_arm64', '--target', 'linux_amd64',
                '--profile', 'no-assert', '--repeat', '2', '--output', str(log), str(self.app)]
        row = dict(graph=[], files=dict(app=dict(bytes=0, ranges=[])), semantic_verdict=None)
        engine = (lambda _: '', self.root/'proof.lean')
        results = [deepcopy(row), Outside('native execution required'), deepcopy(row), Mismatch('bad map')]
        with patch('sys.argv', argv), redirect_stdout(io.StringIO()), patch.object(
                verify, 'kernel', return_value=nullcontext(engine)), patch.object(
                artifacts, 'collect', side_effect=results) as collect_batch:
            code = matrix.main()
        self.assertEqual(code, 1)
        self.assertEqual(collect_batch.call_count, 4)
        entries = [json.loads(line) for line in log.read_text().splitlines()]
        self.assertEqual([r['status'] for r in entries], ['accounted', 'unsupported', 'accounted', 'mismatch'])
        self.assertEqual([r['requested_target'] for r in entries], ['linux_arm64', 'linux_amd64'] * 2)
        self.assertEqual(entries[2]['checks'], 0)
        self.assertTrue(all(r['semantic_verdict'] is None and r['profile']=='no-assert' for r in entries))
        self.assertNotIn('graph_proof', entries[3])

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_certificates(self):
        app = self.root/'nested'
        shutil.copytree(fixture('deep_diamond'), app)
        project = collect(base.RUST, app, verify.Unit, cache=self.root/'cache')
        row = self.artifact(app)
        self.assertEqual(set(project.inputs), set(row['files']))
        graph = row['graph']
        main = next(i for i, v in enumerate(graph) if v['source']=='main.thor')
        branch = next(i for i, v in enumerate(graph) if v['source']=='alpha/lib/call.thor')
        negative = []
        for i, change in [
            (main, dict(direct=['beta/lib','alpha/lib'])), (main,dict(direct=['alpha/lib'])),
            (main, dict(extra=['common'])), (branch,dict(relative=['../../../common'])),
            (branch,dict(after='beta_lib')), (branch,dict(before='beta_lib',after='beta_lib')),
            (branch,dict(target='main.odin')), (branch,dict(relative=['../common'])),
        ]:
            broken = deepcopy(graph)
            broken[i].update(change)
            negative.append(broken)
        negative.extend([graph + [graph[main]], [x for x in graph if not x['source'].startswith('common/')]])
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            lean, script = engine
            artifacts.replay_graphs([row], lean, script)
            artifacts.replay_partitions([row], lean, script)
            self.assertEqual(row['partition_proof'], 'ThorWorkspace.complete')
            # Omit a byte at the seam between two separately valid chunks.
            intervals = [[i,i+1] for i in range(260)]
            example = dict(ranges=intervals, bytes=260)
            script.write_text('import ThorWorkspace\n' + artifacts.partition_code(example, 'ok'))
            lean(str(script))
            for altered in [intervals[:128] + intervals[129:], intervals[:128]+intervals[127:],
                            intervals[1:], intervals[:-1]]:
                script.write_text('import ThorWorkspace\n' +
                                  artifacts.partition_code(dict(ranges=altered, bytes=260), 'bad'))
                with self.assertRaises(RuntimeError):
                    lean(str(script))

            self.assertEqual(row['graph_proof'], 'ThorWorkspace.compose')
            text = 'import ThorWorkspace\n' + HEADER
            text += ''.join(artifacts.graph_code(v, f'bad{i}', True) for i, v in enumerate(negative))
            term = corrupt(project.plans['main.thor'], '"__thor_project:nested/alpha/lib"',
                           '"__thor_project:nested/beta/lib"')
            wrong = replace(project, plans={**project.plans, 'main.thor':term})
            text += 'namespace Redirect\n' + wrong.code(negative=True) + 'end Redirect\n'
            text += project.code() + project.workspace()
            for changed in ['[] destinations', 'sources []', 'sources sources', 'sources destinations.reverse']:
                text += 'example : ¬ ThorWorkspace.Checked active excluded ' + changed + ' units := by decide +kernel\n'
            script.write_text(text)
            lean(str(script))

            session = Replay(engine)
            before = one(session, base.RUST, app, 'normal')
            self.assertEqual(before['status'], 'verified', before['detail'])
            same = one(session, base.RUST, app, 'normal')
            self.assertEqual(same['checks'], 0)
            self.assertGreater(same['goals_reused'], 0)
            path = app/'alpha/lib/call.thor'
            path.write_text(path.read_text().replace('c.plus(x)', 'c.other(x)'))
            after = one(session, base.RUST, app, 'normal')
            self.assertEqual(after['status'], 'verified', after['detail'])
            self.assertGreater(after['goals_reused'], 0)
            self.assertGreater(after['checks'], 0)
            self.assertGreater(after['goals_checked'], 0)
            # Default qualifiers use the directory component, independent
            # of the package declaration used for native linkage.
            main_path = app/'main.thor'
            main_path.write_text(main_path.read_text().replace('import f ', 'import ').replace('f.result','lib.result'))
            implicit = one(session, base.RUST, app, 'normal')
            self.assertEqual(implicit['status'], 'verified', implicit['detail'])

            argv = ['verify-translation', '--project', '--compiler', str(base.RUST), str(app), '--json']
            for args, expected in [(['--artifacts', '--profile', 'release'], 0),
                                   (['--structure', '--artifacts'], 2),
                                   (['--profile', 'release'], 2),
                                   (['--artifacts', '--odin', str(app)], 2)]:
                out = io.StringIO()
                with patch('sys.argv', argv + args), redirect_stdout(out), patch.object(
                        verify, 'kernel', return_value=nullcontext(engine)):
                    status = verify.main()
                info = json.loads(out.getvalue())
                self.assertEqual(status, expected, info.get('detail'))
                if not expected:
                    self.assertEqual(info['status'], 'accounted')
                    self.assertIsNone(info['semantic_verdict'])
                    self.assertEqual(info['graph_proof'], 'ThorWorkspace.compose')
                    self.assertEqual(info['partition_proof'], 'ThorWorkspace.complete')
