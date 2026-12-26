"""8.12e. Compare actual macro expansion to independent Lean eligibility lists."""
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_frontend import modules
from tools import translation_coverage as coverage, translation_scope as scope
from tools.check_vet_source import kernel


PLAN = (base.ROOT/'rust/src/render_plan.rs').read_text()
LOWER = (base.ROOT/'rust/src/lower.rs').read_text()
BODY = LOWER[LOWER.index('    fn render_inner('):LOWER.index('    fn child_contexts(')]
KINDS = re.findall(r'\w+', (base.ROOT/'rust/src/kind.rs').read_text().split('kinds! {')[1].split('}')[0])
KINDS += ['UnknownFutureExpression']
OPS = ['', 'in', 'not_in', '++', '**', '*', '**=', 'unrecognized']


def labels(phase):
    invocation = BODY.split(f'render_plan::{phase}! {{', 1)[1].split('\n        }', 1)[0]
    return re.findall(r'^            (\w+) \{$', invocation, re.M)


def compiled(plan, cases):
    """Exercise Rust returns, error propagation, ordering and fallback after all declines."""
    rust = ['mod plan {', plan, '}', '''
fn run(k:&str, op:&str, thor:bool, protected:bool, stop:&str, fail:bool,
       log:&mut Vec<&'static str>) -> Result<&'static str, &'static str> {
''']
    for phase in ('early', 'typed'):
        late = ', protected' if phase == 'typed' else ''
        rust.append(f'plan::{phase}! {{ k, op, thor{late};')
        for name in labels(phase):
            rust.append(f'''{name} {{
                log.push("{name}");
                if stop == "{name}" {{
                    if fail {{ Err("{name}")?; }}
                    return Ok("{name}");
                }}
            }}''')
        rust.append('}')
        if phase == 'early':
            rust.append('log.push("classify");')
    rust.append('''
    Ok("splice")
}
fn main() {
    for row in include_str!("cases.txt").lines() {
        let xs: Vec<_> = row.split('|').collect();
        let mut log = Vec::new();
        let out = run(xs[0],xs[1],xs[2]=="1",xs[3]=="1",xs[4],xs[5]=="1",&mut log);
        let end = match out { Ok(x)=>x.to_string(), Err(e)=>format!("!{e}") };
        println!("{}:{}",log.join(","),end);
    }
}''')
    with tempfile.TemporaryDirectory(prefix='thor-render-') as td:
        p = Path(td)
        (p/'main.rs').write_text('\n'.join(rust))
        (p/'cases.txt').write_text('\n'.join('|'.join(str(int(x)) if isinstance(x, bool)
                                                     else x for x in row) for row in cases))
        exe = p/('dispatch.exe' if os.name == 'nt' else 'dispatch')
        subprocess.run(['rustc','--edition=2021',p/'main.rs','-o',exe], check=True, timeout=90)
        out = subprocess.run([exe], text=True, capture_output=True, check=True, timeout=60)
        return out.stdout.splitlines()


class Plans(unittest.TestCase):
    def test_production_operands_order_and_missing_probes(self):
        baseline = coverage.render_branches(BODY,PLAN,0)
        self.assertEqual(len(baseline), 67)
        self.assertEqual(len(set(labels('early') + labels('typed'))), 57)
        for bad in (BODY.replace('node.op.as_str(), self.source.thor;', 'kind.as_str(), self.source.thor;'),
                    BODY.replace(', native_type_operand;', ', false;'),
                    BODY.replace('            access {', '            array {'),
                    BODY.replace('            resource {', '            logical {'),
                    BODY.replace('render_plan::early!', 'render_plan::typed!')):
            with self.subTest(change=bad[:130]), self.assertRaises(ValueError):
                coverage.render_branches(bad,PLAN,0)

    def test_branch_inventory_sees_nested_returns_and_opaque_inputs(self):
        (base.ROOT/'dist').mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=base.ROOT/'dist') as td:
            src = Path(td)/'dispatch.rs'
            src.write_text('''struct Lower;
impl Lower {
    fn render_inner() {
        render_plan::typed! { k, op, true, false;
            guarded { if foo() { return; } }
            other { use_result()?; }
        }
        render_plan::early! { a, b, c; broken => {} }
    }
}''')
            rows = list(scope.rust_cases(base.ROOT, [src.relative_to(base.ROOT).as_posix()]))
            kinds = [r[2] for r in rows]
            self.assertEqual(kinds.count('dispatch'), 4)
            self.assertTrue({'opaque','exit','if','invoke:render_plan::typed'} <= set(kinds))

    def test_incorrect_transformations_disagree(self):
        probes = [('Assignment','**=',True,True,'',False), ('Index','',False,False,'',False),
                  ('Call','',True,False,'',False), ('Binary','in',True,False,'',False)]
        expected = compiled(PLAN, probes)
        for before, after in [('!$protected', '$protected'), ('$thor { if matches!($kind, "Index"', 'true { if matches!($kind, "Index"'),
                              ('$default_call }', '$extrema }'), ('$interval }','$interval $interval }')]:
            bad = PLAN.replace(before,after)
            self.assertNotEqual(bad, PLAN)
            observed = compiled(bad, probes)
            self.assertNotEqual(expected, observed)

    def test_kernel_and_native_decisions(self):
        entries = list(product(KINDS, OPS, [False, True], [False, True]))
        with kernel(modules('ThorRenderBoundary')) as (run, script):
            run(str(base.ROOT/'tests/translation_render.lean'))
            script.write_text('''import ThorRenderPlan
open ThorRenderPlan
def main : IO Unit := do
  for k in (''' + json.dumps(KINDS) + ''' : List String) do
    for op in (''' + json.dumps(OPS) + ''' : List String) do
      for th in [false,true] do
        for protectedPlace in [false,true] do
          let a := candidates early k op th false
          let b := candidates typed k op th protectedPlace
          IO.println (String.intercalate "," (a ++ ["classify"] ++ b))
''')
            decisions = run('--run',str(script)).splitlines()
        self.assertEqual(len(entries),len(decisions))
        cases, expected, seen = [], [], set()
        for entry, row in zip(entries,decisions):
            cases.append((*entry,'',False))
            expected.append(row+':splice')
            visited = row.split(',')
            for i, rule in enumerate(visited):
                if rule in seen or rule == 'classify':
                    continue
                seen.add(rule)
                for fail in (False, True):
                    cases.append((*entry,rule,fail))
                    expected.append(','.join(visited[:i+1])+':'+('!' if fail else '')+rule)
        self.assertEqual(seen,set(labels('early')+labels('typed')))
        actual = compiled(PLAN,cases)
        self.assertEqual(len(actual),len(cases))
        for case, record, want in zip(cases, actual, expected):
            self.assertEqual(record,want,case)


NESTED = '''package main
import "core:fmt"
Callback :: fn(value: int) -> int
square :: fn(value: $T) -> T { value * value }
apply :: fn(value: $T, callback: fn(T) -> T) -> T { callback(value) }
ANSWER :: #run apply(7, square)
mark :: proc(order: ^int, n: int) -> int { order^ = order^ * 10 + n; return n }
pick :: proc(x: int, delta := 1) -> int { return x + delta }
work :: proc(order: ^int) -> int {
    defer mark(order, 5)
    values ~:= make([]int, 3, allocator=context.allocator)
    values[0], values[1], values[2] = 4, 5, 6
    values[-1], values[0] = values[0], values[-1]
    defer mark(order, 4)
    if mark(order, 1) == 1 || mark(order, 9) == 9 {
        xs ~:> [x * x for x in values if x != 5]
        out ~:> f"{mark(order, 2)}-{mark(order, 3)}"
        if out != "2-3" || xs[0] != 36 || xs[-1] != 16 { panic("data") }
        return switch pick(xs[-1]) {
        case 17: ANSWER
        case: 0
        }
    }
    return 0
}
main :: proc() {
    order := 0
    first := work(&order)
    callback: Callback = square
    second := apply(8, callback)
    fmt.println(order, first, second)
}
'''

ALLOCATORS = '''package main
main :: proc() {
    a~, b~ := make([]int, 1, allocator=context.allocator), true ? make([]int, 2, allocator=context.allocator) : make([]int, 3%s)
    if len(a) != 1 || len(b) != 2 { panic("wrong sizes") }
}
'''


class Ordinary(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def test_nested_execution_and_cache_reuse(self):
        self.source.write_text(NESTED)
        for flags in ([],['-disable-assert'],base.UNCHECKED):
            for attempt in range(2):
                with self.subTest(flags=flags, attempt=attempt):
                    result = self.invoke('rust','run',flags=flags)
                    self.assertEqual(result.returncode,0,result.stdout+result.stderr)
                    self.assertEqual(result.stdout.strip(),'12345 49 64')

    def test_mixed_allocator_rejection_and_repair(self):
        for flags in ([],['-disable-assert'],base.UNCHECKED):
            with self.subTest(flags=flags):
                self.source.write_text(ALLOCATORS % '')
                rejected = self.invoke('rust','build',flags=flags)
                self.assertNotEqual(rejected.returncode,0)
                self.assertIn('explicit allocator',rejected.stderr)
                self.assertIn('(3:9)',rejected.stderr)
                self.source.write_text(ALLOCATORS % ', allocator=context.allocator')
                accepted = self.invoke('rust','run',flags=flags)
                self.assertEqual(accepted.returncode,0,accepted.stdout+accepted.stderr)

    def test_rejected_host_request_does_not_become_runtime_code(self):
        self.source.write_text(NESTED.replace('#run apply(7, square)', '#run (#runtime apply(7, square))'))
        for flags in ([],['-disable-assert'],base.UNCHECKED):
            rejected = self.invoke('rust','build',flags=flags)
            self.assertNotEqual(rejected.returncode,0)
            self.assertIn('#runtime',rejected.stderr)

    def test_repeated_staged_worker_result_and_disjoint_writes(self):
        self.source.write_text('''package main
import "thor:basic"
import "core:fmt"
Job :: struct { left, right: int }
calc :: proc(a, b: int) -> (sum, product: int) { return a+b, a*b }
inc :: proc(dest: ^int) { dest^ += 1 }
produce :: proc() -> int {
    rows := #run basic.pmap([]Job{{1,2},{3,4}}, calc, workers=2)
    defer delete(rows)
    old := rows[0].sum + rows[1].product
    rows[0].sum = 90
    return old
}
main :: proc() {
    a := produce()
    b := produce()
    jobs := []Job{{2,3},{5,7}}
    rows ~:= basic.pmap(jobs, calc, workers=2)
    state := [2]int{rows[0].sum,rows[1].product}
    basic.pmap([]^int{&state[0],&state[1]}, inc, workers=2)
    fmt.println(a,b,state[0],state[1])
}
''')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust','run',flags=flags)
                self.assertEqual(result.returncode,0,result.stdout+result.stderr)
                self.assertEqual(result.stdout.strip(),'15 15 6 36')
