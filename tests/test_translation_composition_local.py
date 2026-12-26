"""Core 8.2. Check actual calls and indexing in local declaration contexts."""
import hashlib
import json
import re
import unittest

from tests import test_rust_compiler as base, test_translation_local_native as native
from tests import test_translation_local_history as history
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES, SUMMARY, TRACKER, program
from tools.check_vet_source import kernel


def delivery(path, src):
    """Independent exact formatting oracle for the small ASCII pilot grammar."""
    stem = '__thor_' + hashlib.sha256(str(path).encode()).hexdigest()[:12] + '_'
    helpers = []

    def access(match):
        lo, hi = match.span()
        fn = stem + f'access_{lo}_{hi}'
        local = stem + f'access_{lo}_'
        line = src.count('\n', 0, lo) + 1
        column = match.start(1) - src.rindex('\n', 0, lo)
        loc = '{' + json.dumps(str(path), ensure_ascii=False) + f',{line},{column},"main"' + '}'
        helpers.append(
            f'{fn} :: proc "odin"({stem}capture_0: ${stem}Capture_0, '
            f'${stem}Result: typeid) -> {stem}Result {{\n'
            f'{local}base := ({stem}capture_0^)\n'
            f'{local}bound_0 := {match[1]}\n'
            f'return ({local}base)[{stem}sequence.normalize(len({local}base),'
            f'{local}bound_0,{loc},checked=true)]\n}}\n\n')
        return f'{fn}(&(items), type_of({stem}sequence.element(items)))'

    out = re.sub(r'items\[(-[12])\]', access, src)
    before, body = out.split('main :: proc() {\n')
    result = before + 'main :: proc() {\n' + ''.join(helpers) + body.replace('>', '=')
    result += f'\nimport {stem}meta "base:intrinsics"\n'
    if helpers:
        result += f'\nimport {stem}sequence "__thor_runtime:sequence"\n'
    return result


def observations():
    yield 'value :> calculate(items[-1])', [('value', 13)]
    yield 'value :> calculate(items[1])', [('value', 13)]
    yield 'value := calculate(calculate(items[-1]))', [('value', 14)]
    yield 'a, _, b : int > calculate(items[-1]), items[0], calculate(items[-2])', [('a', 13), ('b', 8)]
    yield 'a, b := items[-2], calculate(items[-1])', [('a', 7), ('b', 13)]


class Native(unittest.TestCase):
    setUpClass = classmethod(native.Native.setUpClass.__func__)
    setUp = native.Native.setUp
    invoke = native.Native.invoke
    observe = native.Native.observe
    profile = history.Native.profile
    delivered = history.Native.delivered

    def test_pilot(self):
        path = base.ROOT/'tests/translation_composition_local.lean'
        cases = [path.read_text(encoding='utf8'),
                 'open LocalNativeTests ThorLocalNative CompositionTests']
        header = 'calculate :: proc(n: int) -> int { return n+1 }\n'
        before = ' storage := []int{3,7,12,17}\n items := storage[1:3]\n '
        start = 'package main\n' + header + 'main :: proc() {\n' + before
        extra = (f'[("calculate",(unit,{start.index("calculate")}),.function [int] [int]),'
                 f'("items",localSymbol unit {start.index("items")} slice)]')
        for decl, expected in observations():
            with self.subTest(decl=decl):
                check, actual, output = self.observe(decl, header, before, extra, '[]', '')
                src = start + decl + '\n}\n'
                self.assertEqual(self.source.read_bytes(), src.encode())
                self.assertEqual(output, delivery(self.source, src))
                for flags in ([], ['--no-cache'], ['-thread-count:2']):
                    file, _ = self.delivered(flags)
                    self.assertEqual(file, output.encode())
                # Compare the actual parser packet and resolved use sites
                # in Lean. Whole-file rendering above includes child helpers
                # absent from the declaration-only printer.
                replay = 'replayCall ' + check.removeprefix('check ')
                cases.append(f'example : {replay} {actual} {native.tuples(expected)} = true := '
                             'by decide +kernel')
                if decl == 'value :> calculate(items[-1])':
                    read = f'({src.index("calculate(items")},{src.index("calculate ::")})'
                    self.assertIn(read, actual)
                    wrong = actual.replace(read, '(0,0)', 1)
                    cases.append(f'example : {replay} {wrong} {native.tuples(expected)} = false := '
                                 'by decide +kernel')
                tests = ' || '.join(f'{name} != {n}' for name, n in expected)
                self.source.write_text(start + decl + '\n if ' + tests +
                                       ' { panic("unexpected value") }\n}\n', encoding='utf8')
                for flags in MODES:
                    self.profile('run', flags)
        with kernel(tuple(modules('ThorCompositionPilot'))) as (lean, script):
            lean('-R', 'tests', '-o', str(script.with_name('translation_local_native.olean')),
                 'tests/translation_local_native.lean')
            script.write_text('\n'.join(cases)+'\n', encoding='utf8')
            lean(str(script))

    def verify_modes(self, text, expected):
        self.source.write_text(text, encoding='utf8')
        for flags in MODES:
            with self.subTest(flags=flags):
                result, _ = self.profile('run', flags)
                self.assertEqual(result.strip(), expected)
                cold, _ = self.delivered([*flags, '--no-cache'])
                warm, _ = self.delivered(flags)
                self.assertEqual(cold, warm)

    def test_order_and_old_scope(self):
        chunks = []
        for sep in ('=', '>'):
            for hint in ('', ' int '):
                for arg, digit in [('items[-1]', 3), ('items[-2]', 2), ('items[0]', 1)]:
                    chunks.append(f'''{{
 trace = 0
 x, _, y :{hint}{sep} mark({arg}), mark(x), mark({arg})
 if x != {digit} || y != {digit}7{digit} || trace != y {{ panic("source order") }}
}}''')
        self.verify_modes(program('items := []int{1,2,3}\nx := 7\n' +
                                  '\n'.join(chunks) + '\nfmt.println(x,trace)'), '7 171')

    def test_snapshot_before_bound_and_repeated_call(self):
        self.verify_modes(program('''items := []int{1,2}
other := []int{4,5}
a, _, b :> mark(base(items)[change(&items, other)]), mark(6), mark(items[-1])
fmt.println(a, b, trace, items[0])''', '''
base :: proc(xs: []int) -> []int { _ = mark(1); return xs }
change :: proc(p: ^[]int, other: []int) -> int {
 _ = mark(2)
 p^[1] = 3
 p^ = other
 return -1
}
'''), '123 12365 12365 4')

    def test_scoped_pair_between_scalar_calls(self):
        self.verify_modes(program(TRACKER + '''{
 context.allocator = alloc
 items := []int{1,2,3}
 _, a~, b~, _ :> mark(items[-3]), owned(mark(items[-2])), mark(items[-1])
 if a[-1] != 12 || b[-1] != 13 { panic("order") }
}
''' + SUMMARY, '''
owned :: proc(n: int) -> ([dynamic]int,[dynamic]int) {
 a := make([dynamic]int,1)
 b := make([dynamic]int,1)
 a[0], b[0] = n, n+1
 return a,b
}
'''), '123 2')

    def test_exit_before_later_operand(self):
        self.verify_modes(program('''items := []int{1,2,3}
ok := check(items)
if ok { panic("early exit") }
fmt.println(trace)''', '''
maybe :: proc(x: int) -> (int,bool) { return mark(x),false }
check :: proc(xs: []int) -> bool {
 a, _, b :> mark(xs[-3]), maybe(xs[-2]) or_return, mark(xs[-1])
 return a+b == 0
}
'''), '12')

    def test_rejected_write_and_recovery(self):
        text = program('''items := []int{7, 1}
x :> mark(items[-1])
x += 1
fmt.println(x)''')
        line = text[:text.index('x += 1')].count('\n') + 1
        for flags in MODES:
            for sep in (':=', ':>', ':='):
                with self.subTest(flags=flags, sep=sep):
                    self.source.write_text(text.replace(':>', sep), encoding='utf8')
                    run = self.invoke('rust', directory=True, flags=flags)
                    if sep == ':>':
                        self.assertNotEqual(run.returncode, 0)
                        self.assertIn("Cannot write immutable storage 'x'", run.stderr)
                        self.assertIn(f'{self.source}({line}:1)', run.stderr)
                    else:
                        self.assertEqual(run.returncode, 0, run.stdout+run.stderr)
                        self.assertEqual(run.stdout.strip(), '2')

    def test_scope_body_changes_with_stable_operands(self):
        text = program('''items := []int{4, 9}
answer :> calculate(items[-1])
fmt.println(answer)''', 'calculate :: proc(x:int) -> int { return x+1 }')
        for delta in (1, 2, 1):
            self.source.write_text(text.replace('x+1', f'x+{delta}'), encoding='utf8')
            for flags in ([], ['--no-cache']):
                result, _ = self.profile('run', flags)
                self.assertEqual(result.strip(), str(9 + delta))
