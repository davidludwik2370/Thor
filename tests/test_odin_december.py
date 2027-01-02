"""Acceptance at the December SDK boundary. Check results even with assertions off."""
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

from tests import test_rust_compiler as native, test_tls as lsp

LOOPS = """package main
import "core:fmt"
main :: proc() #type_assert {
    width :: 2
    values := [5]int{1,2,3,4,5}
    total := 0
    outer: #unroll(width, tail=.Unrolled) for value, idx, lane in values {
        captured :> value
        total += captured + idx + lane
        if captured == 4 { break outer }
    }
    #unroll(1) for i := 0; i < 3; i += 1 {total += i}
    #unroll for k in 0..<2 {total += k}
    fmt.println(total)
}
"""


class DecemberCompilerTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix='thor-december-')
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.source = self.root/'main.thor'

    def invoke(self, action, *flags):
        return subprocess.run([native.RUST, action, self.root, *flags], cwd=self.root,
                              text=True, capture_output=True, timeout=120)

    def profiles(self, text, expected):
        self.source.write_text(text)
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('run', *flags)
                self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                self.assertEqual(result.stdout.strip(), expected)
                self.assertNotIn('deprecated', result.stderr)

    def test_target_os_matches_native_check(self):
        text = 'package main\nmain :: proc() {}\n'
        self.source.write_text(text)
        flag = '-minimum-os-version:11.0.0'
        with tempfile.TemporaryDirectory(prefix='odin-os-version-') as folder:
            (Path(folder)/'main.odin').write_text(text)
            direct = subprocess.run(['odin', 'check', folder, flag], cwd=folder,
                                    capture_output=True, text=True, timeout=120)
        self.assertEqual(direct.returncode, 0, direct.stdout+direct.stderr)
        for action in ('check', 'vet'):
            with self.subTest(action=action):
                result = self.invoke(action, flag)
                self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
        invalid = self.invoke('check', '-windows-sdk-root:missing-sdk')
        self.assertEqual(invalid.returncode, 2)
        self.assertIn('not supported by thor check', invalid.stderr)

    def test_december_flag_scopes_in_embedded_help(self):
        for command, option in (
            ('check', '-minimum-os-version:'), ('doc', '-minimum-os-version:'),
            ('strip-semicolon', '-minimum-os-version:'), ('vet', '-minimum-os-version:'),
            ('run', '-windows-sdk-root:'), ('test', '-windows-sdk-root:'),
            ('bundle', '-out:'),
        ):
            with self.subTest(command=command):
                result = subprocess.run([native.RUST, 'help', command, '-full'], cwd=self.root,
                                        env={**os.environ, 'PATH': str(self.root/'no-tools'),
                                             'THOR_ODIN': 'missing-odin'},
                                        capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(option, result.stdout)
                if command == 'check':
                    self.assertNotIn('-windows-sdk-root:', result.stdout)
                    self.assertIn('ODIN_MINIMUM_OS_VERSION', result.stdout)
                    self.assertIn('Booleans accept true or false', result.stdout)

    def test_counted_unroll_and_control_flow(self):
        self.profiles(LOOPS, '22')

    def test_optimized_range_with_disabled_assert(self):
        # Keep this separate from the procedure-value test. A reference to
        # assert as a value would add a dependency and hide the original crash.
        text = """package main
import "core:fmt"
sum :: proc(values: [dynamic;4]int) -> int {
    total := 0
    for x in values {
        assert(x > 0)
        total += x
    }
    return total
}
main :: proc() {
    a := [dynamic;4]int{1,2,3}
    fmt.println(sum(a))
}
"""
        self.profiles(text, '6')
        result = self.invoke('run', '-o:speed', '-disable-assert')
        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
        self.assertEqual(result.stdout.strip(), '6')

    def test_disabled_range_call_preserves_enabled_and_indirect_calls(self):
        self.profiles("""package main
import "core:fmt"
@(disabled=true)
record :: proc(count: ^int, x: int) { count^ += x }
add :: proc(count: ^int, x: int) { count^ += x }
process :: proc(values: [dynamic]int, callback: proc(count: ^int, x: int)) -> int {
    total := 0
    for x in values {
        record(&total, 100)
        add(&total, x)
    }
    for x in values {
        callback(&total, x)
    }
    return total
}
main :: proc() {
    values := make([dynamic]int, 0, 3)
    defer delete(values)
    append(&values, 2, 3, 4)
    fmt.println(process(values, record))
}
""", '18')

    def test_big_optional_exit_stays_in_its_caller(self):
        self.profiles("""#+feature dynamic-literals
package main
import "core:fmt"
parse :: proc(s:string) -> (result:Integer, ok:bool) {
    n := Integer(s) or_return
    defer delete(n)
    return n, true
}
main :: proc() {
    count := 0
    for s in ["bad", "2", "3"] {
        n := parse(s) or_continue
        defer delete(n)
        count += 1
    }
    for s in ["1", "bad", "2"] {
        n := Integer(s) or_break
        defer delete(n)
        count += 1
    }
    fmt.println(count)
}
""", '3')

    def test_missing_constant_load_keeps_long_source_expression(self):
        name = 'missing-' + 'x' * 100 + '.txt'
        self.source.write_text(f'package main\nDATA :: (#load("{name}")) or_panic\nmain :: proc() {{ _ = DATA }}\n')
        result = self.invoke('check')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('main.thor(2:', result.stderr)
        self.assertIn(f'unexpected failure in #load("{name}") or_panic', result.stderr)
        self.assertNotIn('failure_contextless', result.stderr)

    def test_config_boolean_flags_are_exact(self):
        self.source.write_text('package main\nMODE :: #config(MODE,true)\nmain :: proc(){ _ = MODE }\n')
        for value in ('F', 'T', 'True', '0'):
            with self.subTest(value=value):
                result = self.invoke('check', '-define:MODE=' + value)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('main.thor(2:', result.stderr)
                self.assertIn("expected 'true' or 'false'", result.stderr)

    def test_typed_index_preserves_inferred_lane_label_and_tail(self):
        code = LOOPS.replace('idx, lane', '(idx: u32), lane').replace(
            'captured + idx', 'captured + int(idx)')
        self.profiles(code, '22')

    def test_typed_index_checks_each_binding_including_lane(self):
        for bindings, reason in (
            ('v,(i:u32),i', 'Duplicate loop binding'),
            ('v,(i:u32),v', 'Duplicate loop binding'),
            ('v,i,(l:u16)', 'lane type is inferred'),
            ('v,(i:u32),(l:u16)', 'lane type is inferred'),
        ):
            with self.subTest(bindings=bindings):
                self.source.write_text('package main\nmain::proc(){\n'
                                       f'values: [4]int; #unroll(2) for {bindings} in values {{}}\n}}\n')
                result = self.invoke('check')
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('main.thor(3:', result.stderr)
                self.assertIn(reason, result.stderr)

    def test_typed_loop_and_numeric_tokens(self):
        self.profiles("""package main
import "core:fmt"
main :: proc() #no_type_assert {
    xs := [3]int{1,2,3}
    total := 0
    #unroll(2) for item, (idx: u32) in xs {
        total += item + int(idx)
    }
    ok := !
        false
    fmt.println(total, ok, int(0h40c00000), 0b1010)
}
""", '9 true 6 10')
        result = self.invoke('vet')
        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)

    def test_sdk_literal_tables_in_helpers(self):
        self.profiles("""package main
import "core:fmt"
import "core:math"
sample :: fn(x:f64) -> int {
    return int(math.pow(x, 3)) + int(math.cos(x)) + int(math.ln(x))
}
a :: #run sample(2)
b :: #run sample(3)
main :: proc() { fmt.println(a, b, sample(2), sample(3)) }
""", '8 28 8 28')

    def test_user_global_is_not_an_sdk_table(self):
        for attr in ('', '@(rodata)'):
            with self.subTest(attr=attr):
                self.source.write_text('package main\n'+attr+'\ntable := [2]int{4,9}\n'
                    'pick :: fn(n:int)->int { table[n] }\nmain::proc(){_=pick(0)}\n')
                result = self.invoke('check')
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('table', result.stderr)
                self.assertIn('outside the function', result.stderr)

    def test_literal_escapes_and_format_fill_use_different_limits(self):
        self.profiles(r'''package main
import "core:fmt"
main :: proc() {
    c := '\uD800'
    end := '\U0000DFFF'
    s := f"{1:'\uE000'2}"
    defer delete(s)
    fmt.println(int(c), int(end), s)
}
''', '65533 65533 \ue0001')
        for escape in (r'\uD800', r'\udfff', r'\U0000D800', r'\U0000dfff', r'\U00110000'):
            with self.subTest(escape=escape):
                self.source.write_text("package main\nmain :: proc(){\n _ = f\"{1:'"+escape+"'3}\"\n}\n")
                result = self.invoke('check')
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('main.thor(3:', result.stderr)
                self.assertIn('invalid Unicode', result.stderr)

    def test_bounded_soa_columns_follow_rows(self):
        self.profiles("""package main
import "core:fmt"
Point :: struct{x:int}
Row :: struct{v:int, #soa_split pos:Point}
read :: fn(xs:#soa[]Row)->int { len(xs.v) + xs.v[-1] }
main :: proc(){
    rows:#soa[2]Row
    rows[1].v = 10
    view := rows[:]
    column := view.v
    column[-1] += 1
    view.pos.x[-1] = 7
    fmt.println(read(view), rows[1].v, rows[1].pos.x, len(view.pos.x))
}
""", '13 11 7 2')

    def test_bounded_column_is_a_borrow(self):
        for signature, body in (
            ('[]int', 'xs.v'), ('[]int', 'col:=xs.v; col[1:]'),
            ('int', 'xs.v[0] = 3; 0'), ('int', 'delete(xs.v); 0'),
        ):
            with self.subTest(body=body):
                self.source.write_text('package main\nRow :: struct{v:int}\n'
                    'bad :: fn(xs:#soa[]Row)->'+signature+'{'+body+'}\nmain::proc(){}\n')
                result = self.invoke('check')
                self.assertNotEqual(result.returncode, 0)
                self.assertRegex(result.stderr, 'borrowed|input')

    def test_invalid_directives_report_source(self):
        for statement, reason in (
            ('#unroll() for x in 0..<2 { _=x }', '#unroll'),
            ('#unroll for i:=0; i<3; i+=1 {}', '#unroll'),
            ('#reverse #unroll(2) for x in 0..<3 { _=x }', '#reverse'),
            ('#unroll for x,i,k in [2]int{} { _=x;_=i;_=k }', 'lane'),
        ):
            with self.subTest(statement=statement):
                self.source.write_text('package main\nmain::proc(){\n'+statement+'\n}\n')
                result = self.invoke('check')
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('main.thor(3:', result.stderr)
                self.assertIn(reason, result.stderr)


class DecemberEditorTests(unittest.TestCase):
    setUpClass = classmethod(lsp.TLSTests.setUpClass.__func__)
    open = lsp.TLSTests.open
    position = staticmethod(lsp.TLSTests.position)
    hover = lsp.TLSTests.hover
    semantic_spans = lsp.TLSTests.semantic_spans

    def test_counted_lane_in_editor(self):
        client, path = self.open(LOOPS)
        spans = self.semantic_spans(client, path, LOOPS)
        flags = client.capabilities['semanticTokensProvider']['legend']['tokenModifiers']
        readonly = 1 << flags.index('readonly')
        for binding in ('lane', 'idx', 'value'):
            actual = [(kind, bool(mods & readonly)) for _, _, kind, token, mods in spans if token == binding]
            self.assertEqual(actual, [('variable', True)] * 2, binding)
        response = self.hover(client, path, LOOPS, 'lane in')
        self.assertIn('lane: int', response['contents']['value'])
