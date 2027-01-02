"""Operand order, early transfer and source locations through expression helpers."""
import json
import unittest

from tests import test_rust_compiler as native
from tests.test_branch_locations import PREFIX
from verification.practical import order_cases as gen

PROFILES = ([], ['-disable-assert'], native.UNCHECKED)
PRE = '''tick :: proc(s:^int,site,v:int) -> int { s^=s^*10+site; return v }
maybe :: proc(s:^int,ok:bool) -> (int,bool) { return tick(s,2,2),ok }
'''
TRIAL = '''trial :: proc(s:^int,ok:bool) -> (x:int,done:bool) {
    x = 77
    value := EXPR
    return tick(s,9,value),true
}
main :: proc(){ for b in [true,false] { log:=0; v,ok:=trial(&log,b); fmt.println(log,v,ok) } }
'''
NESTED = '''int(tick(s,1,1) in (switch (maybe(s,ok) or_return) {
    case 2: tick(s,3,3)
    case: 0
})..<tick(s,4,4))'''


class OrderCompilerTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    command_timeout = 150

    def run_source(self, src, flags):
        self.source.write_text(src, newline='')
        result = self.invoke('rust', flags=flags)
        self.assertEqual(result.returncode, 0, result.stderr[:1400])
        return result.stdout.splitlines()

    def compare_grid(self, src, flags, expected):
        rows = self.run_source(src, flags)
        self.assertEqual(len(rows), 384)
        for i, (line, want) in enumerate(zip(rows, expected, strict=True)):
            self.assertEqual(tuple(map(int, line.split())), want, (i, gen.KINDS[i % len(gen.KINDS)]))

    def test_runtime_and_run_match_independent_observations(self):
        expected = list(gen.observations())
        for wrap in gen.WRAPS:
            for staged in (False, True):
                src = gen.source(wrap, staged)
                for flags in PROFILES:
                    with self.subTest(wrap=wrap, staged=staged, flags=flags):
                        self.compare_grid(src, flags, expected)

    def test_slice_return_boundary(self):
        # A checked #run helper promotes its returned slice. In an ordinary
        # procedure a view still refers to the backing array after a write.
        for staged in (False, True):
            src = gen.source('ternary', staged).replace(
                'fill :: proc', 'view :: proc(s:^State,n:int)->[]int{ _=n; return s.slot[:] }\nfill :: proc')
            src = src.replace('s.slot[(take(s,1) or_return) - s.slot[0]:]', 'view(s,(take(s,1) or_return))')
            self.assertEqual(src.count('view(s,'), 2)
            expected = list(gen.observations())
            if staged:
                for i in range(len(expected)):
                    name = gen.KINDS[i % len(gen.KINDS)]
                    if name.endswith('_slice'):
                        base = gen.KINDS.index(name.replace('_slice', '_array'))
                        expected[i] = expected[i - gen.KINDS.index(name) + base]
            self.compare_grid(src, [], expected)

    def test_different_traces_are_detected_even_when_results_agree(self):
        normal = gen.source('switch')
        expected = list(gen.observations())
        for before, after in [
            ('defer mark(s,8,0)', ''),
            ('witness: type_of(mark(s,9,0))', '_=mark(s,9,0); witness: int'),
            ('return mark(s,7,v)', 'return mark(s,7,mark(s,7,v))'),
        ]:
            with self.subTest(change=before):
                lines = self.run_source(normal.replace(before, after), [])
                rows = [tuple(map(int, line.split())) for line in lines]
                self.assertEqual([r[:3] for r in rows], [r[:3] for r in expected])
                self.assertNotEqual(rows, expected)

    def test_operand_shapes_and_optional_result_arity(self):
        # Combine distinct live calls in a single program per build profile.
        q = '(maybe(s,ok) or_return)'
        examples = [
            (f'min({q},..xs[:])', '29 2 true', '2'),
            (f'max({q},..xs[:]) or_else 6', '29 4 true', '2'),
            (f'max({q},..xs[:])', '29 4 true', '2'),
            (f'max(tick(s,1,1),**[{q},tick(s,3,3)])', '1239 3 true', '12'),
            (f'xs[{q}-3]', '29 4 true', '2'),
            (f'xs[:][{q}-3]', '29 4 true', '2'),
            ('len(f"{tick(s,1,1)}{'+q+'}{tick(s,3,3)}")', '1239 3 true', '12'),
            (NESTED, '12349 0 true', '12'),
        ]
        src = PREFIX + PRE
        calls, expected = [], []
        for i, (expr, success, stop) in enumerate(examples):
            trial = TRIAL.split('main ::')[0].replace('trial ::', f'trial{i} ::')
            trial = trial.replace('    value :=', '    xs:=[2,3,4]; _=xs\n    value :=')
            if i == 2:
                trial = trial.replace('value := EXPR', 'value,present := EXPR\n    if !present { panic("missing") }')
            src += trial.replace('EXPR', expr)
            calls.append(f'for b in [true,false] {{ log:=0; v,ok:=trial{i}(&log,b); fmt.println(log,v,ok) }}')
            expected.extend((success, f'{stop} 77 false'))
        src += 'main :: proc(){\n' + '\n'.join(calls) + '\n}\n'
        for flags in PROFILES:
            with self.subTest(flags=flags):
                actual = self.run_source(src, flags)
                self.assertEqual(actual, expected)

    def test_nested_transfer_to_error_result_and_nearest_loop(self):
        enum = (PREFIX + 'Err :: enum { Fine,Bad }\n' + PRE + TRIAL.replace('EXPR', NESTED))
        enum = enum.replace('-> (int,bool) { return tick(s,2,2),ok',
                            '-> (int,Err) { return tick(s,2,2),ok ? .Fine : .Bad')
        enum = enum.replace('done:bool', 'done:Err').replace('9,value),true', '9,value),.Fine')
        loop = PREFIX + PRE + '''main :: proc() {
    log:=0
    s:=&log
    for ok in [true,false,true] {
        defer tick(s,8,0)
        value := EXPR
        _ = tick(s,9,value)
    }
    fmt.println(log)
}
'''
        for src, expected in (
            (enum, ['12349 0 Fine', '12 77 Bad']),
            (loop.replace('EXPR', NESTED.replace('or_return','or_break')), ['123498128']),
            (loop.replace('EXPR', NESTED.replace('or_return','or_continue')), ['123498128123498']),
        ):
            for flags in PROFILES:
                with self.subTest(flags=flags, expected=expected):
                    actual = self.run_source(src, flags)
                    self.assertEqual(actual, expected)

    def test_defer_sees_the_actual_operand(self):
        src = PREFIX + PRE + TRIAL.replace('    value :=', '    defer record("exit",#branch_location)\n    value :=')
        expr = '''int((maybe(s,ok) or_return) in
            (switch ok { case true: (maybe(s,!ok) or_return); case: 0 })..<10)'''
        src = src.replace('EXPR', expr)
        sites = [f'exit|{self.source}|{i}|{line.index("maybe")+1}|trial'
                 for i, line in enumerate(src.splitlines(), 1) if ' or_return' in line]
        for flags in PROFILES:
            with self.subTest(flags=flags):
                actual = self.run_source(src, flags)
                self.assertEqual(actual, [sites[1], '22 77 false', sites[0], '2 77 false'])

    def test_invalid_operands_preserve_source_ranges(self):
        for expr, blame, message in [
            ('min(..tick(s,1,3))', 'tick(s,1,3)', 'must be a slice'),
            ('max(**tick(s,1,3))', 'tick(s,1,3)', 'must be a fixed array'),
            ('tick(s,1,2) ** -2', 'tick(s,1,2) ** -2', 'nonnegative exponent'),
        ]:
            for newline in ('\n', '\r\n'):
                with self.subTest(expr=expr, newline=newline):
                    src = PREFIX + PRE + TRIAL.replace('    value := EXPR',
                        '    /* 🌱 */ value := (switch ok { case true: '+expr+'; case: 0 })')
                    src = src.replace('\n', newline)
                    self.source.write_text(src, newline='')
                    result = self.invoke('rust', 'check', flags=['-json-errors'])
                    self.assertEqual(result.returncode, 1, result.stderr[:500])
                    packet = json.loads(result.stderr)
                    self.assertEqual(packet['error_count'], 1)
                    error, = packet['errors']
                    self.assertIn(message, error['msgs'][0])
                    prefix = src[:src.index(blame)]
                    offset = len(prefix.encode())
                    column = len(prefix.rsplit('\n', 1)[-1].encode('utf-16-le'))//2 + 1
                    line = prefix.count('\n')+1
                    self.assertEqual(error['pos'], dict(file=str(self.source), line=line, column=column,
                        end_line=line, end_column=column+len(blame), offset=offset, end_offset=offset+len(blame)))

    def test_multiple_enum_loop_exits_reset_between_iterations(self):
        src = PREFIX + 'Err :: enum { Fine,Bad }\n' + PRE.replace(
            '-> (int,bool) { return tick(s,2,2),ok',
            '-> (int,Err) { return tick(s,2,2),ok ? .Fine : .Bad') + '''main :: proc(){
    log:=0
    s:=&log
    defer record("end",#branch_location)
    for n in [1,2,3] {
        defer record("loop",#branch_location)
        value := int((maybe(s,n!=1) or_continue) in
                  (maybe(s,n!=2) or_continue)..<4)
        _ = tick(s,9,value)
    }
    fmt.println(log)
}
'''
        sites = [f'loop|{self.source}|{i}|{line.index("maybe")+1}|main'
                 for i, line in enumerate(src.splitlines(), 1) if ' or_continue' in line]
        n = len(src.splitlines())
        sites.extend([f'loop|{self.source}|{n-2}|5|main', '222229', f'end|{self.source}|{n}|1|main'])
        for flags in PROFILES:
            with self.subTest(flags=flags):
                actual = self.run_source(src, flags)
                self.assertEqual(actual, sites)

    def test_mixed_destinations_match_split_statements(self):
        src = """package main
import "core:fmt"
score :: proc(i:int) -> (int,bool) { return 5, i != 3 }
limit :: proc(i:int) -> (int,bool) { return 10, i != 1 }
count_valid :: proc(n: int) -> (count: int, ok: bool) {
    for i in 0..<n {
        if (score(i) or_return) in 0..<(limit(i) or_continue) {
            count += 1
        }
    }
    return count, true
}
main :: proc() {
    for n in [1, 2, 3, 4] {
        count, ok := count_valid(n)
        fmt.println(n, count, ok)
    }
}
"""
        condition = 'if (score(i) or_return) in 0..<(limit(i) or_continue)'
        split = src.replace(condition, """points := score(i) or_return
        upper := limit(i) or_continue
        if points >= 0 && points < upper""")
        for flags in PROFILES:
            with self.subTest(flags=flags):
                direct = self.run_source(src, flags)
                simple = self.run_source(split, flags)
                self.assertEqual(direct, ['1 1 true', '2 1 true', '3 2 true', '4 2 false'])
                self.assertEqual(direct, simple)

    def test_earlier_temporary_strings_are_cleaned_on_later_exit(self):
        for expr, expected in [
            ('int(f"{tick(s,1,2)}" in f"{(maybe(s,ok) or_return)}"..<f"{tick(s,3,3)}")',
             ['1239 1 true', '12 77 false']),
            ('int(f"{tick(s,1,2)}" in f"{tick(s,3,1)}"..<f"{(maybe(s,ok) or_return)}")',
             ['1329 0 true', '132 77 false']),
        ]:
            src = PREFIX + PRE + TRIAL.replace('EXPR', expr)
            for flags in PROFILES:
                with self.subTest(expr=expr, flags=flags):
                    self.source.write_text(src, newline='')
                    result = self.invoke('rust', flags=[*flags, '--track-allocations=basic'])
                    self.assertEqual(result.returncode, 0, result.stderr[:600])
                    self.assertEqual(result.stdout.splitlines(), expected)
                    self.assertNotIn('leak', result.stderr.lower())
