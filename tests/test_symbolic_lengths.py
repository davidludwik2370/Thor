"""Stage 4.6. Check specialized reads against values independent of both Thor paths."""
import json
import subprocess
import unittest

from tests import test_index_order as order, test_rust_compiler as native
from verification.practical import composition_run


READERS = """
tail :: proc(a: [$Length]$T) -> T {return a[Length-1]}
item :: proc(a: [$N]$T, i:int) -> T {return a[i]}
back :: proc(a: [$N]$T, i:int) -> T {return a[N-i]}
second :: proc(a: [$N]$T, b: [$M]T) -> T {return b[M-1]}
grow :: proc(a: [$N]$T) -> [N+1]T {b: [N+1]T; return b}
"""


def comparison():
    # Revisit identical lengths with different types and different data.
    # The array literal used by #run is deliberately independent of the
    # local array passed to the runtime call.
    # Batch the independent reads into a single staged result per
    # specialization. Each element still has a separate Python prediction.
    snapshot = """
sample :: proc(a: [$N]$T) -> [2*N+3]T {
    values: [2*N+3]T
    for i in 0..<2*N {
        values[i] = item(a,i-N)
    }
    values[2*N] = tail(a)
    values[2*N+1] = back(a,1)
    values[2*N+2] = back(a,N)
    return values
}
"""
    declarations = ['package main', 'import "core:fmt"', READERS, snapshot,
                    'width :: fn(n:int)->int {n+1}']
    body, expected = [], []
    for j, n in enumerate((2, 5, 1, 3, 2)):
        typ = 'bool' if j == 4 else 'int'
        values = [str(i % 2 == 0).lower() if typ == 'bool' else str(100*j + i + 11) for i in range(n)]
        declarations += [f'K{j} :: #run width({n-1})', f'Row{j} :: [K{j}]{typ}', f'Alias{j} :: Row{j}']
        literal = f'Alias{j}' + '{' + ','.join(values) + '}'
        row = f'row{j}'
        body += [f'{row} := {literal}', f'width{j} := #runtime width({n-1})',
                 f'fmt.println(K{j}, width{j}, len({row}), len(grow({row})))']
        expected.append(f'{n} {n} {n} {n+1}')
        body.append(f'staged{j} := #run sample({literal})')
        for index in range(-n, n):
            body.append(f'fmt.println(staged{j}[{index+n}], item({row},{index}))')
            expected.append(' '.join([values[index]]*2))
        for k, (expr, result) in enumerate(((f'tail({row})', values[-1]), (f'back({row},1)', values[-1]),
                                            (f'back({row},{n})', values[0])), start=2*n):
            body.append(f'fmt.println(staged{j}[{k}], {expr})')
            expected.append(' '.join([result]*2))
    for i, j in ((0,1), (1,0), (2,3), (3,2)):
        body.append(f'fmt.println(second(row{i},row{j}))')
        expected.append(str(100*j + (2,5,1,3)[j] + 10))
    source = '\n'.join(declarations + ['main :: proc() {', *('    '+s for s in body), '}']) + '\n'
    return source, expected


class SymbolicLengths(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    observe = order.EvaluationOrder.observe

    def test_staged_and_runtime_specializations(self):
        source, expected = comparison()
        self.observe(source, expected)

    def test_constant_arithmetic_bindings_and_effects(self):
        source = order.PRELUDE + READERS + """
K :: 2
Width :: (K+1)*2-1
Data :: [Width]int
Copy :: Data
main :: proc() {
    a := Copy{2,3,5,7,11}
    b := [K+1]int{13,17,19}
    fmt.println(tail(a), tail(b), second(a,b), second(b,a))
    fmt.println(item(a,visit(1,-1)), back(b,visit(2,2)))
    {
        K :: 1
        c := [K+1]int{23,29}
        fmt.println(tail(c), second(c,a), item(c,-2))
    }
    empty: [K-2]int
    fmt.println(len(grow(empty)), K, Width, item(b,-K))
}
"""
        self.observe(source, ['11 19 19 11', 'visit 1 -1', 'visit 2 2', '11 17', '29 11 23', '1 2 5 17'])

    def test_rebind_same_width_in_a_shared_cache(self):
        source = '''package main
import "core:fmt"
''' + READERS + '''
step :: fn(x:int) -> int {x+1}
Count :: #run step(INPUT)
Other :: 4
Small :: [Count]int
Large :: [Other]int
Selected :: CHOICE
main :: proc(){
    r := Selected{0=31,1=37}
    x := #run item(Selected{0=31,1=37},INDEX)
    fmt.println(len(r), x, item(r,INDEX), tail(r), len(grow(r)))
}
'''
        # Keep path, edit width, output directory and cache fixed. Change
        # the formal argument, selected alias and index independently.
        for arg, alias, index in ((1,'Small',1), (2,'Small',1), (2,'Large',1),
                                  (2,'Large',0), (1,'Small',0), (1,'Small',1)):
            with self.subTest(argument=arg, alias=alias, index=index):
                raw = source.replace('INPUT', str(arg)).replace('CHOICE', alias).replace('INDEX', str(index))
                self.source.write_text(raw)
                run = self.invoke('rust', flags=['-thread-count:1'])
                self.assertEqual(run.returncode, 0, run.stderr[:600])
                n = arg+1 if alias == 'Small' else 4
                values = [31,37] + [0]*(n-2)
                value = values[index]
                self.assertEqual(run.stdout.splitlines(), [f'{n} {value} {value} {values[-1]} {n+1}'])

    def test_checked_limits_fail_in_the_generic_body(self):
        self.source.write_text('''package main
import "core:os"
''' + READERS + '''
main :: proc(){
    a := [2]int{1,2}
    empty: [0]int
    if os.args[1] == "past" do _ = item(a,2)
    if os.args[1] == "before" do _ = item(a,-3)
    if os.args[1] == "empty" do _ = tail(empty)
}
''')
        for profile, flags in (('checked', []), ('no-assert', ['-disable-assert']),
                               ('optimized', ['-o:speed', '-disable-assert'])):
            exe = self.root/(profile+composition_run.EXE_SUFFIX)
            build = self.invoke('rust', command='build', flags=[*flags, '-thread-count:1', '-out:'+str(exe)])
            self.assertEqual(build.returncode, 0, build.stderr[:500])
            for mode in ('past', 'before', 'empty'):
                with self.subTest(profile=profile, mode=mode):
                    run = subprocess.run([exe, mode], cwd=self.root, capture_output=True, text=True, timeout=20)
                    self.assertNotEqual(run.returncode, 0)
                    self.assertIn('out of range', run.stderr)
                    self.assertEqual(run.stdout, '')

    def test_invalid_size_and_argument_diagnostics(self):
        prelude = '''package main
twice :: fn(n:int)->int{n*2}
Count :: #run twice(1)
shared :: proc(a:[$N]$T,b:[N]T)->T{return b[N-1]}
at :: proc(a:[$N]$T,i:int)->T{return a[i]}
tail :: proc(a:[$N]$T)->T{return a[N-1]}
main :: proc(){
    '''
        for line, column, text in (
                ('_ = shared([2]int{1,2}, [3]int{1,2,3})', 29, "of type '[3]int' to '[2]int'"),
                ('_ = shared([2]int{1,2}, [2]bool{true,false})', 29, "of type '[2]bool' to '[2]int'"),
                ('r: [Count-3]int; _ = r', 9, 'Invalid negative array count'),
                ('_ = #run at([2]int{1,2},2)', 9, 'out of range'),
                ('_ = #run at([2]int{1,2},-3)', 9, 'out of range'),
                ('_ = #run tail([0]int{})', 9, 'out of range')):
            with self.subTest(line=line):
                self.source.write_text(prelude+line+'\n}\n')
                check = self.invoke('rust', command='check', flags=['-json-errors', '-thread-count:1'])
                self.assertEqual(check.returncode, 1, check.stderr[:500])
                errors = [e for e in json.loads(check.stderr)['errors'] if e['type'] == 'error']
                self.assertEqual(len(errors), 1, check.stderr[:500])
                error = errors[0]
                self.assertEqual(error['pos']['file'], str(self.source))
                self.assertEqual((error['pos']['line'], error['pos']['column']), (8, column))
                self.assertIn(text, error['msgs'][0])
