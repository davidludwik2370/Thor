"""Source-level ownership obligations are independent of optimization and vet."""
import itertools
import json
import unittest

from tests import test_rust_compiler as native


class FnNamedOwnerTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    modes = ([], ['-debug'], ['-disable-assert'], native.UNCHECKED)

    def test_named_format_build_reports_only_the_binding(self):
        source = '''package main
template :: #force_inline fn(name: string, #any_int age: int) -> string {
    x := f"{name} is {age} years old"
    return f"{name} is {age} years old"
}
main :: proc() {}
'''
        self.source.write_text(source)
        for flags in (*self.modes, ['--fn-safety=off', *native.UNCHECKED]):
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'build', flags=[*flags, '-json-errors'])
                self.assertEqual(result.returncode, 1, result.stderr)
                issue, = json.loads(result.stderr)['errors']
                self.assertEqual(issue['code'], 'thor/fn-owner-cleanup')
                self.assertEqual(source[issue['pos']['offset']:issue['pos']['end_offset']], 'x')
                self.assertIn('named allocation', issue['msgs'][0])
                self.assertEqual(issue.get('related', []), [])

        result = self.invoke('rust', 'build')
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stderr.count('Error:'), 1, result.stderr)
        self.assertNotIn('Note:', result.stderr)

    def test_cleanup_notes_identify_distinct_origins_and_exits(self):
        origin = 'The owned storage originates here.'
        exit_note = 'This exit can leave the named allocation outstanding.'
        cases = [
            ('x: string; x = f"{n}"; 0', []),
            ('x := make([]int, 2)[1:]\n    return len(x)', [(origin, 'make([]int, 2)')]),
            ('x := f"{n}"; if n > 0 { return 0 }; defer delete(x); return 1',
             [(exit_note, 'return 0')]),
            ('x := f"{n}"; _ = len(x); return 1', [(exit_note, 'return 1')]),
            ('x := f"{n}"\n\n\n    return 1', [(exit_note, 'return 1')]),
            ('x :=\n        f"{n}"; if n > 0 { return 0 }; defer delete(x); return 1',
             [(origin, 'f"{n}"'), (exit_note, 'return 0')]),
        ]
        for body, expected in cases:
            with self.subTest(body=body):
                source = 'package main\nf :: fn(n: int) -> int {\n    ' + body + '\n}\nmain :: proc() {}\n'
                self.source.write_text(source)
                result = self.invoke('rust', 'check', flags=['-json-errors'])
                self.assertEqual(result.returncode, 1, result.stderr)
                issue, = json.loads(result.stderr)['errors']
                self.assertEqual(issue['code'], 'thor/fn-owner-cleanup')
                actual = [(note['message'], source[note['pos']['offset']:note['pos']['end_offset']])
                          for note in issue.get('related', [])]
                self.assertEqual(actual, expected)

    def test_release_transfer_and_expression_temporaries_execute(self):
        self.source.write_text('''package main
width :: fn(text: string) -> int { len(text) }
message :: fn(n: $T) -> string { f"item {n}" }
Label :: message
render :: fn(n: int) -> string {
    x := Label(n)
    y := x
    return y
}
inspect :: fn(n: int) -> int {
    a := render(n)
    b := a
    defer delete(b)
    c ~:> f"item {n}"
    return width(a) + len(c) + width(f"item {n}")
}
borrow :: fn(text: string) -> int { alias := text; return width(alias) }
ANSWER :: #run inspect(3)
main :: proc() {
    got := inspect(3)
    if got != 18 || ANSWER != got || borrow("item") != 4 { panic("unexpected length") }
}
''')
        for flags in self.modes:
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=[*flags, '--track-allocations=basic'])
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stderr, '')

    def test_callback_generic_owned_results_and_early_exits(self):
        source = '''package main
make_label :: fn(n: int) -> string { f"{n}" }
use :: fn(n: $T, cb: fn(T)->string, stop:bool) -> int {
    label := cb(n)
    if stop { return 0 }
    nbytes := len(label)
    delete(label)
    return nbytes
}
C :: #run use(42, make_label, false)
main :: proc() { _ = C }
'''
        self.source.write_text(source)
        result = self.invoke('rust', 'check', flags=['-json-errors'])
        self.assertEqual(result.returncode, 1, result.stderr)
        errors = json.loads(result.stderr)['errors']
        self.assertTrue(any(e['code'] == 'thor/fn-owner-cleanup' and e['pos']['line'] == 4 for e in errors), errors)
        self.source.write_text(source.replace('label := cb(n)', 'label := cb(n); defer delete(label)').replace('    delete(label)', ''))
        result = self.invoke('rust')
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_path_verdicts_for_named_owners(self):
        cases = [
            ('s:=f"{n}"; alias:=s; _=len(alias); return n', {'s'}),
            ('s:=f"{n}"; defer delete(s); s=f"{n+1}"; return n', {'s'}),
            ('s:=f"{n}"; alias:=s; defer delete(alias); s=f"{n+1}"; defer delete(s); return n', set()),
            ('a:=f"{n}"; b:=f"{n+1}"; choice:=a if flag else b; delete(choice); return n', {'a','b'}),
            ('s:=f"{n}"; defer delete(s); { s:=f"{n+1}"; _=len(s) }; return n', {'s'}),
            ('s:=f"{n}"; if flag {delete(s);return n}; return 0', {'s'}),
            ('xs:=make([]int,2); view:=xs[1:]; return len(view)', {'xs'}),
            ('v:=make([]int,3)[1:]; return len(v)', {'v'}),
            ('p:=new(int); p^=n; return p^', {'p'}),
            ('p:^[dynamic]int; if flag{p=new([dynamic]int)}; resize(p,1); if p!=nil{free(p)}; return n', {'p'}),
            ('xs:[dynamic]int; p:=&xs; append(p,n); return len(xs)', {'xs'}),
            ('xs:[dynamic]int; p:=&xs; append(p,n); delete(xs); return n', set()),
            ('xs:[dynamic]int; append(&xs,n); return len(xs)', {'xs'}),
            ('xs:=make([dynamic]int,1); reserve(&xs,20); defer delete(xs); return n', set()),
            ('rows:=make([][]int,1); child:=make([]int,2); rows[0]=child; delete(rows); return n', {'child'}),
            ('rows:=make([][]int,1); rows[0]=make([]int,2); delete(rows[0]); delete(rows); return n', set()),
            ('xs:=make([dynamic][]int,0,2); append(&xs,make([]int,2)); delete(xs); return n', {'xs'}),
            ('xs:=make([dynamic][]int,0,2); append(&xs,make([]int,2)); delete(xs[0]); delete(xs); return n', set()),
            ('xs:[2]int; view:=xs[:]; s:="static"; return len(s)+len(view)', set()),
            ('s:=f"{n}"; if flag {panic("stop")}; delete(s); return n', set()),
            ('nbytes:=len(f"{n}"); return nbytes', set()),
        ]
        for body, expected in cases:
            with self.subTest(body=body):
                self.source.write_text(f'package main\nf::fn(n:int,flag:bool)->int{{{body}}}\nmain::proc(){{}}\n')
                result = self.invoke('rust', 'check', flags=['-json-errors'])
                errors = json.loads(result.stderr)['errors'] if result.stderr.strip() else []
                self.assertEqual(result.returncode, int(bool(expected)), result.stderr)
                self.assertEqual({e['msgs'][0].split("'")[1] for e in errors
                                  if e.get('code') == 'thor/fn-owner-cleanup'}, expected, errors)

    def test_ordinary_helper_must_consume_the_actual_owner_on_every_returning_path(self):
        source = """package main
consume :: proc(text:string, flag:bool) { RELEASE }
work :: fn(n:int, flag:bool)->int {
    text := f"item {n}"
    alias := text
    consume(alias, flag)
    return n
}
main :: proc() {}
"""
        for release, clean in [('delete(text)', True), ('if flag { delete(text) }', False)]:
            with self.subTest(release=release):
                self.source.write_text(source.replace('RELEASE', release))
                result = self.invoke('rust', 'check')
                self.assertEqual(result.returncode, 0 if clean else 1, result.stderr)
                if not clean:
                    self.assertIn("named allocation 'text'", result.stderr)

    def test_complete_branch_release_or_transfer_matrix(self):
        for x, y in itertools.product(('keep', 'release'), repeat=2):
            with self.subTest(yes=x, no=y):
                arms = ['return a' if action == 'keep' else 'delete(a);return f"other {n}"' for action in (x,y)]
                program = ('package main\nf::fn(n:int,flag:bool)->string{a:=f"{n}";if flag{'
                           + arms[0] + '};' + arms[1] + '}\nmain::proc(){}')
                self.source.write_text(program)
                result = self.invoke('rust', 'check')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.source.write_text(program.replace('if flag{', 'if n==2{return f"early {n}"};if flag{'))
                result = self.invoke('rust', 'check')
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn("named allocation 'a'", result.stderr)

    def test_named_fixed_array_callback_requires_all_owned_elements(self):
        for result, body, accepted in [
            ('int', 'return 0', False),
            ('int', 'delete(a[1]); return 0', False),
            ('int', 'delete(a[0]); delete(a[1]); return 0', True),
            ('[2]string', 'return a', True),
            ('string', 'delete(a[0]); return a[1]', True),
            ('string', 'return a[1]', False),
        ]:
            with self.subTest(result=result, body=body):
                source = ('package main\nf :: fn(cb: fn()->[2]string) -> ' + result
                          + ' { a := cb(); ' + body + ' }\nmain :: proc() {}')
                self.source.write_text(source)
                outcome = self.invoke('rust', 'check')
                self.assertEqual(outcome.returncode, 0 if accepted else 1, outcome.stderr)
                if not accepted:
                    self.assertIn("named allocation 'a'", outcome.stderr)

    def test_loop_stores_and_overwrites_keep_distinct_owners(self):
        source = ('package main\nlabels :: fn(n:int) -> [3]string { xs:[3]string; '
                  'for i in 0..<3 { xs[i]=f"{n}" }; return xs }\nmain :: proc() {}')
        self.source.write_text(source)
        result = self.invoke('rust', 'check')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.source.write_text(source.replace('xs[i]=', 'xs[0]='))
        result = self.invoke('rust', 'check')
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("named allocation 'xs[0]'", result.stderr)

    def test_named_declarations_in_ordinary_procs_keep_their_existing_contract(self):
        self.source.write_text('package main\nf::proc(n:int)->int{x:=f"{n}";return len(x)}\nmain::proc(){}')
        result = self.invoke('rust', 'check')
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_vet_applies_fn_only_when_named_allocations_are_accounted_for(self):
        source = '''package main
missing :: proc(n:int)->int { text:=f"item {n}"; return len(text) }
clean :: proc(n:int)->int { text:=f"item {n}"; defer delete(text); return len(text) }
main :: proc() {}
'''
        self.source.write_text(source)
        result = self.invoke('rust', 'vet', flags=['--vet=pure', '--apply'])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.source.read_text(), source.replace('clean :: proc', 'clean :: fn'))
        result = self.invoke('rust', 'build')
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_constant_context_embeds_static_storage_but_runtime_run_creates_an_owner(self):
        base = '''package main
label :: fn(n:int)->string { f"item {n}" }
fixed :: fn(n:int)->[2]string { return {f"item {n}", f"item {n+1}"} }
check :: fn()->int {
    a :: #run label(7)
    b :: #run fixed(7)
    alias := b[0]
    return len(a) + len(alias)
}
main :: proc() { n:=check(); if n!=12 {panic("static result")} }
'''
        self.source.write_text(base)
        result = self.invoke('rust')
        self.assertEqual(result.returncode, 0, result.stderr)
        for binding in (':=', ':>'):
            with self.subTest(binding=binding):
                self.source.write_text(base.replace('a :: #run', 'a ' + binding + ' #run'))
                result = self.invoke('rust', 'build', flags=native.UNCHECKED)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn("named allocation 'a'", result.stderr)

    def test_out_parameter_can_install_an_owner_inside_an_already_named_container(self):
        base = """package main
fill :: proc(out:^[]int){ out^ = make([]int, 2) }
work :: fn()->int {
    rows := make([][]int, 1)
    fill(&rows[0])
    delete(rows)
    return 0
}
main :: proc() {}
"""
        for clean in (False, True):
            with self.subTest(clean=clean):
                self.source.write_text(base.replace('delete(rows)', 'delete(rows[0]); delete(rows)') if clean else base)
                result = self.invoke('rust', 'check')
                self.assertEqual(result.returncode, 0 if clean else 1, result.stderr)
                if not clean:
                    self.assertIn("named allocation 'rows'", result.stderr)

    def test_large_fixed_array_forwards_whole_and_checks_replaced_elements(self):
        for result, body, accepted in [
            ('[2048]string', 'return a', True),
            ('int', 'return len(a)', False),
            ('[2048]string', 'a[1]=f"new"; return a', False),
            ('[2048]string', 'delete(a[1]); a[1]=f"new"; return a', True),
        ]:
            with self.subTest(body=body):
                self.source.write_text('package main\nf::fn(cb:fn()->[2048]string)->'+result+
                                       '{a:=cb();'+body+'}\nmain::proc(){}')
                r = self.invoke('rust', 'check')
                self.assertEqual(r.returncode, 0 if accepted else 1, r.stderr)
                if not accepted:
                    self.assertIn("named allocation 'a'", r.stderr)

    def test_runtime_sized_callback_rows_and_scratch_cleanup(self):
        source = '''package main
make_rows :: fn()->[][]int {
    rows:=make([][]int,2)
    rows[0]=make([]int,2)
    rows[1]=make([]int,3)
    return rows
}
count_rows :: fn(cb:fn()->[][]int)->int { rows:=cb(); count:=len(rows); delete(rows); return count }
width :: fn(cb:fn()->[][]int)->int {
    rows:=cb()
    row:=rows[1]
    count:=len(row)
    delete(row)
    delete(rows)
    return count
}
main :: proc() {
    count:=count_rows(make_rows)
    columns:=width(make_rows)
    if count!=2 || columns!=3 { panic("unexpected dimensions") }
}
'''
        self.source.write_text(source)
        for flags in self.modes:
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=[*flags, '--track-allocations=basic'])
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stderr, '')
        self.source.write_text(source.replace('    delete(row)\n', ''))
        result = self.invoke('rust', 'check')
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("named allocation 'row'", result.stderr)

        self.source.write_text('package main\n'
                               'f::fn(cb:fn()->[][]int)->[][]int{rows:=cb();row:=rows[0];delete(row);return rows}\n'
                               'main::proc(){}\n')
        result = self.invoke('rust', 'check', flags=['-json-errors'])
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertTrue(any(e.get('code') == 'thor/fn-safety' and
                            'cannot return result' in e['msgs'][0] and 'released' in e['msgs'][0]
                            for e in json.loads(result.stderr)['errors']), result.stderr)
