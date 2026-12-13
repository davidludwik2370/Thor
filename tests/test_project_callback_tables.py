"""Bounded, entry-point tests for callback dispatch and the effects on the caller."""
import unittest

from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base


NODE = '''Node :: struct { value: int }
Op :: proc(n:^Node)
touch :: proc(n:^Node) { n.value=3 }
drop :: proc(n:^Node) { free(n) }
apply :: proc(cb: Op, n:^Node) { cb(n) }'''
LOCAL = 'n:=new(Node) or_panic; '
OPS = '''Op :: proc(p:^int)
add :: proc(p:^int) { p^ += 2 }
sub :: proc(p:^int) { p^ -= 1 }
apply :: proc(cb:Op, p:^int) { cb(p) }'''
TRAP = 'zero:^int; _=zero^'


class CallbackTableTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check

    def test_all_ordered_pairs_and_copied_callbacks(self):
        # Only reading after a release, or a second release, is a violation.
        for first in ('touch', 'drop'):
            for second in ('touch', 'drop'):
                for direct in (False, True):
                    with self.subTest(first=first, second=second, direct=direct):
                        body = LOCAL + f't:=[2]Op{{{first},{second}}}; '
                        body += 't[0](n); t[1](n)' if direct else 'for op in t { apply(op,n) }'
                        if first == second == 'touch':
                            body += '; free(n)'
                        r = self.check(body, 'unsafe' if first == 'drop' else 'safe', declarations=NODE)
                        if first == 'drop':
                            messages = [s['message'] for s in r['trace']]
                            self.assertTrue(any('callback' in m and second in m for m in messages), r)
                            self.assertTrue(any(m.startswith('Free record') for m in messages), r)
                            self.assertTrue('ended' in messages[-1] or 'second time' in messages[-1], r)
                        else:
                            self.assertEqual(r['leaks'], {'definite': 0, 'unverified': 0}, r)

    def test_target_writes_are_visible_in_caller_and_next_callback(self):
        setup='x:=3; t:=[2]Op{add,sub}; for op in t { apply(op,&x) }; '
        for op, expected in [('!=','safe'), ('==','unsafe')]:
            self.check(setup+f'if x {op} 4 {{ '+TRAP+' }',expected,declarations=OPS)
        # Two names for the same integer must see intervening writes.
        self.check('x:=7; p:=&x; q:=p; t:=[1]Op{sub}; t[0](q); _=p^; if p^!=6 { '+TRAP+' }',
                   'safe', declarations=OPS)

    def test_fixed_array_copy_saved_value_and_slot_replacement(self):
        for select, expected in [('old','safe'),('copy[0]','safe'),('t[0]','unsafe')]:
            with self.subTest(select=select):
                self.check(LOCAL+'t:=[1]Op{touch}; copy:=t; old:=t[0]; t[0]=drop; '+select+
                           '(n); _=n.value; free(n)', expected, declarations=NODE)

    def test_typed_tables_zero_initialization_and_direct_scalar_borrow(self):
        decl = OPS + '\nTable :: [2]Op'
        for init, start in [('x := 4',4), ('x: int = 4',4), ('x: int',0)]:
            with self.subTest(init=init):
                self.check(init+'; ops:Table; ops[1]=add; ops[1](&x); if x!='+str(start+2)+' { '+TRAP+' }',
                           'safe',declarations=decl)
        self.check('x:=0; ops:Table; ops[0]=add; ops[1](&x)','unsafe',declarations=decl)
        self.check('x:=0; ops:Table={add,sub}; copy:Table=ops; ops[0]=nil; copy[0](&x); if x!=2 { '+TRAP+' }',
                   'safe',declarations=decl)

    def test_range_observes_writes_to_later_slots_and_reverse_order(self):
        body=LOCAL+'t:=[2]Op{touch,touch}; for cb,i in t { if i==0 { t[1]=drop }; cb(n) }; _=n.value'
        self.check(body,'unsafe',declarations=NODE)
        prefix=LOCAL+'t:=[2]Op{drop,touch}; '
        self.check(prefix+'#reverse for cb in t { cb(n) }','safe',declarations=NODE)
        self.check(prefix+'for cb in t { cb(n) }','unsafe',declarations=NODE)

    def test_constant_tables_aliases_and_table_arguments(self):
        decl=NODE+'''
Table :: [2]Op
release :: drop
ops :: Table{touch,release}
visit :: proc(t:Table, p:^Node) { for cb in t { cb(p) } }'''
        self.check(LOCAL+'visit(ops,n)', 'safe', declarations=decl)
        self.check(LOCAL+'ops[1](n); _=n.value','unsafe',declarations=decl)
        self.check(LOCAL+'for cb in ops { apply(cb,n) }; _=n.value','unsafe',declarations=decl)

    def test_nil_unselected_selected_and_guarded(self):
        setup=LOCAL+'t:=[2]Op{touch,nil}; '
        self.check(setup+'t[0](n); free(n)','safe',declarations=NODE)
        r=self.check(setup+'t[1](n); free(n)','unsafe',declarations=NODE)
        self.assertIn('nil',r['trace'][-1]['message'])
        self.check(setup+'for cb in t { if cb!=nil { cb(n) } }; free(n)','safe',declarations=NODE)
        r=self.check(LOCAL+'missing: Op; t:=[1]Op{missing}; apply(t[0],n)','unsafe',declarations=NODE)
        self.assertIn('nil',r['trace'][-1]['message'])

    def test_unknown_target_and_unsupported_callback_body(self):
        decl=NODE+'\nmutable: Op = touch'
        r=self.check(LOCAL+'t:=[2]Op{touch,mutable}; t[1](n); free(n)','undetermined',declarations=decl)
        self.assertTrue(any('callback' in s['message'] and 'mutable' in s['message'] for s in r['undetermined']),r)
        decl=NODE+'\nopaque :: proc(n:^Node) { addr:=transmute(uintptr)n; _=addr }'
        r=self.check(LOCAL+'t:=[2]Op{touch,opaque}; for cb in t { cb(n) }; free(n)','undetermined',declarations=decl)
        self.assertTrue(any('opaque' in s.get('call_chain',[]) for s in r['undetermined']),r)
        self.check(LOCAL+'t:=[2]Op{touch,opaque}; t[0](n); free(n)','safe',declarations=decl)

    def test_unknown_index_requires_every_continuing_slot(self):
        decl=NODE+'\npick :: fn(x:int) -> int { x }'
        setup=LOCAL+'i:=pick(0); '
        self.check(setup+'t:=[2]Op{touch,touch}; t[i](n); free(n)','safe',declarations=decl)
        r=self.check(setup+'t:=[2]Op{touch,drop}; t[i](n); _=n.value','undetermined',declarations=decl)
        self.assertTrue(any('unproved' in s['message'] for s in r['undetermined']),r)
        entries=','.join(['touch']*40)
        self.check(setup+f't:=[40]Op{{{entries}}}; t[i](n); free(n)','safe',declarations=decl)
        names=[f'op{k}' for k in range(40)]
        decl+='\n'+'\n'.join(f'{name} :: proc(n:^Node) {{ n.value={k} }}' for k,name in enumerate(names))
        entries=','.join(names)
        r=self.check(setup+f't:=[40]Op{{{entries}}}; t[i](n); free(n)','undetermined',declarations=decl)
        self.assertTrue(any('32 executions' in s['message'] for s in r['undetermined']),r)

    def test_borrow_after_scope_exit_and_effectful_call_arguments(self):
        decl=OPS+'\nplus :: proc(p:^int) -> int { p^ += 1; return p^ }\nsum :: proc(a,b:int) -> int { return a+b }'
        self.check('p:^int; {x:=4; p=&x}; ops:=[1]Op{add}; ops[0](p)','unsafe',declarations=decl)
        self.check('x:=4; if sum(plus(&x),x)==9 { '+TRAP+' }','undetermined',declarations=decl)
        self.check('x:=4; ops:=[1]Op{add}; ops[0](&x)','undetermined',declarations=OPS,flags=['-no-bounds-check'])

    def test_anonymous_entries_and_copying_between_tables(self):
        body=LOCAL+'ops:=[2]Op{proc(n:^Node){ n.value=5 }, proc(n:^Node){ free(n) }}; '
        self.check(body+'ops[1]=ops[0]; ops[1](n); free(n)','safe',declarations=NODE)
        self.check(body+'ops[1](n); ops[0](n)','unsafe',declarations=NODE)

    def test_callback_returned_from_helper_keeps_its_selected_target(self):
        decl = NODE + '\nTable :: [2]Op\nchoose :: proc(t:Table, i:int) -> Op { return t[i] }'
        for slot, expected in [(0,'safe'), (1,'unsafe')]:
            with self.subTest(slot=slot):
                body = LOCAL+f't:=Table{{touch,drop}}; saved:=choose(t,{slot}); t[1]=touch; '
                self.check(body+'saved(n); _=n.value; free(n)', expected, declarations=decl)

    def test_unknown_index_write_keeps_distinct_slot_identities(self):
        decl=NODE+'\npick :: fn(x:int) -> int { x }'
        body=LOCAL+'idx:=pick(1); t:=[2]Op{touch,touch}; t[idx]=drop; t[1](n); _=n.value'
        self.check(body,'undetermined',declarations=decl)

    def test_slice_owners_and_aliases_cross_callback_boundaries(self):
        decl = """Op :: proc(xs:[]int)
release :: proc(xs:[]int) { delete(xs) }
read_one :: proc(xs:[]int) { _=xs[0] }
"""
        for order, expected in [('read_one,release','safe'), ('release,read_one','unsafe')]:
            with self.subTest(order=order):
                body = 'xs:=make([]int,2); alias:=xs[:]; ops:=[2]Op{'+order+'}; '
                self.check(body+'for cb in ops { cb(alias) }',expected,declarations=decl)

    def test_indirect_table_mutation_requires_a_proof_before_reuse(self):
        decl=NODE+'\nTable :: [1]Op\nreplace :: proc(t:^Table) { t^[0]=drop }'
        r=self.check(LOCAL+'t:=Table{touch}; replace(&t); t[0](n); _=n.value',
                     'undetermined',declarations=decl)
        self.assertTrue(r['undetermined'])

    def test_native_iteration_reads_current_table_and_copies_have_value_semantics(self):
        self.source.write_text('package main\nimport "core:fmt"\n'+OPS+'''
main :: proc() {
    x:=0
    ops:=[2]Op{add,add}
    copy:=ops
    first:=ops[0]
    for cb,i in ops { if i==0 { ops[1]=sub }; apply(cb,&x) }
    after:=x
    copy[1](&x)
    first(&x)
    fmt.println(after,x)
}''')
        for flags in ([],['-disable-assert'],base.UNCHECKED):
            with self.subTest(flags=flags):
                run=self.invoke('rust','run',flags)
                self.assertEqual(run.returncode,0,run.stderr)
                self.assertEqual(run.stdout.strip(),'1 5')
