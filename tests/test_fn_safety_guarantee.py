"""Fail-closed fn proof obligations, independent of successful native execution."""
import unittest
import subprocess
import os
from pathlib import Path
from tests import test_fn_safety_flow as flow
from tests import test_rust_compiler as native


class FnSafetyGuaranteeTests(unittest.TestCase):
    setUpClass = classmethod(flow.FnSafetyFlowTests.setUpClass.__func__)
    setUp = flow.FnSafetyFlowTests.setUp
    invoke = flow.FnSafetyFlowTests.invoke
    compare = flow.FnSafetyFlowTests.compare
    check = flow.FnSafetyFlowTests.check
    accepted = flow.FnSafetyFlowTests.accepted
    rejected = flow.FnSafetyFlowTests.rejected

    def test_generic_proof_alternatives_have_stable_emission_order(self):
        self.source.write_text("""package main
size_for :: fn($T: typeid) -> int { size_of(T) }
main :: proc() {
    if size_for(u64) != 8 || size_for(i16) != 2 { panic("size") }
}
""")
        result = self.invoke('rust', 'transpile', flags=['--comptime=required'])
        self.assertEqual(result.returncode, 0, result.stderr)
        source = Path(result.stdout.strip()).read_text()
        self.assertIn('((T==i16))||((T==u64))', source)

    def test_nullable_indirect_calls_trap_only_when_invoked(self):
        self.source.write_text("""package main
import "core:os"
Callback :: fn(x:int)->int
Box :: struct { cb:Callback }
square :: fn(x:int)->int {x*x}
direct :: fn(x:int)->int {square(x)}
guarded :: fn(cb:Callback,x:int)->int {if cb==nil{return 7};cb(x)}
apply :: fn(cb:Callback,x:$T)->int {alias:=cb;alias(x=int(x))}
helper :: proc(b:Box,x:int)->int {return b.cb(x)}
through_helper :: fn(b:Box,x:int)->int {helper(b,x)}
from_result :: fn(factory:fn()->Callback,x:int)->int {factory()(x)}
zero_callback :: fn()->Callback {return nil}
maybe :: fn(cb:Callback,use:bool)->int {if use{return apply(cb,3)};return 7}
main :: proc() {
    cb:Callback
    switch len(os.args) {
    case 1:
        if maybe(cb,false)!=7 || guarded(cb,3)!=7 {panic("unused nil")}
        cb=square
        if maybe(cb,true)!=9 || through_helper({cb},3)!=9 || direct(3)!=9 {panic("non-nil")}
    case 2: _=maybe(cb,true)
    case 3: _=through_helper({cb},3)
    case: _=from_result(zero_callback,3)
    }
}""")
        binary = self.root / ('callbacks.exe' if os.name == 'nt' else 'callbacks')
        flags = ['--comptime=required', '-thread-count:1']
        for config in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(config=config):
                build = self.invoke('rust', 'build', flags=[*flags, *config, '-out:'+str(binary)])
                self.assertEqual(build.returncode, 0, build.stderr)
                for argc in range(4):
                    run = subprocess.run([binary, *(['arg'] * argc)], cwd=self.root,
                                         capture_output=True, text=True, timeout=15)
                    if argc:
                        self.assertNotEqual(run.returncode, 0)
                        self.assertIn('Cannot call a nil fn callback', run.stderr)
                    else:
                        self.assertEqual(run.returncode, 0, run.stderr)
        result = self.invoke('rust', 'transpile', flags=flags)
        self.assertEqual(result.returncode, 0, result.stderr)
        emitted = Path(result.stdout.strip()).read_text()
        self.assertIn('.checked_callback(alias)', emitted)
        self.assertIn('.checked_callback(b.cb)', emitted)
        self.assertNotIn('.checked_callback(cb)', emitted)  # guarded(cb, x)
        self.assertNotIn('.checked_callback(square)', emitted)

    def test_compile_time_callback_guard_and_lazy_nil(self):
        code = """package main
C :: fn(int)->int
square :: fn(x:int)->int{x*x}
maybe :: fn(cb:C,x:int,do_call:bool)->int{if do_call{return cb(x)};return 7}
A :: #run maybe(nil,3,false)
B :: #run maybe(square,3,true)
main :: proc(){if A!=7 || B!=9{panic("compile-time callbacks")}}
"""
        self.compare(code)
        self.source.write_text(code.replace('maybe(nil,3,false)', 'maybe(nil,3,true)'))
        bad = self.invoke('rust', 'build')
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn('Cannot call a nil fn callback', bad.stderr)

    def test_computed_callee_is_captured_once_before_its_arguments(self):
        code = """C :: fn(x:int)->int
square :: fn(x:int)->int{x*x}
pick :: proc(count:^int,cb:C)->C {count^+=1;return cb}
read :: fn(cb:C)->int{n:=0;result:=pick(&n,cb)(n);return 10*n+result}
main :: proc(){if read(square)!=11{panic("callee evaluation order")}}"""
        self.accepted(code, runtime=True)

    def test_callee_effects_precede_argument_reads(self):
        prefix = "C::fn(x:int)->int\nsquare::fn(x:int)->int{x*x}"
        self.rejected("release::proc(row:[]int,cb:C)->C{delete(row);return cb}\n"
                      "f::fn(cb:C)->int{row:=make([]int,1);return release(row,cb)(row[0])}\nmain::proc(){}",
                      prefix=prefix)
        self.accepted("read::proc(row:[]int,cb:C)->C{_=row[0];return cb}\n"
                      "take::proc(row:[]int)->int{v:=row[0];delete(row);return v}\n"
                      "f::fn(cb:C)->int{row:=make([]int,1);row[0]=3;return read(row,cb)(take(row))}\n"
                      "main::proc(){if f(square)!=9{panic(\"target before argument\")}}",
                      prefix=prefix, runtime=True)

    def test_mixed_named_and_opaque_callback_targets_keep_the_full_contract(self):
        prefix = "C::fn(xs:[]int)->int\nignore::fn(xs:[]int)->int{7}"
        for source in ("cb", "factory()"):
            extra = "cb:C" if source == "cb" else "factory:fn()->C"
            body = ("f::fn(flag:bool,"+extra+")->int{target:C=ignore;if flag{target="+source+"};"
                    "row:=make([]int,1);delete(row);return target(row)}")
            with self.subTest(source=source):
                self.rejected(body+"\nmain::proc(){}", prefix=prefix)

    def test_normative_contract_example(self):
        import re
        document=(native.ROOT/'docs/fn-memory-safety.md').read_text()
        examples=re.findall(r'```thor\n(.*?)```',document,re.S)
        self.assertEqual(len(examples),1)
        self.accepted(examples[0]+'\nmain::proc(){if read_copy()!=7{panic("contract")}}',runtime=True)

    def test_parallel_writes_require_distinct_cells_even_with_one_worker(self):
        prefix = 'import "thor:basic"\nset::proc(x:^int){x^=5}'
        code = 'f::fn()->int{v:[2]int;basic.pmap([]^int{&v[0],&v[1]},set,workers=1);v[0]+v[1]}'
        self.accepted(code+'\nmain::proc(){N::#run f();if N!=10 || f()!=10{panic("parallel writes")}}',
                      prefix=prefix, runtime=True)
        for other in ('&v[0]', 'nil'):
            with self.subTest(other=other):
                result, findings = self.check(code.replace('&v[1]', other)+'\nmain::proc(){}', prefix=prefix)
                self.assertEqual(result.returncode, 1, findings)
                self.assertTrue(any('pmap' in str(f) for f in findings), findings)

    def test_parallel_release_requires_distinct_row_owners(self):
        prefix = 'import "thor:basic"\nrelease::proc(row:[]int){delete(row)}'
        setup = 'first:=make([]int,1);second:=make([]int,1);'
        for rows, result in (('first,first', '0'), ('first,second', 'first[0]')):
            with self.subTest(rows=rows, result=result):
                status, findings = self.check('f::fn()->int{'+setup+'jobs:=[2][]int{'+rows+'};'
                                              'basic.pmap(jobs[:],release);return '+result+'}\nmain::proc(){}',
                                              prefix=prefix)
                self.assertEqual(status.returncode, 1, findings)
                message = 'disjoint' if rows == 'first,first' else 'released'
                self.assertTrue(any(message in f['msgs'][0] for f in findings), findings)

    def test_exact_range_order_and_empty_cleanup(self):
        setup = 'a:=make([]int,1);b:=make([]int,1);b[0]=7;rows:=[2][]int{a,b};'
        empty = 'empty:=[0][]int{};for row in empty{delete(row)};'
        for loop, remaining in (('for', 'b'), ('#reverse for', 'a')):
            with self.subTest(loop=loop):
                body = setup + empty + loop + ' row in rows{delete(row);break};'
                code = 'f::fn()->int{'+body+'v:='+remaining+'[0];delete('+remaining+');v}'
                expected = 7 if remaining == 'b' else 0
                self.accepted(code+f'\nmain::proc(){{if f()!={expected}{{panic("range order")}}}}', runtime=True)
                released = 'a' if remaining == 'b' else 'b'
                self.rejected('f::fn()->int{'+body+'return '+released+'[0]}\nmain::proc(){}')

    def test_labelled_transfers_follow_the_named_scope_and_run_its_cleanup(self):
        body = ('total:=0;outer:for i in 0..<2{for j in 0..<1{if i==0{continue outer};'
                'if j==0{break outer}};total+=10};')
        self.accepted('f::fn()->int{row:=make([]int,1);'+body+'v:=row[0]+total;delete(row);v}'
                      '\nmain::proc(){if f()!=0{panic("labelled transfer")}}', runtime=True)
        self.rejected('f::fn()->int{row:=make([]int,1);'
                      'outer:for _ in 0..<1{defer delete(row);switch 1{case:break outer}};'
                      'return row[0]}\nmain::proc(){}')

    def test_or_return_failure_keeps_callee_effects_and_local_cleanup(self):
        prefix = 'read::proc(row:[]int,yes:bool)->(int,bool){delete(row);return 1,yes}'
        code = 'f::fn(yes:bool)->(int,bool){row:=make([]int,1);defer delete(row);v:=read(row,yes) or_return;return v,true}'
        self.rejected(code+'\nmain::proc(){}', prefix=prefix)

    def test_result_default_does_not_own_later_borrowed_assignments(self):
        for function in ('f::fn(xs:[]int)->(row:=[]int{1}){row=xs;return}',
                         'f::fn()->(row:=[]int{1}){local:=[3,4];row=local[:];return}'):
            with self.subTest(function=function):
                result, findings = self.check(function+'\nmain::proc(){}')
                self.assertEqual(result.returncode, 1, findings)
                self.assertTrue(any('borrowed' in e['msgs'][0] for e in findings), findings)

    def test_named_return_observes_deferred_replacement(self):
        bad = ('f::fn()->(out:[]int){row:=make([]int,1);'
               'defer {out=row;delete(row)};return make([]int,2)}')
        self.rejected(bad+'\nmain::proc(){}')
        self.accepted('f::fn()->(out:[]int){defer {out[0]=7};return make([]int,1)}'
                      '\nmain::proc(){v:=f();defer delete(v);if v[0]!=7{panic("named result")}}', runtime=True)

    def test_unchecked_prefix_view_requires_matching_length_proof(self):
        predicate = 'fits::proc(a,b:string)->bool{return len(a)>=len(b)}'
        view = ('view::proc(a,b:string)->string #no_bounds_check {'
                'if fits(a,b){return a[len(b):]};return a}')
        body = 'f::fn(a,b:string)->int{return len(view(a,b))}'
        self.accepted(body+'\nmain::proc(){if f("abc","a")!=2{panic("prefix")}}',
                      prefix=predicate+'\n'+view, runtime=True)
        for wrong in (predicate.replace('>=','<='), predicate.replace('len(a)','len(b)')):
            with self.subTest(predicate=wrong):
                status, findings = self.check(body+'\nmain::proc(){}', prefix=wrong+'\n'+view)
                self.assertEqual(status.returncode, 1, findings)
                self.assertTrue(any('static bounds proof' in e['msgs'][0] for e in findings), findings)

    def test_conditional_helper_store_preserves_original_contents(self):
        prefix = 'replace::proc(p:^[]int,next:[]int,b:bool){if b{p^=next}}'
        self.rejected('f::fn(b:bool)->int{old:=make([]int,1);next:=make([]int,1);'
                      'row:=old;replace(&row,next,b);delete(old);return row[0]}\nmain::proc(){}',
                      prefix=prefix)
        self.accepted('f::fn(b:bool)->int{old:=make([]int,1);next:=make([]int,1);'
                      'row:=old;replace(&row,next,b);n:=row[0];delete(old);delete(next);return n}'
                      '\nmain::proc(){if f(true)!=0||f(false)!=0{panic("conditional store")}}',
                      prefix=prefix, runtime=True)

    def test_fixed_append_helper_keeps_existing_element_owners(self):
        prefix = 'Rows::[dynamic;3][]int\npush::proc(dst:^Rows,row:[]int){append(dst,row)}'
        setup = ('first:=make([]int,1);second:=make([]int,1);rows:Rows;'
                 'push(&rows,first);push(&rows,second);')
        self.rejected('f::fn()->int{'+setup+'delete(first);return rows[0][0]}\nmain::proc(){}',
                      prefix=prefix)
        self.accepted('f::fn()->int{'+setup+'v:=rows[0][0]+rows[1][0];delete(first);delete(second);v}'
                      '\nmain::proc(){if f()!=0{panic("fixed append")}}', prefix=prefix, runtime=True)

    def test_unknown_literal_index_retains_possible_element_owners(self):
        body = 'item:=make([]int,1);other:=make([]int,1);rows:=[][]int{item,other};'
        self.rejected('f::fn(i:int)->int{'+body+'alias:=rows[i];delete(item);alias[0]}\nmain::proc(){}')
        self.rejected('f::fn(i:int)->int{'+body+'rows[i]=other;delete(item);rows[0][0]}\nmain::proc(){}')
        self.accepted('f::fn(i:int)->int{'+body+'n:=rows[i][0];delete(item);delete(other);n}\nmain::proc(){if f(1)!=0{panic("row")}}', runtime=True)

    def test_type_only_extent_queries_preserve_operand_evaluation(self):
        code = '''Deck::[dynamic;4]int
touch::proc(p:^int)->[2]int{p^=9;return {}}
f::fn()->int{x:=3;deck:Deck;a:=len(touch(&x));b:=cap(&deck);return x+a+b}
main::proc(){if f()!=9{panic("constant extent evaluated its operand")}}'''
        self.accepted(code, runtime=True)
        self.rejected('Deck::[dynamic;4]int\ncount::proc(p:^Deck)->int{return len(p)}\nf::fn()->int{p:^Deck;return count(p)}\nmain::proc(){}')

    def test_clear_keeps_fixed_array_views_and_element_owners(self):
        prefix = 'Deck::[dynamic;4][]int\nreset::proc(deck:^Deck){clear(deck)}'
        setup = 'buf:=make([]int,1);deck:Deck;append(&deck,buf);view:=deck[:];reset(&deck);'
        self.accepted('f::fn()->int{'+setup+'value:=len(deck)+view[0][0];delete(buf);return value}\nmain::proc(){if f()!=0{panic("clear")}}',
                      prefix=prefix, runtime=True)
        self.rejected('f::fn()->int{'+setup+'delete(buf);return view[0][0]}\nmain::proc(){}',
                      prefix=prefix)

    def test_procedure_name_has_static_storage_in_checked_helpers(self):
        code = 'label::proc()->string{name:=#procedure;return f"{name}"}\nf::fn()->string{label()}\nmain::proc(){s:=f();defer delete(s);if s!="label"{panic("name")}}'
        self.accepted(code, runtime=True)

    def test_optional_union_projection_preserves_selected_owner(self):
        prefix = 'Choice::union{int,[]int}'
        setup = 'buf:=make([]int,1);tagged:=Choice(buf);row:=tagged.([]int) or_else nil;'
        self.rejected('f::fn()->int{'+setup+'delete(buf);return row[0]}\nmain::proc(){}',
                      prefix=prefix)
        self.accepted('f::fn()->int{'+setup+'n:=row[0];delete(buf);return n}\nmain::proc(){if f()!=0{panic("union")}}',
                      prefix=prefix, runtime=True)

    def test_implicit_union_members_survive_assignment_call_and_return(self):
        prefix = ('Choice::union{int,[]int}\nBox::struct{choice:Choice}\n'
                  'wrap::proc(x:[]int)->Choice{return x}\n'
                  'get::proc(c:Choice)->int{switch row in c{case []int:return row[0];case int:return row;case:return 0}}')
        for use in ('c:Choice;c=row;v:=get(c)', 'v:=get(row)', 'v:=get(wrap(row))',
                    'box:=Box{row};v:=get(box.choice)'):
            with self.subTest(use=use):
                self.accepted('f::fn()->int{row:=make([]int,1);row[0]=7;'+use+';delete(row);return v}'
                              '\nmain::proc(){if f()!=7{panic("union")}}', prefix=prefix, runtime=True)
                self.rejected('f::fn()->int{row:=make([]int,1);delete(row);'+use+';return v}'
                              '\nmain::proc(){}', prefix=prefix)

    def test_copy_retains_reference_and_callback_cells(self):
        for code in (
            'f::fn()->int{x:=make([]int,1);src:=[][]int{x};dst:=make([][]int,1);copy(dst,src);delete(x);return dst[0][0]}',
            'f::fn()->int{src:=[]fn()->int{nil};dst:=make([]fn()->int,1);copy(dst,src);return dst[0]()}',
        ):
            with self.subTest(code=code):
                self.rejected(code+'\nmain::proc(){}')

    def test_exclusive_append_proof_keeps_escaped_views_protected(self):
        self.accepted('build::fn(n:int)->[dynamic]int{a:[dynamic]int;for i in 0..<n{append(&a,i)};return a}\nmain::proc(){a:=build(21);defer delete(a);if len(a)!=21||a[20]!=20{panic("growth")}}', runtime=True)
        self.rejected('f::fn(n:int)->int{a:=make([dynamic]int,1,1);saved:=a[:];for i in 0..<n{append(&a,i)};return saved[0]}\nmain::proc(){}')

    def test_checked_append_preserves_native_overloads_and_capacity(self):
        body = '''a:=make([dynamic]u8,n,n);append(array=&a,arg=u8(1))
    append(&a,"abcd");append(&a,u8(2),u8(3));result:=len(a)+cap(a)+int(a[2]);delete(a);return result'''
        code = ('f::fn(n:i16)->int{'+body+'}\nnative_result::proc(n:i16)->int{'+body+'}\n'
                'main::proc(){if f(1)!=native_result(1){panic("checked append changed native behavior")}}')
        self.accepted(code, runtime=True)
        self.rejected('f::fn()->int{a:=make([dynamic]u8,1,3);v:=a[:];append(&a,"four");return int(v[0])}\nmain::proc(){}')

    def test_single_job_preserves_pointer_and_release_obligations(self):
        prefix = 'import "thor:basic"\nset::proc(x:^int){x^=5}'
        result, findings = self.check('f::fn()->int{p:^int;basic.pmap([]^int{p},set);return 0}\nmain::proc(){}', prefix=prefix)
        self.assertEqual(result.returncode, 1, findings)
        self.assertTrue(any('nil' in str(f) for f in findings), findings)
        prefix = 'import "thor:basic"\ndrop::proc(x:[]int){delete(x)}'
        self.rejected('f::fn()->int{x:=make([]int,1);basic.pmap([][]int{x},drop);x[0]}\nmain::proc(){}', prefix=prefix)

    def test_inferred_and_caller_metadata_parameters_keep_their_types(self):
        code='f::fn(x:=7,expr:>#caller_expression(x),loc:>#caller_location)->int{if loc.line<=0{panic("location")};x+len(expr)}\nA::#run f()\nmain::proc(){if A!=7||f(2)!=3{panic("metadata")}}'
        self.accepted(code,runtime=True)

    def test_interpolation_order_temporary_cleanup_and_owned_results(self):
        self.accepted('f::fn(x:int)->string{f"number {x:03}"}\nmain::proc(){s~:=f(7);if s!="number 007"{panic("format")}}',runtime=True)
        self.rejected('drop::proc(xs:[]int)->int{delete(xs);return 1}\nf::fn()->string{xs:=make([]int,1);return f"{drop(xs)} {xs[0]}"}\nmain::proc(){}')
        self.rejected('borrow::proc(s:string)->string{return s}\nf::fn()->int{s:=borrow(f"temp");len(s)+int(s[0])}\nmain::proc(){}')
        self.accepted('length::fn(s:string)->int{len(s)}\nf::fn()->int{length(f"text")}\nmain::proc(){if f()!=4{panic("temporary")}}',runtime=True)

    def test_comprehensions_preserve_source_and_element_lifetimes(self):
        self.accepted('copy::fn(xs:[]$T)->[]T{[x*x for x in xs if x>0]}\nmain::proc(){A~:=#run copy([]int{2,3});ys~:=copy([]int{2,3});if len(ys)!=2||ys[1]!=9||A[0]!=4{panic("comprehension")}}',runtime=True)
        self.rejected('drop::proc(xs:[]int)->int{delete(xs);return 1}\nf::fn()->[]int{xs:=make([]int,1);return [drop(xs) for x in xs]}\nmain::proc(){}')
        self.rejected('f::fn()->[]int{rows:=make([][]int,1);xs:=make([]int,1);rows[0]=xs;delete(xs);return [row[0] for row in rows]}\nmain::proc(){}')

    def test_nil_entry_branches_are_checked_without_known_call_sites(self):
        self.rejected('f::fn(p:^int)->int{if p==nil{xs:=make([]int,1);delete(xs);return xs[0]};p^}\nmain::proc(){}')
        self.rejected('f::fn(cb:fn(int)->int)->int{if cb==nil{xs:=make([]int,1);delete(xs);return xs[0]};cb(7)}\nmain::proc(){}')
        self.accepted('f::fn(cb:fn()->int)->int{if cb==nil{return 7};cb()}\nmain::proc(){cb:fn()->int;if f(cb)!=7{panic("nil contract")}}',runtime=True)

    def test_generic_scalar_reader_handles_caller_private_types(self):
        code='package main\nimport "lib"\n@(private="file") Box::struct{n:int}\nmain::proc(){if lib.read(Box{7})!=7{panic("reader")}}'
        self.compare(code,files={'lib/read.thor':'package lib\nread::fn(x:$T)->int{x.n}\n'},flags=['--comptime=required','-thread-count:1'])

    def test_generic_proof_import_preserves_the_original_dependency_path(self):
        code='package main\nimport "./types"\nf::fn(x:$T)->int{x.n+1}\nmain::proc(){if f(types.Box{7})!=8{panic("imported type")}}'
        self.compare(code,files={'types/main.thor':'package types\nBox::struct{n:int}\n'},flags=['--comptime=required','-thread-count:1'])

    def test_generic_readers_handle_local_numeric_aliases(self):
        self.compare('package main\nimport "lib"\nmain::proc(){Local::distinct int;x:=Local(7);if lib.id(x)!=x||lib.square(x)!=49{panic("local aliases")}}',files={'lib/read.thor':'package lib\nid::fn(x:$T)->T{x}\nsquare::fn(x:$T)->T{x*x}\n'},flags=['--comptime=required','-thread-count:1'])

    def test_padding_remains_outside_the_logical_value_proof(self):
        self.accepted('Pad::struct{_:rawptr,n:int,_:map[int]int}\nf::fn(a,b:Pad)->Pad{a+b}\nmain::proc(){out:=f(Pad{n=2},Pad{n=3});if out.n!=5{panic("padding")}}',runtime=True)

    def test_expanded_values_keep_nested_aliases_and_padding_rules(self):
        self.rejected('Box::struct{xs:[]int,n:int}\nf::fn()->int{xs:=make([]int,1);box:=Box{xs,7};alias,n:=expand_values(box);delete(xs);alias[0]+n}\nmain::proc(){}')
        self.accepted('Box::struct{xs:[]int,n:int}\nf::fn()->int{xs:=make([]int,1);box:=Box{xs,7};alias,n:=expand_values(box);v:=alias[0]+n;delete(xs);return v}\nmain::proc(){if f()!=7{panic("expansion")}}',runtime=True)

    def test_loop_conditions_are_rechecked_after_body_effects(self):
        self.rejected('''step::proc(xs:[]int)->bool{delete(xs);return true}
f::fn()->int{xs:=make([]int,1);for step(xs){};return 0}
main::proc(){}''')

    def test_range_elements_retain_nested_ownership(self):
        self.rejected('''f::fn()->int{rows:=make([][]int,1);xs:=make([]int,1);rows[0]=xs;delete(xs);for row in rows{_=row[0]};delete(rows);return 0}
main::proc(){}''')
        self.accepted('''f::fn()->int{rows:=make([][]int,1);xs:=make([]int,1);xs[0]=7;rows[0]=xs;v:=0;for row in rows{v+=row[0]};delete(xs);delete(rows);return v}
main::proc(){if f()!=7{panic("range")}}''', runtime=True)

    def test_panic_messages_must_still_be_live(self):
        self.rejected('''f::fn()->int{s:=strings.clone("bad");delete(s);panic(s);return 0}
main::proc(){}''', prefix='import "core:strings"')

    def test_aliased_helper_writes_require_an_ordering_proof(self):
        code='''Box::struct{xs:[]int}
change::proc(p,q:^Box){p.xs=make([]int,1);delete(q.xs)}
f::fn()->int{p:=new(Box);change(p,p);v:=p.xs[0];free(p);return v}
main::proc(){}'''
        result, findings = self.check(code, mode='strict')
        self.assertEqual(result.returncode, 1, findings)
        self.assertTrue(any('effect ordering is unproved' in str(f) for f in findings), findings)

    def test_allocation_overflow_guards_survive_unchecked_builds(self):
        cases = [
            'xs:=make([]u64,n);delete(xs)',
            'xs:=make([dynamic]u64,n);delete(xs)',
            'xs:=make([dynamic]u64,0,n);delete(xs)',
            'xs:=make(#soa[]Row,n);delete(xs)',
            'xs:=make(#soa[dynamic]Row,0,n);delete(xs)',
            'xs:[dynamic]u64;reserve(&xs,n);delete(xs)',
            'xs:[dynamic]u64;resize(&xs,n);delete(xs)',
        ]
        for body in cases:
            code='package main\nRow::struct{a,b:u64}\nf::fn(n:int)->int{'+body+';return 0}\nmain::proc(){_=f(max(int)/size_of(u64)+1)}'
            for flags in ([], ['-disable-assert'], native.UNCHECKED):
                with self.subTest(body=body, flags=flags):
                    self.compare(code, flags=['--fn-safety=strict','--comptime=required','-thread-count:1',*flags], fail='Pure allocation size overflow')

    def test_scratch_rejects_negative_requests_without_assertions(self):
        code='package main\nimport p "thor:pure"\nmain::proc(){s:p.Scratch;p.scratch_init(&s);defer p.scratch_destroy(&s);a:=p.scratch_allocator(&s);_,_=a.procedure(a.data,.Alloc,-1,8,nil,0)}'
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare(code, flags=flags, fail='Pure allocation size overflow')

    def test_zero_sized_new_does_not_imply_a_nonnull_entry(self):
        self.rejected('''Empty::struct{}
drop::proc(p:^Empty,xs:[]int){if p==nil{delete(xs)}}
f::fn()->int{p:=new(Empty);xs:=make([]int,1);drop(p,xs);xs[0]}
main::proc(){}''')

    def test_loop_binding_addresses_end_at_the_loop_scope(self):
        self.rejected('''f::fn()->int{p:=new(int);values:=[1]int{7};for value in values{p=&value};p^}
main::proc(){}''')

    def test_using_calls_cannot_hide_cleanup_effects(self):
        code='''Box::struct{x:int}
drop::proc(xs:[]int)->Box{delete(xs);return {7}}
f::fn()->int{xs:=make([]int,1);using drop(xs);xs[0]}
main::proc(){}'''
        result,findings=self.check(code,mode='strict')
        self.assertEqual(result.returncode,1,findings)
        self.assertTrue(any("'using' can only be applied to an entity" in f['msgs'][0]
                            or f.get('code','').startswith('thor/fn-safety') for f in findings), findings)
        self.rejected(code.replace('using drop(xs)', 'box:=drop(xs);using box'))

    def test_generic_native_inference_cannot_bypass_the_proof_inventory(self):
        code='''pick::fn(x:$T)->int{when T==int{return x}else{xs:=make([]int,1);delete(xs);return xs[0]}}
wrapper::proc(x:$T)->int{return pick(x)}
main::proc(){_=pick(1);_=wrapper("bad")}'''
        self.source.write_text('package main\n'+code)
        result=self.invoke('rust','check',flags=['--fn-safety=strict','--comptime=required','-thread-count:1'])
        self.assertNotEqual(result.returncode,0,result.stderr)
        self.assertIn('fn safety:',result.stderr)

    def test_native_instantiations_cannot_execute_unproved_generic_bodies(self):
        code='''package main
pick::fn(x:$T)->int{when T==int{return x}else{xs:=make([]int,1);delete(xs);return xs[0]}}
main::proc(){_=pick(1)}'''
        self.source.write_text(code)
        result=self.invoke('rust','transpile',flags=['--fn-safety=strict','--comptime=required'])
        self.assertEqual(result.returncode,0,result.stderr)
        generated=Path(result.stdout.strip())
        text=generated.read_text()
        self.assertIn('fn_safety_instance_',text)
        generated.write_text(text+'\ntrigger_unchecked_instantiation::proc(){_=pick("bad")}\n')
        # This check deliberately runs the backend without another Thor source
        # analysis, simulating a specialization introduced by native inference.
        from tests.oracles.frontend import frontend_binary
        _,executable=frontend_binary('odin')
        result=subprocess.run([str(executable),'check',str(generated.parent),'-thread-count:1',
            '-collection:thor='+str(native.ROOT/'runtime'),
            '-collection:__thor_runtime='+str(native.ROOT/'runtime')],capture_output=True,text=True,timeout=60)
        self.assertNotEqual(result.returncode,0,result.stderr)
        self.assertIn('fn_safety_instance_',result.stderr)

    def test_global_unchecked_flag_is_an_explicit_guarantee_opt_out(self):
        code = '''package main
import "core:os"
at :: fn(xs: []int, i: int) -> int #bounds_check { xs[i] }
main :: proc() {
    xs := [19]
    if at(xs[:], len(os.args)-1) != 19 { panic("wrong result") }
}
'''
        self.source.write_text(code)
        program = str(self.root/('index-test.exe' if os.name == 'nt' else 'index-test'))
        for flags in ([], ['-disable-assert'], ['-no-bounds-check']):
            with self.subTest(flags=flags):
                build = self.invoke('rust', 'build', flags=['--comptime=required', *flags,
                                                          '-out:'+program])
                self.assertEqual(build.returncode, 0, build.stderr)
                run = subprocess.run([program], cwd=self.root, capture_output=True)
                self.assertEqual(run.returncode, 0, run.stderr)
                if '-no-bounds-check' not in flags:
                    past_end = subprocess.run([program, 'past-end'], cwd=self.root,
                                              text=True, capture_output=True)
                    self.assertNotEqual(past_end.returncode, 0)
                    self.assertIn('bounds', past_end.stderr.lower())

    def test_pointer_to_container_reads_and_writes_follow_the_payload_owner(self):
        for kind in ('[]int','[dynamic]int'):
            with self.subTest(kind=kind):
                self.rejected('f::fn()->int{xs:=make('+kind+',1);p:^'+kind+'=new_clone(xs);delete(xs);v:=p[0];free(p);return v}\nmain::proc(){}')
                self.rejected('f::fn()->int{xs:=make('+kind+',1);p:^'+kind+'=new_clone(xs);delete(xs);p[0]=7;free(p);return 0}\nmain::proc(){}')
                self.accepted('f::fn()->int{xs:=make('+kind+',1);p:=new_clone(xs);p[0]=7;v:=p[0];delete(xs);free(p);return v}\nmain::proc(){if f()!=7{panic("pointer header")}}',runtime=True)

    def test_uninstantiated_templates_have_no_executable_unproved_body(self):
        code='''unused::fn(x:$T)->int{xs:=make([]int,1);delete(xs);return xs[0]}
main::proc(){}'''
        result,findings=self.check(code,mode='strict')
        self.assertEqual(result.returncode,0,findings)
        self.assertEqual(findings,[])
        result,findings=self.check(code.replace('main::proc(){}','main::proc(){_=unused(1)}'),mode='strict')
        self.assertEqual(result.returncode,1,findings)

    def test_reference_ranges_preserve_backing_and_header_lifetimes(self):
        for kind in ('[]int', '[dynamic]int'):
            with self.subTest(kind=kind):
                self.rejected('f::fn()->int{xs:=make('+kind+',1);for &v in xs{delete(xs);return v};0}\nmain::proc(){}')
                self.rejected('f::fn()->int{xs:=make('+kind+',1);p:^'+kind+'=new_clone(xs);delete(xs);for v in p{_=v};free(p);0}\nmain::proc(){}')
        self.accepted('f::fn()->int{xs:=make([]int,1);for &v in xs{v=7};n:=xs[0];delete(xs);return n}\nmain::proc(){if f()!=7{panic("reference range")}}',runtime=True)
        self.rejected('f::fn()->int{rows:=make([][]int,1);xs:=make([]int,1);delete(xs);for &row in rows{row=xs};rows[0][0]}\nmain::proc(){}')

    def test_deferred_returns_keep_scalar_copies_and_validate_backing(self):
        # The scalar return is evaluated before cleanup and remains valid.
        self.accepted('drop::proc(xs:[]int)->int{delete(xs);return 0}\nf::fn()->int{xs:=make([]int,1);defer drop(xs);return xs[0]}\nmain::proc(){if f()!=0{panic("deferred scalar")}}',runtime=True)
        self.rejected('drop::proc(xs:[]int)->int{delete(xs);return 0}\nf::fn()->[]int{xs:=make([]int,1);defer drop(xs);return xs}\nmain::proc(){}')

    def test_compile_switch_declarations_keep_types_and_owners(self):
        safe='f::fn()->int{#switch 2{case 1:xs:=7;case 2:xs:=make([]int,1);defer delete(xs)};xs[0]}\nmain::proc(){if f()!=0{panic("selected scope")}}'
        self.accepted(safe,runtime=True)
        self.rejected(safe.replace('defer delete(xs)','delete(xs)'))

    def test_compile_time_declarations_have_the_enclosing_storage_scope(self):
        self.rejected('f::fn()->int{p:^int;{#switch 2{case 2:x:=7;p=&x}};p^}\nmain::proc(){}')
        self.accepted('f::fn()->int{p:^int;#switch 2{case 2:x:=7;p=&x};p^}\nmain::proc(){if f()!=7{panic("selected local")}}',runtime=True)

    def test_checked_run_cannot_reuse_a_relaxed_cache_entry(self):
        import json
        import tempfile
        code='package main\nf::fn()->int{r:struct{n:int};p:=&r.n;return p^}\nVALUE::#run f()\nmain::proc(){if VALUE!=0{panic("cache")}}'
        self.source.write_text(code)
        with tempfile.TemporaryDirectory(prefix='thor-fn-policy-cache-') as cache:
            for flags in (['--fn-safety=off','-no-bounds-check'], []):
                result=self.invoke('rust','build',flags=['--cache-dir',cache,'-thread-count:1','-json-errors',*flags])
                if flags:
                    self.assertEqual(result.returncode,0,result.stderr)
                else:
                    self.assertEqual(result.returncode,1,result.stderr)
                    packet=json.loads(result.stderr)
                    self.assertTrue(any(d.get('code')=='thor/fn-safety-unverified' for d in packet['errors']),packet)


if __name__ == '__main__':
    unittest.main()
