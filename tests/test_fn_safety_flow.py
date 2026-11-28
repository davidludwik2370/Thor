"""Switch edges, shared heap cells and bounded recursive safety summaries."""
import json
import unittest
from tests import test_fn_safety as base
from tests import test_rust_compiler as native


class FnSafetyFlowTests(unittest.TestCase):
    setUpClass=classmethod(base.FnSafetyTests.setUpClass.__func__)
    setUp=base.FnSafetyTests.setUp
    invoke=base.FnSafetyTests.invoke
    compare=base.FnSafetyTests.compare
    check=base.FnSafetyTests.check

    def accepted(self,code,*,runtime=False,prefix=''):
        result,findings=self.check(code,mode='strict',prefix=prefix)
        self.assertEqual(result.returncode,0,findings)
        self.assertEqual(findings,[])
        if runtime:
            for flags in ([],['-disable-assert'],native.UNCHECKED):
                self.compare('package main\n'+prefix+'\n'+code,flags=['--fn-safety=prototype','--comptime=required',*flags])

    def rejected(self,code,*,prefix=''):
        result,findings=self.check(code,prefix=prefix)
        self.assertEqual(result.returncode,1,findings)
        self.assertTrue(any(f.get('code')=='thor/fn-safety' for f in findings),findings)

    def test_switch_values_relational_ranges_and_multiple_results(self):
        code='''classify::fn(x:int)->int{switch x{case <10:0;case 10..<20:1;case:2}}
pair::fn(x:int)->(int,int){return switch x{case 0:2,3;case:4,5}}
main::proc(){a,b:=pair(0);if classify(8)!=0||classify(15)!=1||classify(50)!=2||a+b!=5{panic("switch")}}'''
        self.accepted(code,runtime=True)

    def test_switch_statement_release_and_fallthrough_edges(self):
        bad='''f::fn(n:int)->int{xs:=make([]int,1);switch n{case 0:delete(xs);case:};xs[0]}
main::proc(){}'''
        self.rejected(bad)
        self.rejected('''f::fn(n:int)->int{xs:=make([]int,1);switch n{case 0:delete(xs);fallthrough;case: return xs[0]};return 0}
main::proc(){}''')
        self.accepted('''f::fn(n:int)->int{xs:=make([]int,1);switch n{case 0:delete(xs);return 1;case:};v:=xs[0];delete(xs);return v}
main::proc(){if f(0)!=1||f(2)!=0{panic("early")}}''',runtime=True)

    def test_switch_default_and_untested_matches_are_not_executed(self):
        code='''drop::proc(xs:[]int)->int{delete(xs);return 2}
f::fn()->int{xs:=make([]int,1);switch 1{case:delete(xs);case 1:case drop(xs):};v:=xs[0];delete(xs);return v}
main::proc(){if f()!=0{panic("selection")}}'''
        self.accepted(code,runtime=True)

    def test_switch_expression_owners_and_callbacks(self):
        code='''square::fn(x:int)->int{x*x}
triple::fn(x:int)->int{x*3}
choose::fn(n:int)->[]int{return switch n{case 0:make([]int,2);case:make([]int,3)}}
f::fn(n:int)->int{cb:=switch n{case 0:square;case:triple};rows:=choose(n);v:=cb(len(rows));delete(rows);return v}
main::proc(){if f(0)!=4||f(1)!=9{panic("owner callback")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('case:triple','case:nil'))

    def test_compile_switch_generic_selection_and_run(self):
        code='''choose::fn(xs:[]$T)->T{return #switch T{case int:xs[0];case:xs[1]}}
VALUE::#run choose([]int{7})
main::proc(){if VALUE!=7{panic("compile switch")}}'''
        self.accepted(code,runtime=True)

    def test_heap_slice_header_copies_share_element_updates(self):
        code='''f::fn()->int{rows:=make([][]int,1);alias:=rows;xs:=make([]int,1);alias[0]=xs;v:=rows[0][0];delete(rows[0]);delete(rows);return v}
main::proc(){if f()!=0{panic("heap")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('v:=rows[0][0];delete(rows[0])','delete(xs);v:=rows[0][0]'))

    def test_heap_distinct_indices_and_rebased_views(self):
        code='''f::fn()->int{rows:=make([][]int,2);a:=make([]int,1);b:=make([]int,1);rows[0]=a;rows[1]=b;view:=rows[1:];delete(a);v:=view[0][0];delete(b);delete(rows);return v}
main::proc(){if f()!=0{panic("indices")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('delete(a);v:=view[0][0]','delete(b);v:=view[0][0]'))

    def test_inline_array_and_record_copies_do_not_share_fields(self):
        code='''Box::struct{rows:[]int}
f::fn()->int{a:=make([]int,1);b:=make([]int,1);first:=[1]Box{{a}};second:=first;second[0].rows=b;delete(a);v:=second[0].rows[0];delete(b);return v}
main::proc(){if f()!=0{panic("inline copy")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('v:=second[0].rows[0]','v:=first[0].rows[0]'))

    def test_pointer_record_aliases_and_callback_fields(self):
        code='''Box::struct{rows:[]int,cb:fn(int)->int}
square::fn(x:int)->int{x*x}
f::fn()->int{p:=new(Box);q:=p;xs:=make([]int,1);q.rows=xs;p.cb=square;v:=q.cb(len(p.rows));delete(xs);free(p);return v}
main::proc(){if f()!=1{panic("pointer")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('v:=q.cb(len(p.rows))','p.cb=nil;v:=q.cb(len(p.rows))'))
        self.rejected(code.replace('v:=q.cb(len(p.rows));delete(xs)','delete(xs);v:=p.rows[0]'))

    def test_field_sensitive_helper_reads_releases_and_writes(self):
        code='''Box::struct{a,b:[]int}
peek::proc(box:Box)->int{return box.b[0]}
put::proc(rows:[][]int,xs:[]int){rows[0]=xs}
f::fn()->int{a:=make([]int,1);b:=make([]int,1);box:=Box{a,b};delete(a);rows:=make([][]int,1);put(rows,b);v:=peek(box)+rows[0][0];delete(b);delete(rows);return v}
main::proc(){if f()!=0{panic("helper")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('v:=peek(box)+rows[0][0];delete(b)','delete(b);v:=peek(box)+rows[0][0]'))

    def test_direct_mutual_and_generic_scalar_recursion(self):
        code='''sum::fn(xs:[]$T,n:int)->T{if n==0{return 0};xs[n-1]+sum(xs,n-1)}
even::fn(n:int)->bool{if n==0{return true};odd(n-1)}
odd::fn(n:int)->bool{if n==0{return false};even(n-1)}
Alias::sum
VALUE::#run Alias([]int{1,2,3},3)
main::proc(){xs:=[1,2,3];if VALUE!=6||sum(xs[:],3)!=6||!even(8)||odd(8){panic("recursion")}}'''
        self.accepted(code,runtime=True)

    def test_recursive_owned_results_and_release_effects(self):
        code='''copy::fn(n:int)->[]int{if n==0{return make([]int,2)};copy(n-1)}
f::fn()->int{xs:=copy(3);v:=xs[0];delete(xs);return v}
main::proc(){if f()!=0{panic("recursive owned")}}'''
        self.accepted(code,runtime=True)
        self.rejected('''drop::proc(xs:[]int,n:int){if n==0{delete(xs);return};drop(xs,n-1)}
f::fn()->int{xs:=make([]int,1);drop(xs,3);xs[0]}
main::proc(){}''')

    def test_recursive_proof_cannot_hide_a_deep_release(self):
        self.rejected('''deep::fn(n:int)->int{if n>0{return deep(n-1)};xs:=make([]int,1);delete(xs);xs[0]}
main::proc(){}''')

    def test_compile_switch_declarations_keep_enclosing_scope(self):
        code='''f::fn()->int{#switch 2{case 1:missing();case 2:xs:=make([]int,1);defer delete(xs);case:missing()};xs[0]}
main::proc(){if f()!=0{panic("compile scope")}}'''
        self.accepted(code,runtime=True)

    def test_inline_array_access_reads_only_the_selected_element(self):
        code='''f::fn()->int{a:=make([]int,1);b:=make([]int,1);rows:=[2][]int{a,b};delete(a);v:=rows[1][0];delete(b);return v}
main::proc(){if f()!=0{panic("selected element")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('rows[1][0]','rows[0][0]'))

    def test_local_pointer_nil_guards_and_freed_headers(self):
        self.rejected('f::fn()->int{p:^int;p^}\nmain::proc(){}')
        self.accepted('f::fn()->int{p:^int;if p!=nil{return p^};return 3}\nmain::proc(){if f()!=3{panic("nil")}}',runtime=True)
        self.rejected('f::fn()->int{p:=new([dynamic]int);free(p);len(p)}\nmain::proc(){}')

    def test_unevaluated_type_queries_do_not_release_storage(self):
        code='''drop::proc(xs:[]int)->int{delete(xs);return 0}
f::fn()->int{xs:=make([]int,1);_=size_of(drop(xs));v:=xs[0];delete(xs);return v}
main::proc(){if f()!=0{panic("query")}}'''
        self.accepted(code,runtime=True)

    def test_unknown_indices_preserve_possible_aliases_and_nil_callbacks(self):
        self.rejected('''f::fn(i:int)->int{rows:=make([][]int,2);xs:=make([]int,1);rows[0]=xs;delete(xs);rows[i][0]}
main::proc(){}''')
        self.rejected('''f::fn(i:int)->int{rows:=make([][]int,2);xs:=make([]int,1);ys:=make([]int,1);rows[0]=xs;rows[i]=ys;delete(xs);rows[0][0]}
main::proc(){}''')
        self.rejected('''square::fn(x:int)->int{x*x}
f::fn(i:int)->int{callbacks:=make([]fn(int)->int,2);callbacks[i]=square;callbacks[0](3)}
main::proc(){}''')

    def test_helper_releases_only_the_selected_record_field(self):
        code='''Box::struct{a,b:[]int}
drop::proc(box:Box){delete(box.a)}
pick::proc(box:Box)->[]int{return box.b}
f::fn()->int{a:=make([]int,1);b:=make([]int,1);box:=Box{a,b};drop(box);chosen:=pick(box);v:=chosen[0];delete(b);return v}
main::proc(){if f()!=0{panic("field effects")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('return box.b','return box.a'))

    def test_pointer_helper_stores_and_stack_return_rejection(self):
        code='''Box::struct{rows:[]int}
put::proc(p:^Box,xs:[]int){p.rows=xs}
f::fn()->int{p:=new(Box);xs:=make([]int,1);put(p,xs);v:=p.rows[0];delete(xs);free(p);return v}
main::proc(){if f()!=0{panic("pointer helper")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('v:=p.rows[0];delete(xs)','delete(xs);v:=p.rows[0]'))
        self.rejected('''escape::proc()->^int{x:=3;return &x}
f::fn()->int{escape()^}
main::proc(){}''')

    def test_recursive_callbacks_and_deferred_results(self):
        code='''invoke::fn(n:int,cb:fn(int)->int)->int{cb(n)}
count::fn(n:int)->int{if n==0{return 1};invoke(n-1,count)+1}
VALUE::#run count(4)
main::proc(){if VALUE!=5||count(3)!=4{panic("recursive callback")}}'''
        self.accepted(code,runtime=True)
        self.rejected('''f::fn(n:int)->[]int{if n>0{return f(n-1)};xs:=make([]int,1);defer delete(xs);return xs}
main::proc(){}''')

    def test_type_switch_reference_variants_keep_borrowed_identity(self):
        code='''Choice::union{[]int,int}
read::fn(value:Choice)->int{switch item in value{case []int:return item[0];case int:return item;case:return 0}}
f::fn()->int{xs:=make([]int,1);choice:=Choice(xs);v:=read(choice);delete(xs);return v}
main::proc(){if f()!=0||read(Choice(3))!=3{panic("type switch")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('v:=read(choice);delete(xs)','delete(xs);v:=read(choice)'))

    def test_helper_argument_aliases_preserve_release_read_order(self):
        self.rejected('''use::proc(a,b:[]int)->int{delete(a);return b[0]}
f::fn()->int{xs:=make([]int,1);use(xs,xs)}
main::proc(){}''')
        code='''use::proc(a,b:[]int)->int{v:=b[0];delete(a);return v}
f::fn()->int{xs:=make([]int,1);use(xs,xs)}
main::proc(){if f()!=0{panic("ordered aliases")}}'''
        self.accepted(code,runtime=True)

    def test_helper_stored_dangling_values_do_not_become_fresh_live_owners(self):
        self.rejected('''put::proc(rows:[][]int){xs:=make([]int,1);rows[0]=xs;delete(xs)}
f::fn()->int{rows:=make([][]int,1);put(rows);rows[0][0]}
main::proc(){}''')

    def test_helper_returns_the_pre_call_alias_after_replacement(self):
        code='''exchange::proc(rows:[][]int)->[]int{old:=rows[0];rows[0]=make([]int,2);return old}
f::fn()->int{rows:=make([][]int,1);xs:=make([]int,1);rows[0]=xs;old:=exchange(rows);delete(old);v:=rows[0][0];delete(rows[0]);delete(rows);return v}
main::proc(){if f()!=0{panic("pre-call alias")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('delete(old);v:=rows[0][0]','delete(xs);v:=old[0]'))

    def test_recursive_heap_run_cache_is_rechecked_before_execution(self):
        code='''put::proc(rows:[][]int){xs:=make([]int,1);rows[0]=xs}
compute::fn(n:int)->int{if n>0{return compute(n-1)};rows:=make([][]int,1);put(rows);v:=rows[0][0];delete(rows[0]);delete(rows);return v}
VALUE::#run compute(2)
main::proc(){if VALUE!=0{panic("cached heap")}}'''
        for _ in range(2):
            result,findings=self.check(code,mode='strict',command='build')
            self.assertEqual(result.returncode,0,findings)
        bad=code.replace('rows[0]=xs}','rows[0]=xs;delete(xs)}')
        result,findings=self.check(bad,command='build')
        self.assertEqual(result.returncode,1,findings)
        self.assertTrue(any(f.get('code')=='thor/fn-safety' for f in findings),findings)

    def test_recursive_specialization_depth_budget_stays_explicit(self):
        code='\n'.join(f'f{i}::fn(n:int)->int{{if n==0{{return 0}};f{(i+1)%80}(n-1)}}' for i in range(80))+'\nmain::proc(){}'
        result,findings=self.check(code,mode='strict')
        self.assertEqual(result.returncode,1,findings)
        self.assertTrue(any('budget' in str(f) or 'converge' in str(f) for f in findings),findings)

    def test_weak_element_and_field_stores_preserve_liveness(self):
        self.rejected('''f::fn(i:int)->int{rows:=make([][]int,2);xs:=make([]int,1);rows[i]=xs;delete(xs);rows[0][0]}
main::proc(){}''')
        self.rejected('''Box::struct{rows:[]int}
f::fn(i:int)->int{boxes:=make([]Box,2);xs:=make([]int,1);boxes[i].rows=xs;delete(xs);boxes[0].rows[0]}
main::proc(){}''')

    def test_nil_guard_reads_a_weakly_initialized_callback_element(self):
        code='''square::fn(x:int)->int{x*x}
f::fn(i:int)->int{callbacks:=make([]fn(int)->int,2);callbacks[i]=square;if callbacks[0]!=nil{v:=callbacks[0](3);delete(callbacks);return v};delete(callbacks);return 0}
main::proc(){if f(0)!=9||f(1)!=0{panic("guarded element")}}'''
        self.accepted(code,runtime=True)
        bad='''use::fn(xs:[]int)->int{xs[0]}
f::fn(i:int)->int{callbacks:=make([]fn([]int)->int,2);callbacks[i]=use;xs:=make([]int,1);delete(xs);if callbacks[0]!=nil{return callbacks[0](xs)};return 0}
main::proc(){}'''
        self.rejected(bad)
        fields='''Box::struct{cb:fn(int)->int}
square::fn(x:int)->int{x*x}
f::fn(i:int)->int{boxes:=make([]Box,2);boxes[i].cb=square;if boxes[0].cb!=nil{v:=boxes[0].cb(3);delete(boxes);return v};delete(boxes);return 0}
main::proc(){if f(0)!=9||f(1)!=0{panic("guarded field")}}'''
        self.accepted(fields,runtime=True)

    def test_flow_checks_preserve_native_source(self):
        from pathlib import Path
        code='''package main
read::fn(xs:[]int,n:int)->int{if n==0{return xs[0]};read(xs,n-1)}
f::fn(n:int)->int{rows:=make([][]int,1);xs:=make([]int,1);rows[0]=xs;v:=switch n{case <0:read(rows[0],1);case:read(rows[0],2)};delete(xs);delete(rows);return v}
main::proc(){_=f(3)}'''
        self.source.write_text(code)
        emitted=[]
        for mode in ('off','strict'):
            result=self.invoke('rust','transpile',flags=['--fn-safety='+mode,'--comptime=required'])
            self.assertEqual(result.returncode,0,result.stderr)
            emitted.append(Path(result.stdout.strip()).read_text())
        self.assertEqual(emitted[0],emitted[1])

    def test_nested_fn_cannot_pass_a_nil_callback_to_a_required_contract(self):
        self.rejected('''apply::fn(cb:fn(int)->int)->int{cb(3)}
f::fn()->int{cb:fn(int)->int;apply(cb)}
main::proc(){}''')
        self.rejected('''identity::proc(cb:fn(int)->int)->fn(int)->int{return cb}
f::fn()->int{cb:fn(int)->int;forwarded:=identity(cb);forwarded(3)}
main::proc(){}''')
        code='''call::fn(cb:fn(int)->int)->int{cb(3)}
square::fn(x:int)->int{x*x}
f::fn()->int{call(square)}
main::proc(){if f()!=9{panic("callback precondition")}}'''
        self.accepted(code,runtime=True)

    def test_callback_identity_can_forward_nil_to_a_guard(self):
        code='''identity::proc(cb:fn(int)->int)->fn(int)->int{return cb}
f::fn()->int{cb:fn(int)->int;forwarded:=identity(cb);if forwarded!=nil{return forwarded(3)};return 4}
main::proc(){if f()!=4{panic("forwarded nil")}}'''
        self.accepted(code,runtime=True)

    def test_variadic_reference_arguments_keep_their_element_owners(self):
        self.rejected('''drop::proc(rows:..[]int){delete(rows[0])}
f::fn()->int{xs:=make([]int,1);drop(xs);xs[0]}
main::proc(){}''')
        code='''read::fn(rows:..[]int)->int{rows[0][0]+rows[1][0]}
f::fn()->int{xs:=make([]int,1);ys:=make([]int,1);v:=read(xs,ys);delete(xs);delete(ys);return v}
main::proc(){if f()!=0{panic("variadic refs")}}'''
        self.accepted(code,runtime=True)

    def test_borrowed_literal_storage_is_tracked_across_helpers(self):
        self.rejected('''escape::proc()->[]int{xs:=[]int{1,2};alias:=xs;return alias}
f::fn()->int{escape()[0]}
main::proc(){}''')
        code='''head::fn(xs:[]int)->int{xs[0]}
f::fn()->int{head([]int{3,4})}
main::proc(){if f()!=3{panic("literal borrow")}}'''
        self.accepted(code,runtime=True)

    def test_pointer_dereference_preconditions_reach_callers(self):
        self.rejected('''read::proc(p:^int)->int{return p^}
f::fn()->int{p:^int;read(p)}
main::proc(){}''')
        code='''read::proc(p:^int)->int{return p^}
f::fn()->int{p:=new(int);p^=3;v:=read(p);free(p);return v}
main::proc(){if f()!=3{panic("nonnull pointer")}}'''
        self.accepted(code,runtime=True)
        guarded='''read::proc(p:^int)->int{if p==nil{return 0};return p^}
f::fn()->int{p:^int;read(p)}
main::proc(){}'''
        result,findings=self.check(guarded,mode='strict')
        self.assertEqual(result.returncode,1,findings)
        self.assertTrue(any('nil path' in str(f) for f in findings),findings)

    def test_compile_time_enum_cases_keep_the_selector_context(self):
        code='''Kind::enum{first=-2,second=5}
Alias::Kind
choose::fn($kind:Alias)->int{return #switch kind{case <.second:7;case .second:9;case:0}}
A::#run choose(.first)
B::#run choose(.second)
main::proc(){if A!=7||B!=9{panic("enum cases")}}'''
        self.accepted(code,runtime=True)

    def test_unmodeled_big_storage_cannot_silently_pass_strict(self):
        for code in [
            'f::fn()->int{value:=Integer(3);delete(value);return 0}\nmain::proc(){}',
            'Box::struct{value:Integer}\nf::fn()->int{box:=Box{3};delete(box.value);return 0}\nmain::proc(){}',
            'f::fn()->int{values:=[1]Integer{3};delete(values[0]);return 0}\nmain::proc(){}',
        ]:
            with self.subTest(code=code):
                result,findings=self.check(code,mode='off')
                self.assertEqual(result.returncode,0,findings)
                result,findings=self.check(code,mode='strict')
                self.assertEqual(result.returncode,1,findings)
                self.assertTrue(any('big-number' in str(f) for f in findings),findings)
        self.rejected('''put::proc(rows:[]^int){value:=7;rows[0]=&value}
f::fn()->int{rows:=make([]^int,1);put(rows);rows[0]^}
main::proc(){}''')
        self.rejected('''a::fn(n:int)->int{if n==0{return 0};b(n-1)}
b::fn(n:int)->int{xs:=make([]int,1);delete(xs);if n==0{return xs[0]};a(n-1)}
main::proc(){}''')


if __name__=='__main__':unittest.main()
