"""Fast fn contracts: managed numbers, relocation, graphs and entry nullability."""
from pathlib import Path
import unittest
from tests import test_fn_safety_flow as flow

class FnSafetyContractTests(unittest.TestCase):
    setUpClass=classmethod(flow.FnSafetyFlowTests.setUpClass.__func__)
    setUp=flow.FnSafetyFlowTests.setUp
    invoke=flow.FnSafetyFlowTests.invoke
    compare=flow.FnSafetyFlowTests.compare
    check=flow.FnSafetyFlowTests.check
    accepted=flow.FnSafetyFlowTests.accepted
    rejected=flow.FnSafetyFlowTests.rejected

    def test_big_number_value_copies_operators_and_reset(self):
        code='''Alias::Integer
Box::struct{value:Alias}
identity::fn(x:$T)->T{big.clone(x)}
f::fn()->int{a:=Integer(3);b:=a;delete(a);delete(a);b+=2;c:=identity(b*b);q:=Rational(c,2);n:=q.numerator;d:=q.denominator;ok:=n==25&&d==2;delete(b);delete(c);delete(q);delete(n);delete(d);if ok{return 7};return 0}
A::#run f()
main::proc(){if A!=7||f()!=7{panic("big copies")}}'''
        self.accepted(code,runtime=True,prefix='import "thor:big"')

    def test_big_aggregate_copies_keep_shallow_aliases(self):
        self.rejected('''Box::struct{value:Integer}
f::fn()->int{a:=Box{3};b:=a;delete(a.value);if b.value==0{return 1};return 0}
main::proc(){}''')
        self.accepted('''Box::struct{value:Integer}
f::fn()->int{a:=Box{3};b:=a.value;delete(a.value);ok:=b==3;delete(b);if ok{return 3};return 0}
main::proc(){if f()!=3{panic("field copy")}}''',runtime=True)
        self.accepted('''f::fn()->int{xs:=[1]Integer{3};b:=xs[0];delete(xs[0]);ok:=b==3;delete(b);if ok{return 3};return 0}
main::proc(){if f()!=3{panic("element copy")}}''',runtime=True)

    def test_dynamic_growth_retargets_only_the_mutated_header(self):
        self.accepted('''f::fn()->int{xs:[dynamic]int;append(&xs,3);append(&xs,4);v:=xs[0]+xs[1];delete(xs);return v}
A::#run f()
main::proc(){if A!=7||f()!=7{panic("growth")}}''',runtime=True)
        self.rejected('''f::fn()->int{xs:=make([dynamic]int,1);view:=xs[:];reserve(&xs,100);view[0]}
main::proc(){}''')
        self.rejected('''f::fn()->int{xs:=make([dynamic]int,1);alias:=xs;reserve(&xs,100);delete(alias);0}
main::proc(){}''')

    def test_recursive_temporary_ranges_and_packed_appends(self):
        code = '''gather :: fn(n: int) -> (out: [dynamic]int) {
    branch :: fn(depth: int) -> (out: [dynamic]int) {
        if depth == 0 { append(&out, 1); return }
        for i in 0..<depth {
            for value in branch(depth-1) { append(&out, value+i) }
        }
        return
    }
    for i in 0..<n { append(&out, ..branch(i)[:]) }
    return
}
check_rows :: proc() {
    xs := gather(4)
    defer delete(xs)
    expected := [?]int{1,1,1,2,1,2,2,3,3,4}
    if len(xs) != len(expected) { panic("length") }
    for value, i in xs { if value != expected[i] { panic("element") } }
}
main :: proc() {
    backing := context.allocator
    tracker: mem.Tracking_Allocator
    mem.tracking_allocator_init(&tracker, backing, backing)
    defer mem.tracking_allocator_destroy(&tracker)
    context.allocator = mem.tracking_allocator(&tracker)
    check_rows()
    context.allocator = backing
    if tracker.total_allocation_count == 0 || len(tracker.allocation_map) != 0 ||
       len(tracker.bad_free_array) != 0 { panic("temporary cleanup") }
}'''
        self.accepted(code, runtime=True, prefix='import "core:mem"')
        result, findings = self.check(code, command='vet', prefix='import "core:mem"')
        self.assertEqual(result.returncode, 0, findings)

    def test_repeated_flat_callback_results_used_only_for_copies(self):
        self.accepted('''pair :: fn(n: int) -> []int {
    xs := make([]int, 2); xs[0] = n; xs[1] = 10; return xs
}
sum :: fn(n: int, next: fn(int)->[]int) -> int {
    total := 0
    for i in 0..<n {
        for v in (next(i))[0:] { total += v }
    }
    return total
}
TOTAL :: #run sum(3, pair)
main :: proc(){ if TOTAL != 33 || sum(3, pair) != 33 { panic("callback") } }''', runtime=True)

    def test_fixed_append_copies_a_fresh_flat_result(self):
        self.accepted('''one::fn(n:int)->[]int{a:=make([]int,1);a[0]=n;return a}
f::fn(n:int)->int{xs:[dynamic;8]int;for i in 0..<n{append(&xs,..one(i))};return xs[1]}
main::proc(){if f(3)!=1{panic("fixed spread")}}''', runtime=True)

    def test_shadowed_name_does_not_alias_big_number_accumulator(self):
        self.accepted('''Box::struct{total:int}
count::fn(n:int)->Integer{
    inc::fn(total:int)->int{total+1}
    b:=Box{n};total:=Integer(0);for i in 0..<inc(total=b.total){total+=1};return total
}
main::proc(){v:=count(3);defer delete(v);if v!=4{panic("count")}}''', runtime=True)

    def test_growth_through_helpers_moves_only_the_cleanup_obligation(self):
        helpers = 'push::proc(dst:^[dynamic]int,src:[]int){append(dst,..src)}'
        safe = '''f::fn()->int{xs:=make([dynamic]int,1,1);src:=[1]int{7};
            push(&xs,src[:]);v:=xs[1];delete(xs);return v}
main::proc(){if f()!=7{panic("helper growth")}}'''
        self.accepted(safe, prefix=helpers, runtime=True)
        forwarded = safe.replace('src:=[1]int{7};', '').replace('push(&xs,src[:])', 'forward(&xs)')
        self.accepted(forwarded, prefix=helpers+'\nforward::proc(dst:^[dynamic]int){src:=[1]int{7};push(dst,src[:])}', runtime=True)
        self.accepted(safe, prefix=helpers.replace('append(dst,..src)', 'reserve(dst,4);resize(dst,1);append(dst,..src)'), runtime=True)
        self.rejected(safe.replace('push(&xs,src[:])','push(&xs,xs[:])'), prefix=helpers)
        self.rejected(safe.replace('push(&xs,src[:]);v:=xs[1]', 'view:=xs[:];push(&xs,src[:]);v:=view[0]'), prefix=helpers)
        for code, prefix in (
            (safe.replace('delete(xs);', ''), helpers),
            (safe, helpers.replace('append(dst,..src)', 'dst^=make([dynamic]int,2);append(dst,..src)')),
            (safe, helpers.replace('append(dst,..src)', 'local:=dst^;append(&local,..src);dst^=make([dynamic]int,2)')),
            (safe, helpers.replace('append(dst,..src)', 'if src[0]<0{append(dst,..src)}else{dst^=make([dynamic]int,2)}')),
        ):
            with self.subTest(prefix=prefix, code=code):
                result, findings = self.check(code, prefix=prefix)
                self.assertEqual(result.returncode, 1, findings)
                self.assertIn('thor/fn-owner-cleanup', [item.get('code') for item in findings])

    def test_packed_append_tracks_source_and_destination_lifetimes(self):
        for call in ('append(&xs, ..src)', 'append(array=&xs, args=src)'):
            with self.subTest(call=call):
                code = '''f::fn()->int{xs:=make([dynamic]int,1,2);xs[0]=9;src:=xs[:];
                    CALL;v:=src[0]+xs[1];delete(xs);return v}
main::proc(){if f()!=18{panic("stable spread")}}'''.replace('CALL', call)
                self.accepted(code, runtime=True)
                self.rejected(code.replace('1,2)', '1,1)'))
        self.rejected('''f::fn()->[dynamic]int{xs:[dynamic]int;src:=make([]int,2);
            alias:=src[:];delete(src);append(&xs,..alias);return xs}
main::proc(){}''')
        self.rejected('''put::proc(p:^[]int)->[]int{a:=make([]int,1);p^=a;return a}
f::fn(n:int)->int{slot:[]int;sum:=0;for i in 0..<n{for v in put(&slot){delete(slot);sum+=v}};return sum}
main::proc(){}''')

    def test_spread_preserves_reference_bearing_and_named_owner_obligations(self):
        for body, message in (
            ('xs:[dynamic][]int;src:=make([][]int,1);append(&xs,..src);delete(src);delete(xs)', 'element-copy contract'),
            ('xs:=make([]int,1);for v in xs {_=v}', 'named allocation'),
        ):
            with self.subTest(body=body):
                result, findings = self.check('f::fn()->int{'+body+';return 0}\nmain::proc(){}')
                self.assertEqual(result.returncode, 1, findings)
                self.assertIn(message, str(findings))

    def test_no_relocation_proofs_and_zeroed_resize(self):
        self.accepted('''f::fn()->int{xs:=make([dynamic]int,1,8);xs[0]=5;view:=xs[:];reserve(&xs,4);append(&xs,7);resize(&xs,4);v:=view[0]+xs[1]+xs[3];delete(xs);return v}
main::proc(){if f()!=12{panic("reserved growth")}}''',runtime=True)
        self.accepted('''f::fn()->int{xs:=make([dynamic][]int,1,4);ys:=make([]int,1);xs[0]=ys;resize(&xs,0);delete(ys);resize(&xs,1);v:=len(xs[0]);delete(xs);return v}
main::proc(){if f()!=0{panic("zeroed resize")}}''',runtime=True)

    def test_growth_helper_and_nested_references(self):
        self.accepted('''grow::proc(xs:^[dynamic][]int,ys:[]int){append(xs,ys)}
f::fn()->int{xs:[dynamic][]int;ys:=make([]int,1);ys[0]=9;grow(&xs,ys);v:=xs[0][0];delete(ys);delete(xs);return v}
main::proc(){if f()!=9{panic("growth helper")}}''',runtime=True)
        self.rejected('''grow::proc(xs:^[dynamic][]int,ys:[]int){append(xs,ys)}
f::fn()->int{xs:[dynamic][]int;ys:=make([]int,1);grow(&xs,ys);delete(ys);xs[0][0]}
main::proc(){}''')

    def test_nullable_helper_entry_effects_and_aliases(self):
        self.accepted('''read::proc(p:^int)->int{if p==nil{return 3};return p^}
Alias::read
f::fn()->int{p:^int;q:=new(int);q^=4;v:=Alias(p)+Alias(q);free(q);return v}
main::proc(){if f()!=7{panic("nil entries")}}''',runtime=True)
        self.rejected('''drop::proc(p:^int,xs:[]int){if p==nil{delete(xs)}}
f::fn()->int{p:^int;xs:=make([]int,1);drop(p,xs);xs[0]}
main::proc(){}''')

    def test_nullable_callback_entries_and_opaque_nested_results(self):
        self.accepted('''Box::struct{cb:fn(int)->int}
apply::proc(b:Box,x:int)->int{if b.cb==nil{return 7};return b.cb(x)}
f::fn()->int{b:Box;apply(b,3)}
main::proc(){if f()!=7{panic("nil callback entry")}}''',runtime=True)
        self.rejected('''Box::struct{cb:fn(int)->int}
drop::proc(b:Box,xs:[]int){if b.cb==nil{delete(xs)}}
f::fn()->int{b:Box;xs:=make([]int,1);drop(b,xs);xs[0]}
main::proc(){}''')
        self.accepted('''Box::struct{xs:[][]int}
f::fn(cb:fn()->Box)->int{out:=cb();a:=out.xs[0];b:=out.xs[1];delete(a);v:=b[0];delete(b);delete(out.xs);return v}
main::proc(){}''')
        self.rejected('''f::fn(cb:fn()->[][]int)->int{out:=cb();a:=out[0];delete(a);out[0][0]}
main::proc(){}''')

    def test_cyclic_local_graphs_preserve_aliases_and_dead_storage(self):
        safe='''Node::struct{next:^Node,xs:[]int}
f::fn()->int{p:=new(Node);p.next=p;p.xs=make([]int,1);p.xs[0]=7;rows:=make([]^Node,1);rows[0]=p;copied:=slice.clone(rows);v:=copied[0].next.xs[0];delete(p.xs);free(p);delete(rows);delete(copied);return v}
main::proc(){if f()!=7{panic("cyclic graph")}}'''
        self.accepted(safe,runtime=True,prefix='import "core:slice"')
        self.rejected(safe.replace('v:=copied[0].next.xs[0];delete(p.xs);','delete(p.xs);v:=copied[0].next.xs[0];'),prefix='import "core:slice"')
        self.rejected(safe.replace('v:=copied[0].next.xs[0];delete(p.xs);free(p);','delete(p.xs);free(p);v:=copied[0].next.xs[0];'),prefix='import "core:slice"')

    def test_nullable_selected_callback_and_generic_heap_entry(self):
        code='''Box::struct{cb:fn(int)->int}
square::fn(x:int)->int{x*x}
apply::proc(box:$T,x:int)->int{if box.cb==nil{return 1};return box.cb(x)}
f::fn(flag:bool)->int{b:Box;if flag{b.cb=square};apply(b,3)}
main::proc(){if f(false)!=1||f(true)!=9{panic("nullable generic")}}'''
        self.accepted(code,runtime=True)
        self.accepted('''read::proc(ps:[]^int)->int{if ps[0]==nil{return 7};return ps[0]^}
f::fn()->int{ps:=make([]^int,1);v:=read(ps);delete(ps);return v}
main::proc(){if f()!=7{panic("nil heap entry")}}''',runtime=True)

    def test_opaque_results_through_generics_and_runtime_callback(self):
        code='''Box::struct{xs:[][]int}
make_box::fn()->Box{xs:=make([][]int,2);xs[0]=make([]int,1);xs[1]=make([]int,1);xs[1][0]=9;return Box{xs}}
forward::fn(cb:fn()->$T)->T{cb()}
f::fn(cb:fn()->Box)->int{box:=forward(cb);first:=box.xs[0];second:=box.xs[1];delete(first);v:=second[0];delete(second);delete(box.xs);return v}
main::proc(){cb:fn()->Box=make_box;if f(cb)!=9{panic("opaque graph")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('v:=second[0]','v:=first[0]'))

    def test_opaque_fixed_array_ownership_and_sibling_independence(self):
        self.accepted('''f::fn(cb:fn()->[2][]int)->int{out:=cb();delete(out[0]);v:=out[1][0];delete(out[1]);return v}
main::proc(){}''')
        self.rejected('''f::fn(cb:fn()->[2][]int)->int{out:=cb();delete(out[0]);out[0][0]}
main::proc(){}''')

    def test_nil_callback_result_requires_a_guard_only_at_its_use(self):
        self.accepted('''f::fn(cb:fn()->fn(int)->int)->int{result:=cb();if result!=nil{return result(3)};return 0}
main::proc(){}''')
        self.accepted('''f::fn(cb:fn()->fn(int)->int)->int{result:=cb();result(3)}
main::proc(){}''')

    def test_bounded_opaque_generations_and_wildcard_cleanup_fail_closed(self):
        for code,needle in [
            ('f::fn(cb:fn()->[]int)->int{for i in 0..<2{xs:=cb();delete(xs)};return 0}\nmain::proc(){}','generation tracking'),
            ('f::fn(cb:fn()->[][]int,i:int)->int{xs:=cb();delete(xs[i]);return 0}\nmain::proc(){}','stable index'),
        ]:
            with self.subTest(needle=needle):
                result,findings=self.check(code,mode='strict')
                self.assertEqual(result.returncode,1,findings)
                self.assertTrue(any(needle in str(f) for f in findings),findings)

    def test_zero_big_storage_and_negative_capacity_requests(self):
        self.accepted('''Box::struct{value:Integer}
f::fn()->int{a:=Box{0};b:=a;delete(a.value);if b.value!=0{panic("zero alias")};xs:=make([dynamic]int,1,4);xs[0]=7;view:=xs[:];reserve(&xs,-1);resize(&xs,-1);v:=view[0];delete(xs);return v}
main::proc(){if f()!=7{panic("zero/clamped")}}''',runtime=True)

    def test_new_contracts_revalidate_warm_run_and_all_comptime_modes(self):
        safe='''f::fn()->int{xs:[dynamic]int;append(&xs,7);v:=xs[0];delete(xs);return v}
A::#run f()
main::proc(){if A!=7{panic("run")}}'''
        for mode in ('required','normal','aggressive','override'):
            for repeat in range(2):
                result,findings=self.check(safe,mode='strict',flags=['--comptime='+mode],command='build')
                self.assertEqual(result.returncode,0,findings)
        bad=safe.replace('v:=xs[0];delete(xs);return v','view:=xs[:];reserve(&xs,100);v:=view[0];delete(xs);return v')
        result,findings=self.check(bad,mode='strict',command='build')
        self.assertEqual(result.returncode,1,findings)
        self.assertTrue(any(f.get('code')=='thor/fn-safety' for f in findings),findings)

    def test_contract_analysis_does_not_modify_generated_code(self):
        self.source.write_text('''package main
f::fn()->int{x:=Integer(3);xs:[dynamic]int;append(&xs,3);v:=xs[0];delete(xs);delete(x);return v}
main::proc(){if f()!=3{panic("value")}}''')
        outputs=[]
        for mode in ('off','prototype','strict'):
            result=self.invoke('rust','transpile',flags=['--comptime=required','--fn-safety='+mode])
            self.assertEqual(result.returncode,0,result.stderr)
            outputs.append(Path(result.stdout.strip()).read_text())
        self.assertEqual(outputs[0],outputs[1])
        self.assertEqual(outputs[0],outputs[2])

    def test_opaque_tagged_results_preserve_the_selected_owner(self):
        code='''Choice::union{[]int,int}
f::fn(cb:fn()->Choice)->int{value:=cb();switch item in value{case []int:v:=item[0];delete(item);return v;case int:return item;case:return 0}}
main::proc(){}'''
        self.accepted(code)
        self.rejected(code.replace('v:=item[0];delete(item);','delete(item);v:=item[0];'))

    def test_big_scoped_cleanup_and_multi_assignment_keep_owners_separate(self):
        self.accepted('''f::fn()->int{a~:=Integer(3);b~:=Integer(7);a,b=b,a;if a!=7||b!=3{panic("numeric swap")};a+=b;if a!=10{panic("numeric update")};return 10}
A::#run f()
main::proc(){if A!=10||f()!=10{panic("scoped numeric")}}''',runtime=True)

    def test_opaque_array_views_keep_element_owner_identity(self):
        self.rejected('''f::fn(cb:fn()->[2][]int)->int{out:=cb();view:=out[:];delete(view[0]);out[0][0]}
main::proc(){}''')
        self.accepted('''f::fn(cb:fn()->[2][]int)->int{out:=cb();view:=out[:];delete(view[0]);v:=view[1][0];delete(out[1]);return v}
main::proc(){}''')

    def test_opaque_returns_cannot_hide_released_lazy_children(self):
        for typ in ('[][]int','[2][]int'):
            with self.subTest(typ=typ):
                code=f'f::fn(cb:fn()->{typ})->{typ}{{out:=cb();delete(out[0]);out}}\nmain::proc(){{}}'
                self.rejected(code)
                # Replacing that cell before returning repairs the graph.
                self.accepted(code.replace('delete(out[0]);out','delete(out[0]);out[0]=make([]int,1);out'))

    def test_deep_opaque_returns_validate_grandchildren_and_replacements(self):
        code='''f::fn(cb:fn()->[][][]int)->[][][]int{out:=cb();delete(out[0][0]);out}
main::proc(){}'''
        self.rejected(code)
        self.accepted(code.replace('delete(out[0][0]);out','delete(out[0][0]);out[0][0]=make([]int,1);out'))

    def test_nil_header_inspection_after_release_does_not_read_the_payload(self):
        code='''clean::proc(p:^int)->int{free(p);if p==nil{return 0};return 7}
f::fn()->int{p:=new(int);v:=clean(p);xs:=make([]int,1);delete(xs);if xs==nil{return 0};return v}
main::proc(){if f()!=7{panic("nil headers")}}'''
        self.accepted(code,runtime=True)
        self.rejected(code.replace('if xs==nil{return 0};return v','if xs!=nil{return xs[0]};return v'))

    def test_growth_nil_entry_has_no_effects(self):
        self.accepted('''grow::proc(p:^[dynamic]int){append(p,3);resize(p,4);reserve(p,8)}
f::fn()->int{p:^[dynamic]int;grow(p);return 7}
main::proc(){if f()!=7{panic("nil growth")}}''',runtime=True)
        self.accepted('''f::fn(flag:bool)->int{p:^[dynamic]int;if flag{p=new([dynamic]int)};resize(p,1);if p!=nil{delete(p^);free(p)};return 7}
main::proc(){if f(false)!=7||f(true)!=7{panic("nullable growth")}}''',runtime=True)

    def test_bulk_copy_preserves_lifetime_of_referenced_elements(self):
        code='''f::fn()->int{rows:=make([][]int,1);source:=make([][]int,1);xs:=make([]int,1);source[0]=xs;copy(rows,source);delete(xs);rows[0][0]}
main::proc(){}'''
        result,findings=self.check(code,mode='strict')
        self.assertEqual(result.returncode,1,findings)
        self.assertTrue(any('released' in str(f) for f in findings),findings)
        self.accepted('''f::fn()->int{xs:=make([]int,1);ys:=make([]int,1);xs[0]=7;copy(ys,xs);v:=ys[0];delete(xs);delete(ys);return v}
main::proc(){if f()!=7{panic("scalar copy")}}''',runtime=True)

    def test_free_helpers_share_callers_scratch_in_regular_builds(self):
        code='''package main
Free::free
drop::proc(p:^$T){Free(ptr=p)}
Alias::drop
forward::proc(p:^int){Alias(p)}
f::fn()->int{p:=new(int);p^=7;v:=p^;forward(p);return v}
A::#run f()
main::proc(){if A!=7||f()!=7{panic("free helper")}}'''
        from tests import test_rust_compiler as native
        for flags in ([],['-disable-assert'],native.UNCHECKED):
            self.compare(code,flags=['--fn-safety=off','--comptime=required',*flags])

    def test_free_builtin_alias_keeps_allocator_and_borrow_restrictions(self):
        cases=[
            'f::fn()->int{p:=new(int);free(p,context.allocator);return 0}',
            'Free::free\nf::fn()->int{p:=new(int);Free(ptr=p,allocator=context.allocator);return 0}',
            'Free::free\nf::fn(xs:[]int)->int{Free(raw_data(xs));return 0}',
        ]
        for code in cases:
            with self.subTest(body=code):
                main='main::proc(){xs:=[1];_=f(xs[:])}' if 'xs:[]int' in code else 'main::proc(){_=f()}'
                result,findings=self.check(code+'\n'+main,mode='off',command='build')
                self.assertEqual(result.returncode,1,findings)
                self.assertTrue(findings)

    def test_negative_indices_overlap_the_actual_tail_owner(self):
        self.rejected('''f::fn(cb:fn()->[2][]int)->int{out:=cb();delete(out[-1]);out[1][0]}
main::proc(){}''')
        self.rejected('''f::fn()->int{rows:=make([][]int,1);xs:=make([]int,1);rows[-1]=xs;delete(xs);rows[0][0]}
main::proc(){}''')
        self.accepted('''f::fn(cb:fn()->[2][]int)->int{out:=cb();delete(out[-1]);v:=out[0][0];delete(out[0]);return v}
main::proc(){}''')

    def test_generic_opaque_result_shapes_are_isolated_per_instantiation(self):
        code='''forward::fn(cb:fn()->$T)->T{cb()}
read::fn(xs:[][]int)->int{xs[0][0]}
nested::fn(cb:fn()->[][]int)->int{xs:=forward(cb);v:=read(xs);delete(xs[0]);delete(xs);return v}
text::fn(cb:fn()->string)->int{s:=forward(cb);v:=len(s);delete(s);return v}
main::proc(){}'''
        self.accepted(code)
        self.rejected(code.replace('v:=read(xs);delete(xs[0]);','delete(xs[0]);v:=read(xs);'))

    def test_big_compound_zero_rhs_keeps_the_result_owner(self):
        for op in ('+=','<<=','**='):
            with self.subTest(operator=op):
                self.rejected('Box::struct{value:Integer}\nf::fn()->int{a:=Box{3};a.value'+op+'0;b:=a;delete(a.value);if b.value==3{return 1};return 0}\nmain::proc(){}')
        self.accepted('''Box::struct{value:Integer}
f::fn()->int{a:=Box{3};a.value+=0;b:=a.value;delete(a.value);v:=b==3;delete(b);if v{return 3};return 0}
main::proc(){if f()!=3{panic("numeric compound")}}''',runtime=True)

if __name__=='__main__':unittest.main()
