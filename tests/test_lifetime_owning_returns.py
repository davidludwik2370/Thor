"""Owned returns across alternatives, including empty and dropped owners."""
import unittest
from tests import test_lifetime_vet as base
from tests.test_rust_compiler import UNCHECKED


SWITCH = '''choose :: fn(n: int) -> string {
 return switch n {
 case < 0: f"negative {n}"
 case <= 10: f"small {n}"
 case != 20: f"other {n}"
 case: f"twenty {n}"
 }
}
'''


class LifetimeOwningReturnTests(unittest.TestCase):
    setUpClass=classmethod(base.LifetimeVetTests.setUpClass.__func__)
    setUp=base.LifetimeVetTests.setUp
    invoke=base.LifetimeVetTests.invoke
    vet=base.LifetimeVetTests.vet
    codes=base.LifetimeVetTests.codes

    def test_checked_buffer_choice_has_one_owner_per_call(self):
        for decl in [SWITCH,
                     'choose::fn(n:int)->string{if n<0{return f"left {n}"};return f"right {n}"}\n',
                     'choose::fn(n:int)->[]int{return switch n{case <0:make([]int,1);case:make([]int,2)}}\n']:
            with self.subTest(decl=decl):
                codes = self.codes(decl + '''main::proc(){
 a ~:> choose(-1)
 b := choose(2)
 defer delete(b)
 _=len(a)+len(b)
}''')
                self.assertEqual(codes, [])

    def test_switch_result_still_needs_caller_cleanup(self):
        for body in ['a:=choose(1);_=a',
                     'a:=choose(1);if len(a)>20{delete(a)}',
                     'a:=choose(1);b:=choose(2);delete(a);_=b']:
            with self.subTest(body=body):
                findings = self.vet(SWITCH + 'main::proc(){' + body + '}')
                self.assertEqual([f['code'] for f in findings], ['thor/leak-unknown'])
                pos = findings[0]['pos']
                call = self.source.read_text()[pos['offset']:pos['end_offset']]
                self.assertEqual(call, 'choose(2)' if 'b:=' in body else 'choose(1)')

    def test_released_choice_alias_is_not_live(self):
        for op in ['delete(alias)', '_=alias[0]']:
            with self.subTest(op=op):
                codes = self.codes(SWITCH + 'main::proc(){a:=choose(2);alias:=a;delete(a);' + op + '}')
                self.assertTrue(any(c.startswith('thor/lifetime') for c in codes), codes)

    def test_proc_choosing_between_existing_owners_cannot_export_both(self):
        codes = self.codes('''choose::proc(n:int)->[]int{
 a:=make([]int,1)
 b:=make([]int,2)
 return switch n{case 0:a;case:b}
}
main::proc(){v~:=choose(1);_=v}''')
        self.assertTrue(any(c.startswith('thor/leak') for c in codes), codes)

    def test_checked_result_proof_requires_checked_build(self):
        codes = self.codes(SWITCH + 'main::proc(){x~:>choose(1);_=x}', flags=['-no-bounds-check'])
        self.assertIn('thor/leak-unknown', codes)

    def test_switch_result_runtime_cleanup(self):
        self.source.write_text('package main\nimport "core:mem"\n' + SWITCH + '''main::proc(){
 backing:=context.allocator
 tracker:mem.Tracking_Allocator
 mem.tracking_allocator_init(&tracker,backing,backing)
 defer mem.tracking_allocator_destroy(&tracker)
 context.allocator=mem.tracking_allocator(&tracker)
 expected:=[5]string{"negative -5","small 0","small 10","other 12","twenty 20"}
 for n,i in [-5,0,10,12,20] {
  label ~:> choose(n)
  if label!=expected[i] {panic("wrong switch result")}
 }
 context.allocator=backing
 if tracker.total_allocation_count==0 || tracker.current_memory_allocated!=0 ||
    len(tracker.bad_free_array)!=0 {panic("result cleanup")}
}
''')
        for flags in [[], ['-disable-assert'], UNCHECKED]:
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_pure_monotonic_dynamic_returns_are_owners(self):
        for declaration,ret in [('v:[dynamic]int','return v'),('','return')]:
            sig='[dynamic]int' if declaration else '(v:[dynamic]int)'
            self.assertEqual(self.codes('load::fn(n:int)->'+sig+'{'+declaration+';for i in 0..<n{append(&v,i)};'+ret+'}\nmain::proc(){v:=load(2);_=v[0];delete(v)}'),[])

    def test_procedure_multi_results_keep_the_owning_result(self):
        self.assertEqual(self.codes('load::proc(n:int)->(v:[dynamic]int,ok:bool){for i in 0..<n{append(&v,i)};return v,true}\nmain::proc(){v,ok:=load(2);_=ok;delete(v)}'),[])

    def test_header_reassignment_does_not_receive_an_ownership_proof(self):
        codes=self.codes('flag:bool\nbad::proc()->[dynamic]int{v:[dynamic]int;append(&v,1);if flag{v=nil};return v}\nmain::proc(){}')
        self.assertTrue(any(c.startswith('thor/leak') for c in codes),codes)

    def test_unreturned_owner_branch_remains_reported(self):
        codes=self.codes('flag:bool\nbad::proc()->[dynamic]int{v:[dynamic]int;append(&v,1);if flag{return nil};return v}\nmain::proc(){}')
        self.assertTrue(any(c.startswith('thor/leak') for c in codes),codes)

    def test_returning_a_cleaned_header_remains_a_lifetime_issue(self):
        codes=self.codes('bad::proc()->[dynamic]int{v:[dynamic]int;append(&v,1);delete(v);return v}\nmain::proc(){}')
        self.assertTrue(any(c.startswith('thor/lifetime') for c in codes),codes)

    def test_reference_elements_do_not_gain_a_shallow_cleanup_proof(self):
        codes=self.codes('load::proc(n:int)->[dynamic][]int{v:[dynamic][]int;for i in 0..<n{append(&v,make([]int,2))};return v}\nmain::proc(){v:=load(2);delete(v)}')
        self.assertTrue(any(c.startswith('thor/leak') for c in codes),codes)

    def test_opaque_header_mutation_is_not_assumed_monotonic(self):
        codes=self.codes('load::proc(n:int,change:proc(v:^[dynamic]int))->[dynamic]int{v:[dynamic]int;append(&v,1);change(&v);return v}\nmain::proc(){}')
        self.assertIn('thor/lifetime-unknown',codes)

if __name__=='__main__':unittest.main()
