"""The project proof must preserve storage identity across language projections.

Only vet the invalid examples. Runtime checks use the original bundled examples.
"""
from pathlib import Path
import unittest

from tests import test_vet_more_contracts as contracts


EXAMPLES = Path(__file__).parents[1] / 'examples'


class ProjectionProofs(unittest.TestCase):
    setUpClass = classmethod(contracts.EntryContracts.setUpClass.__func__)
    setUp = contracts.EntryContracts.setUp
    invoke = contracts.EntryContracts.invoke
    reviewed_sdk = contracts.EntryContracts.reviewed_sdk
    check = contracts.EntryContracts.check
    packet = contracts.EntryContracts.packet
    rejected = contracts.EntryContracts.rejected

    def clean(self, packet):
        result = packet['memory_safety']
        self.assertEqual(result['verdict'], 'safe', result)
        self.assertEqual(result['leaks'], {'definite': 0, 'unverified': 0}, packet['errors'])
        self.assertFalse([e for e in packet['errors'] if 'lifetime' in e['code']])

    def test_bundled_projections(self):
        self.reviewed_sdk()
        for example in ('parameter_contracts', 'default_callbacks', 'switch-results',
                        'slice_access', 'native_run'):
            with self.subTest(example=example):
                source = EXAMPLES / example
                for extra in source.glob('*.odin'):
                    (self.app / extra.name).write_bytes(extra.read_bytes())
                    self.addCleanup((self.app / extra.name).unlink)
                result = self.packet((source / 'demo.thor').read_text(), directory=True)
                self.clean(result)

    def test_copy_live_prefix_and_overlap(self):
        # A forward walk on a right shift, a backward walk on a left shift,
        # or a stale entry for a source zero changes the conditional release.
        for init, operation, expected in [
            ('a[0]=1; a[1]=2', 'copy(a[1:],a[:2])', 'a[2]==2'),
            ('a[1]=1; a[2]=2', 'copy(a[:2],a[1:])', 'a[0]==1'),
            ('a[0]=1; a[2]=2', 'copy(a[2:],a[1:])', 'a[2]==0'),
            ('a[2]=5', 'copy(a[:0],a[2:])', 'a[2]==5'),
        ]:
            with self.subTest(operation=operation):
                body = ('a:=make([]int,3); '+init+'; '+operation+'; '
                        'if '+expected+' { delete(a) }; _=a[0]')
                report = self.check(body, 'unsafe')
                self.assertTrue(report['trace'])

    def test_copy_checks_both_backings_and_wrapped_borrows(self):
        prefix = 'package main\nmain :: proc(){ a:=make([]int,2); b:=make([]int,2); alias:=a; delete(a); '
        for call in ('copy(alias,b)', 'copy(b,alias)', 'copy(alias[:],b)', 'copy(b,alias[1:])'):
            with self.subTest(call=call):
                self.rejected(prefix + call + '; delete(b) }')
        declarations = '''
transfer :: proc(#ro items, #mut out: []int) { copy(out,items) }
move :: transfer
'''
        body = 'a:=make([]int,3); defer delete(a); move(a[:2],a[1:]); transfer(a,a)'
        self.check(body, 'safe', declarations=declarations)
        self.rejected('package main\n'+declarations+'''
main :: proc(){a:=make([]int,1); b:=make([]int,1); view:>a; delete(a); move(view,b); delete(b)}''')

    def test_copy_of_references_does_not_detach_children(self):
        self.rejected('''package main
main :: proc() {
    child:=make([]int,1)
    input:=[][]int{child}
    output:=make([][]int,1)
    defer delete(output)
    copy(output,input)
    delete(child)
    _=output[0][0]
}''')

    def test_metadata_cannot_hide_argument_effects_or_callback_changes(self):
        self.reviewed_sdk()
        source = (EXAMPLES/'parameter_contracts/demo.thor').read_text()
        self.rejected(source.replace('    describe(number)', '''    scratch:=make([]int,1)
    delete(scratch)
    describe(scratch[0])'''))
        self.rejected(source.replace('    captured ~:=', '''    callback = nil
    captured ~:='''))
        self.rejected(source.replace('    copy_values(source, destination)', '''    delete(destination)
    copy_values(source, destination)'''))

    def test_permutation_checks_actual_body_and_selected_override(self):
        self.reviewed_sdk()
        declarations = '''package main
import s "core:slice"
ordered :: proc(input: $S/[]$Item, before := proc(a,b:Item)->bool {return a<b})->[]Item {
    out:=s.clone(input)
    s.sort_by(out,before)
    return out
}
reverse :: proc(lhs,rhs:int)->bool {return lhs>rhs}
'''
        body = '''main :: proc(){
    source:=[]int{5,3,8}
    first:=ordered(source)
    defer delete(first)
    other:=ordered(source,before=reverse)
    defer delete(other)
    if first[0]!=3 || other[0]!=8 {panic("order")}
}'''
        self.clean(self.packet(declarations+body))
        for bad in (
            declarations.replace('return lhs>rhs', 'p:=make([]int,1); delete(p); return p[0]>rhs'),
            declarations.replace('return a<b', 'p:=make([]int,1); delete(p); return p[0]==0 && a<b'),
            declarations.replace('s.sort_by(out,before)', 'delete(out); s.sort_by(out,before)'),
            declarations.replace('return out', 'return input'),
        ):
            with self.subTest(bad=bad):
                self.rejected(bad+body)

    def test_record_permutation_does_not_certify_borrowed_fields(self):
        self.reviewed_sdk()
        source = (EXAMPLES/'default_callbacks/demo.thor').read_text()
        self.rejected(source.replace('    people :=', '''    buf:=make([]byte,3)
    name:=string(buf)
    delete(buf)
    people :=''').replace('{"Ada", 36}', '{name, 36}'))

    def test_switch_slots_keep_separate_cleanup_obligations(self):
        self.reviewed_sdk()
        source = (EXAMPLES/'switch-results/demo.thor').read_text()
        for cleanup in ('', 'if number == 9 { return }; defer delete(message)'):
            with self.subTest(cleanup=cleanup):
                packet = self.packet(source.replace('defer delete(message)',cleanup))
                leaks = packet['memory_safety']['leaks']
                self.assertGreater(sum(leaks.values()), 0, packet)
                self.assertEqual(packet['memory_safety']['verdict'], 'safe')
        self.rejected(source.replace('    assert(message ==', '''    delete(message)
    assert(message =='''))

    def test_runtime_switch_checks_selected_rhs_and_early_exit(self):
        prefix = '''package main
main :: proc(){
    values:=make([]int,1)
    a,b:=1,2
    delete(values)
    a,b=switch {
        case a==1: '''
        for pair in ('values[0],a', 'b,values[0]'):
            self.rejected(prefix+pair+'\n        case: break\n    }\n    _=a; _=b\n}')
        self.check('a,b:=1,2; a,b=switch {case false: b,a; case: break}; _=a; _=b', 'safe')

    def test_frozen_values_materialize_per_binding(self):
        self.reviewed_sdk()
        src = EXAMPLES / 'native_run'
        (self.app/'eligible.odin').write_bytes((src/'eligible.odin').read_bytes())
        code = (src/'demo.thor').read_text()
        for owner in ('report','another'):
            with self.subTest(owner=owner):
                cleanup = 'defer pure.destroy('+owner+')'
                packet = self.packet(code.replace(cleanup,''), directory=True)
                self.assertGreater(sum(packet['memory_safety']['leaks'].values()), 0, packet)
                for extra in (cleanup, 'delete('+owner+'.values)', 'pure.destroy('+owner+')'):
                    invalid = self.packet(code.replace(cleanup,cleanup+'\n    '+extra), directory=True)
                    self.assertNotEqual(invalid['memory_safety']['verdict'], 'safe', invalid)
        shallow = self.packet(code.replace('another := #run make_report("native Odin", 4)',
                                            'another := report'), directory=True)
        self.assertNotEqual(shallow['memory_safety']['verdict'], 'safe', shallow)

    def test_returned_projection_preserves_original_owner(self):
        declarations = '''
split :: proc(src: []int) -> ([]int, int, bool) {
    if len(src)>1 {return src[1:],len(src),true}
    return src[:],0,false
}
'''
        use = 'v,n:>(split(data) or_panic); '
        body = 'data:=make([]int,2); defer delete(data); '+use+'_ = v[0]+n'
        self.check(body, 'safe', declarations=declarations)
        self.rejected('package main\n'+declarations+'main :: proc(){'+body.replace(
            'defer delete(data); ', '').replace('_ =', 'delete(data); _ =')+'}')
        self.rejected('package main\n'+declarations.replace('return src[:],0,false',
                                                           'delete(src); return src[:],0,false')+
                      'main :: proc(){'+body+'}')

    def test_record_copy_does_not_copy_nested_slice_storage(self):
        self.reviewed_sdk()
        source = (EXAMPLES/'slice_access/demo.thor').read_text()
        self.rejected(source.replace('defer delete(storage)', '// pinned owner removed')
                      .replace('    row.count = 7','    delete(storage)\n    row.count = 7'))
        self.rejected(source.replace('    row.count = 7','    delete(storage)\n    row.count = 7'))
        self.rejected(source.replace('defer delete(output)','// no defer')
                      .replace('    selected[0] = 10','    delete(output)\n    selected[0] = 10'))
