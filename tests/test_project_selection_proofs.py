"""Bounded selection and storage identity checks. Negative programs are only vetted."""
import json
from itertools import product
import unittest

from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base


RECORDS = '''
Row :: []int
Op :: proc(xs: Row)
Holder :: struct { data: Row, action: Op, next: ^Holder }
read :: proc(xs: Row) { _=xs[-1] }
drop :: proc(xs: Row) { delete(xs) }
tail :: proc(xs: Row) -> Row { return xs[(-2):] }
'''
ONE = 'xs:=make([]int,3); '
TWO = ONE + 'ys:=make([]int,3); '


class SelectionProofTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check

    def test_integer_switch_selects_one_owner(self):
        # Python supplies the expected arm independently of both Thor passes.
        for test, matches in [('< 0', lambda x: x < 0), ('<= 0', lambda x: x <= 0),
                              ('> 0', lambda x: x > 0), ('>= 0', lambda x: x >= 0),
                              ('!= 0', lambda x: x != 0), ('-1..<1', lambda x: -1 <= x < 1),
                              ('-1..=0', lambda x: -1 <= x <= 0), ('-1, 1', lambda x: x in (-1, 1))]:
            for x in (-1, 0, 1):
                for result in (True, False):
                    with self.subTest(test=test, x=x, result=result):
                        head = TWO + f'n:int={x}; '
                        if result:
                            body = f'v:=switch n {{case {test}: xs; case: ys}}; delete(xs); _=v[-1]; delete(ys)'
                        else:
                            body = f'switch n {{case {test}: delete(xs); case: delete(ys)}}; _=xs[-1]; delete(xs)'
                        report = self.check(head+body, 'unsafe' if matches(x) else 'safe')
                        if matches(x):
                            self.assertIn('after its release', report['trace'][-1]['message'])

    def test_first_match_default_and_unevaluated_results(self):
        decl = 'take :: proc(xs:[]int) -> []int { delete(xs); return xs }'
        self.check(ONE+'n:=1; v:=switch n {case <2: xs; case <5: take(xs); case: take(xs)}; '
                   '_=v[0]; delete(xs)', 'safe', declarations=decl)
        self.check(ONE+'n:=1; v:=switch {case n>1: xs; case: take(xs)}; _=v[0]',
                   'unsafe', declarations=decl)
        self.check(ONE+'n:=1; switch n {case: delete(xs); case <2: _=xs[0]}; delete(xs)', 'safe')

    def test_unknown_match_checks_all_continuations_without_inventing_a_witness(self):
        decl = 'pick :: fn(x:int)->int { x }'
        head = TWO + 'i:=pick(0); v:=switch i {case <0: xs; case: ys}; '
        self.check(head+'_=v[-1]; delete(xs); delete(ys)', 'safe', declarations=decl)
        for name in ('xs', 'ys'):
            r = self.check(head+f'delete({name}); _=v[-1]', 'undetermined', declarations=decl)
            self.assertFalse(r['trace'])

    def test_signed_offsets_on_projections_and_rows(self):
        for form in ('xs[-3:-1][-1]', 'tail(xs)[-1]', 'xs[(-2):][-2]', 'xs[i:j][-1]'):
            for stale in (False, True):
                with self.subTest(form=form, stale=stale):
                    start = ONE + ('i:=-3; j:=-1; ' if 'i:j' in form else '')
                    # Form a view before release. Formation after release
                    # has a different diagnostic from a later element read.
                    receiver, index = form.rsplit('[', 1)
                    operations = ['delete(xs)', '_=v['+index]
                    if not stale:
                        operations.reverse()
                    self.check(start+f'v:Row={receiver}; '+'; '.join(operations),
                               'unsafe' if stale else 'safe', declarations=RECORDS)
        self.check(ONE+'h:Holder; h.data=xs[-2:]; delete(xs); _=h.data[-1]', 'unsafe', declarations=RECORDS)
        self.check(ONE+'rows:=make([][]int,2); rows[-1]=xs; v:=rows[1]; delete(xs); _=v[-1]',
                   'unsafe')
        self.check(ONE+'xs[0]=1; xs[-1]=2; v:=xs[-3:-1]; if v[-2]==1 {delete(xs)}; _=xs[-1]',
                   'unsafe')
        self.check(ONE+'_=xs[-1]; delete(xs)', 'undetermined', flags=['-no-bounds-check'])

    def test_file_local_odin_bounds_and_signed_map_keys(self):
        body = 'main::proc(){'+ONE+'n:=-1; _=xs[n]; delete(xs); _=xs[0]}'
        # The migrated file stops at the native bounds check. The original
        # Thor program reaches the second access.
        for marker, expected in [('', 'unsafe'), (' /*odin-bounds*/', 'safe')]:
            self.source.write_text('package main'+marker+'\n'+body+'\n')
            run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
            self.assertEqual(json.loads(run.stderr)['memory_safety']['verdict'], expected, run.stderr)
        for flags, expected in [([], 'unsafe'), (['--odin-compatible'], 'safe'), ([], 'unsafe')]:
            r = self.check(ONE+'n:=-1; _=xs[n]; delete(xs); _=xs[0]', expected, flags=flags)
            self.assertEqual(r['flags'],flags)
        self.check(TWO+'m:=make(map[int][]int); m[-1]=xs; m[1]=ys; delete(xs); _=m[-1][0]', 'unsafe')

    def test_copied_fields_keep_original_target_and_backing(self):
        for saved_cb in (True, False):
            for saved_view in (True, False):
                with self.subTest(saved_cb=saved_cb, saved_view=saved_view):
                    body = TWO + ('h:=Holder{action=drop,data=xs}; old:Op=h.action; prior:=h.data; '
                                  'h.action=read; h.data=ys; ')
                    body += ('old' if saved_cb else 'h.action')+'('
                    body += ('prior' if saved_view else 'h.data')+'); _=xs[-1]'
                    if not (saved_cb and saved_view):
                        body += '; delete(xs)'
                    if not saved_cb or saved_view:
                        body += '; delete(ys)'
                    self.check(body,'unsafe' if saved_cb and saved_view else 'safe', declarations=RECORDS)

    def test_shallow_free_and_table_replacement_across_a_cycle(self):
        head = ONE+'p:=new(Holder) or_panic; p.next=p; p.action=read; p.data=xs; '
        self.check(head+'v:=p.next.data; cb:=p.action; free(p); cb(v); delete(xs)',
                   'safe', declarations=RECORDS)
        self.check(head+'p.next.action=drop; p.action(p.data); _=xs[0]', 'unsafe', declarations=RECORDS)
        self.check(head+'t:=[2]Op{p.action,drop}; t[-2]=drop; t[0](xs); _=xs[0]',
                   'unsafe', declarations=RECORDS)
        self.check(head+'p.action=nil; p.action(xs)', 'unsafe', declarations=RECORDS)
        self.check(head+'free(p); p.action(xs)', 'unsafe', declarations=RECORDS)
        self.check(head+'p.action=external; p.action(xs)', 'undetermined',
                   declarations=RECORDS+'external:Op=read\n')

    def test_switch_callback_and_view_product(self):
        # Two independent first-match decisions choose the target and the
        # backing. In the middle case these come from different generations.
        actions = ('drop', 'read')
        for old, new, n, owner, path in product(actions, actions, (-1, 0, 1),
                                                ('xs', 'ys'), ('owner', 'alias', 'subview')):
            with self.subTest(old=old, new=new, n=n, owner=owner, path=path):
                action = old if n < 0 else new
                backing = 'xs' if n <= 0 else 'ys'
                released = backing if action == 'drop' else None
                head = TWO + f'''
                    h:=Holder{{data=xs, action={old}}}
                    p:=&h
                    p.next=p
                    saved:=p.next.action
                    prior:=p.data
                    p.next.data=ys
                    p.action={new}
                    n:int={n}
                    cb:=switch n {{case <0: saved; case: p.next.action}}
                    v:=switch n {{case <=0: prior; case: p.data}}
                '''
                access = owner if path == 'owner' else ('prior' if owner == 'xs' else 'p.next.data')
                if path == 'subview':
                    head += f'part:={access}[-3:-1]\n'
                    access = 'part'
                cleanup = '; '.join(f'delete({xs})' for xs in ('xs', 'ys') if xs != released)
                program = head+f'cb(v); _={access}[-1]; '+cleanup
                report = self.check(program, 'unsafe' if owner == released else 'safe', declarations=RECORDS)
                if owner == released:
                    self.assertIn('after its release', report['trace'][-1]['message'])
