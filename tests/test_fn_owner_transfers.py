"""Concrete-path oracle for named allocation cleanup and whole-owner transfers."""
import itertools
import json
from pathlib import Path
import unittest

from tests import test_rust_compiler as native


OWNERS = frozenset(('a', 'b'))
ALLOCATE = 'a:=make([]int,1); b:=make([]int,2);'


def exit_cases():
    # No path uses or returns an already released owner. This isolates the
    # obligation to dispose of every owner left at a normal exit.
    actions = [(freed, result) for freed in ((), ('a',), ('b',), ('a', 'b'))
               for result in ('a', 'b', 'nil') if result not in freed]
    for yes, no in itertools.product(actions, repeat=2):
        missing = set()
        for freed, result in (yes, no):
            missing.update(OWNERS.difference(freed, (result,)))
        for common, deferred in itertools.product((False, True), repeat=2):
            arms = []
            for freed, result in (yes, no):
                cleanup = ''.join(('defer ' if deferred else '') + f'delete({v});' for v in freed)
                select = 'out=' if common else 'return '
                arms.append(f'{cleanup}{select}{result}')
            body = f'if flag {{ {arms[0]} }} else {{ {arms[1]} }}'
            if common:
                body += '; return'
            signature = '(flag:bool)->(out:[]int)' if common else '(flag:bool)->[]int'
            yield signature, ALLOCATE + body, missing


def index_cases():
    # i and j are independent. Enumerate the two in-bounds values of each.
    index_values = {'0': (0,), '1': (1,), 'i': (0, 1), 'j': (0, 1)}
    for initial in itertools.product(('a', 'b'), repeat=2):
        slots = f'slots:=[2][]int{{{initial[0]},{initial[1]}}};'
        for materialize, replacement, write, read in itertools.product(
                (False, True), ('a', 'b'), ('0', '1', 'i'), ('0', '1', 'j')):
            missing = set()
            for w, r in itertools.product(index_values[write], index_values[read]):
                values = list(initial)
                values[w] = replacement
                missing.update(OWNERS.difference((values[r],)))
            initialize = f'slots[0]={initial[0]}; slots[1]={initial[1]};' if materialize else ''
            setup = ALLOCATE + slots + initialize + f'slots[{write}]={replacement};'
            for signature, exit_code in (('(i,j:int)->int', f'delete(slots[{read}]); return 0'),
                                         ('(i,j:int)->[]int', f'return slots[{read}]')):
                yield signature, setup + exit_code, missing
                if len(missing) == 1:
                    other, = missing
                    yield signature, setup + f'delete({other});' + exit_code, set()


def whole_array_cases():
    # Concrete final arrays on every in-bounds path. Repeated i denotes the
    # same index and j is independent. A return transfers both final slots.
    values = ('nil', 'a', 'b')
    for initial in (*itertools.product(values, repeat=2), None):
        setup = ('rows:[2][]int;' if initial is None else
                 f'rows:=[2][]int{{{initial[0]},{initial[1]}}};')
        for first in values:
            for second in (None, *itertools.product(('0', '1', 'i', 'j'), values)):
                writes = f'rows[i]={first};'
                if second:
                    k, replacement = second
                    writes += f'rows[{k}]={replacement};'
                missing = set()
                for i, j in itertools.product(range(2), repeat=2):
                    rows = list(initial or ('nil', 'nil'))
                    rows[i] = first
                    if second:
                        rows[{'0': 0, '1': 1, 'i': i, 'j': j}[k]] = replacement
                    missing.update(OWNERS.difference(rows))
                yield '(i,j:int)->[2][]int', ALLOCATE + setup + writes + 'return rows', missing


class NamedTransferProofTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def check_cases(self, cases):
        # Compile accepted cases separately, so they also reach backend checks.
        for failing in (False, True):
            group = [case for case in cases if bool(case[2]) == failing]
            for start in range(0, len(group), 48):
                lines = ['package main', 'main::proc(){}']
                expected = {}
                for signature, body, missing in group[start:start + 48]:
                    line = len(lines) + 1
                    lines.append(f'probe_{line}::fn{signature}{{{body}}}')
                    expected[line] = missing
                self.source.write_text('\n'.join(lines) + '\n')
                result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
                errors = json.loads(result.stderr)['errors'] if result.stderr.strip() else []
                self.assertEqual(result.returncode, int(failing), result.stderr[:1200])
                observed = {line: set() for line in expected}
                for error in errors:
                    self.assertEqual(error.get('code'), 'thor/fn-owner-cleanup', error)
                    self.assertEqual(Path(error['pos']['file']), self.source, error)
                    line, column = error['pos']['line'], error['pos']['column']
                    owner = lines[line-1][column-1]
                    self.assertIn(owner, OWNERS, error)
                    observed[line].add(owner)
                for line, owners in expected.items():
                    self.assertEqual(observed[line], owners, lines[line-1])

    def test_branch_cleanup_and_return_oracle(self):
        cases = list(exit_cases())
        self.assertEqual(len(cases), 256)
        self.check_cases(cases)

    def test_element_release_and_transfer_oracle(self):
        cases = list(index_cases())
        self.assertEqual(len(cases), 488)
        self.check_cases(cases)

    def test_whole_array_transfer_oracle(self):
        cases = list(whole_array_cases())
        self.assertEqual(len(cases), 390)
        self.check_cases(cases)

    def test_released_rows_in_returned_arrays(self):
        # A separate oracle tracks dangling headers, including an independent
        # by-value copy. A caller can observe every element of the result.
        for release in ('delete(alias)', 'defer delete(alias)'):
            lines = ['package main', 'main::proc(){}']
            expected = set()
            for slot, clear, result in itertools.product(('0', '1', 'i'), ('0', '1', 'i', 'j', None), ('rows', 'original')):
                body = ('a:=make([]int,2); alias:=a; rows:[2][]int;'
                        f'rows[{slot}]=a;')
                if result == 'original':
                    body += 'original:=rows;'
                if clear:
                    body += f'rows[{clear}]=nil;'
                body += f'{release};return {result}'
                line = len(lines) + 1
                lines.append(f'f_{line}::fn(i,j:int)->[2][]int{{{body}}}')
                for i, j in itertools.product(range(2), repeat=2):
                    indices = {'0': 0, '1': 1, 'i': i, 'j': j}
                    if result == 'original' or clear is None or indices[slot] != indices[clear]:
                        expected.add(line)
            self.source.write_text('\n'.join(lines))
            checked = self.invoke('rust', 'check', flags=['-json-errors'])
            self.assertEqual(checked.returncode, 1, checked.stderr)
            errors = json.loads(checked.stderr)['errors']
            for error in errors:
                self.assertEqual(error['code'], 'thor/fn-safety', error)
                self.assertIn('storage was released', error['msgs'][0])
            self.assertEqual({e['pos']['line'] for e in errors}, expected)

    def test_array_copies_views_helpers_and_branch_transfers(self):
        cases = [
            ('rows[i]=a; snapshot:=rows; rows[i]=nil; return snapshot', None),
            ('view:=rows[:]; view[i]=a; return rows', None),
            ('if flag {rows[0]=a} else {rows[1]=a}; return rows', None),
            ('if flag {rows[i]=a} else {delete(a)}; return rows', None),
            ('rows[i]=a; alias:=rows[:]; alias[j]=nil; return rows', 'thor/fn-owner-cleanup'),
            ('rows[i]=a; clear(&rows[i]); return rows', 'thor/fn-owner-cleanup'),
            ('rows[i]=a; box:=Box{rows}; box.slots[i]=nil; return box.slots', 'thor/fn-owner-cleanup'),
            ('rows[i]=a; return rows[j]', 'thor/fn-owner-cleanup'),
            ('rows[i]=a; return rows if flag else [2][]int{}', 'thor/fn-owner-cleanup'),
            ('rows[i]=a; defer delete(a); return rows', 'thor/fn-safety'),
            ('rows[i]=a; delete(rows[i]); return rows', 'thor/fn-safety'),
            ('rows[i]=a; delete(a); return rows[j]', 'thor/fn-safety'),
            ('rows[i]=a; defer rows[i]=nil; return rows', None),
            ('k:=i; rows[k]=a; k=j; rows[k]=nil; delete(a); return rows', 'thor/fn-safety'),
        ]
        for body, code in cases:
            with self.subTest(body=body):
                result_type = '[]int' if body.endswith('return rows[j]') else '[2][]int'
                self.source.write_text('package main\nBox::struct{slots:[2][]int}\n'
                                       'clear::proc(slot:^[]int){slot^=nil}\n'
                                       f'f::fn(i,j:int,flag:bool)->{result_type}{{'
                                       f'a:=make([]int,2);rows:[2][]int;{body}}}\nmain::proc(){{}}')
                checked = self.invoke('rust', 'check', flags=['-json-errors'])
                self.assertEqual(checked.returncode, int(code is not None), checked.stderr)
                if code:
                    errors = json.loads(checked.stderr)['errors']
                    self.assertEqual({e['code'] for e in errors}, {code}, errors)

    def test_nested_inline_runtime_slots(self):
        for typ, slot, selected in [('[2]Box', 'rows[i].row', 'rows[j].row'),
                                    ('[2][2][]int', 'rows[i][j]', 'rows[j][i]')]:
            for finish, result_type, code in [
                    ('return rows', typ, None),
                    (f'{slot}=nil;return rows', typ, 'thor/fn-owner-cleanup'),
                    ('delete(a);return rows', typ, 'thor/fn-safety'),
                    (f'return {selected}', '[]int', 'thor/fn-owner-cleanup')]:
                with self.subTest(slot=slot, finish=finish):
                    self.source.write_text('package main\nBox::struct{row:[]int}\n'
                                           f'f::fn(i,j:int)->{result_type}{{rows:{typ};a:=make([]int,1);'
                                           f'{slot}=a;{finish}}}\nmain::proc(){{}}')
                    checked = self.invoke('rust', 'check', flags=['-json-errors'])
                    self.assertEqual(checked.returncode, int(code is not None), checked.stderr)
                    if code:
                        errors = json.loads(checked.stderr)['errors']
                        self.assertIn(code, {e['code'] for e in errors}, errors)

    def test_deferred_stores_to_a_named_array_result(self):
        for body, accepted in [('defer rows[i]=a', True), ('rows[i]=a;defer rows[i]=nil', False)]:
            with self.subTest(body=body):
                self.source.write_text('package main\nf::fn(i:int)->(rows:[2][]int){'
                                       f'a:=make([]int,1);{body};return}}\nmain::proc(){{}}')
                checked = self.invoke('rust', 'check', flags=['-json-errors'])
                self.assertEqual(checked.returncode, int(not accepted), checked.stderr)
                if not accepted:
                    issue, = json.loads(checked.stderr)['errors']
                    self.assertEqual(issue['code'], 'thor/fn-owner-cleanup')

    def test_helper_result_keeps_whole_and_single_slot_ownership_distinct(self):
        # fn promotion clones populated slots, while proc results preserve the
        # original aliases. Both can return an owner in an unknown slot.
        for maker, length in itertools.product(('fn', 'proc'), (2, 8, 9, 2048)):
            typ = f'[{length}][]int'
            helper = f'place::{maker}(i:int)->{typ}{{a:=make([]int,1);rows:{typ};rows[i]=a;return rows}}'
            actions = [('return rows', typ, None),
                       ('return rows[j]', '[]int', 'thor/fn-owner-cleanup'),
                       ('delete(rows[j]);return nil', '[]int', 'thor/fn-owner-cleanup'),
                       ('rows[j]=nil;return rows', typ, 'thor/fn-owner-cleanup'),
                       ('delete(rows[j]);return rows', typ, 'thor/fn-safety')]
            if maker == 'fn' and length == 2:
                actions.append(('delete(rows[0]);delete(rows[1]);return nil', '[]int', None))
            for action, result_type, code in actions:
                with self.subTest(maker=maker, length=length, action=action):
                    self.source.write_text('package main\n' + helper + '\n' +
                                           f'f::fn(i,j:int)->{result_type}{{rows:=place(i);{action}}}\nmain::proc(){{}}')
                    checked = self.invoke('rust', 'check', flags=['-json-errors'])
                    self.assertEqual(checked.returncode, int(code is not None), checked.stderr)
                    if code:
                        errors = json.loads(checked.stderr)['errors']
                        self.assertIn(code, {e['code'] for e in errors}, errors)

    def test_whole_array_result_executes_at_compile_time_and_runtime(self):
        self.source.write_text('''package main
place :: fn(second: bool, n: $T) -> [2][]T {
    row := make([]T, 1)
    row[0] = n
    rows: [2][]T
    i := 1 if second else 0
    rows[i] = row
    return rows
}
main :: proc() {
    right := #run place(true, 42)
    if len(right[0]) != 0 || right[1][0] != 42 { panic("compile-time placement") }
    delete(right[1])
    choices := [2]bool{false, true}
    for second in choices {
        rows := place(second, 42)
        i := 1 if second else 0
        if len(rows[1-i]) != 0 || len(rows[i]) != 1 || rows[i][0] != 42 { panic("runtime placement") }
        rows[i][0] = 7
        delete(rows[i])
    }
}
''')
        for flags in ([], ['-debug'], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                executed = self.invoke('rust', flags=[*flags, '--track-allocations=basic'])
                self.assertEqual(executed.returncode, 0, executed.stderr)
                self.assertEqual(executed.stderr, '')

    def test_conditional_owner_in_helper_results_and_out_parameters(self):
        for optional in ('return', 'out'):
            required = 'out^=v;' if optional == 'return' else ''
            branches = ('if flag {return v}; return nil' if optional == 'return' else
                        'if flag {out^=v; return v}; out^=nil; return v')
            helper = f'choose::proc(out:^[]int,flag:bool)->[]int{{v:=make([]int,2);{required}{branches}}}'
            for slot, action in itertools.product(('result', 'out'), ('return', 'delete')):
                with self.subTest(optional=optional, slot=slot, action=action):
                    tail = 'return '+slot if action == 'return' else f'delete({slot}); return nil'
                    caller = f'f::fn(flag:bool)->[]int{{out:[]int; result:=choose(&out,flag); {tail}}}'
                    self.source.write_text(f'package main\n{helper}\n{caller}\nmain::proc(){{}}\n')
                    result = self.invoke('rust', 'check')
                    missing = slot == ('result' if optional == 'return' else 'out')
                    self.assertEqual(result.returncode, int(missing), result.stderr)
                    if missing:
                        self.assertIn('must be released or transferred', result.stderr)

    def test_out_parameter_selects_an_existing_owner_on_two_early_exits(self):
        for yes, no in itertools.product(('a', 'b'), repeat=2):
            helper = f'pick::proc(p:^[]int,flag:bool,a,b:[]int){{if flag{{p^={yes};return}};p^={no}}}'
            self.source.write_text('package main\n' + helper + '\n' +
                                   f'f::fn(flag:bool)->[]int{{{ALLOCATE} p:[]int;pick(&p,flag,a,b);return p}}\n'
                                   + 'main::proc(){}\n')
            result = self.invoke('rust', 'check', flags=['-json-errors'])
            self.assertEqual(result.returncode, 1, result.stderr)
            errors = json.loads(result.stderr)['errors']
            self.assertTrue(all(e.get('code') == 'thor/fn-owner-cleanup' for e in errors), errors)
            self.assertEqual({e['msgs'][0].split("'")[1] for e in errors},
                             (OWNERS - {yes}) | (OWNERS - {no}))

    def test_large_callback_array_has_the_same_transfer_rule_as_a_small_array(self):
        for length, left, right in itertools.product((2, 2048), ('a', 'empty'), ('a', 'empty')):
            with self.subTest(length=length, left=left, right=right):
                typ = f'[{length}]string'
                self.source.write_text(f'package main\nf::fn(cb:fn()->{typ},flag:bool)->{typ}{{'
                                       f'a:=cb();empty:{typ}; return {left} if flag else {right}}}\nmain::proc(){{}}')
                result = self.invoke('rust', 'check')
                missing = 'empty' in (left, right)
                self.assertEqual(result.returncode, int(missing), result.stderr)
                if missing:
                    self.assertIn("named allocation 'a'", result.stderr)


if __name__ == '__main__':
    unittest.main()
