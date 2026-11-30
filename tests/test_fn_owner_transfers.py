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
