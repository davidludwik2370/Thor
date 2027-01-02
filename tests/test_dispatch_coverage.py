"""Paired Stage 3. Rejected calls are checked statically only."""
from copy import deepcopy
import json
import unittest

from tests import test_rust_compiler as base
from verification.practical import dispatch_cases as gen, dispatch_replay as replay


def native_programs():
    # Execute both choices of every all-live fixture. Each generic declaration
    # is reused across several call sites, including reordered named inputs.
    for scalar in gen.TYPES:
        for form in range(len(gen.FORMS)):
            body, checks = ['package main'], ['main :: proc() {']
            cases = [t for t in gen.trials() if not t.retired and t.form == form and t.scalar == scalar]
            body.append(cases[0].declarations())
            for i,t in enumerate(cases):
                body.append(t.function(f'pick{i}'))
                for flag,reader in zip(('false','true'),gen.ROUTES[t.route],strict=True):
                    checks += [f'n{i}{flag} := pick{i}({flag})',
                               f'r{i}{flag} := #runtime pick{i}({flag})',
                               f'if n{i}{flag} != {(19,53)[reader]} || r{i}{flag} != {(19,53)[reader]} '
                               f'{{ panic("{t.name}-{flag}") }}']
            yield '\n'.join(body+checks+['}', ''])


def many(count, retire=False):
    # Mix a generic reader with concrete alternatives. Dropping it changes
    # both the answer and the number compared to the implementation limit.
    declarations = [f'c{i} :: fn(x: []int) -> int {{ return {i} }}' for i in range(count-1)]
    declarations.append(f'c{count-1} :: fn(x: []$T) -> int {{ return int(x[0]) }}')
    choices = [f'if n == {i} {{ f = c{i} }}' for i in range(1,count)]
    return '\n'.join(['package main','C :: fn(x: []int) -> int',*declarations,
                      'choose :: fn(n: int) -> int {', 'f: C = c0', *choices,
                      'xs := make([]int,1)', 'xs[0] = 97',
                      ('' if retire else 'defer ')+'delete(xs)', 'return f(xs)', '}',
                      'main :: proc() {',
                      f'a := choose({count-1})', 'b := choose(1)',
                      'if a != 97 || b != 1 { panic("target") }', '}', ''])


MULTI = """package main
C :: fn(x: []int) -> int
D :: fn(x: []i32) -> int
same :: fn(x: []$T) -> int {
    when T == int { return int(x[0])+1 }
    else { return int(x[0])+2 }
}
sample :: fn() -> int {
    a := make([]int,1)
    b := make([]i32,1)
    a[0] = 4
    b[0] = 6
    defer delete(a)
    defer delete(b)
    f: C = same
    g: D = same
    return f(a)*100 + g(b)
}
main :: proc() {
    answer := sample()
    at_compile_time :: #run sample()
    if answer != 508 || at_compile_time != 508 { panic("specialization") }
}
"""

SWAPPED = """package main
F :: fn(first: []int, second: []i32) -> int
G :: fn(first: []i32, second: []int) -> int
generic :: fn(x: []$T, y: []$U) -> int {
    when T == int { return int(x[0]) }
    else { return int(y[0]) }
}
pick :: fn() -> int {
    a := make([]int,1)
    b := make([]i32,1)
    a[0] = 7
    b[0] = 3
    defer delete(a)
    defer delete(b)
    f: F = generic
    g: G = generic
    n := f(a,b)
    m := g(second=a, first=b)
    return n*10 + m
}
main :: proc() { n := #runtime pick(); if n != 77 { panic("types") } }
"""

OVERLOAD = """package main
specific :: fn(x:int) -> int { return x+1 }
other :: fn(x:$T) -> int { return 43 }
select_number :: proc{specific, other}
run_it :: fn(x:int) -> int { return select_number(x) }
main :: proc() {
    a := run_it(6)
    b := select_number(i32(6))
    if a != 7 || b != 43 { panic("overload") }
}
"""


class DispatchCompilerTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    command_timeout = 120

    def native(self, src):
        self.source.write_text(src,newline='')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust',flags=flags)
                self.assertEqual(result.returncode,0,result.stderr[:1100])

    def diagnostic(self, src, command, text, call):
        self.source.write_text(src,newline='')
        result = self.invoke('rust',command,flags=['-json-errors'])
        self.assertEqual(result.returncode,1,result.stderr[:600])
        packet = json.loads(result.stderr)
        errors = [e for e in packet['errors'] if e['type']=='error']
        # A budget stop can also report missing provenance at the return.
        relevant = [e for e in errors if text in e['msgs'][0]]
        self.assertEqual(len(relevant),1,errors)
        pos = relevant[0]['pos']
        self.assertEqual(src[pos['offset']:pos['end_offset']],call)
        if 'released' in text:
            self.assertEqual(len(errors),1)
            self.assertEqual(relevant[0]['code'],'thor/fn-safety')
        else:
            self.assertEqual(relevant[0]['code'],'thor/fn-safety-unverified')

    def test_selection_in_three_native_modes(self):
        count = 0
        for i,src in enumerate(native_programs()):
            with self.subTest(batch=i):
                self.native(src)
            count += src.count('panic(')
        self.assertEqual(count,240)

    def test_cannot_rank_away_a_runtime_alternative(self):
        for index,cmd in enumerate(('transpile','check','build','vet')):
            for form,stale in ((0,2),(1,1)):
                t = gen.Trial(('branch','reverse','field','snapshot')[index],form,
                              gen.TYPES[index%2],bool(index%2),stale)
                with self.subTest(case=t.name,command=cmd):
                    self.diagnostic(t.program(),cmd,'storage was released',t.call)

    def test_eight_targets_and_overflow(self):
        self.diagnostic(many(9),'transpile','more than eight callback alternatives','f(xs)')
        self.diagnostic(many(8,True),'vet','storage was released','f(xs)')
        self.native(many(8))

    def test_same_body_two_substitutions_and_compile_time(self):
        self.native(MULTI)

    def test_parenthesized_callbacks_select_at_compile_time_and_runtime(self):
        t = gen.Trial('conditional',2,'int',False,0)
        src = t.program().split('main :: proc')[0].replace(
            'left if flag else right','((left)) if flag else (right)')
        self.native(src+"""main :: proc() {
    first :: #run pick(false)
    second :: #run pick(true)
    a := #runtime pick(false)
    b := #runtime pick(true)
    if first != 53 || second != 19 || a != 53 || b != 19 { panic("conditional") }
}
""")

    def test_same_body_reverses_its_read_set(self):
        # The first specialization reads x and the second reads y. Both
        # must read a, even with swapped named argument order at the call.
        self.native(SWAPPED)
        alternate = SWAPPED.replace('defer delete(b)','delete(b)')
        expired = SWAPPED.replace('defer delete(a)','').replace(
            '    m :=','    delete(a)\n    m :=')
        for cmd in ('check','vet'):
            self.source.write_text(alternate,newline='')
            valid = self.invoke('rust',cmd,flags=['-json-errors'])
            self.assertEqual(valid.returncode,0,valid.stderr)
            if cmd == 'vet':
                self.assertEqual(json.loads(valid.stderr)['memory_safety']['verdict'],'safe')
            self.diagnostic(expired,cmd,'storage was released','g(second=a, first=b)')

    def test_true_overloads_still_rank_by_type(self):
        self.native(OVERLOAD)


class DispatchEvidenceTests(unittest.TestCase):
    def test_panel_is_balanced_and_rejects_altered_conclusions(self):
        cases = replay.schedule()
        rows = list(map(replay.predict,cases))
        summary = replay.audit(rows)
        self.assertEqual(len({t.program() for t in cases}),360)
        self.assertEqual(summary['counts'],dict(accepted=180,rejected=180,analysis=540,call=780,consume=780))
        self.assertEqual(len(summary['refused']),21)
        for wrong in (rows[1:],rows+rows[:1],rows[::-1]):
            with self.assertRaises(ValueError):
                replay.audit(wrong)

    def test_complete_keys_and_argument_provenance(self):
        trial = gen.Trial('reverse',2,'i32',True,0)
        row = replay.predict(trial)
        calls = [e for e in row[3] if e[0]=='call']
        self.assertEqual([e[3] for e in calls],[{'T':'i32'},{'T':'i32','U':'i32'}]*2)
        self.assertLess(calls[0][4][0][0][0],calls[0][4][1][0][0])
        for i in (1,3,6,8):
            for j in (1,2,3,4):
                bad = deepcopy(row)
                bad[3][i][j] = None
                with self.subTest(event=i,field=j), self.assertRaises(ValueError):
                    replay.validate(trial,bad)

    def test_narrowed_targets_read_only_their_actual_input(self):
        for route,reader in [('saved',0),('last',1),('field-copy',0),('table-copy',1)]:
            for retired in (1,2):
                t = gen.Trial(route,0,'int',False,retired)
                self.assertEqual(t.rejected,reader+1==retired)
                effects = [e[2][1] for e in replay.predict(t)[3] if e[0]=='consume']
                self.assertEqual(effects,[[['input',reader]]]*(1 if t.rejected else 2))
