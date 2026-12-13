"""Contracts describe effects on each normal return, never unconditional hints."""
import itertools
import json
from pathlib import Path
import unittest

from tests import test_project_build_contracts as base

SLOT = """
@(contract={.take(data) if ok, .owns(dst, data) if ok})
put :: proc(dst: ^[]int, data: []int, accept: bool) -> (ok: bool) {
    if !accept { return false }
    dst^ = data
    return true
}
"""
PUSH = """
@(contract={.take(data) if ok, .owns(list, data) if ok})
push :: proc(list: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(list, data) == 1
}
"""
MAYBE = """
@(contract={.take(data) if ok})
maybe :: proc(data: []int, accept: bool) -> (ok: bool) {
    if accept { delete(data) }
    return accept
}
"""
DIRECT = """
@(contract={.take(data), .owns(dst, data)})
store :: proc(dst: ^[]int, data: []int) { dst^ = data }
"""
FORWARD = """
@(contract={.take(data), .return_owned})
forward :: proc(data: []int) -> []int { return data }
"""


def program(helpers, body=''):
    return 'package main\n' + helpers + '\nmain :: proc() {\n' + body + '\n}\n'


class OwnershipTransfers(unittest.TestCase):
    setUpClass = classmethod(base.BuildContracts.setUpClass.__func__)
    setUp = base.BuildContracts.setUp
    invoke = base.BuildContracts.invoke
    verify = base.BuildContracts.verify

    def test_runtime_outcomes_debug_release_and_cached_edits(self):
        src = program(SLOT + PUSH.replace('[dynamic]', '[dynamic; 1]'), """
    first: []int
    x := make([]int, 2)
    x[0] = 42
    if put(&first, x, true) {
        if first[0] != 42 { panic("wrong owner") }
        delete(first)
    } else { delete(x); panic("unexpected rejection") }
    second: []int
    y := make([]int, 2)
    y[0] = 7
    if put(&second, y, false) { delete(second); panic("unexpected acceptance") }
    else {
        if y[0] != 7 { panic("caller lost the input") }
        delete(y)
    }
    list: [dynamic; 1][]int
    a := make([]int, 1)
    if !push(&list, a) { delete(a); panic("first append") }
    b := make([]int, 1)
    if push(&list, b) { panic("over capacity") } else { delete(b) }
    for row in list { delete(row) }
""")
        for flags in ([], ['-disable-assert'], base.base.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(src, command='run', flags=flags)
                self.verify(src.replace('delete(first)', 'delete(x)'), 'live owner',
                            command='build', flags=flags, at='x)\n    } else')
                self.verify(src.replace('== 1', '== 0'), 'result guard', command='build', flags=flags)
                self.verify(src, command='build', flags=flags)

    def test_two_outcome_cleanup_matrix(self):
        # The live id on success is the destination, on failure the original.
        # Ground truth does not consult the checker or depend on source order.
        for inverse, alias, yes, no in itertools.product([False, True], [False, True],
                                                         ['dst', 'data', None], ['dst', 'data', None]):
            with self.subTest(inverse=inverse, alias=alias, yes=yes, no=no):
                def release(which):
                    if not which:
                        return ''
                    name = 'other' if which == 'data' and alias else which
                    return f'delete({name})'
                cond = '!retained' if inverse else 'saved'
                text = 'dst: []int; data := make([]int, 3)\n'
                if alias:
                    text += 'other := data; _ = other\n'
                text += 'saved := put(&dst, data, true)\n'
                if inverse:
                    text += 'retained := !saved\n'
                text += f'if {cond} {{ {release(yes)} }} else {{ {release(no)} }}'
                self.verify(program(SLOT, text), None if (yes, no) == ('dst', 'data') else 'contract:')

    def test_transfer_shapes_and_forwarding(self):
        for source in [
            program(DIRECT, 'dst: []int; x := make([]int, 2); store(&dst, x); delete(dst)'),
            program(DIRECT.replace('.take(data)', '.write(dst), .take(data)'),
                    'dst: []int; store(data=make([]int, 3), dst=&dst); defer delete(dst)'),
            program(FORWARD, 'x := make([]int, 2); y ~:= forward(x); _ = y[1]'),
            program(FORWARD + 'wrap :: proc(a: []int) -> []int { return forward(a) }',
                    'x := make([]int, 2); y := wrap(x); delete(y)'),
            program(MAYBE.replace('.take', '.consume'),
                    'a := make([]int, 1); if !maybe(a, false) { delete(a) }'),
            program(SLOT.replace('if ok', 'if !ok').replace('return false', 'return !false')
                    .replace('return true', 'return false'),
                    'dst: []int; a := make([]int, 2); if put(&dst,a,true) {delete(a)} else {delete(dst)}'),
            program(SLOT.replace('if !accept { return false }\n    dst^ = data\n    return true',
                                 'if accept { dst^ = data }; return accept'),
                    'dst: []int; a := make([]int, 2); if put(&dst,a,true) {delete(dst)} else {delete(a)}'),
        ]:
            with self.subTest(source=source):
                self.verify(source, command='run')

    def test_conditional_call_through_helpers_and_aliases(self):
        helpers = PUSH + """
via :: proc(row: []int, table: ^[dynamic][]int) -> bool {
    return push(data=row, list=table)
}
"""
        body = """
    list := make([dynamic][]int, 0)
    defer delete(list)
    a := make([]int, 2)
    old := a[1:]
    call :: via
    success := call(a, &list)
    if success == false { _ = old[0]; delete(a) }
    for row in list { delete(row) }
"""
        self.verify(program(helpers, body), command='run')
        for old, new, msg in [
            ('if success == false', '_ = old[0]; if success == false', 'live owner'),
            ('if success == false', 'if success', 'live owner'),
            ('if success == false', 'if len(list) == 0', 'live owner'),
            ('a := make', 'a ~:= make', 'deferred or scoped'),
            ('success :=', 'defer delete(a); success :=', 'deferred or scoped'),
            ('call(a,', 'call(a[:],', 'whole owner'),
            ('call(a,', 'call(old,', 'whole owner'),
            ('success :=', 'delete(a); success :=', 'live owner'),
            ('success :=', 'delete(list); success :=', 'destination must be live'),
            ('for row in list { delete(row) }', '', 'deferred or scoped'),
            ('defer delete(list)', '', 'destination still owns'),
            ('success :=', 'copy_list := list; _ = copy_list; success :=', 'list header'),
        ]:
            with self.subTest(new=new):
                self.verify(program(helpers, body.replace(old, new)), msg)

    def test_bad_body_even_without_calls(self):
        for helper, old, new, error in [
            (DIRECT, 'dst^ = data', '', 'destination'),
            (DIRECT, 'dst^ = data', 'delete(data)', 'destination'),
            (DIRECT, 'dst^ = data', 'dst^ = make([]int, 2); delete(data)', 'caller-owned'),
            (DIRECT, 'dst^ = data', 'dst^ = data[:]', 'whole owner'),
            (DIRECT, 'dst^ = data', 'dst^ = data; delete(data)', 'live owner'),
            (DIRECT, 'dst^ = data', 'defer delete(data); dst^ = data', 'deferred'),
            (DIRECT, 'dst^ = data', 'old := data; dst^ = data; old[0] = 0', 'live owner'),
            (SLOT, 'return true', 'return false', 'different ownership'),
            (SLOT, 'return false', 'delete(data); return false', 'different owners'),
            (SLOT, 'if ok', 'if !ok', 'result guard'),
            (MAYBE, 'return accept', 'return !accept', 'result guard'),
            (MAYBE, 'return accept', 'return true', 'returned flag'),
            (MAYBE, 'if accept', 'if len(data) > 0', 'contract:'),
            (PUSH, '== 1', '== 0', 'result guard'),
            (PUSH, 'return append(list, data) == 1', 'append(list, data); return true', 'contract:'),
            (PUSH, 'return append(list, data) == 1', 'n := append(list, data); _ = n; return true', 'returned flag'),
            (FORWARD, 'return data', 'return data[:]', 'borrowed'),
            (FORWARD, 'return data', 'return make([]int, 2)', 'borrowed'),
        ]:
            with self.subTest(change=new):
                self.verify(program(helper.replace(old, new)), error)

    def test_missing_ambiguous_and_malformed_clauses(self):
        for old, new, msg in [
            ('.take(data) if ok, ', '', 'Pair .owns'),
            ('.take(data) if ok', '.take(data)', 'same result guard'),
            ('.take(data)', '.consume(data)', 'Pair .owns'),
            ('if ok', 'if accept', 'named bool'),
            ('if ok', 'if !', 'named bool result'),
            ('if ok', 'if ', 'named bool result'),
            ('if ok', 'if other', 'named bool'),
            ('.take', '.read', 'accept a result guard'),
            ('(ok: bool)', 'bool', 'named bool'),
            ('(ok: bool)', '(ok: int)', 'named bool'),
            ('(ok: bool)', '(ok: bool, n: int)', 'named bool'),
            ('.owns(dst, data)', '.owns(dst)', 'two parameter names'),
            ('.owns(dst, data)', '.owns(data, data)', 'cannot own itself'),
            ('.owns(dst, data)', '.owns(z, data)', 'Unknown parameter'),
            ('.owns(dst, data)', '.owns(dst, data) if ok, .owns(dst, data)', 'one destination'),
            ('.owns(dst, data)', '.owns(data, dst)', 'Pair .owns'),
            ('if ok, .owns', 'if ok, .read(dst), .owns', 'writable'),
            ('if ok, .owns', 'if ok, .take(data) if !ok, .owns', 'contract:'),
        ]:
            with self.subTest(new=new):
                self.verify(program(SLOT.replace(old, new)), msg)

    def test_whole_input_and_destination_are_distinct_and_live(self):
        for body, reason in [
            ('dst := make([]int, 1); store(&dst, a)', 'overwrite'),
            ('dst: []int; store(&dst, a); store(&dst, make([]int, 1))', 'empty'),
            ('dst: []int; store(&dst, a); delete(a)', 'live owner'),
            ('dst: []int; store(&dst, a); _ = dst', 'destination still owns'),
            ('dst: []int; store(&dst, a[1:])', 'whole owner'),
            ('dst: []int; store(&dst, []int{3})', 'whole owner'),
            ('dst: []int; buf: [3]int; store(&dst, buf[:])', 'whole owner'),
            ('dst: []int; flag := put(&dst, a, true); _ = dst[0]; _ = flag', 'Check the transfer result'),
            ('dst: []int; put(&dst, a, false)', 'conditional'),
            ('dst: []int; if put(&dst, make([]int,1), false) {delete(dst)}', 'conditional'),
            ('alias := a; out := forward(a); delete(out); _ = alias[0]', 'live owner'),
            ('out := forward(a); _ = out', 'returned owner'),
        ]:
            with self.subTest(body=body):
                self.verify(program(SLOT + DIRECT + FORWARD, 'a := make([]int, 3); ' + body), reason)
        helpers = DIRECT.replace('data: []int', 'data: []int, b: []int').replace(
            '.take(data)', '.read(b), .take(data)')
        self.verify(program(helpers, 'dst: []int; x:=make([]int,2); store(&dst,x,x[:]); delete(dst)'),
                    'alias')

    def test_append_count_evidence_and_cleanup(self):
        body = """
    list: [dynamic][]int
    defer delete(list)
    a := make([]int, 3)
    if push(&list, a) {
        for row in list { delete(row) }
    } else { delete(a) }
"""
        for recipe in ['return 1 == append(list,data)', 'return append(list,data) > 0',
                       'n, _ := append(list,data); return n != 0',
                       'ok = append(list,data) == 1; return',
                       'if append(list,data) == 1 { return true }; return false']:
            with self.subTest(recipe=recipe):
                self.verify(program(PUSH.replace('return append(list, data) == 1', recipe), body))
        mandatory = PUSH.replace(' if ok', '').replace(' -> (ok: bool)', '').replace(
            'return append(list, data) == 1', '_ = append(list, data) or_panic')
        direct = """list: [dynamic][]int
    x := make([]int, 2)
    push(&list, x)
    for row in list { delete(row) }
    delete(list)"""
        self.verify(program(mandatory, direct), command='run')
        self.verify(program(mandatory.replace(' or_panic', ''), direct), 'contract:')
        self.verify(program(mandatory, direct.replace('delete(list)', 'delete(list); delete(x)')), 'live owner')
        self.verify(program(mandatory, direct.replace('for row in list { delete(row) }', '')), 'outstanding rows')

    def test_independent_flags_cannot_discharge_each_other(self):
        body = """
    a := make([]int, 1)
    b := make([]int, 1)
    a_ok := maybe(a, true)
    b_ok := maybe(b, false)
    if !a_ok { delete(a) }
    if !b_ok { delete(b) }
"""
        self.verify(program(MAYBE, body), command='run')
        self.verify(program(MAYBE, body.replace('!a_ok', '!b_ok')), 'live owner')
        self.verify(program(MAYBE, body.replace('if !a_ok { delete(a) }', '')), 'conditional')

    def test_vet_rechecks_both_arms_without_inventing_a_double_release(self):
        for helper, body in [
            (MAYBE, 'a:=make([]int,2); if !maybe(a,true) {delete(a)}'),
            (SLOT, 'dst:[]int; a:=make([]int,2); if put(&dst,a,true) {delete(dst)} else {delete(a)}'),
            (PUSH, 'list:[dynamic][]int; defer delete(list); a:=make([]int,1); '
                   'if !push(&list,a) { delete(a) }; for row in list { delete(row) }'),
        ]:
            with self.subTest(helper=helper):
                self.source.write_text(program(helper, body))
                run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'], directory=True)
                self.assertEqual(run.returncode, 0, run.stderr)
                packet = json.loads(run.stderr)
                self.assertEqual(packet['memory_safety']['verdict'], 'safe', packet)
                self.assertFalse([e for e in packet['errors'] if e['code'].startswith(
                    ('thor/lifetime', 'thor/leak'))], packet)
        self.verify(program(MAYBE, 'a:=make([]int,2); if maybe(a,true) {delete(a)}'),
                    'live owner', command='vet')

    def test_cannot_pass_forwarding_off_as_release(self):
        for source, fn in [
            (FORWARD, 'return forward(input)'),
            (DIRECT, 'out: []int; store(&out, input); return out'),
        ]:
            template = """
@(contract={.take(input), .return_owned})
wrap :: proc(input: []int) -> []int { %s }
""" % fn
            text = program(source + template, 'x:=make([]int,2); result:=wrap(x); delete(result)')
            self.verify(text, command='run')
            self.verify(text.replace('.take(input)', '.consume(input)'), 'forwarded')

    def test_multiple_owners_and_early_return(self):
        helper = """
@(contract={.owns(left, a) if ok, .owns(right, b) if ok, .take(b) if ok, .take(a) if ok})
pair :: proc(left, right: ^[]int, a, b: []int, accept: bool) -> (ok: bool) {
    if !accept { return false }
    left^ = a
    right^ = b
    return true
}
"""
        text = program(helper, """
    first: []int; second: []int
    x := make([]int, 2)
    y := make([]int, 2)
    if !pair(&first, &second, x, y, true) { delete(x); delete(y); return }
    delete(first)
    delete(second)
""")
        self.verify(text, command='run')
        self.verify(text.replace('&second', '&first'), 'distinct')
        self.verify(text.replace('left^ = a', 'right^ = a'), 'empty')
        self.verify(text.replace('left, a)', 'right, a)'), 'receives with .owns')
        self.verify(text.replace(', x, y, true', ', x, x, true'), 'alias')

    def test_apply_and_guide_example(self):
        from tests.test_vet_capabilities import example
        text = example('conditional-transfer')
        # Leave the blank line where the attribute was erased. All emitted
        # executable statements, including cleanup, must be byte-identical.
        plain = text[:text.index('@(')] + '\n' + text[text.index('push ::'):]
        emitted = []
        for source in (plain, text):
            self.source.write_text(source)
            run = self.invoke('rust', 'transpile')
            self.assertEqual(run.returncode, 0, run.stderr)
            emitted.append(Path(run.stdout.strip()).read_bytes())
        self.assertEqual(*emitted)
        self.verify(text, command='run')
        run = self.invoke('rust', 'vet', ['--apply'])
        self.assertEqual(run.returncode, 0, run.stderr)
        changed = self.source.read_text()
        self.assertIn(text[text.index('@('):text.index('push ::')], changed)
        self.verify(changed, command='run')
        self.verify(changed.replace('if !push', 'if push'), 'live owner')

    def test_contract_on_separate_file_and_caller_cache(self):
        helper = self.app / 'take.thor'
        text = program('', '''
    a := make([]int, 2)
    if !maybe(a, false) { delete(a) }
''')
        helper.write_text('package main\n' + MAYBE)
        self.verify(text, directory=True)
        self.verify(text.replace('!maybe', 'maybe'), 'live owner', directory=True)
        helper.write_text('package main\n' + MAYBE.replace('return accept', 'return !accept'))
        self.verify(text, 'result guard', directory=True)
        helper.write_text('package main\n' + MAYBE)
        self.verify(text, directory=True)

    def test_element_types_and_the_callers_pending_obligations(self):
        for elem in ['byte', 'bool', 'f64', 'rune', 'u16']:
            with self.subTest(elem=elem):
                text = program(PUSH, """
    list ~:= make([dynamic][]int, 0)
    a := make([]int, 3)
    b := make([]int, 2)
    first := push(&list, a)
    if !first { delete(a) }
    second := push(&list, b)
    if !second { delete(b) }
    for row in list { delete(row) }
""").replace('[]int', '[]' + elem)
                self.verify(text)
                self.verify(text.replace('!second', '!first'), 'live owner')
                self.verify(text.replace('delete(row)', '_ = row'), 'deferred or scoped')

    def test_transfer_cannot_hide_in_short_circuit_or_optional_execution(self):
        # Both negative cases are only checked, never executed.
        for use in ('result := false && maybe(a, true); _ = result',
                    'result := maybe(a, true) == maybe(b, true); _ = result'):
            with self.subTest(use=use):
                self.verify(program(MAYBE, 'a:=make([]int,1); b:=make([]int,1); ' + use), 'contract:')
