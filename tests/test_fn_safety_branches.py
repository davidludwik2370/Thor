"""Bounded differential check of payload reads after one runtime branch."""
import itertools
import json
from pathlib import Path
import unittest

from tests import test_rust_compiler as native


# x and y start as copies of the owners a and b. A fresh view is always
# nonempty and starts at index 1. Copying an alias only copies its header.
OPERATIONS = {
    ('x', 'a'): 'x = a[1:]', ('x', 'b'): 'x = b[1:]',
    ('y', 'a'): 'y = a[1:]', ('y', 'b'): 'y = b[1:]',
    ('x', 'y'): 'x = y', ('y', 'x'): 'y = x',
    ('delete', 'a'): 'delete(a)', ('delete', 'b'): 'delete(b)',
}


def concrete_path(operations):
    backing = {'a': 'a', 'b': 'b', 'x': 'a', 'y': 'b'}
    freed = set()
    for target, source in operations:
        if source in freed:
            # Taking a fresh view of released storage or releasing it twice
            # already breaks the prefix. Isolate the safety of the final read.
            return None
        if target == 'delete':
            freed.add(source)
        else:
            backing[target] = backing[source]
    return backing, freed


def branch_cases():
    # Every placement of 0..3 operations before, inside either arm, or after
    # the if. Each final payload read is the (at most) fourth operation.
    for size in range(4):
        for ops in itertools.product(OPERATIONS, repeat=size):
            for i, j, k in itertools.combinations_with_replacement(range(size + 1), 3):
                before, yes, no, after = ops[:i], ops[i:j], ops[j:k], ops[k:]
                paths = (concrete_path(before + yes + after), concrete_path(before + no + after))
                if None in paths:
                    continue
                verdicts = []
                for alias in ('x', 'y'):
                    if any(backing[alias] in freed for backing, freed in paths):
                        verdicts.append('unsafe')
                    elif any(backing[alias] in freed for backing, _ in paths for _, freed in paths):
                        # Each real path is safe. A checker that forgets which
                        # branch selected the owner can conservatively reject it.
                        verdicts.append('correlated')
                    else:
                        verdicts.append('safe')
                yield (before, yes, no, after), verdicts


def statements(ops):
    return ''.join(OPERATIONS[op] + '; ' for op in ops)


class BranchAliasTests(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def test_bounded_alias_reads_after_if(self):
        cases = branch_cases()
        probes_by_kind = {
            'direct': ('v := x[0]', 'return v + y[0]'),
            'helper': ('_ = first(x)', '_ = first(y)'),
            'defer': ('{ defer _ = x[0] }', '{ defer _ = y[0] }'),
        }
        counts = {kind: {'safe': 0, 'correlated': 0, 'unsafe': 0} for kind in probes_by_kind}
        while batch := list(itertools.islice(cases, 128)):
            lines = ['package main', 'first :: fn(row: []int) -> int { row[0] }', 'main :: proc() {}']
            probes = {}
            expected_cleanup = set()
            for index, ((before, yes, no, after), verdicts) in enumerate(batch):
                header = (f'branch_{index} :: fn(flag: bool) -> int {{ '
                          'a := make([]int, 2); b := make([]int, 2); x := a; y := b; '
                          f'{statements(before)}if flag {{ {statements(yes)}}} '
                          f'else {{ {statements(no)}}}; {statements(after)}')
                lines.append(header)
                live = set().union(*({'a', 'b'} - concrete_path(before + arm + after)[1] for arm in (yes, no)))
                expected_cleanup.update((len(lines), name) for name in live)
                # Check each independent access at its own source location.
                # Each deferred read runs at the end of its inner block.
                for kind in ('helper', 'defer', 'direct'):
                    for probe, verdict in zip(probes_by_kind[kind], verdicts):
                        lines.append(probe)
                        probes[len(lines)] = (kind, verdict, header + probe + ' }')
                lines.append('}')

            self.source.write_text('\n'.join(lines) + '\n')
            result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
            findings = json.loads(result.stderr)['errors'] if result.stderr.strip() else []
            self.assertEqual(result.returncode, int(bool(findings)), result.stderr[:1200])
            reported = set()
            cleanup = set()
            for finding in findings:
                self.assertEqual(Path(finding['pos']['file']), self.source, finding)
                line = finding['pos']['line']
                if finding.get('code') == 'thor/fn-owner-cleanup':
                    cleanup.add((line, lines[line-1][finding['pos']['column']-1]))
                    continue
                self.assertIn(line, probes, finding)
                self.assertIn(finding.get('code'), ('thor/fn-safety', 'thor/fn-safety-unverified'), finding)
                message = ' '.join(finding['msgs'])
                self.assertTrue('released on a reachable path' in message or
                                'correlated liveness' in message, finding)
                reported.add(line)
            self.assertEqual(cleanup, expected_cleanup)
            for line, (kind, verdict, witness) in probes.items():
                self.assertEqual(line in reported, verdict == 'unsafe', witness)
                counts[kind][verdict] += 1
        for kind, count in counts.items():
            self.assertEqual(count, {'safe': 12454, 'correlated': 556, 'unsafe': 4340}, kind)

    def test_helper_and_deferred_reads_survive_a_repaired_view(self):
        # Both branch outcomes own the current header. Reserve once more after
        # the read so the final delete has one exact owner on both paths.
        self.source.write_text("""package main
first :: fn(row: []$T) -> T { row[0] }
checked_helper :: proc(flag: bool) -> int {
    xs := make([dynamic]int, 1, 2)
    xs[0] = 7
    view := xs[:]
    if flag {
        reserve(&xs, 16)
        xs[0] = 11
        view = xs[:]
    }
    alias := view
    result := first(alias)
    { defer result += first(view) }
    reserve(&xs, 128)
    delete(xs)
    return result
}
f :: fn(flag: bool) -> int { checked_helper(flag) }
Before :: #run f(false)
After :: #run f(true)
main :: proc() {
    a := f(false)
    b := f(true)
    if a != 14 || b != 22 || Before != a || After != b { panic("incorrect selected view") }
}
""")
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=['--fn-safety=strict', '--comptime=required',
                                                    '-thread-count:1', *flags])
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_helper_defer_and_nested_branch_effects_at_the_actual_read(self):
        prefix = """package main
first :: proc(row: []int) -> int { return row[0] }
drop :: proc(row: []int) { delete(row) }
index_after_drop :: proc(row: []int) -> int { delete(row); return 0 }
get :: proc(row: []int, i: int) -> int { return row[i] }
rebind :: proc(dest: ^[]int, row: []int) { dest^ = row }
test :: fn(flag, again: bool) -> int {
    a := make([]int, 2)
    b := make([]int, 2)
    x := a
    if flag { x = b; delete(a) }
"""
        # The two named owners intentionally have outstanding cleanup on some
        # paths. Check the independent read (or cleanup) at its exact column.
        cases = [
            ('alias := x[1:]\nreturn first(alias)', 'first(alias)', False),
            ('c := make([]int, 1)\ndrop(c)\nreturn first(x)', 'first(x)', False),
            ('if again { x = b }\nreturn first(x)', 'first(x)', False),
            ('if again { x = a }\nreturn first(x)', 'first(x)', True),
            ('n := 0\n{ defer n = first(x) }\nreturn n', 'first(x)', False),
            ('n := 0\n{ defer n = first(x); defer drop(a) }\nreturn n', 'first(x)', True),
            ('y := x\n{ defer drop(a) }\nreturn first(y)', 'first(y)', True),
            ('return x[index_after_drop(a)]', 'x[index_after_drop(a)]', True),
            ('return get(x, index_after_drop(a))', 'get(x, index_after_drop(a))', True),
            ('box := [2][]int{x, a}\nreturn first(box[0])', 'first(box[0])', False),
            ('box := [2][]int{x, a}\nreturn first(box[1])', 'first(box[1])', True),
            ('n := 0\n{ defer n = first(x); x = a }\nreturn n', 'first(x)', True),
            ('rebind(&x, a)\nreturn first(x)', 'first(x)', True),
            ('drop(b)\nreturn first(x)', 'first(x)', True),
            ('drop(x)\nreturn 0', 'drop(x)', True),
        ]
        for body, token, unsafe in cases:
            with self.subTest(body=body):
                text = prefix + body + '\n}\nmain :: proc() {}\n'
                self.source.write_text(text)
                result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
                findings = json.loads(result.stderr)['errors']
                self.assertEqual(result.returncode, 1)
                self.assertTrue(any(f.get('code') == 'thor/fn-owner-cleanup' for f in findings))
                offset = len(prefix) + body.index(token)
                position = (text.count('\n', 0, offset) + 1, offset - text.rfind('\n', 0, offset))
                safety = {(f['pos']['line'], f['pos']['column']) for f in findings
                          if f.get('code') in ('thor/fn-safety', 'thor/fn-safety-unverified')}
                self.assertEqual(position in safety, unsafe, findings)
                if not unsafe:
                    self.assertFalse(safety, findings)

    def test_relocation_after_join_invalidates_earlier_views(self):
        # An unchanged second arm must not revive the captured proof. A fresh
        # slice of the current header in the relocating arm repairs it.
        prefix = """package main
first :: proc(row: []int) -> int { return row[0] }
f :: fn(flag, again: bool) -> int {
    xs := make([dynamic]int, 1, 2)
    view := xs[:]
    if flag { reserve(&xs, 16); view = xs[:] }
"""
        for grow, repair in itertools.product(('reserve(&xs, 128)', 'grow(&xs)'), (False, True)):
            with self.subTest(grow=grow, repair=repair):
                helpers = 'grow :: proc(xs: ^[dynamic]int) { reserve(xs, 128) }\n'
                start = prefix.replace('f :: fn', helpers + 'f :: fn')
                body = '    if again { ' + grow + ('; view = xs[:]' if repair else '') + ' }\n'
                text = start + body + '    return first(view)\n}\nmain :: proc() {}\n'
                self.source.write_text(text)
                result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
                findings = json.loads(result.stderr)['errors']
                self.assertEqual(result.returncode, 1)
                safety = {f['pos']['line'] for f in findings if f.get('code') != 'thor/fn-owner-cleanup'}
                call_line = len(start.splitlines()) + 1
                read_line = call_line + 1
                self.assertEqual(read_line in safety, not repair, findings)
                # A helper summary that may release its input still needs the
                # ordinary cleanup proof, independently of the later read.
                permitted = {call_line} if grow.startswith('grow') else set()
                self.assertFalse(safety - permitted - {read_line}, findings)

    def test_growth_with_known_spare_capacity_preserves_a_selected_view(self):
        for capacity, moves in ((4, False), (32, True)):
            with self.subTest(capacity=capacity):
                self.source.write_text(f"""package main
f :: fn(flag: bool) -> int {{
    a := make([]int, 1)
    buf := make([dynamic]int, 1, 8)
    view := a
    if flag {{ view = buf[:]; delete(a) }}
    reserve(&buf, {capacity})
    return view[0]
}}
main :: proc() {{}}
""")
                result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
                findings = json.loads(result.stderr)['errors']
                self.assertEqual(result.returncode, 1)
                reads = [f['pos']['line'] for f in findings if f.get('code') != 'thor/fn-owner-cleanup']
                self.assertEqual(reads, [8] if moves else [], findings)

    def test_read_proof_does_not_transfer_ownership(self):
        self.source.write_text("""package main
f :: fn(flag: bool) -> []int {
    a := make([]int, 1)
    b := make([]int, 1)
    x := a
    if flag { x = b; delete(a) }
    _ = x[0]
    return x
}
main :: proc() {}
""")
        result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
        findings = json.loads(result.stderr)['errors']
        self.assertEqual(result.returncode, 1)
        safety = [(f['pos']['line'], ' '.join(f['msgs'])) for f in findings
                  if f.get('code') in ('thor/fn-safety', 'thor/fn-safety-unverified')]
        self.assertEqual({line for line, _ in safety}, {8}, findings)
        self.assertTrue(any('result' in message for _, message in safety), findings)

    def test_expression_results_keep_the_selected_branch(self):
        prefix = """package main
drop_pick :: proc(a, b: []int) -> []int { delete(a); return b }
maybe :: proc(a: []int, ok: bool) -> ([]int, bool) { return a, ok }
f :: fn(flag: bool) -> int {
    a := make([]int, 1)
    b := make([]int, 1)
"""
        for selection in (
                'x := flag ? drop_pick(a,b) : a',
                'x := drop_pick(a,b) if flag else a',
                'x := switch flag { case true: drop_pick(a,b); case: a }',
                'x := maybe(a,flag) or_else drop_pick(a,b)'):
            with self.subTest(selection=selection):
                lines = prefix.splitlines() + selection.splitlines()
                lines += ['n := x[0]', 'return n + a[0]', '}', 'main :: proc() {}']
                self.source.write_text('\n'.join(lines) + '\n')
                result = self.invoke('rust', 'check', flags=['--comptime=required', '-json-errors'])
                findings = json.loads(result.stderr)['errors']
                self.assertEqual(result.returncode, 1)
                # Only the unconditional read of the original owner is stale.
                other = [f for f in findings if f.get('code') != 'thor/fn-owner-cleanup']
                self.assertEqual([(f['pos']['line'], f['pos']['column']) for f in other],
                                 [(lines.index('return n + a[0]') + 1, 12)], findings)
