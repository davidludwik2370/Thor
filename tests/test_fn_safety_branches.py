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
        accepted = rejected = conservative = 0
        while batch := list(itertools.islice(cases, 128)):
            lines = ['package main', 'main :: proc() {}']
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
                # Both reads are side-effect free. Give each its own diagnostic
                # line so rejecting one cannot conceal a missed read of the other.
                for alias, probe, verdict in zip(('x', 'y'), ('v := x[0]', 'return v + y[0]'), verdicts):
                    lines.append(probe)
                    probes[len(lines)] = (verdict, header + f'return {alias}[0] }}')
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
            for line, (verdict, witness) in probes.items():
                if verdict == 'unsafe':
                    self.assertTrue(line in reported, 'Missed unsafe read:\n' + witness)
                    rejected += 1
                elif line in reported:
                    self.assertEqual(verdict, 'correlated', 'Rejected safe read:\n' + witness)
                    conservative += 1
                else:
                    accepted += 1
        # Pin the coverage of the input grammar, not the number of conservative
        # rejections: improved correlation tracking can accept those safely.
        self.assertEqual(rejected, 4340)
        self.assertEqual(accepted + rejected + conservative, 17350)
        print(f'Bounded branch reads: {accepted} safe accepted, {rejected} unsafe rejected, '
              f'{conservative} safe conservatively rejected.')
