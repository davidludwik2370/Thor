"""Generated call-boundary lifetime cases. Only the live programs are executed."""
import itertools
import unittest

from tests import test_fn_safety as safety
from tests import test_lifetime_vet as lifetime
from tests import test_rust_compiler as native


DECLARATIONS = """Reader :: fn([]int) -> int
Holder :: struct { read: Reader, row: []int }
count :: fn(row: []int) -> int { len(row) }
count_generic :: fn(row: []$T) -> int { len(row) }
forward :: fn(row: []$T, cb: fn([]T)->int) -> int { cb(row) }
"""
ALIASES = {
    'copy': 'alias := row',
    'view': 'alias := row[1:][1:]',
    'field': 'holder := Holder{count, row[2:]}; alias := holder.row',
}
CALLS = {
    'direct': 'count(alias)',
    'generic': 'count_generic(alias)',
    'field': 'reader := Holder{count, nil}; cb := reader.read; cb(alias)',
    'forward': 'forward(cb=count, row=alias)',
}


def generated(live, *, checked_caller=False):
    # A projection in the callback body exercises the mandatory fn checker.
    # A header-only callback isolates the separate call-site contract in vet.
    declarations = DECLARATIONS.replace('len(row)', 'int(row[0])') if checked_caller else DECLARATIONS
    lines = [declarations]
    cases = []
    for alias, call, cleanup in itertools.product(ALIASES, CALLS, ('explicit', 'deferred')):
        name = f'case_{alias}_{call}_{cleanup}'
        cases.append(name)
        signature = 'fn() -> int' if checked_caller else 'proc()'
        lines += [f'{name} :: {signature} {{', 'row := make([]int, 5)', ALIASES[alias]]
        *setup, expression = CALLS[call].split('; ')
        lines.extend(setup)
        if cleanup == 'deferred':
            if live:
                lines.append('defer delete(row)')
            else:
                lines.append('{ defer delete(row) }')
        elif not live:
            lines.append('delete(row)')
        size = 0 if checked_caller else (5 if alias == 'copy' else 3)
        lines.append(f'if {expression} != {size} {{ panic("{name}") }} // check {name}')
        if live and cleanup == 'explicit':
            lines.append('delete(row)')
        if checked_caller:
            lines.append('return 1')
        lines.append('}')
    lines += ['main :: proc() {', *(('_ = ' if checked_caller else '')+name+'()' for name in cases), '}']
    return '\n'.join(lines)


class GeneratedFnSafetyTests(unittest.TestCase):
    setUpClass = classmethod(lifetime.LifetimeVetTests.setUpClass.__func__)
    setUp = lifetime.LifetimeVetTests.setUp
    invoke = lifetime.LifetimeVetTests.invoke
    vet = lifetime.LifetimeVetTests.vet
    compare = native.RustCompilerTests.compare
    check = safety.FnSafetyTests.check

    def test_each_released_argument_is_reported_at_its_call(self):
        findings = self.vet(generated(False), checks='lifetime', flags=['--unverified'])
        lines = self.source.read_text().splitlines()
        expected = {i for i, line in enumerate(lines, 1) if '// check ' in line}
        actual = {f['pos']['line'] for f in findings if f['code'] == 'thor/lifetime'}
        self.assertEqual(actual, expected, [(f['pos']['line'], f['msgs'][0]) for f in findings])

    def test_live_alias_callback_cleanup_combinations(self):
        code = generated(True)
        self.assertEqual(self.vet(code, flags=['--unverified']), [])
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare('package main\n'+code, flags=['--comptime=required', *flags])

    def test_checked_fn_callers_and_callbacks_that_read_the_view(self):
        live = generated(True, checked_caller=True)
        result, findings = self.check(live)
        self.assertEqual(result.returncode, 0, findings)
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare('package main\n'+live, flags=['--comptime=required', *flags])
        bad = generated(False, checked_caller=True)
        result, findings = self.check(bad)
        self.assertEqual(result.returncode, 1, findings)
        lines = self.source.read_text().splitlines()
        expected = {i for i, line in enumerate(lines, 1) if '// check ' in line}
        actual = {f['pos']['line'] for f in findings if f.get('code') == 'thor/fn-safety'}
        self.assertEqual(actual, expected, findings)

    def test_compile_time_alias_callback_and_cleanup_combinations(self):
        holders = ['cb := count', 'table := [1]Reader{count}; cb := table[0]']
        for binding, cleanup in itertools.product(holders, ('defer delete(row)', 'delete(row)')):
            with self.subTest(binding=binding, cleanup=cleanup):
                body = ['row := make([]int, 5)', 'alias := row[1:]', binding]
                if cleanup.startswith('defer'):
                    body.append(cleanup)
                body.append('n := forward(alias, cb)')
                if cleanup.startswith('delete'):
                    body.append(cleanup)
                body.append('return n')
                src = ('package main\n'+DECLARATIONS+'compute :: fn() -> int {\n'+'\n'.join(body)
                       +'\n}\nANSWER :: #run compute()\nmain :: proc(){if ANSWER != 4 {panic("wrong result")}}')
                self.compare(src, flags=['--comptime=required'])


if __name__ == '__main__':
    unittest.main()
