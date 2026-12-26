"""Compare independently calculated events, both Lean semantics and native Thor."""

from itertools import product
import json
from pathlib import Path
import shutil
import unittest

from tests import test_rust_compiler as base
from tools import verify_translation as verify

FIX = Path(__file__).parent / 'fixtures/composition'


def events(bound, jump, when_value):
    # Construct the visible events without simulating generated helpers.
    result = []
    for i in range(3):
        for j in range(2):
            result.extend([1, 2, 3])
            if i < bound:
                entry = 1
                result.append(4)
            elif i == bound:
                entry = 2
                result.extend([5, 6])
            else:
                entry = 0
                result.append(5)
            result.extend([20 + entry, 8])
            if entry == when_value and j == 0:
                if jump == 1:
                    break
                if jump == 2:
                    return result + [9, 7, 10]
                if jump == 3:
                    return result + [9, 10]
        result.append(9)
    return result + [7, 10]


def expected():
    return [events(*args) for args in product(range(4), range(4), range(3))]


class Nesting(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_both_semantics(self):
        with verify.kernel((*verify.PROJECT_MODELS, 'ThorProducts')) as (lean, _):
            lean(str(FIX / 'products.lean'))
            traces = lean(str(FIX / 'trace.lean')).splitlines()
        source, target = map(json.loads, traces)
        self.assertEqual(source, expected())
        self.assertEqual(target, expected())

    def test_native(self):
        self.source.write_bytes((FIX / 'trace' / 'main.thor').read_bytes())
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                actual = [list(map(int, row.split())) for row in result.stdout.splitlines()]
                self.assertEqual(actual, expected())

    def test_compound_projection(self):
        self.source.write_bytes((FIX / 'products' / 'main.thor').read_bytes())
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.split(), ['1', '2', '42', '9'])
