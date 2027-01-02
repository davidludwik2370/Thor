"""Observe the values in the 4.1 survey independently of both project readers."""
import re
import unittest

from tests import test_rust_compiler as native
from verification.practical import composition_run
from verification.practical.indexing_cases import SURVEY


# For the simple reads, the array is [1,2,3]. A single i is 1 and a
# pair i,j is 0,1. In particular a[a[i]] reads a[2], and i-j is -1.
# Keep these expectations separate from the verification labels and edits.
EXPECT = {
    '1': 2, '-1': 3, 'i': 2, '-i': 3, 'i+1': 3, 'i-1': 1, '-i+1': 1, '(i)': 2,
    '1+i': 3, '1+1': 3, 'i+0+1': 3, 'i+j': 2, 'i+i': 3, 'i-j': 3, 'i*2': 3,
    'i*2-1': 2, 'i+(j-1)': 1, 'i+j*2': 3, 'a[i]': 3, 'pick()': 1, 'pick()+i': 2,
    'i+pick()': 2, 'pick()+pick()': 1, 'pick(i)': 2, 'read i': 2, 'read i+j': 2,
    'discard i': 2, 'discard i+j': 2, 'write i': '[1, 9, 3]', 'write i+j': '[1, 9, 3]',
    'compound i': '[1, 3, 3]', 'compound i+j': '[1, 3, 3]', 'slice i': '[2, 3]',
    'slice i+j': '[2, 3]', 'lazy i': 'true', 'lazy i+j': 'true', 'switch i': 'equal',
    'switch i+j': 'equal', 'nested i': 2, 'slice guard i': 2, 'nested i+j': 2,
    'slice guard i+j': 2, 'immutable index': 2, 'immutable pair': 2, 'field': 2,
    'unsigned': 2, 'local 3': 3, 'local 1+2': 3, 'local N': 3, 'local N+1': 3,
    'result N': 2, 'result N+0': 2, 'result N+1': 3, 'result 1+N': 3, 'result N*2': 4,
    'result direct': 2, 'local generic': 3, 'body 0': 1, 'body N-1': 2, 'body i': 2,
    'alias': 2, 'constant subscript': 2, 'comparison switch i': 'otherwise',
    'comparison switch i+j': 'otherwise',
}


def observed(name, source, number):
    # The original programs usually discard the value or immediately return.
    # Observe just the selected expression, final contents or taken branch.
    # Give each file's top-level declarations private names for one native build.
    declarations, body = source.removeprefix('package main\n').split('main :: proc() {\n')
    body, last = body.removesuffix('\n}\n').rsplit('\n    ', 1)
    if name.startswith('comparison switch '):
        declarations = declarations.replace('hit :: proc() {}', 'hit :: proc() {fmt.println("less")}')
        declarations = declarations.replace('miss :: proc() {}', 'miss :: proc() {fmt.println("otherwise")}')
    elif name.startswith('switch '):
        last = last.replace('case 2: return', 'case 2: fmt.println("equal"); case: fmt.println("other")')
    elif name.startswith(('write ', 'compound ')):
        last += '\n    fmt.println(a)'
    else:
        if name.startswith('lazy '):
            expression = last.removeprefix('if ').removesuffix(' do return')
        elif last.startswith('if '):
            expression = last.removeprefix('if ').removesuffix(' == 2 do return')
        elif last.startswith('_ = '):
            expression = last.removeprefix('_ = ')
            if name.startswith('result ') or expression == 'a':
                expression = f'len({expression})'
        else:
            raise ValueError(f'{name}: unreviewed observation')
        last = f'fmt.println({expression})'
    proc = f'{declarations}sample_{number} :: proc() {{\n{body}\n    {last}\n}}\n'
    for symbol in re.findall(r'^(\w+) ::', declarations, re.M):
        proc = re.sub(rf'\b{symbol}\b', f'{symbol}_{number}', proc)
    return proc


class IndexingAudit(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def test_native_observations_include_the_unmodeled_forms(self):
        self.assertEqual(set(SURVEY), set(EXPECT))
        procedures = [observed(name, row['source'], i) for i, (name, row) in enumerate(SURVEY.items())]
        calls = ''.join(f'    fmt.println({i})\n    sample_{i}()\n' for i in range(len(procedures)))
        source = 'package main\nimport "core:fmt"\n' + ''.join(procedures) + 'main :: proc() {\n' + calls + '}\n'
        expected = [str(value) for i, name in enumerate(SURVEY) for value in (i, EXPECT[name])]
        for profile in composition_run.PROFILES:
            with self.subTest(profile=profile):
                composition_run.run_one(source, profile, expected, None, native.RUST)
