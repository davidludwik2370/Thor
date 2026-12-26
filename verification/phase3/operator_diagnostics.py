"""Compare the diagnostic obligations in P3ArithmeticCases and Boundary.

This is a conformance check. No successful compilation of a required
rejection is treated as a passing test. Do not execute a disputed case.
"""
import json
from pathlib import Path
import subprocess
import tempfile

from .standalone import THOR

SOURCE = Path(__file__).parent / 'fixtures/arithmetic/main.thor'


def cases():
    for exponent in ('-1', '(1-2)'):
        expr = 'n ** ' + exponent
        text = ('package main\nvalue :: proc(n: int) -> int { return ' + expr +
                ' }\nmain :: proc() { if value(4) == 10 { return } }\n')
        yield expr, text, 'nonnegative exponent', expr
    combined = 'T in [int, Same] && T not_in [int]'
    text = SOURCE.read_text().replace('T not_in [bool]', 'T not_in [int]')
    yield 'compound predicate', text, 'clause evaluated to false', combined


def probe():
    issues = []
    with tempfile.TemporaryDirectory(prefix='phase3-arithmetic-') as folder:
        root = Path(folder)
        path = root / 'main.thor'
        for case, text, reason, span in cases():
            if text.count(span) != 1:
                raise ValueError('diagnostic anchor is ambiguous in ' + case)
            path.write_text(text)
            start = text.encode().index(span.encode())
            end = start + len(span.encode())
            for action in ('check', 'build', 'vet'):
                result = subprocess.run([THOR, action, '--diagnostic-format=json'],
                                        cwd=root, timeout=90, capture_output=True, text=True)
                errors = [e for e in json.loads(result.stderr)['errors'] if e['type'] == 'error']
                if result.returncode == 0 and not errors:
                    issues.append(f'thor {action} accepted {case}')
                    continue
                if result.returncode != 1 or not errors or reason not in errors[0]['msgs'][0]:
                    raise RuntimeError(f'Unexpected {action} result for {case}: {result.stderr}')
                pos = errors[0]['pos']
                if Path(pos['file']).resolve() != path.resolve():
                    raise RuntimeError('diagnostic names a different source')
                actual = pos['offset'], pos['end_offset']
                if actual != (start, end):
                    issues.append(f'thor {action} highlighted {actual} for {case}, expected {(start, end)}')
    return issues


if __name__ == '__main__':
    differences = probe()
    for difference in differences:
        print(difference)
    raise SystemExit(int(bool(differences)))
