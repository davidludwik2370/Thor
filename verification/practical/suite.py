"""Run the reviewed sample with the repository's native-only policy and cleanup."""
import os
import re
from pathlib import Path
import sys
from unittest.mock import patch

from tools import test_compiler, translation_gate as gate
from .roster import selection


class Results(test_compiler.ProgressResult):
    """Capture positive outcomes as well as failures, including subtest parent IDs."""
    outcomes = {}

    def addSuccess(self, test):
        super().addSuccess(test)
        self.outcomes.setdefault(test.id(), 'passed')

    def addSkip(self, test, reason):
        super().addSkip(test, reason)
        self.outcomes.setdefault(getattr(test, 'test_case', test).id(), 'skipped')

    def addSubTest(self, test, subtest, err):
        super().addSubTest(test, subtest, err)
        if err is not None:
            self.outcomes[test.id()] = 'failed'

    def addFailure(self, test, err):
        super().addFailure(test, err)
        self.outcomes[test.id()] = 'failed'

    def addError(self, test, err):
        super().addError(test, err)
        self.outcomes[test.id()] = 'failed'

    def addUnexpectedSuccess(self, test):
        super().addUnexpectedSuccess(test)
        self.outcomes[test.id()] = 'failed'

    def addExpectedFailure(self, test, err):
        super().addExpectedFailure(test, err)
        self.outcomes[test.id()] = 'expected-failure'


def main(out, plan=None, cache=None):
    dest = Path(out)
    if dest.exists():
        raise ValueError(f'choose a fresh report path: {dest}')
    floor = gate.load(gate.FLOOR)
    pattern = selection(floor)
    if cache:
        from .batch import shared_kernel, check_vet_source
        check_vet_source.kernel = shared_kernel(Path(cache))
    if plan:
        pattern = '^(?:' + '|'.join(map(re.escape, gate.load(Path(plan)))) + ')$'
    args = ['tools/test_compiler.py', '--match', pattern, '--output', str(dest)]
    os.environ['THOR_TEST_PREBUILT'] = '1'
    with patch.object(test_compiler, 'ProgressResult', Results), patch.object(sys, 'argv', args):
        Results.outcomes = {}
        status = test_compiler.main()
    packet = gate.load(dest)
    packet.update(outcomes=Results.outcomes, floor=gate.fingerprint(floor),
                  compiler=gate.digest((gate.ROOT / gate.COMPILER).read_bytes()))
    gate.save(dest, packet)
    return status


if __name__ == '__main__':
    raise SystemExit(main(*sys.argv[1:]))
