#!/usr/bin/env python3
"""Run the maintained native compiler tests and record their outcomes."""
import argparse
import importlib
import json
import os
from pathlib import Path
import re
import sys
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import odin_failures


def flatten(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from flatten(test)
        else:
            yield test


class ProgressResult(unittest.TextTestResult):
    def startTest(self, test):
        super().startTest(test)
        self.previous_case = os.environ.get('THOR_TEST_CASE')
        os.environ['THOR_TEST_CASE'] = test.id()
        self.current_start = time.monotonic()

    def stopTest(self, test):
        if self.previous_case is None:
            os.environ.pop('THOR_TEST_CASE', None)
        else:
            os.environ['THOR_TEST_CASE'] = self.previous_case
        super().stopTest(test)
        if not hasattr(self, 'timings'):
            self.timings = {}
        self.timings[test.id()] = time.monotonic()-self.current_start

    def addError(self, test, error):
        super().addError(test, error)
        self.stream.writeln(self._exc_info_to_string(error, test))

    def addFailure(self, test, error):
        super().addFailure(test, error)
        self.stream.writeln(self._exc_info_to_string(error, test))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--match', default='.*', help='regular expression over full test names')
    parser.add_argument('--list', action='store_true', help='list selected tests without running them')
    parser.add_argument('--output', type=Path, help='write a machine-readable final result')
    options = parser.parse_args()
    tests = {}
    for path in sorted((ROOT/'tests').glob('test_*.py')):
        module = importlib.import_module('tests.'+path.stem)
        for test in flatten(unittest.defaultTestLoader.loadTestsFromModule(module)):
            tests.setdefault(test.id(), test)
    selected = [test for name, test in tests.items() if re.search(options.match, name)]
    # Older result readers expect this list. The reference suite lives only in Git history.
    archived = []
    if options.list:
        print(json.dumps({'selected': [test.id() for test in selected], 'archived': archived}, indent=2))
        return 0
    with odin_failures.native_run(ROOT, options.output) as journal:
        return run(options, selected, archived, journal)


def run(options, selected, archived, journal):
    from tools.storage import prune
    cleanup=prune(ROOT,apply=True)
    if cleanup['removed']:print(f"Removed {len(cleanup['removed'])} obsolete development artifacts.",flush=True)
    print(f'Running {len(selected)} native tests.', flush=True)
    started = time.monotonic()
    result = None
    packet = {'mode': 'native',
              'selected': [test.id() for test in selected], 'archived': archived,
              'success': False}
    report_saved = True

    def save_report():
        if options.output is None:
            return True
        try:
            options.output.parent.mkdir(parents=True, exist_ok=True)
            temporary = options.output.with_suffix(options.output.suffix+'.tmp')
            temporary.write_text(json.dumps(packet, indent=2)+'\n', encoding='utf-8')
            temporary.replace(options.output)
            return True
        except OSError as error:
            print(f'Could not save test results: {error}', file=sys.stderr)
            return False

    try:
        result = unittest.TextTestRunner(verbosity=2, resultclass=ProgressResult).run(unittest.TestSuite(selected))
    except BaseException as error:
        packet.update(aborted=True, error=f'{type(error).__name__}: {error}')
        raise
    finally:
        packet['seconds'] = time.monotonic()-started
        if result is not None:
            packet.update(tests=result.testsRun, test_seconds=getattr(result, 'timings', {}),
                success=result.wasSuccessful(),
                skipped=[{'test': test.id(), 'reason': reason} for test, reason in result.skipped],
                failures=[{'test': test.id(), 'detail': detail} for test, detail in result.failures],
                errors=[{'test': test.id(), 'detail': detail} for test, detail in result.errors])
        if not odin_failures.clean(packet, journal):
            packet['success'] = False
        report_saved = save_report()
        # Failed/interrupted suites keep their source and reports, rather than
        # keeping an unbounded history of disposable caches and object files.
        try:
            cleanup = prune(ROOT,apply=True)
            packet['cleanup_removed'] = cleanup['removed']
        except Exception as error:
            packet.update(success=False, cleanup_error=str(error))
            print(f'Development cleanup failed: {error}', file=sys.stderr)
        if not report_saved:
            packet.update(success=False, report_error='Could not save test results before cleanup.')
        packet['seconds'] = time.monotonic()-started
        saved_after_cleanup = save_report()
        report_saved = saved_after_cleanup and report_saved
    return not packet['success'] or not report_saved


if __name__ == '__main__':
    raise SystemExit(main())
