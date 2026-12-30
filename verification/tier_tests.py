"""Plan and execute complete, disjoint batches of Python test methods."""
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import unittest

from tools import test_compiler, translation_gate as gate
from verification.practical import batch, measure, suite

ROOT = gate.ROOT
QUICK = frozenset("""
    assertion_hygiene basic cli_default_source fn_safety fn_safety_generated
    fstring_lifetimes pure_callbacks python_retirement rust_compiler
    rust_disk_cache rust_syntax_cache switch_results tiers tls unused_locals
    vet_projections
""".split())
PILOT = 'verification.phase3.test_pilot.'
# Larger suites with expensive subprocesses get scheduled first, even on
# a machine with no prior timings. Costs affect order, never membership.
HEAVY = {
    'test_translation_composition': 570, 'test_translation_composed': 396,
    'test_translation_parser': 354, 'test_translation_workspace': 341,
    'test_translation_staging': 317, 'test_translation_driver': 299,
    'test_translation_challenge': 294, 'test_comptime_modes': 294,
    'test_readme_examples': 248, 'test_practical_selected': 235,
    'test_translation_index_pilot': 223, 'test_translation_evaluation': 182,
}
# Each of these methods runs a large fixture matrix inside a single test.
# Avoid assigning several matrices to the last worker on the first run.
PILOT_COSTS = {
    'test_header_results': 429, 'test_lexical_instances': 335,
    'test_static_results': 289, 'test_finite_profiles': 281,
    'test_type_argument_profiles': 260, 'test_label_profiles': 250,
    'test_receipt_profiles': 242, 'test_effect_profiles': 238,
    'test_notice_results': 237, 'test_reduction_profiles': 185,
    'test_ordered_profiles': 157, 'test_nominal_identity': 156,
    'test_enum_records': 147, 'test_nominal_storage': 141,
    'test_caption_profiles': 134, 'test_nominal_time': 124,
}


def history(previous):
    if previous is None:
        return {}
    if previous.is_file():
        return gate.load(previous)['test_seconds']
    times = dict(gate.load(previous/'native/tests.json')['test_seconds'])
    pilots = previous/'verification/tests.json'
    if pilots.exists():
        times.update(gate.load(pilots)['test_seconds'])
    return times


def native_roster(tier):
    # Use exactly the maintained runner's discovery and de-duplication.
    plan = json.loads(subprocess.check_output(
        [sys.executable, 'tools/test_compiler.py', '--list'], cwd=ROOT))
    gate.require(not plan['archived'], 'unexpected exclusions in native suite')
    names = plan['selected']
    if tier == 'quick':
        modules = {'test_'+m for m in QUICK}
        names = [n for n in names if n.split('.')[1] in modules]
        gate.require({n.split('.')[1] for n in names} == modules, 'incomplete quick suite')
    return names


def verification_roster():
    names = []
    for path in sorted((ROOT/'verification').rglob('test_*.py')):
        module = '.'.join(path.relative_to(ROOT).with_suffix('').parts)
        names += [t.id() for t in test_compiler.flatten(
            unittest.defaultTestLoader.loadTestsFromName(module))]
    gate.require(any(n.startswith(PILOT) for n in names), 'missing verification pilots')
    return names


def partition(names, lanes, timings=None):
    """Keep fixture lifetimes intact. Only the independent temporary-project pilots split."""
    timings = timings or {}
    gate.require(lanes > 0 and names and len(set(names)) == len(names), 'invalid roster')
    units = defaultdict(list)
    for n in names:
        units[n if n.startswith(PILOT) else n.rsplit('.', 2)[0]].append(n)
    def cost(key):
        module = key.split('.')[-1]
        group = units[key]
        if all(n in timings for n in group):
            return sum(max(0.001, timings[n]) for n in group)
        if key.startswith(PILOT):
            return PILOT_COSTS.get(module, 7)
        return HEAVY.get(module, len(group))
    chunks = [[] for _ in range(min(lanes, len(units)))]
    loads = [0.]*len(chunks)
    for key in sorted(units, key=cost, reverse=True):
        lane = loads.index(min(loads))
        chunks[lane].extend(units[key])
        loads[lane] += cost(key)
    return chunks


def worker(plan, dest):
    """Use the native result callbacks without monkeypatching nested runner tests."""
    names = gate.load(plan)
    wanted = set(names)
    started = time.monotonic()
    modules = dict.fromkeys(n.rsplit('.', 2)[0] for n in names)
    selected = {}
    for module in modules:
        tests = unittest.defaultTestLoader.loadTestsFromName(module)
        for case in test_compiler.flatten(tests):
            if isinstance(case, unittest.loader._FailedTest):
                raise ValueError('failed to import '+module) from case._exception
            if case.id() in wanted:
                selected.setdefault(case.id(), case)
    measure.exact(list(selected), names, 'loaded method')
    suite.Results.outcomes = {}
    runner = unittest.TextTestRunner(verbosity=2, resultclass=suite.Results)
    from verification import replay_worker
    with replay_worker.session():
        result = runner.run(unittest.TestSuite(selected.values()))
    def issues(rows, key='detail'):
        return [{'test':t.id(),key:v} for t,v in rows]
    packet = dict(mode='native', tests=result.testsRun, selected=list(selected), archived=[],
                  outcomes=result.outcomes, success=result.wasSuccessful(),
                  test_seconds=getattr(result,'timings',{}), seconds=time.monotonic()-started,
                  skipped=issues(result.skipped,'reason'), errors=issues(result.errors),
                  failures=issues(result.failures),
                  floor=gate.fingerprint(gate.load(gate.FLOOR)),
                  compiler=gate.digest((ROOT/gate.COMPILER).read_bytes()))
    gate.save(dest, packet)
    return not result.wasSuccessful()


def reconcile(names, parts):
    report = batch.merge(parts)
    measure.test_outcomes(report, dict(selected=names, archived=[]))
    gate.require('not-run' not in report['outcomes'].values(), 'missing outcome')
    return report


def project(report, roster):
    """Project the checked release selection, including failures and all subtests."""
    names = set(roster['selected'])
    gate.require(not roster['archived'] and names <= report['outcomes'].keys(), 'missing reviewed method')
    packet = dict(report, selected=roster['selected'], tests=len(names))
    for key in ('test_seconds','outcomes'):
        packet[key] = {n:report[key][n] for n in roster['selected']}
    for key in ('errors','failures','skipped'):
        packet[key] = [r for r in report[key] if r['test'].split(' ',1)[0] in names]
    packet['seconds'] = sum(packet['test_seconds'].values())
    packet['success'] = 'failed' not in packet['outcomes'].values()
    measure.test_outcomes(packet,roster)
    return packet


if __name__ == '__main__':
    if sys.argv[1] == 'proofs':
        from verification.phase3 import check
        check.check(packets=True, jobs=int(sys.argv[2]), with_selected=True,
                    shared=Path(os.environ['THOR_TEST_LEAN_IMPORTS']))
    elif sys.argv[1] == 'projects':
        floor = gate.load(gate.FLOOR)
        actual = gate.corpus(Path(sys.argv[2]), floor['projects'], Path(sys.argv[3]))
        gate.require(actual == floor['projects'], 'project coverage changed')
    else:
        raise SystemExit(worker(*map(Path,sys.argv[1:])))
