"""Fresh compiler evidence for the memory models, required by the release tier."""

import argparse
from collections import Counter
import json
from pathlib import Path

from tests.native_paths import rust_binary
from tools.translation_gate import digest, fingerprint, load, require, save
from . import memory_interactions as interactions
from . import correspondence, memory_campaign as campaign, memory_compare as base
from . import memory_cross as cross, memory_products as products, safety_proof


# Measured before integration. These are separate program and command counts.
# A change to a family cannot be made up for by growing another one.
GROUPS = {
    'one': (7488, 9984),
    'baseline': (2496, 3000),
    'four': (10002, 13336),
    'two': (6336, 8448),
    'held': (3072, 4096),
    'three': (2640, 2976),
    'five': (1212, 1512),
}
FAMILIES = {
    'one': 'growth nested loops',
    'two': 'compose/tuple compose/named compose/generic compose/callback exits '
           'specialize/int specialize/u8 specialize/i32 specialize/u16',
    'three': 'maps keys arena budget',
    'four': 'mixed',
    'five': 'cells factory rebinding region relocation ordering entry borrow contract transfer',
    'held': 'mixed',
}
PROFILES = ('checked', 'no-assert', 'unchecked')
REGRESSIONS = Path(__file__).with_name('release-regressions.json')


def regressions(outcomes):
    """Require the named regression methods even if discovery drops a file."""
    required = load(REGRESSIONS)['tests']
    missing = [name for name in required if outcomes.get(name) != 'passed']
    require(required and len(set(required)) == len(required), 'invalid regression inventory')
    require(not missing, f'missing or unsuccessful release regressions: {missing}')
    return len(required)


def native_counts(name, samples):
    if name == 'baseline':
        expected = {**{'defer-' + mode: 192 for mode in PROFILES},
                    **{mode: 480 for mode in (*PROFILES, 'staged')}}
        require(samples == expected, 'baseline native observations changed')
        return sum(samples.values())
    expected = []
    for variant in FAMILIES[name].split():
        family, _, specialization = variant.partition('/')
        kinds = (False,) if name == 'three' else (False, True)
        if name == 'five':
            if family in ('borrow', 'contract', 'transfer'):
                kinds = (True,)
            elif family in ('rebinding', 'region', 'ordering', 'entry'):
                kinds = (False,)
        for checked in kinds:
            staged = checked and family not in interactions.CONTRACTS
            for profile in ((*PROFILES, 'staged') if staged else PROFILES):
                expected.append([family, specialization, checked, profile, 24 if checked else 12])
    require(samples == expected, 'incomplete native observations in '+name)
    return sum(row[-1] for row in samples)


def cache_history():
    """Independently reconstruct the required cold/warm edit sequence."""
    for good, bad in products.histories():
        for command in (('transpile', 'vet') if good.checked else ('vet',)):
            for p in (good, good, bad, bad, good):
                result = ('refused' if p.checked else 'unsafe') if p.fault else (
                    'accepted' if command == 'transpile' else 'safe')
                yield [p.name, command, result]


def run_group(directory, name, jobs):
    log = directory / (name+'.jsonl')
    compiler = digest(rust_binary().read_bytes())
    if name == 'baseline':
        samples = base.check(log, jobs, True)
        cache = []
    else:
        extra = cross.EXTRA if name == 'held' else ()
        samples, cache = campaign.check('four' if extra else name, log, jobs, True, *extra)
    require(digest(rust_binary().read_bytes()) == compiler, 'compiler changed in '+name)
    save(directory/(name+'.json'), dict(group=name, compiler=compiler, rows=digest(log.read_bytes()),
                                      samples=samples, cache=cache))


def check_interactions(rows):
    # A stale argument with no proven dereference, competing stops and
    # definite bounds traps cannot use the two-way valid/invalid replay.
    plan = list(interactions.programs())
    commands = [(p, 'transpile' if p.checked else 'vet') for p in plan]
    commands.extend((p, 'vet') for p in plan if p.checked)
    counts = Counter()
    for (p, command), row in zip(commands, rows, strict=True):
        label = interactions.expectation(p)
        require((row['name'], row['command'], row['expected']) == (p.name, command, label)
                and not row['mismatch'] and not interactions.issue(p, row), 'bad evidence for '+p.name)
        counts[p.family, campaign.subject(p), command, label, row['result']] += 1
    require(not campaign.precision_losses(counts, 'five'), 'lost interaction decisions')


def check_group(directory, name, compiler):
    data = load(directory/(name+'.json'))
    path = directory/(name+'.jsonl')
    require(data['group'] == name and data['compiler'] == compiler and
            data['rows'] == digest(path.read_bytes()), 'mixed memory evidence in '+name)
    with path.open() as rows:
        count = sum(1 for _ in rows)
    if name == 'five':
        with path.open() as rows:
            check_interactions(map(json.loads, rows))
    with path.with_suffix('.log').open() as log:
        header = log.readline().split()
    programs, commands = GROUPS[name]
    require(count == commands and header == [
        'programs', str(programs), load(REGRESSIONS)['plans'][name], 'compiler', compiler],
            'incomplete memory group '+name)
    expected = list(cache_history()) if name == 'three' else []
    require(data['cache'] == expected and len(expected) == (100 if name == 'three' else 0),
            'missing or changed cache history in '+name)
    return dict(programs=programs, commands=count, native=native_counts(name,data['samples']),
                cache=len(expected), plan=header[2], rows=data['rows'])


def check_live(data, compiler):
    previous = correspondence.recorded()
    correspondence.audit(data)
    require(data['toolchain']['compiler'] == compiler, 'wrong live compiler')
    require(set(load(correspondence.RECORD.with_name('disagreements-after.json'))['cases'])
            <= data['runs'].keys(), 'historical disagreement missing')
    if data['toolchain'] == previous['toolchain']:
        require(correspondence.comparable(data) == correspondence.comparable(previous),
                'live outcomes changed for the reviewed toolchain')
    summary = correspondence.summary(data)
    require((summary['requests'], summary['history'], summary['tracked']) == (79, 10, 12)
            and summary['commands'] == dict(build=78, vet=63, transpile=27, run=43),
            'incomplete live comparison')
    return summary


def reconcile(directory, compiler):
    # The release Lean audit also re-elaborates these statements and checks
    # the very same pinned grid. Never accept a saved compiler run in its place.
    require(cross.verify(directory, safety_proof.recorded()) == compiler,
            'wrong compiler for shared Lean inputs')
    require(cross.check_records(directory/'baseline.jsonl', base.model.cases(),
                                judge=base.disagreement) == compiler, 'wrong baseline compiler')
    groups = {name: check_group(directory,name,compiler) for name in GROUPS}
    live = load(directory/'correspondence.json')
    comparison = check_live(live,compiler)
    totals = {k: sum(g[k] for g in groups.values()) for k in ('programs','commands','native','cache')}
    require(totals == dict(programs=33246, commands=43352, native=5268, cache=100),
            'incomplete release memory comparison')
    return dict(compiler=compiler, proof=safety_proof.PIN, groups=groups, totals=totals,
                correspondence=comparison, observations=fingerprint(live))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group', choices=GROUPS)
    parser.add_argument('directory', type=Path)
    parser.add_argument('jobs', type=int, choices=range(1, 5))
    args = parser.parse_args()
    run_group(args.directory, args.group, args.jobs)
