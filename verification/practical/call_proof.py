"""Replay the Stage 4 call proofs and compare them with independent finite models."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import tempfile

from . import cleanup_proof as cleanup, ownership as own, selected, storage_proof as storage
from .ownership import phase
from tools.translation_gate import digest, fingerprint, load, require, save

HERE = Path(__file__).resolve().parent / 'calls'
RECORD = HERE.parent / 'calls.json'
DOC = phase.HERE / 'call-proof.md'
PIN = '2ea159370265901b76645d8cec789182faad73155281f44fe94b00c6c6fba0ed'
MODULES = tuple('Call' + name for name in """
    Targets Stack Table Scan Graph Binding Source Body Resume Dispatch
    Contracts Cycle Workers Batch Pool Policy Join Ledger
    RecursiveChecks ExampleChecks ContractChecks BoundaryChecks WorkerChecks Grid
""".split())
PREFIX = 'Practical.Calls.'


def read_sources():
    require({p.stem for p in HERE.glob('*.lean')} == set(MODULES), 'call module list changed')
    return {name: phase.base.read(HERE/(name+'.lean')).decode() for name in MODULES}


def inventory():
    assigned = storage.assignments(storage.INVENTORY.read_text(), '4')
    require(len(assigned) == 34 and len({s.split('/')[0] for s in assigned}) == 27,
            'changed Stage 4 inventory')
    return assigned


def manifest(sources):
    require(tuple(sources) == MODULES, 'call module order changed')
    names, controls, guards = storage.declarations(sources, PREFIX, 'CallGrid')
    mapping = storage.routes(DOC.read_text(), inventory(), names, controls.union(guards),
                             prefix=PREFIX)
    return dict(modules={m:digest(s.encode()) for m,s in sources.items()},
                foundation=selected.foundation(sources), cleanup=digest(cleanup.RECORD.read_bytes()),
                claims=names, guards=guards, handoffs=mapping)


def expected():
    # Dynamic possibilities are sets of values, including a known nil.
    # The later write changes the current binding but cannot change a copy.
    for i in range(512):
        active, both, nil, unknown, guard, one, two, latest, three = (
            bool(i & (1 << b)) for b in range(9))
        values = {1}
        if both:
            values.add(None if nil else 2)
        if latest:
            values = {3}
        available = {v for v, present in [(None, guard), (1, one), (2, two), (3, three)]
                     if present}
        ok = not active or (not unknown and values <= available)
        yield f'targets {i} {str(ok).lower()}'

    for n, i in product((1, 2), range(128)):
        free, later, read, send, branch, first_only, expired = (
            bool(i & (1 << b)) for b in range(7))
        # The optional other branch always consumes its owner. This arm
        # still has to discharge it once and read before retirement.
        ok = (not expired and sum([free, later, send]) == 1 and
              not (free and (read or (first_only and n != 1))))
        yield f'payment {n} {i} {str(ok).lower()}'

    for i in range(64):
        expired, moved, first, second, opaque, missing = (
            bool(i & (1 << b)) for b in range(6))
        ok = not missing and (not (expired or moved) or not (first or second or opaque))
        yield f'input {i} {str(ok).lower()}'

    # Starting with a live owner, either handler may spend it or delegate
    # to the other. Both live and spent are reachable for each handler.
    for i in range(128):
        yield f'recursive {i} {str(i == 15).lower()}'

    for a, b, c, d in product(range(6), repeat=4):
        ok = a <= b and c <= d and set(range(a, b)).isdisjoint(range(c, d))
        yield f'ranges {a} {b} {c} {d} {str(ok).lower()}'


def compare(rows):
    reference = list(expected())
    require(len(rows) == len(reference), 'missing or extra call grid output')
    for i, (a, b) in enumerate(zip(rows, reference)):
        require(a == b, f'call observation {i} expected {b}, found {a}')
    return dict(Counter(row.split()[0] for row in rows))


def inspect(root, search, sources, *, jobs=2):
    return storage.replay(root, search, sources, manifest(sources), jobs, 'Call', PREFIX,
                          compare, lambda: manifest(read_sources()))


def audit(data, pin):
    names = data['claims'].keys()
    require(names == data['statements'].keys() == data['dependencies'].keys() and
            all(set(a) <= own.ALLOWED for a in data['dependencies'].values()),
            'changed call dependencies')
    require({k:v for k,v in data.items() if k not in ('dependencies','statements','grid')} ==
            manifest(read_sources()), 'changed call sources or handoffs')
    require(data['grid'] == compare(list(expected())), 'changed call grid')
    require(fingerprint(data) == pin, 'unreviewed call results')
    return data


def recorded():
    cleanup.recorded()
    return audit(load(RECORD), PIN)


def check_current(root, search, *, jobs=2):
    """Use the already rebuilt cleanup and Phase 3 modules in the release gate."""
    require(inspect(root, search, read_sources(), jobs=jobs) == recorded(), 'call proof replay changed')
    print('Call proofs', PIN, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('check','recorded','candidate'))
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if args.mode == 'recorded':
        result = recorded()
    else:
        phase.verify_files()
        sources = read_sources()
        manifest(sources)
        all_sources = dict(storage.read_sources(), **cleanup.read_sources(), **sources)
        extra = {n for s in all_sources.values() for n in re.findall(r'^import (P3\w+)', s, re.M)}
        cache = phase.base.prepare()
        with tempfile.TemporaryDirectory(prefix='.calls-', dir=cache.parent) as tmp:
            root = Path(tmp)
            search = own.prepare(root, cache, extra | {'P3GeneralSpecOperators'})
            require(own.check(root, search) == own.recorded(), 'ownership mismatch')
            storage.check_current(root, search)
            cleanup.check_current(root, search)
            result = inspect(root, search, sources)
        if args.mode == 'check':
            require(result == recorded(), 'call proof replay changed')
        else:
            require(args.out and not args.out.exists(), 'specify a new --out file')
            save(args.out, result)
    print(len(result['claims']), 'declarations', result['grid'], fingerprint(result))


if __name__ == '__main__':
    main()
