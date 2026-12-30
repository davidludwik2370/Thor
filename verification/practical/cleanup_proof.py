"""Audit named cleanup, exit paths and caller settlement in the memory model."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import tempfile

from . import ownership as own, selected, storage_proof as storage
from .ownership import phase
from tools.translation_gate import digest, fingerprint, load, require, save

HERE = Path(__file__).resolve().parent / 'cleanup'
RECORD = HERE.parent / 'cleanup.json'
DOC = phase.HERE / 'cleanup-proof.md'
PIN = 'a026679b66802443d6f527d9497d1b5d3003cffaf49213f6b60b62389785cadf'
MODULES = tuple('Cleanup' + name for name in """
    Order Pairs Paths Frame Publication Review Checked Invariant Slots Machine Selection Emit
    Once Fate Settlement Witness Custody Rows Retained Values Handoff
    CaseChecks ExitChecks TransferChecks ReturnChecks LoopChecks HandoffChecks RowChecks Grid
""".split())
PREFIX = 'Practical.Cleanup.'


def read_sources():
    require({p.stem for p in HERE.glob('*.lean')} == set(MODULES), 'cleanup module list changed')
    return {name: phase.base.read(HERE/(name+'.lean')).decode() for name in MODULES}


def inventory():
    assigned = storage.assignments(storage.INVENTORY.read_text(), '3')
    require(len(assigned) == 39 and len({s.split('/')[0] for s in assigned}) == 30,
            'changed Stage 3 inventory')
    return assigned


def manifest(sources):
    require(tuple(sources) == MODULES, 'cleanup module order changed')
    names, controls, guards = storage.declarations(sources, PREFIX, 'CleanupGrid')
    mapping = storage.routes(DOC.read_text(), inventory(), names, controls.union(guards),
                             prefix=PREFIX)
    return dict(modules={m:digest(s.encode()) for m,s in sources.items()},
                foundation=selected.foundation(sources), storage=digest(storage.RECORD.read_bytes()),
                claims=names, guards=guards, handoffs=mapping)


def expected():
    # Two initial owners. One result and exactly one distinct release must
    # exhaust them. Registration time and the return site do not change that.
    def accounts(owner, mask):
        return (owner, mask) in ((0, 2), (1, 1))

    def branch(i):
        return accounts(i & 1, (i >> 1) & 3)

    for x in range(32):
        for y in range(32):
            yield f'branch {x} {y} {str(branch(x) and branch(y)).lower()}'
        keep = (x >> 1 if x & 16 else x) & 1
        yield f'delayed {x} {str(accounts(keep, (x >> 2) & 3)).lower()}'
    for a, b, k, mask in product(range(6), range(6), range(6), range(4)):
        slots = {a: 0}
        slots[b] = 1
        yield f'index {a} {b} {k} {mask} {str(accounts(slots.get(k), mask)).lower()}'
    for i in range(64):
        named, alias, moved, read, release, returned = (bool(i & (1 << b)) for b in range(6))
        used = not read or (alias and not moved)
        balanced = int(release) + int(returned)
        ok = used and int(named or alias) <= balanced <= 1
        yield f'rotation {i} {str(ok).lower()}'


def compare(rows):
    reference = list(expected())
    require(len(rows) == len(reference), 'missing or extra cleanup grid output')
    for i, (a, b) in enumerate(zip(rows, reference)):
        require(a == b, f'cleanup observation {i} expected {b}, found {a}')
    return dict(Counter(row.split()[0] for row in rows))


def inspect(root, search, sources, *, jobs=2):
    return storage.replay(root, search, sources, manifest(sources), jobs, 'Cleanup', PREFIX,
                          compare, lambda: manifest(read_sources()))


def audit(data, pin):
    names = data['claims'].keys()
    require(names == data['statements'].keys() == data['dependencies'].keys() and
            all(set(a) <= own.ALLOWED for a in data['dependencies'].values()),
            'changed cleanup dependencies')
    require({k:v for k,v in data.items() if k not in ('dependencies','statements','grid')} ==
            manifest(read_sources()), 'changed cleanup sources or handoffs')
    require(data['grid'] == compare(list(expected())), 'changed cleanup grid')
    require(fingerprint(data) == pin, 'unreviewed cleanup results')
    return data


def recorded():
    storage.recorded()
    return audit(load(RECORD), PIN)


def check_current(root, search, *, jobs=2):
    """Use the already rebuilt storage and Phase 3 modules in the release gate."""
    require(inspect(root, search, read_sources(), jobs=jobs) == recorded(), 'cleanup proof replay changed')
    print('Cleanup proofs', PIN, flush=True)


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
        all_sources = dict(storage.read_sources(), **sources)
        extra = {n for s in all_sources.values() for n in re.findall(r'^import (P3\w+)', s, re.M)}
        cache = phase.base.prepare()
        with tempfile.TemporaryDirectory(prefix='.cleanup-', dir=cache.parent) as tmp:
            root = Path(tmp)
            search = own.prepare(root, cache, extra | {'P3GeneralSpecOperators'})
            require(own.check(root, search) == own.recorded(), 'ownership mismatch')
            storage.check_current(root, search)
            result = inspect(root, search, sources)
        if args.mode == 'check':
            require(result == recorded(), 'cleanup proof replay changed')
        else:
            require(args.out and not args.out.exists(), 'specify a new --out file')
            save(args.out, result)
    print(len(result['claims']), 'declarations', result['grid'], fingerprint(result))


if __name__ == '__main__':
    main()
