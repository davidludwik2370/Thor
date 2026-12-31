"""Replay the Stage 5 checked function proofs and compare them with independent finite models."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import tempfile

from . import call_proof as calls, cleanup_proof as cleanup, ownership as own, selected, storage_proof as storage
from .ownership import phase
from tools.translation_gate import digest, fingerprint, load, require, save

HERE = Path(__file__).resolve().parent / 'functions'
RECORD = HERE.parent / 'functions.json'
DOC = phase.HERE / 'function-proof.md'
PIN = '8e2204f2c64e69cc63e665c7b5f98c131cf2caab7377056600bcb6bca961fbf5'
MODULES = tuple('Fn' + name for name in """
    Choices Profile Kernel Coverage Cycles Segment Guards Project Reader
    Entries Policy Emission Splice Return Whole Control Consensus Teams Launch
    JoinChecks ProofChecks LoopChecks PolicyChecks SiteChecks TeamChecks Grid
""".split())
PREFIX = 'Practical.CheckedFn.'


def read_sources():
    require({p.stem for p in HERE.glob('*.lean')} == set(MODULES), 'checked function module list changed')
    return {name: phase.base.read(HERE/(name+'.lean')).decode() for name in MODULES}


def inventory():
    assigned = storage.assignments(storage.INVENTORY.read_text(), '5')
    require(len(assigned) == 11 and len({s.split('/')[0] for s in assigned}) == 9,
            'changed Stage 5 inventory')
    return assigned


def manifest(sources):
    require(tuple(sources) == MODULES, 'checked function module order changed')
    names, controls, guards = storage.declarations(sources, PREFIX, 'FnGrid')
    mapping = storage.routes(DOC.read_text(), inventory(), names, controls.union(guards),
                             prefix=PREFIX)
    return dict(modules={m:digest(s.encode()) for m,s in sources.items()},
                foundation=selected.foundation(sources), calls=digest(calls.RECORD.read_bytes()),
                policy=digest(phase.base.read(phase.ROOT/'proofs'/'ThorChecks.lean')),
                claims=names, guards=guards, handoffs=mapping)


def expected():
    # Independent model. Choose the closest explicit setting, then
    # compute the actual byte position by Python sequence indexing.
    positions = range(0, 8, 2)
    for p, scopes, i in product(range(16), range(27), (-5, -4, -1, 0, 3, 4)):
        relative = not (p & 3)
        nearest = next((v for v in (scopes % 3, scopes // 3 % 3, scopes // 9) if v), 2)
        try:
            if i < 0 and not relative:
                raise IndexError
            offset = positions[i]
        except IndexError:
            result = 'trap' if nearest == 2 else 'excluded'
        else:
            result = f'at{offset}'
        yield f'index {p} {scopes} {i} {"excluded" if p & 4 else result}'

    # Publication must account for both the retained caller resource
    # and the delivery. A scheduled free is too late to invalidate an
    # earlier read. A trap ends the path before deferred work.
    for i in range(512):
        lost, single, stale, free, pay, trap, read, defer, exhausted = (
            bool(i & (1 << b)) for b in range(9))
        reachable = not exhausted and not stale and (single or not lost)
        after_free = read and free and not defer
        ok = reachable and not after_free and (trap or (free and pay))
        yield f'nested {i} {str(ok).lower()}'

    for i in range(256):
        enabled, free, later, read, assertion, trap, send, omit = (
            bool(i & (1 << b)) for b in range(8))
        access = read and (enabled or not assertion)
        balanced = sum((free, later, send)) == 1
        ok = not omit and not (free and access) and (trap or balanced)
        yield f'exit {i} {str(ok).lower()}'

    # Compare by division, including zero-width requests and integers
    # above the largest representable native signed result.
    for limit, count, width, service in product(
            (0, 8, 2**31-1, 2**63-1), (-2, -1, 0, 1, 2, 7, 8, 9, 2**31-1, 2**31, 2**63-1, 2**63),
            (0, 1, 2, 8, 2**32), (False, True)):
        fits = count >= 0 and (not width or count <= limit // width)
        result = str(count * width) if service and fits else 'stop'
        yield f'size {limit} {count} {width} {str(service).lower()} {result}'


def compare(rows):
    reference = list(expected())
    require(len(rows) == len(reference), 'missing or extra function grid output')
    for i, (a, b) in enumerate(zip(rows, reference)):
        require(a == b, f'function observation {i} expected {b}, found {a}')
    return dict(Counter(row.split()[0] for row in rows))


def inspect(root, search, sources, *, jobs=2):
    return storage.replay(root, search, sources, manifest(sources), jobs, 'Fn', PREFIX,
                          compare, lambda: manifest(read_sources()))


def audit(data, pin):
    names = data['claims'].keys()
    require(names == data['statements'].keys() == data['dependencies'].keys() and
            all(set(a) <= own.ALLOWED for a in data['dependencies'].values()),
            'changed function dependencies')
    require({k:v for k,v in data.items() if k not in ('dependencies','statements','grid')} ==
            manifest(read_sources()), 'changed function sources or handoffs')
    require(data['grid'] == compare(list(expected())), 'changed function grid')
    require(fingerprint(data) == pin, 'unreviewed function results')
    return data


def recorded():
    calls.recorded()
    return audit(load(RECORD), PIN)


def check_current(root, search, *, jobs=2):
    """Use the already rebuilt call and Phase 3 modules in the release gate."""
    require(inspect(root, search, read_sources(), jobs=jobs) == recorded(), 'function proof replay changed')
    print('Checked function proofs', PIN, flush=True)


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
        all_sources = dict(storage.read_sources(), **cleanup.read_sources(), **calls.read_sources(), **sources)
        extra = {n for s in all_sources.values() for n in re.findall(r'^import (P3\w+)', s, re.M)}
        cache = phase.base.prepare()
        with tempfile.TemporaryDirectory(prefix='.functions-', dir=cache.parent) as tmp:
            root = Path(tmp)
            search = own.prepare(root, cache, extra | {'P3GeneralSpecOperators'})
            require(own.check(root, search) == own.recorded(), 'ownership mismatch')
            storage.check_current(root, search)
            cleanup.check_current(root, search)
            calls.check_current(root, search)
            result = inspect(root, search, sources)
        if args.mode == 'check':
            require(result == recorded(), 'function proof replay changed')
        else:
            require(args.out and not args.out.exists(), 'specify a new --out file')
            save(args.out, result)
    print(len(result['claims']), 'declarations', result['grid'], fingerprint(result))


if __name__ == '__main__':
    main()
