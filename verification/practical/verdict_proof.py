"""Replay the Stage 6 project verdict proofs and compare them with independent finite models."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import tempfile

from . import function_proof as functions
from . import call_proof as calls, cleanup_proof as cleanup, ownership as own, selected, storage_proof as storage
from .ownership import phase
from tools.translation_gate import digest, fingerprint, load, require, save

HERE = Path(__file__).resolve().parent / 'verdicts'
RECORD = HERE.parent / 'verdicts.json'
DOC = phase.HERE / 'verdict-proof.md'
PIN = '79264044f281e685654e483f0a66f83022af00ef48f5ebf56980a2774725060a'
MODULES = tuple('Vt' + name for name in """
    Reach Probe Queue Search Rights Region Table Composition Alternative Routes Selection
    Startup Decision Reasons Report Separation Advisory Guarantee Cases
    PathChecks MethodChecks InputChecks CallChecks DeliveryChecks PolicyChecks ProjectChecks Grid
""".split())
PREFIX = 'Practical.Verdicts.'


def read_sources():
    require({p.stem for p in HERE.glob('*.lean')} == set(MODULES), 'verdict module list changed')
    return {name: phase.base.read(HERE/(name+'.lean')).decode() for name in MODULES}


def inventory():
    assigned = storage.assignments(storage.INVENTORY.read_text(), '6')
    require(len(assigned) == 5 and len({s.split('/')[0] for s in assigned}) == 4,
            'changed Stage 6 inventory')
    return assigned


def declarations(sources):
    require(tuple(sources) == MODULES, 'verdict module order changed')
    names, controls, guards = storage.declarations(sources, PREFIX, 'VtGrid')
    # The two fixture lemmas establish properties of the sample machine.
    # Neither may be substituted for a general project theorem.
    controls.update(n.removeprefix(PREFIX) for n, mod in names.items() if mod == 'VtCases')
    return names, controls, guards


def manifest(sources):
    names, controls, guards = declarations(sources)
    mapping = storage.routes(DOC.read_text(), inventory(), names, controls.union(guards),
                             prefix=PREFIX)
    return dict(modules={m:digest(s.encode()) for m,s in sources.items()},
                foundation=selected.foundation(sources), functions=digest(functions.RECORD.read_bytes()),
                policy=digest(phase.base.read(phase.ROOT/'proofs'/'VetVerdict.lean')),
                claims=names, guards=guards, handoffs=mapping)


def paths(a, b, c, fuel, backup):
    """Lengths and fault positions of the three paths, calculated separately."""
    # Outcomes are normal return, trap, exit, opaque, missing, stale read,
    # absent callback and loop. The third path begins with no allocation.
    unresolved = False
    for outcome, site in [(a, 3), (b, 2), (c, 4)]:
        extra = site == 4
        needs = 1 if extra else {0: 4, 5: 3}.get(outcome, 2)
        if fuel < needs or outcome in (3, 4, 7):
            unresolved = True
        elif outcome in (5, 6):
            events = [4] if extra else [1, site] + ([5] if outcome == 5 else [])
            return 'failure-' + '-'.join(map(str, events)), unresolved
    if not unresolved:
        return 'closed', False
    # A complete table can cover a cutoff. It has no loop row.
    if backup and max(a, b, c) <= 2:
        return 'alternative', False
    return 'pending', True


def rights(method, heap, slot):
    # Regions described as absolute byte offsets, generation and ticket.
    first, end, generation, owner = [
        (0, 1, 1, None), (1, 2, 1, None), (0, 2, 1, 5),
        (0, 2, 1, None), (0, 2, 1, 5), (2, 2, 1, None),
        (0, 2, 1, 6), (0, 1, 1, 5), (0, 1, 2, None),
    ][slot]
    live = heap != 1 and generation == (2 if heap == 5 else 1)
    if method == 0:
        valid = live and owner in (None, 6 if heap == 2 else 5)
    elif method == 2:
        valid = live and generation == 1 and owner is None and end <= 1
    else:
        valid = live and generation == 1 and heap != 2 and owner in (None, 5)
    writable = slot != 4
    # Reissuing ownership replaces the ticket without moving the bytes.
    consume = (valid and writable and owner is not None and (first, end) == (0, 2)
               and heap not in (3, 4) and method != 2)
    bits = [valid and first + size <= end and (writable or not write)
            for size, write in [(0, False), (1, False), (1, True), (2, False),
                                (2, True), (3, False)]]
    return ''.join('1' if bit else '0' for bit in bits + [consume]*3)


def expected():
    for a, b, c, fuel, fallback in product(range(8), range(8), range(8), range(1, 5), (False, True)):
        result, gap = paths(a, b, c, fuel, fallback)
        yield f'paths {a} {b} {c} {fuel} {str(fallback).lower()} {result} {str(gap).lower()}'
    for k in range(4):
        for mask, notes in product(range(32), range(8)):
            good = mask == 31 and (not k or bool(notes & (1 << (k-1))))
            yield f'joins {k} {mask} {notes} {str(good).lower()}'
        for h, w in product(range(6), range(9)):
            yield f'rights {k} {h} {w} {rights(k, h, w)}'
    for i, a, b in product(range(4), range(8), range(8)):
        answer, gap = paths(a, b, 0, 6, False)
        if i in (1, 2) or answer == 'pending':
            status = 'pending 0 0 1'
        elif answer == 'closed':
            status = 'safe 0 0 0'
        else:
            status = f'failure 3 {answer.count("-")} {int(gap)}'
        yield f'report {i} {a} {b} {status}'


def compare(rows):
    reference = list(expected())
    require(len(rows) == len(reference), 'missing or extra verdict grid output')
    for i, (a, b) in enumerate(zip(rows, reference)):
        require(a == b, f'verdict observation {i} expected {b}, found {a}')
    return dict(Counter(row.split()[0] for row in rows))


def inspect(root, search, sources, *, jobs=2):
    return storage.replay(root, search, sources, manifest(sources), jobs, 'Vt', PREFIX,
                          compare, lambda: manifest(read_sources()))


def audit(data, pin):
    names = data['claims'].keys()
    require(names == data['statements'].keys() == data['dependencies'].keys() and
            all(set(a) <= own.ALLOWED for a in data['dependencies'].values()),
            'changed verdict dependencies')
    require({k:v for k,v in data.items() if k not in ('dependencies','statements','grid')} ==
            manifest(read_sources()), 'changed verdict sources or handoffs')
    require(data['grid'] == compare(list(expected())), 'changed verdict grid')
    require(fingerprint(data) == pin, 'unreviewed verdict results')
    return data


def recorded():
    functions.recorded()
    return audit(load(RECORD), PIN)


def check_current(root, search, *, jobs=2):
    """Use the already rebuilt checked function and Phase 3 modules in the release gate."""
    require(inspect(root, search, read_sources(), jobs=jobs) == recorded(), 'verdict proof replay changed')
    print('Project verdict proofs', PIN, flush=True)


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
        all_sources = dict(storage.read_sources(), **cleanup.read_sources(), **calls.read_sources(),
                           **functions.read_sources(), **sources)
        extra = {n for s in all_sources.values() for n in re.findall(r'^import (P3\w+)', s, re.M)}
        cache = phase.base.prepare()
        with tempfile.TemporaryDirectory(prefix='.verdicts-', dir=cache.parent) as tmp:
            root = Path(tmp)
            search = own.prepare(root, cache, extra | {'P3GeneralSpecOperators'})
            require(own.check(root, search) == own.recorded(), 'ownership mismatch')
            storage.check_current(root, search)
            cleanup.check_current(root, search)
            calls.check_current(root, search)
            functions.check_current(root, search)
            result = inspect(root, search, sources)
        if args.mode == 'check':
            require(result == recorded(), 'verdict proof replay changed')
        else:
            require(args.out and not args.out.exists(), 'specify a new --out file')
            save(args.out, result)
    print(len(result['claims']), 'declarations', result['grid'], fingerprint(result))


if __name__ == '__main__':
    main()
