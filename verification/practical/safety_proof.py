"""Supplemental, compositional memory obligations on the reviewed Phase 3 library."""
from collections import Counter
from itertools import product
from pathlib import Path

from tools.translation_gate import digest, fingerprint, load, require
from . import memory_cross as cross
from . import ownership as own, selected, storage_proof as storage, verdict_proof as verdict
from .ownership import phase

HERE = Path(__file__).resolve().parent / 'safety'
RECORD = HERE.parent / 'safety.json'
PIN = 'c9c14f24b7e0f8f9a5a502dd36e76899ea516d68c34823d2afe548cf23538c06'
PREFIX = 'Practical.Memory.'
MODULES = tuple('Ms' + name for name in """
    Image Entry Cells Install Stack Debt Finite Checked
    ImageChecks CellChecks StackChecks NestedChecks DepthChecks
    Inspect Table Growth Lift Cut Fragment Methods StorageChecks FragmentChecks MethodChecks
    Mirror Fault Routines Containers MirrorChecks
    Buffers Relocation Unwind Helpers Dispatch Staged Target Bundle Chain Assurance LowerChecks Grid
""".split())


def read_sources():
    require({p.stem for p in HERE.glob('*.lean')} == set(MODULES), 'memory module list changed')
    return {name: phase.base.read(HERE / (name + '.lean')).decode() for name in MODULES}


def manifest(sources):
    require(tuple(sources) == MODULES, 'memory proof modules changed')
    names, controls, guards = storage.declarations(sources, PREFIX, 'MsGrid')
    return dict(modules={m: digest(s.encode()) for m, s in sources.items()},
                foundation=selected.foundation(sources), verdicts=digest(verdict.RECORD.read_bytes()),
                campaign=cross.inputs(), answers=fingerprint(list(cross.answers())),
                claims=names, controls=sorted(controls), guards=guards)


def observed_exit(mask):
    """Evaluate the cleanup log with two symbolic owners and tagged values."""
    chosen = 1 + (mask & 1)
    current = chosen if mask & 64 else 1
    frozen = current
    live = {1, 2}
    actions = [op for bit, op in ((4, "move"), (8, "delete"), (16, "inspect")) if mask & bit]
    if not mask & 32:
        actions.reverse()
    for op in actions:
        if op == "move":
            current = 3 - chosen
        elif op == "delete":
            live.remove(chosen)
        elif current not in live:
            return "fault"
    sent = current if mask & 2 else frozen
    return str(sent) if sent in live else "stale"


def expected():
    yield from cross.answers()
    for mask in range(128):
        yield f'lowered {mask} {observed_exit(mask)}'
    for mask in range(32):
        other, remove, release_key, release_table, copy = (bool(mask & (1 << i)) for i in range(5))
        # Both headers name the same table. Equal keys keep their first backing.
        valid = not release_table and (not release_key or (other and remove))
        yield f'table {mask} {str(valid).lower()}'
        saved, release_first, first_unchanged, cleanup_first, early = (bool(mask & (1 << i)) for i in range(5))
        source = 0 if first_unchanged else 1
        freed = source if release_first else 1
        read = 0 if saved else source
        yield f'exit {mask} {str(not cleanup_first or freed != read).lower()}'
    for mask in range(64):
        named, alias, release, read, defer, forward = (bool(mask & (1 << i)) for i in range(6))
        alive = not release
        ok = (alive or not read) and (alive or not defer)
        if forward:
            ok &= alive and not defer
        elif named or alias:
            ok &= release or defer
        yield f'nested {mask} {str(ok).lower()}'
    for pos, size in product(range(18), repeat=2):
        yield f'choices {pos} {size} {str(pos + size <= 16).lower()} {str(pos + size <= 8).lower()}'


def compare(rows):
    reference = list(expected())
    require(len(rows) == len(reference), 'missing or extra memory grid output')
    for i, (a, b) in enumerate(zip(rows, reference)):
        require(a == b, f'memory observation {i} expected {b}, found {a}')
    return dict(Counter(row.split()[0] for row in rows))


def inspect(root, search, *, jobs=2):
    sources = read_sources()
    cross.write_inputs(root)
    return storage.replay(root, search, sources, manifest(sources), jobs, 'Ms', PREFIX,
                          compare, lambda: manifest(read_sources()))


def audit(data, pin):
    require(data['claims'].keys() == data['statements'].keys() == data['dependencies'].keys()
            and all(set(a) <= own.ALLOWED for a in data['dependencies'].values()),
            'changed memory proof dependencies')
    require({k: v for k, v in data.items() if k not in ('dependencies', 'statements', 'grid')}
            == manifest(read_sources()), 'changed memory proof sources')
    require(data['grid'] == compare(list(expected())), 'changed memory grid')
    require(fingerprint(data) == pin, 'unreviewed memory results')
    return data


def recorded():
    verdict.recorded()
    return audit(load(RECORD), PIN)


def check_current(root, search, *, jobs=2):
    require(inspect(root, search, jobs=jobs) == recorded(), 'memory proof replay changed')
    print('Compositional memory proofs', PIN, flush=True)
