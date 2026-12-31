"""Replay the Stage 7 model and compare its executable rules with independent oracles."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import tempfile

from . import ownership as own, storage_proof as storage
from .ownership import phase
from tools.translation_gate import digest, fingerprint, load, require, save

HERE = Path(__file__).resolve().parent / 'hardening'
RECORD = HERE.parent / 'hardening.json'
PREFIX = 'Practical.Hardening.'
PIN = '3c7ccd98ca6e63f4a56ae2d27314605def170bae85c0b208cd10b3fc5e0fbe67'
MODULES = tuple('H' + name for name in
                'Join Storage Summary Dispatch Stage Cache Edit Bridge Checks Grid'.split())
EXTRA = {p.stem:p for p in [*(own.HERE / ('Own'+m+'.lean') for m in
                              ('Join','Branches','Iteration','Effects')),
                             HERE.parent/'calls/CallTargets.lean']}


def sources():
    require({p.stem for p in HERE.glob('*.lean')} == set(MODULES), 'changed hardening modules')
    return {m:phase.base.read(HERE/(m+'.lean')).decode() for m in MODULES}


def foundation(code):
    # Include the transitive closure of imports, excluding unrelated proofs.
    used = {}
    pending = list(code)
    while pending:
        name = pending.pop()
        if name == 'Std' or name in used:
            continue
        path = EXTRA.get(name, phase.ROOT/'proofs'/(name+'.lean'))
        raw = code[name].encode() if name in code else phase.base.read(path)
        used[name] = digest(raw)
        pending.extend(re.findall(r'^import +(\w+)', raw.decode(), re.M))
    require(EXTRA.keys() <= used.keys(), 'disconnected proof inputs')
    return {m:h for m,h in sorted(used.items()) if m not in code}


def manifest(code):
    require(tuple(code) == MODULES, 'changed proof order')
    claims, controls, guards = storage.declarations(code, PREFIX, 'HGrid')
    require(not guards and 'Practical.Hardening.Bridge.afterEdit' in claims,
            'missing composition or unchecked controls')
    return dict(modules={m:digest(text.encode()) for m,text in code.items()},
                imports=foundation(code), claims=claims, controls=sorted(controls))


def expected():
    # Each branch independently picks and retires an original slot. A saved
    # alias survives growth only when refreshed or the backing was retained.
    for n in range(256):
        live = all((n >> i ^ n >> (i+2)) & 1 for i in range(2))
        relocated = n & 16 and not n & 32
        late = n & 192 == 192
        yield f'life {n} {int(live and not relocated and not late)}'

    for n in range(512):
        # Two distinct fresh results must be 2 and 3, in either order.
        fresh = (n & 15) in (11,14) and not n & 16
        complete = ((n >> 5) ^ (n >> 7)) & 3 == 3
        yield f'transfer {n} {int(fresh and complete)}'

    for n in range(1024):
        # Only target 0 has all good exits. A saved value predates the write.
        slot = (n >> 7) & 1
        saved = (n >> (2*slot)) & 3
        current = (n >> 4) & 3 if (n >> 6) & 1 == slot else saved
        chosen = (saved,current) if n & 256 else (saved if n & 512 else current,)
        yield f'callback {n} {int(not any(chosen))}'

    for n in range(4096):
        # Traverse from the root independently of the bounded Lean sweeps.
        seen, work = set(), [0]
        while work:
            i = work.pop()
            if i not in seen:
                seen.add(i)
                work.extend(j for j in range(3) if n & (1 << (3*i+j)))
        yield f'stage {n} {int(all(not n & (512 << i) for i in seen))}'

    for n in range(512):
        root = n >> 8
        needed = (1 << root) | ((n >> (2*root)) & 3)
        present = (n >> 4) & 3
        passing = present & ~(n >> 6)
        local = needed & passing == needed
        whole = local and passing == present and all(
            not ((n >> (2*i)) & 3 & ~present) for i in range(2) if present & (1 << i))
        yield f'partial {n} {int(local)+2*whole}'

    for n in range(128):
        # The reply is from the current world even if an old packet survived.
        hit = (n & 47) == 0 and bool(n & 16) == bool(n & 64)
        answer = 2 if n & 1 else int(not n & 2)
        yield f'history {n} {3*hit+answer}'

    for n in range(144):
        # Construct the new byte sequence directly and locate the marker.
        start, end = n % 3, 4 + n // 3 % 3
        output = [10,11][:start] + [7]*(n//9%4) + [12,13] + [9]*(n//36) + [14,15][end-4:]
        yield f'edit {n} {output.index(12)} {output.index(13)+1} {output}'


def compare(rows):
    reference = list(expected())
    require(len(rows) == len(reference), 'missing or extra hardening observations')
    for actual, wanted in zip(rows,reference):
        require(actual == wanted, f'hardening observation {actual!r}, expected {wanted!r}')
    return dict(counts=dict(Counter(row.split()[0] for row in rows)), digest=fingerprint(rows))


def replay(root, search, jobs):
    code = sources()
    return storage.replay(root, search, code, manifest(code), jobs, 'H', PREFIX, compare,
                          lambda: manifest(sources()))


def audit(data, pin):
    info = manifest(sources())
    require({k:v for k,v in data.items() if k not in ('dependencies','statements','grid')} ==
            info, 'changed proof sources or claims')
    require(data['statements'].keys() == data['dependencies'].keys() == info['claims'].keys()
            and all(data['statements'].values())
            and all(set(a) <= own.ALLOWED for a in data['dependencies'].values()),
            'missing statement or unexpected proof dependency')
    require(data['grid'] == compare(list(expected())), 'changed hardening observations')
    require(fingerprint(data) == pin, 'unreviewed hardening proof record')
    return data


def recorded():
    return audit(load(RECORD), PIN)


def check_current(root, search, *, jobs=2):
    # The release run has already checked the ownership and callback modules.
    require(replay(root, search, jobs) == recorded(), 'changed hardening replay')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['candidate','check','recorded'])
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if args.action == 'recorded':
        data = recorded()
    else:
        if args.action == 'candidate':
            require(args.out and not args.out.exists(), 'specify a new --out file')
        cache = phase.base.prepare()
        with tempfile.TemporaryDirectory(prefix='.hardening-',dir=cache.parent) as temp:
            root = Path(temp)
            search = os.pathsep.join(map(str,(root,cache)))
            phase.compile_group(root, search, {m:phase.base.read(p).decode() for m,p in EXTRA.items()}, 2)
            data = replay(root, search, 2)
        audit(data, fingerprint(data))
        if args.action == 'candidate':
            save(args.out, data)
        else:
            require(data == recorded(), 'hardening proof replay changed')
    print(len(data['claims']), 'declarations', len(data['controls']), 'controls',
          data['grid']['counts'], fingerprint(data))


if __name__ == '__main__':
    main()
