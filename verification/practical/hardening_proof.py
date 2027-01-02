"""Replay the Stage 7 model and compare its executable rules with independent oracles."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import tempfile

from . import alias_cases, branch_cases, compose_cases, dispatch_cases, mixed_cases, order_cases, ownership as own, storage_proof as storage
from .ownership import phase
from tools.translation_gate import digest, fingerprint, load, require, save

HERE = Path(__file__).resolve().parent / 'hardening'
RECORD = HERE.parent / 'hardening.json'
PREFIX = 'Practical.Hardening.'
PIN = '1647b537ba0c3de8d39533e09ab7c8e55ce140594ec235b8b506b8e68761f2a6'
MODULES = tuple('H' + name for name in
                'Join Storage Summary Dispatch Stage Cache Edit Bridge Execution Return Linked Checks ReturnChecks Control Explore Route BranchChecks Projection Growth Alias AliasChecks Specialize Selection SelectionChecks CallFrame Compose ComposeChecks Limits LimitsChecks Order OrderChecks Mixed MixedChecks Grid'.split())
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
    required = {PREFIX + name for name in (
        'Bridge.afterEdit', 'Execution.safePrefix', 'Execution.frame', 'Execution.death',
        'Execution.retirements', 'Returns.balance', 'Returns.derive', 'Returns.sound',
        'Linked.selectedPaths', 'Linked.replay', 'Control.returnOrder', 'Control.ordinaryOrder',
        'Explore.exactRows', 'Explore.frontier', 'Explore.completePaths', 'Route.exact',
        'Control.returnSnapshot', 'Route.refusal', 'Route.coverage', 'Route.accepted', 'Route.replay',
        'Projection.exact', 'Projection.unmodified', 'Projection.intervals', 'Projection.windowRead',
        'Growth.resized', 'Growth.staleForever', 'Growth.shrink', 'Growth.cleared', 'Growth.savedAlias',
        'Alias.retained', 'Alias.shared', 'Alias.expired', 'Alias.reloaded', 'Alias.choices',
        'Alias.histories', 'Alias.inhabited', 'Alias.storageTrace', 'Alias.stillExpired', 'Alias.coverage',
        'Alias.commonRoom', 'Alias.consumed', 'Alias.batch', 'Alias.reserveLength',
        'Specialize.collected', 'Specialize.solve', 'Specialize.unique', 'Selection.preserved',
        'Selection.saved', 'Selection.replaced', 'Selection.total', 'Selection.collected',
        'Selection.refusal', 'Selection.coverage',
        'CallFrame.actualRead', 'CallFrame.entry', 'CallFrame.position', 'CallFrame.untouched',
        'CallFrame.restored', 'CallFrame.discharge', 'CallFrame.composed',
        'Compose.descent', 'Compose.chain', 'Compose.result', 'Compose.coverage', 'Compose.demand', 'Compose.scalarExit',
        'Mixed.success', 'Mixed.destination', 'Mixed.roundTrip', 'Mixed.simulation', 'Mixed.normal',
        'Mixed.bypass', 'Mixed.nesting', 'Mixed.lifo', 'Mixed.scopes', 'Mixed.delivered',
        'Mixed.reachable', 'Mixed.exactTable', 'Mixed.fromExpression',
        'Order.sameRule', 'Order.preserve', 'Order.exactResult', 'Order.stop', 'Order.call',
        'Order.order', 'Order.afterFirst', 'Order.branch', 'Order.erased', 'Order.once',
        'Order.borrowed', 'Order.returned', 'Order.unwound', 'Order.nesting',
        'Limits.schedule', 'Limits.full', 'Limits.seen', 'Limits.witness', 'Limits.exactCover', 'Limits.complete',
        'Limits.lengthCost', 'Limits.firstWitness', 'Limits.witnessWindow',
        'Limits.safe', 'Limits.noStitch', 'Limits.violation', 'Limits.cutoff', 'Limits.bypassExact',
        'Limits.continued', 'Limits.validity', 'Limits.ownership')}
    require(not guards and required <= claims.keys(),
            'missing composition or unchecked controls')
    return dict(modules={m:digest(text.encode()) for m,text in code.items()},
                imports=foundation(code), claims=claims, controls=sorted(controls))


def expected():
    yield from mixed_cases.expected_rows()
    yield from order_cases.expected_rows()
    # Two independent arms in preorder. A result can be open, safe or
    # witnessed, never a patchwork of two incomplete inspections.
    for n in range(512):
        l, r, fuel = n % 4, n//4 % 4, n//16 % 4
        seen = (fuel >= 2 and l == 3) or (fuel >= 3 and r == 3)
        covered = (fuel == 3 and l == r == 0) or n//64 % 4 == 3
        verdict = 0 if n < 256 else 2 if seen else int(covered)
        yield f'limit {n} {verdict}'
    # The leading bit is a sentinel. All lower bits are individual visits.
    for n in range(504):
        word = n//8 + 1
        bypass = n%8 == 7 and word > 1 and word & (word+1) == 0
        yield f'bypass {n} {int(bypass)}'
    yield from compose_cases.expected_rows()
    yield from dispatch_cases.expected_rows()
    yield from alias_cases.expected_rows()
    yield from branch_cases.expected_rows()
    # Algebraic oracle independent of generation identifiers and receipt lists.
    # Returning and dropping opposite cells leaves exactly one owner. The
    # primary header survives all growth, aliases only retained or refreshed.
    for n in range(1024):
        correct_cleanup = n & 3 in (1, 2) and not n & 4
        current_alias = not n & 16 or bool(n & 32)
        mode = (n >> 6) & 7
        single_use = mode in (5, 6) or (mode in (0, 1) and current_alias)
        accepted = correct_cleanup and single_use and not n & 512
        yield f'handoff {n} {int(accepted)}'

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
