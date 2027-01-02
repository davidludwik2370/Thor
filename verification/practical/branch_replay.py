"""Cross-check source routes and real compiler evidence for the branch proof."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import tempfile

from . import branch_cases as gen, evidence
from .checks import require, digest, fingerprint


def planned(t):
    src = t.program()
    offsets = [m.start() for m in re.finditer(r'make\(', src)]
    require(len(offsets) == 2 and src.isascii(), 'unexpected source coordinates')
    exits, cleanups = [], []
    selected = sorted(set(map(int, gen.ROUTES[t.kind])))
    for i in selected:
        begin = src.index(f'kept{i} :=')
        end = src.index('return', begin)
        winner = t.owner(i)
        lost = t.affected(i) and t.fault <= 3
        expired = t.affected(i) and t.fault > 3
        released = [] if lost else [1-winner, winner] if expired else [1-winner]
        if t.deferred:
            released.reverse()
        life = [[[o, 0], 2 if k in released else 1] for k, o in enumerate(offsets)]
        exits.append(['exit', end, [[[offsets[winner], 0]]], life])
        for k in released:
            site = src.index('delete(' + 'ab'[k] + ')', begin, end)
            cleanups.append(['cleanup', site, [offsets[k], 0], 1])
    if not t.fault:
        return [0], [0,'safe',[]], exits, cleanups
    arm = (t.fault-1) % 3
    if t.fault <= 3:
        pos = src.index('ba'[t.owner(arm)] + ' := make')
        error = [1, 'thor/fn-owner-cleanup', pos]
    else:
        error = [1, 'thor/fn-safety', exits[arm][1]]
    return error, error, exits, cleanups


def verify(t, status, vet, passes):
    trans, verdict, exits, cleanups = planned(t)
    evidence.same(trans, status, t.name + ' build')
    evidence.same(verdict, vet, t.name + ' vet')
    evidence.same(1 if t.fault else 2, len(passes), t.name + ' analysis passes')
    for i, events in enumerate(passes):
        evidence.same(['analysis', bool(i), [digest(t.program().encode())]], events[0], 'analysis pass')
        evidence.same(Counter(analysis=1, exit=len(exits), cleanup=len(cleanups)),
                      Counter(e[0] for e in events), 'branch event kinds')
        actual = [e for e in events if e[0] == 'exit']
        evidence.same(exits, sorted(actual, key=lambda e: e[1]), t.name + ' return paths')
        # Reconcile by source arm, allowing different arm traversal orders
        # but never reordering deferred operations within an arm.
        def rank(event):
            return next((i for i, end in enumerate(exits) if event[1] < end[1]), len(exits))
        actual = [e for e in events if e[0] == 'cleanup']
        evidence.same(cleanups, sorted(actual, key=rank), t.name + ' cleanup paths')


def split(events):
    result = []
    for e in events:
        if e[0] == 'analysis':
            result.append([])
        if e[0] in ('analysis', 'exit', 'cleanup', 'stop'):
            require(result, 'unscoped event')
            result[-1].append(e)
    return result


def capture(t, compiler, observer):
    with tempfile.TemporaryDirectory(prefix='thor-routes-') as tmp:
        root = Path(tmp).resolve()
        src = root/'main.thor'
        src.write_bytes(t.program().encode())
        build, product, _, _ = evidence.invoke(compiler, root, src, 'transpile')
        vet, packet, _, _ = evidence.invoke(compiler, root, src, 'vet')
        alternate, copy, _, events = evidence.invoke(observer, root, src, 'transpile', observe=True)
        evidence.same([build, product], [alternate, copy], t.name+' instrumentation')
        observed, other, _, trace = evidence.invoke(observer, root, src, 'vet', observe=True)
        evidence.same([vet, packet], [observed, other], t.name+' vet instrumentation')
        passes = split(events)
        evidence.same(passes[:1], split(trace), t.name+' check after transpile')
        require(t.program().encode() == src.read_bytes(), 'source after replay')
        return [t.name, build[:3], vet[:3], passes]


PLAN = 'facac127edd975601d767c49b54671985b1127f46ec4c5f1d0b77b048f863ea7'


def schedule():
    items = (*gen.cases(), *gen.boundaries())
    require(len(items) == len({t.name for t in items}) == 342, 'changed branch inventory')
    evidence.same(PLAN, fingerprint([[t.name, t.program()] for t in items]), 'review branch inputs')
    return items


def boundary(t):
    src = t.program()
    owner = [src.index('make('), 0]
    events = [['analysis', False, [digest(src.encode())]]]
    bad = t.name.endswith('-lost')
    status = [1, 'thor/fn-owner-cleanup', src.index('a :=')] if bad else [0]
    if t.name.startswith('propagate'):
        events.append(['exit', src.index('return'), [[], []], []])
        # A defer before or_return is executed on both exits. A direct
        # cleanup below the expression can only be reached on success.
        for _ in range(1 if bad else 2):
            events.append(['cleanup', src.index('delete('), owner, 1])
        events.append(['exit', src.index('probe(p)'), [[], []], [[owner, 1 if bad else 2]]])
        events.append(['exit', src.rindex('return'), [[], []], [[owner, 2]]])
    else:
        before = t.name == 'stop-before'
        if before:
            events.append(['cleanup', src.index('delete('), owner, 1])
            status = [1, 'thor/fn-safety', src.index('a[0]')]
        events.append(['stop', src.index('panic('), [[owner, 2 if before else 1]]])
        live = [[owner, 1]]
        if bad:
            live.append([[src.rindex('make('), 0], 1])
        events.append(['exit', src.index('return'), [[live[-1][0]]], live])
    return [t.name, status, status if status[0] else [0, 'safe', []], [events]]


def validate(t, row):
    if isinstance(t, gen.Boundary):
        evidence.same(boundary(t), row, t.name)
    else:
        name, build, vet, passes = row
        evidence.same(t.name, name, 'program order')
        verify(t, build, vet, passes)


def challenges(t, row):
    from copy import deepcopy
    if t.name == 'nested-00-0':
        for i in range(2):
            for label in ('missing', 'duplicate', 'lost arm', 'snapshot', 'life', 'cleanup', 'source'):
                changed = deepcopy(row)
                events = changed[3][i]
                exits = [e for e in events if e[0] == 'exit']
                if label == 'missing':
                    events.remove(exits[1])
                elif label == 'duplicate':
                    events.append(exits[0])
                elif label == 'lost arm':
                    # Two routes share an owner. Keep the count and the
                    # ownership summary intact but repeat one return site.
                    exits[2][1] = exits[0][1]
                elif label == 'snapshot':
                    exits[0][2] = exits[1][2]
                elif label == 'life':
                    exits[0][3][0][1] = 2
                elif label == 'cleanup':
                    events.remove(next(e for e in events if e[0] == 'cleanup'))
                else:
                    events[0][2] = []
                yield f'{label}-{i}', changed
    if t.name == 'fall-01-4':
        changed = deepcopy(row)
        events = changed[3][0]
        first = t.program().index('return')
        a, b = [i for i, e in enumerate(events) if e[0] == 'cleanup' and e[1] < first]
        events[a], events[b] = events[b], events[a]
        yield 'cleanup order', changed
    if t.name == 'stop-deferred':
        changed = deepcopy(row)
        events = changed[3][0]
        events.remove(next(e for e in events if e[0] == 'stop'))
        yield 'omitted stop', changed
    if t.name == 'propagate':
        changed = deepcopy(row)
        events = changed[3][0]
        events.remove(next(e for e in events if e[0] == 'exit' and e[1] == t.program().index('probe(p)')))
        yield 'omitted propagation', changed


def audit(rows):
    counts, refused = Counter(), []
    for t, row in zip(schedule(), rows, strict=True):
        validate(t, row)
        counts.update([row[1][1] if row[1][0] else 'accepted'])
        counts.update(e[0] for batch in row[3] for e in batch)
        for label, changed in challenges(t, row):
            try:
                validate(t, changed)
            except ValueError:
                refused.append(label)
            else:
                raise ValueError('missed branch control ' + label)
    require(len(set(refused)) == len(refused) == 17, 'incomplete branch controls')
    return dict(programs=342, commands=4*342, counts=dict(counts), refused=refused)


def record(folder, binary, observer):
    def run(t):
        row = capture(t, binary, observer)
        validate(t, row)
        return row

    # Reuse the release observer. Keep compiler state private to a single
    # source, with only a small number of in-flight compiler processes.
    with (folder/'branches.jsonl').open('x') as out, ThreadPoolExecutor(2) as workers:
        for i, row in enumerate(workers.map(run, schedule()), 1):
            print(evidence.canonical(row), file=out, flush=True)
            if i % 36 == 0 or i == 342:
                print(f'Branch programs {i}/342', flush=True)


def check(folder):
    import json
    from tools.check_semantics import unique
    with (folder/'branches.jsonl').open() as lines:
        return audit(json.loads(line, object_pairs_hook=unique) for line in lines)
