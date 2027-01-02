"""Independent comparisons for nested alias selection and capacity changes."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile

from . import alias_cases as gen, evidence
from .checks import digest, fingerprint, require


def selected(t, events):
    if isinstance(t, gen.Scalar):
        return [e for e in events if e[0] in ('path', 'end', 'buffer', 'slice', 'resize', 'retained', 'index')]
    # Record all checked reads at the final projection, including the
    # container, even when the final owner itself is still alive.
    start = t.program().index('answer := ') + len('answer := ')
    return [e for e in events if e[0] in ('analysis', 'grow', 'cleanup', 'exit', 'stop')
            or e[0] == 'read' and e[1] >= start]


def status(result, packet):
    if result[0] != 1:
        return result[:3]
    ends = sorted(e['pos']['end_offset'] for e in packet['errors'] if e['type'] == 'error')
    return [*result[:3], ends]


def capture(t, binary, observer):
    with tempfile.TemporaryDirectory(prefix='thor-alias-') as tmp:
        folder = Path(tmp).resolve()
        src = folder/'main.thor'
        src.write_bytes(t.program().encode())
        # Analyze every case with the release binary, including the
        # rejected ones. The test-only probes cannot influence its result.
        cmd = 'vet' if isinstance(t, gen.Scalar) else 'transpile'
        double = (isinstance(t, gen.Nested) and t.stale and t.read == 'parent' and t.early)
        count = 2 if double else 1
        regular, packet, _, _ = evidence.invoke(binary, folder, src, cmd, error_count=count)
        seen, observed, _, events = evidence.invoke(observer, folder, src, cmd, observe=True, error_count=count)
        evidence.same([regular,packet], [seen,observed], t.name+' observer mismatch')
        result = status(regular, packet)
        if cmd == 'transpile':
            vet, packet, _, _ = evidence.invoke(binary, folder, src, 'vet', error_count=count)
            if not vet[0]:
                evidence.same([], packet['errors'], t.name+' redundant findings')
        else:
            vet = regular
        require(src.read_bytes() == t.program().encode(), 'changed alias input')
        return [t.name, result, status(vet, packet), selected(t, events)]


PLAN = '72e7a59ff1a250583a68aea62fc20e0077b55a62cbcf93be937896a609f4176a'


def schedule():
    cases = (*gen.scalars(), *gen.trials())
    require(len({t.name for t in cases}) == len(cases) == 594, 'alias inventory')
    evidence.same(PLAN, fingerprint([[t.name,t.program()] for t in cases]), 'review alias programs')
    return cases


def nested(t):
    import re
    src = t.program()
    origin = {key:src.index('make(', src.index(key+' := make')) for key in ('rows','x','y')}
    start = src.index('answer := ') + len('answer := ')
    op = src.index(t.op+'(')
    old = origin[t.root]
    current = dict(origin)
    if not t.room:
        current[t.root] = op
    # The function checker is conservative about possible relocation.
    # Generation 3 in a life mask means both live and retired paths.
    def life(at):
        if not t.room and at == old:
            return 3
        return 2 if t.early and at == current['x'] else 1

    length = 2 if t.op == 'reserve' else 3
    grow = ['grow',op,t.op,[[old,0]],[[current[t.root],0]],2,t.cap,3,length,
            t.cap if t.room else 3,t.room]
    reads = []
    if t.read != 'saved':
        parent = origin['rows'] if t.read in ('parent','other') else current['rows']
        reads.append(['read',start,[parent,0],life(parent)])
    # At an expired prefix the checker still visits the old child for
    # diagnostics. A write through the new header cannot update that copy.
    if t.read == 'saved' or (t.read == 'parent' and t.stale):
        leaf = origin['x']
    else:
        leaf = current[t.leaf]
    reads.append(['read',start,[leaf,0],life(leaf)])
    before, after = [], []
    for m in re.finditer(r'delete\((\w+)\)', src):
        events = before if m.start() < start else after
        events.append(['cleanup',m.start(),[current[m[1]],0],1])
    owners = sorted(set(origin.values()) | set(current.values()))
    end = [[[a,0],3 if a == old and not t.room else 2] for a in owners]
    end.append([['local',src.index(t.root+' := make')],2])
    trace = []
    for promoted in ([False] if t.rejected else [False,True]):
        trace.append(['analysis',promoted,[digest(src.encode())]])
        trace.extend([grow,*before,*reads,*after,['exit',src.index('return answer'),[[]],end]])
    # A stale parent diagnostic stops at the outer subscript. The
    # separate child diagnostic extends through the final element.
    end = start + len(t.expression)
    ends = [end]
    if t.outer and t.stale:
        ends = [end-len('[1]')]
        if t.read == 'parent' and t.early:
            ends.append(end)
    error = [1,'thor/fn-safety',start,ends]
    return [t.name,error if t.rejected else [0],error if t.rejected else [0,'safe',[]],trace]


def scalar(t):
    src = t.program()
    make, old = src.index('make('), src.index('a[1:]')
    op, read = src.index(t.op+'('), src.index('_ = ')+4
    status = ([3,'unsafe',[src.index('proc'),make,src.index('old :='),op,read]]
              if t.rejected else [0,'safe',[]])
    trace = [['path',[]],['end','fork',make]]

    def prefix(path):
        trace.extend([['path',path],['buffer',make,0,2,t.cap],['slice',old,1,2,2,True]])

    # Odin's three outcomes past capacity. The project proof may stop
    # immediately on the first concrete violation.
    if not t.room:
        for path in ([True],[True,True]):
            prefix(path)
            trace.append(['end','fork',op])
    for path in ([[True]] if t.room else [[True,True,True],[True,True,False],[True,False]]):
        prefix(path)
        more = len(path) == 3
        moved = more and path[-1]
        fail = len(path) == 2
        length = 2 if fail or t.op == 'reserve' else 3
        cap = (8 if t.op == 'append' else 3) if more else t.cap
        trace.append(['retained' if fail else 'resize',op,int(moved),length,cap])
        if t.read == 'now':
            trace.append(['slice',src.rindex('a[1:]'),1,length,length,True])
        offset = int(t.read != 'a')
        count = 1 if t.read == 'old' else length-offset
        target = 0 if t.read == 'old' else int(moved)
        trace.append(['index',read,target,offset,count,1-offset,t.rejected])
        if t.rejected:
            trace.append(['end','violation'])
            break
        trace.append(['end','normal'])
    else:
        trace.extend([['path',[False]],['buffer',make,0,0,0],['slice',old,1,0,0,True],['end','trap',old]])
    return [t.name,status,status,trace]


def predict(t):
    return scalar(t) if isinstance(t, gen.Scalar) else nested(t)


def validate(t, row):
    expected = predict(t)
    evidence.same(expected[:3], row[:3], t.name+' verdict')
    require(len(row) == 4 and isinstance(row[3], list), 'invalid observations')
    evidence.same(len(expected[3]),len(row[3]),t.name+' event count')
    for i, (a,b) in enumerate(zip(expected[3],row[3],strict=True)):
        evidence.same(a,b,f'{t.name} event {i}')


def challenges(t, row):
    # Mutate real observations, including cases where all verdicts and
    # the number of events are unchanged.
    from copy import deepcopy
    if t.name == 'buffer-append-2-now':
        edits = [('moved id','resize',2,0), ('capacity','resize',4,3),
                 ('retained length','retained',3,3), ('slice offset','index',3,0),
                 ('slice extent','index',4,1), ('missing failure','retained',0,None),
                 ('branch polarity','path',1,[True])]
    elif t.name == 'buffer-resize-2-old':
        edits = [('stale read','index',6,False), ('stale trace','end',2,0)]
    elif t.name == 'outer-reserve-2-0-saved-1-0':
        edits = [('saved child','read',2,[t.program().index('make(',t.program().index('y := make')),0]),
                 ('expired child','read',3,3), ('lost cleanup','cleanup',0,None),
                 ('lost pass','analysis',0,None), ('allocation source','grow',3,[]),
                 ('growth source','grow',1,0), ('exit life','exit',3,[])]
    elif t.name == 'outer-resize-2-1-parent-0-0':
        edits = [('expired parent','read',3,1), ('skipped prefix','read',0,None)]
    elif t.name == 'inner-append-4-1-refresh-0-0':
        edits = [('in capacity','grow',10,False), ('lost refresh','read',2,[])]
    else:
        return
    for label, kind, index, value in edits:
        changed = deepcopy(row)
        events = changed[3]
        event = next(e for e in events if e[0] == kind)
        if value is None:
            events.remove(event)
        else:
            event[index] = value
        yield label, changed


def audit(rows):
    from collections import Counter
    counts, refused = Counter(), []
    cases = schedule()
    for t, row in zip(cases, rows, strict=True):
        validate(t, row)
        counts.update([row[1][1] if row[1][0] else 'accepted'])
        counts.update(e[0] for e in row[3])
        for label, changed in challenges(t, row):
            try:
                validate(t, changed)
            except ValueError:
                refused.append(label)
            else:
                raise ValueError('missed alias control ' + label)
    require(len(set(refused)) == len(refused) == 20, 'alias controls')
    commands = sum(2 if isinstance(t, gen.Scalar) else 3 for t in cases)
    return dict(programs=len(cases), commands=commands, counts=dict(counts), refused=refused)


def record(folder, binary, observer):
    def run(t):
        row = capture(t, binary, observer)
        validate(t, row)
        return row
    cases = schedule()
    with (folder/'aliases.jsonl').open('x') as out, ThreadPoolExecutor(2) as workers:
        for i, row in enumerate(workers.map(run, cases), 1):
            print(evidence.canonical(row), file=out, flush=True)
            if i % 50 == 0 or i == len(cases):
                print(f'Alias programs {i}/{len(cases)}', flush=True)


def check(folder):
    import json
    from tools.check_semantics import unique
    with (folder/'aliases.jsonl').open() as lines:
        return audit(json.loads(line, object_pairs_hook=unique) for line in lines)
