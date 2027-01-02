"""Check actual callback planning and consumed summaries against source selection."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
import tempfile

from tools.check_semantics import unique
from . import dispatch_cases as gen, evidence
from .checks import digest, fingerprint, require

PLAN = '810d1e7898a98d0affd9b36f93176a90bb9cadc66ccf05aca8ef82907eb0d1b4'


def schedule():
    cases = tuple(gen.trials())
    require(len({t.name for t in cases}) == len(cases) == 360, 'dispatch inventory')
    evidence.same(PLAN, fingerprint([[t.name,t.program()] for t in cases]), 'review dispatch programs')
    return cases


def predict(t):
    src = t.program()
    site = src.rindex(t.call)
    actuals = [[[src.index('make(',src.index(param+' := make')),0]] for param in ('a','b')]
    trace = []
    for promoted in ([False] if t.rejected else [False,True]):
        trace.append(['analysis',promoted,[digest(src.encode())]])
        for i in t.alternatives:
            body = src.index('fn(',src.index(('left','right')[i]+' ::'))
            bindings = dict.fromkeys(gen.FORMS[t.form][i],t.scalar)
            trace.append(['call',site,body,bindings,deepcopy(actuals)])
            trace.append(['consume',site,[True,[['input',i]],[[]]]])
    error = [1,'thor/fn-safety',site,site+len(t.call),
             'fn safety: storage was released on a reachable path before this use']
    return [t.name,error if t.rejected else [0],error.copy() if t.rejected else [0,'safe',[]],trace]


def status(result, packet):
    if result[0] == 1:
        return [*result[:3],packet['errors'][0]['pos']['end_offset'],result[3]]
    return result


def capture(t, binary, observer):
    with tempfile.TemporaryDirectory(prefix='thor-dispatch-') as tmp:
        folder = Path(tmp).resolve()
        src = folder/'main.thor'
        src.write_bytes(t.program().encode())
        reg, packet, _, _ = evidence.invoke(binary,folder,src,'transpile')
        seen, obs, _, events = evidence.invoke(observer,folder,src,'transpile',observe=True)
        evidence.same([reg,packet],[seen,obs],t.name+' observer mismatch')
        vet, report, _, _ = evidence.invoke(binary,folder,src,'vet')
        if not vet[0]:
            evidence.same([],report['errors'],t.name+' redundant findings')
        require(src.read_bytes() == t.program().encode(), 'changed dispatch input')
        trace = [e for e in events if e[0] in ('analysis','call','consume','indirect')]
        return [t.name,status(reg,packet),status(vet,report),trace]


def validate(t, row):
    want = predict(t)
    require(isinstance(row,list) and len(row) == 4 and isinstance(row[3],list), 'invalid dispatch record')
    evidence.same(want[:3],row[:3],t.name+' verdict')
    evidence.same(len(want[3]),len(row[3]),t.name+' event count')
    for i,(x,y) in enumerate(zip(want[3],row[3],strict=True)):
        evidence.same(x,y,f'{t.name} event {i}')


def challenges(t, row):
    if t.name == 'branch-0-int-0-0':
        # Even when both inputs are live, omitting either read is an error.
        for label, start in [('missing concrete',1),('missing generic',3)]:
            bad = deepcopy(row)
            del bad[3][start:start+2]
            yield label,bad
        edits = [('body',3,2,row[3][1][2]), ('erased',3,3,{}),
                 ('invented',1,3,{'U':'int'}), ('wrong type',3,3,{'T':'i32'}),
                 ('duplicate effect',4,2,row[3][2][2]), ('source',0,2,[]),
                 ('promotion',5,1,False), ('call location',1,1,0), ('summary location',2,1,0)]
    elif t.name == 'snapshot-2-i32-1-0':
        edits = [('dropped parameter',3,3,{'T':'i32'}), ('mixed slots',3,3,{'T':'i32','U':'int'}),
                 ('named order',1,4,list(reversed(row[3][1][4]))), ('opaque',3,0,'indirect')]
    elif t.name in ('saved-0-int-0-0','last-0-int-0-0','table-copy-0-int-0-0'):
        edits = [(t.route+' target',1,2,t.program().index('fn(', t.program().index(
            ('right' if t.route=='saved' else 'left')+' ::')))]
    elif t.name == 'branch-0-int-0-2':
        for label, i, change in [('accepted',1,[0]),('vet safe',2,[0,'safe',[]]),
                                 ('wrong span',1,[*row[1][:3],0,row[1][4]])]:
            bad = deepcopy(row)
            bad[i] = change
            yield label,bad
        return
    else:
        return
    for label, i, j, value in edits:
        bad = deepcopy(row)
        bad[3][i][j] = value
        yield label,bad


def audit(rows):
    counts, refused = Counter(), []
    cases = schedule()
    for t,row in zip(cases,rows,strict=True):
        validate(t,row)
        counts.update(['rejected' if row[1][0] else 'accepted'])
        counts.update(e[0] for e in row[3])
        for label,bad in challenges(t,row):
            try:
                validate(t,bad)
            except ValueError:
                refused.append(label)
            else:
                raise ValueError('missed dispatch control '+label)
    require(len(set(refused)) == len(refused) == 21, 'dispatch controls')
    return dict(programs=len(cases),commands=3*len(cases),counts=dict(counts),refused=refused)


def record(folder, binary, observer):
    def run(t):
        row = capture(t,binary,observer)
        validate(t,row)
        return row
    cases = schedule()
    with (folder/'dispatch.jsonl').open('x') as out, ThreadPoolExecutor(2) as workers:
        for i,row in enumerate(workers.map(run,cases),1):
            print(evidence.canonical(row),file=out,flush=True)
            if i % 50 == 0 or i == len(cases):
                print(f'Dispatch programs {i}/{len(cases)}',flush=True)


def check(folder):
    with (folder/'dispatch.jsonl').open() as lines:
        return audit(json.loads(line,object_pairs_hook=unique) for line in lines)
