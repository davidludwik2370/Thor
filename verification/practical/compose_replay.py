"""Match a nested chain of checked calls against independent source predictions."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
import tempfile

from tools.check_semantics import unique
from . import compose_cases as gen, evidence
from .checks import digest, fingerprint, require

PLAN = '2dc711bbfc992da1d02b45833478c96fd0b43fb36ac8c132dbbfa117d517f47f'


def schedule():
    items = tuple(gen.trials())
    require(len({t.name for t in items}) == len(items) == 480, 'composition inventory')
    evidence.same(PLAN, fingerprint([[t.name,t.source(),gen.project(t) if t.fault=='live' else None] for t in items]), 'review call chain sources')
    return items


def status(code, packet):
    if code[0]:
        return [*code[:3],packet['errors'][0]['pos']['end_offset'],code[3]]
    return code


def capture(t, binary, observer):
    with tempfile.TemporaryDirectory(prefix='thor-compose-') as tmp:
        folder = Path(tmp).resolve()
        src = folder / 'main.thor'
        src.write_bytes(t.source().encode())
        reg, packet, _, _ = evidence.invoke(binary,folder,src,'transpile')
        seen, obs, _, events = evidence.invoke(observer,folder,src,'transpile',observe=True)
        evidence.same([reg,packet],[seen,obs],t.name+' observer mismatch')
        vet, report, _, _ = evidence.invoke(binary,folder,src,'vet')
        if not vet[0]:
            evidence.same([],report['errors'],t.name+' redundant findings')
        require(src.read_bytes() == t.source().encode(), 'changed composition input')
        return [t.name,status(reg,packet),status(vet,report),[e for e in events if e[0]!='stmt'],
                project(t,binary,observer) if t.fault=='live' else None]


def predict(t):
    """Model each frame with separate inputs and newly issued result identities."""
    src = t.source()
    producer,relay,probe = [src.index('fn(',src.index(name+' ::')) for name in ('produce','relay','probe')]
    a,b,l,r = [[src.index('make(',src.index(name+' := make')),0] for name in 'ablr']
    inner,outer = src.index('produce('),src.index('relay(')
    subst = {'T':t.scalar}
    inputs = [['input',0],['input',1]]
    before = [[i,1] for i in inputs]
    produced = [[a],[],[b]]
    leaf = [True,[inputs[t.reader]],produced]
    # Each owner is new to the receiving frame. The scalar is never allocated.
    local = [[inner,0],[inner,1]]
    forwarded = [[local[t.order[0]]],[]]+([[local[t.order[1]]]] if len(t.order)==2 else [])
    slot = t.reader ^ t.inner
    summary = [True,[inputs[slot]],forwarded]
    got = [[outer,i] for i in range(len(t.order))]
    required = (l,r)[t.required]
    result = [0]
    vet = [0,'safe',[]]
    if t.verdict in ('input','expired'):
        start,end = ((outer,src.index(')',outer)+1) if t.verdict=='input'
                     else (src.index('m[0]'),src.index('m[0]')+4))
        result = [1,'thor/fn-safety',start,end,
                  'fn safety: storage was released on a reachable path before this use']
    elif t.verdict=='omitted':
        pos = src.index('m, tag')
        result = [1,'thor/fn-owner-cleanup',pos,pos+1,
                  "fn ownership: named allocation 'm' must be released or transferred on every normal exit. "
                  "Use explicit cleanup, a scoped owner (~:= or ~:>), or return the owner."]
    if result[0]:
        vet = result.copy()
    trace = []
    for promoted in ([False] if result[0] else [False,True]):
        trace += [
            ['analysis',promoted,[digest(src.encode())]],
            ['enter',producer,subst,True],
            ['fresh',a],['fresh',b],
            ['read',src.index('xy'[t.reader]+'[0]'),inputs[t.reader],1],
            ['read',src.index('a[0]'),a,1],['read',src.index('b[0]'),b,1],
            ['exit',src.index('return a,'),produced,before+[[a,1],[b,1]]],
            ['publish',producer,leaf],
            ['enter',relay,subst,True],
            ['call',inner,producer,subst,[[i] for i in (inputs[::-1] if t.inner else inputs)]],
            ['reuse',producer,subst,True,leaf],['consume',inner,leaf],
            ['read',inner,inputs[slot],1],
            ['fresh',local[0]],['fresh',local[1]]]
        for i,owner in enumerate(local):
            if i not in t.order:
                trace.append(['cleanup',src.index('delete('+'uv'[i]+')'),owner,1])
        trace += [
            ['exit',src.index('return',relay),forwarded,
             before+[[o,1 if i in t.order else 2] for i,o in enumerate(local)]],
            ['publish',relay,summary],
            ['enter',probe,{},True],
            ['fresh',l],['fresh',r],
            ['read',src.index('l[0]'),l,1],['read',src.index('r[0]'),r,1]]
        pending = []
        for name,owner,when in [('l',l,'left'),('r',r,'right')]:
            (trace if t.fault==when else pending).append(['cleanup',src.index(f'delete({name})'),owner,1])
        trace += [
            ['call',outer,relay,subst,[[r],[l]] if t.outer else [[l],[r]]],
            ['reuse',relay,subst,True,summary],['consume',outer,summary],
            ['read',outer,required,2 if t.verdict=='input' else 1]]
        trace += [['fresh',o] for o in got]
        for name,owner in zip('mk',got):
            if name=='m' and t.fault=='omitted':
                continue
            (trace if name=='m' and t.fault=='expired' else pending).append(
                ['cleanup',src.index(f'delete({name})'),owner,1])
        trace += [['read',src.index(name+'[0]'),o,2 if name=='m' and t.fault=='expired' else 1]
                  for name,o in zip('mk',got)]
        trace += pending[::-1]
        trace += [
            ['exit',src.index('return int'),[[]],[[l,2],[r,2]]+
             [[o,1 if i==0 and t.fault=='omitted' else 2] for i,o in enumerate(got)]],
            # Read summaries and named allocation diagnostics are distinct.
            ['publish',probe,[t.verdict not in ('input','expired'),[],[[]]]]]
    proof = None
    if t.fault=='live':
        caller = gen.project(t)
        shape = [True,False]+([True] if len(t.order)==2 else [])
        proof = [[0,'safe',[]],[['struct-tuple',caller.index('relay('),relay,subst,shape]]]
    return [t.name,result,vet,trace,proof]


def validate(t,row):
    want = predict(t)
    require(isinstance(row,list) and len(row)==5 and isinstance(row[3],list),'malformed composition record')
    evidence.same(want[:3],row[:3],t.name+' verdict')
    evidence.same(want[4],row[4],t.name+' procedure proof')
    evidence.same(len(want[3]),len(row[3]),t.name+' trace length')
    for i,(x,y) in enumerate(zip(want[3],row[3],strict=True)):
        evidence.same(x,y,f'{t.name} action {i}')


def project(t, binary, observer):
    with tempfile.TemporaryDirectory(prefix='thor-tuple-') as tmp:
        folder = Path(tmp).resolve()
        src = folder / 'main.thor'
        src.write_bytes(gen.project(t).encode())
        vet,report,_,_ = evidence.invoke(binary,folder,src,'vet')
        seen,obs,_,events = evidence.invoke(observer,folder,src,'vet',observe=True)
        evidence.same([vet,report],[seen,obs],t.name+' changed vet')
        evidence.same([],report['errors'],t.name+' procedure findings')
        require(src.read_bytes()==gen.project(t).encode(),'changed procedure source')
        return [vet,[e for e in events if e[0]=='struct-tuple']]


def challenges(t,row):
    # Change an intermediate proof even where the final answer stays the same.
    if t.name=='swap-110-i32-live':
        for label,kind,index,field,value in [
            ('wrong input at leaf','call',0,4,[[['input',0]],[['input',1]]]),
            ('erased binding','call',1,3,{}),
            ('read from opposite actual','read',6,2,[0,0]),
            ('changed promotion','analysis',1,1,False),
            ('lost result position','exit',1,2,[]),
            ('missing precondition','consume',1,2,[True,[],[]]),
            ('stale publication','publish',1,2,[True,[],[]]),
            ('caller skipped cleanup','exit',2,3,[]),
            ('reused generation','fresh',3,1,[0,0]),
            ('dead argument','read',3,3,2),
        ]:
            bad = deepcopy(row)
            event = [e for e in bad[3] if e[0]==kind][index]
            event[field] = value
            yield label,bad
        for label,kind,field in [('producer','publish',2),('relay','consume',2),
                                 ('forwarded','exit',2),('cached','reuse',4)]:
            bad = deepcopy(row)
            event = [e for e in bad[3] if e[0]==kind][1]
            outputs = event[field] if kind=='exit' else event[field][2]
            outputs.reverse()
            yield label+' result reversal',bad
        for label,value in [('omitted procedure proof',[]),('forged procedure trace',[[0,'safe',[]],[]])]:
            bad = deepcopy(row)
            bad[4] = value
            yield label,bad
        for label,field,value in [('procedure target',2,0),('procedure substitution',3,{'T':'int'}),
                                  ('procedure layout',4,[True,True,False])]:
            bad = deepcopy(row)
            bad[4][1][0][field] = value
            yield label,bad
    if t.name=='first-000-int-live':
        for kind in ('cleanup','read','consume','call','exit','reuse','fresh'):
            bad = deepcopy(row)
            del bad[3][next(i for i,e in enumerate(bad[3]) if e[0]==kind)]
            yield 'missing '+kind,bad
        bad = deepcopy(row)
        first = next(e for e in bad[3] if e[0]=='cleanup')
        first[2][1] = 0
        yield 'released forwarded owner',bad
    if t.name in ('direct-000-int-left','last-110-i32-expired','alias-001-int-omitted'):
        for label,idx,value in [('accepted',1,[0]),('incorrect verdict',2,[0,'safe',[]]),
                                ('location',1,[*row[1][:3],0,row[1][4]])]:
            bad = deepcopy(row)
            bad[idx] = value
            yield t.fault+' '+label,bad


def audit(rows):
    counts,events,refused = Counter(),Counter(),[]
    cases = schedule()
    for t,row in zip(cases,rows,strict=True):
        validate(t,row)
        counts[t.verdict] += 1
        events.update(e[0] for e in row[3])
        for label,bad in challenges(t,row):
            try:
                validate(t,bad)
            except ValueError:
                refused.append(label)
            else:
                raise ValueError('missed composition control '+label)
    require(len(set(refused))==len(refused)==36,'composition controls')
    projects = sum(t.fault=='live' for t in cases)
    return dict(programs=len(cases)+projects,commands=3*len(cases)+2*projects,projects=projects,
                counts=dict(counts),events=dict(events),refused=refused)


def record(folder,binary,observer):
    def run(t):
        row = capture(t,binary,observer)
        validate(t,row)
        return row
    cases = schedule()
    with (folder/'compose.jsonl').open('x') as out, ThreadPoolExecutor(2) as workers:
        for i,row in enumerate(workers.map(run,cases),1):
            print(evidence.canonical(row),file=out,flush=True)
            if i%50==0 or i==len(cases):
                print(f'Composition programs {i}/{len(cases)}',flush=True)


def check(folder):
    with (folder/'compose.jsonl').open() as lines:
        return audit(json.loads(line,object_pairs_hook=unique) for line in lines)
