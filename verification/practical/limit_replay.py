"""Independent preorder and resource accounting for vet's two project checks."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import tempfile

from tools.check_semantics import unique
from . import evidence
from .checks import ROOT, digest, fingerprint, require

PLAN = '81fba13e695f73b19af8939080ee0522186d11c44a0706a7777523ad0ed57e3c'
PATHS, WORK, STRUCTURAL, DEPTH = 32, 16384, 4096, 80
TAILS = {
    'complete': '',
    'trap': '_ = a0[0]',
    'witness': 'delete(a0); _ = a0[0]',
    'opaque': '_ = typeid_of(int)',
    'late': 'if len(a0)==0 { _ = typeid_of(int) }',
    'candidate': 'if len(a0)==0 { x:=make([]int,1); delete(x); _ = x[0] }',
}


def wrap(body, decl=''):
    return 'package main\n'+decl+'\nmain :: proc() {\n'+body+'\n}\n'


@dataclass(frozen=True)
class Case:
    kind: str
    n: int

    @property
    def name(self):
        return f'{self.kind}-{self.n}'

    @property
    def flags(self):
        return ['-no-bounds-check'] if self.kind == 'startup' else []

    def source(self):
        n = self.n
        if self.kind == 'depth':
            chain = [f'p{i} :: proc() {{ '+(f'p{i+1}()' if i<n else 'x:=1; _ = x')+' }'
                     for i in range(n+1)]
            return wrap('p0()', '\n'.join(chain))
        if self.kind == 'work':
            return wrap('n := 0\nfor i in 0..<30 {\n'+'n = n + i\n'*n+'}\n_ = n\n')
        if self.kind in ('switch','if'):
            test = ('switch i {\n        case 0: fallthrough\n        case 1: continue\n        case:\n        }'
                    if self.kind == 'switch' else 'if i < 2 { continue }')
            return wrap(f'''    xs := make([]int,1)
    for i in 0..<{n} {{
        {test}
        delete(xs)
    }}
    delete(xs)''')
        return wrap(''.join(f'a{i} := make([]int,1)\ndefer delete(a{i})\n' for i in range(n))+
                    ('' if self.flags else TAILS[self.kind]))


def cases():
    for kind in TAILS:
        for n in range(1,8):
            yield Case(kind,n)
    for kind, sizes in [('startup',(0,1,4,5)),('depth',(1,16,17,18,19,20,21,40)),
                        ('work',(135,136,137,138,139,408,409,815,816,817,818,819,820,821)),
                        ('switch',(1,2,3,4)),('if',(1,2,3,4))]:
        for n in sizes:
            yield Case(kind,n)


def schedule():
    tests = tuple(cases())
    require(len(tests)==len({t.name for t in tests})==76,'limit inventory')
    evidence.same(PLAN,fingerprint([[t.name,t.flags,t.source()] for t in tests]),'review limit sources')
    return tests


def branches(t, src):
    # Enumerate the tree without the production queue. At depth k each bit
    # records a successful or failed allocation. A true bit leaves one
    # unvisited sibling. Only the first failing input may reach the extra
    # allocation in the hypothetical diagnostic cases.
    origins = [src.index('make(',src.index(f'a{i} :=')) for i in range(t.n)]
    if t.kind == 'candidate':
        origins.append(src.index('make(',src.index('x:=')))

    def preorder(bits):
        d = len(bits)
        extra = d > 0 and t.kind == 'candidate' and not bits[0]
        if d < t.n + int(extra):
            yield bits, ['fork',origins[d]]
            yield from preorder(bits+[True])
            yield from preorder(bits+[False])
        elif t.kind == 'witness':
            yield bits, ['violation'] if bits[0] else ['trap',src.index('a0[0]')]
        elif t.kind == 'opaque' or (t.kind == 'late' and not bits[0]):
            yield bits, ['gap']
        elif extra:
            yield bits, ['violation'] if bits[-1] else ['trap',src.index('x[0]')]
        elif t.kind == 'trap' and not bits[0]:
            yield bits, ['trap',src.index('a0[0]')]
        else:
            yield bits, ['normal']

    for path,end in preorder([]):
        yield path, origins[len(path)-1] if path else src.index('proc()'), [],end


def linear(t,src):
    n = t.n
    if t.kind == 'depth':
        # Each extra call enters four more levels. The leaf block at depth
        # 81 is outside the two 80-level allowances.
        if n < 19:
            yield [],src.index('main :: proc')+8,[],['normal']
        else:
            at = src.index('{',src.index('p19 ::'))
            yield [],src.index('main :: proc')+8,[
                ['spent',82,DEPTH+1],['limit','execution_depth',DEPTH,at]],['gap']
    elif t.kind == 'work':
        # Seven startup visits, then a block and four nodes per assignment
        # in each iteration. Account for the final read outside the loop.
        events = []
        if 7+30*(1+4*n)+2 > WORK:
            within = (WORK-7)%(1+4*n)-1
            require(within>=0,'work cut at a block rather than an expression')
            stmt,operand = divmod(within,4)
            at = src.index('n = n') + len('n = n + i\n')*stmt + (0,4,4,8)[operand]
            events = [['spent',WORK+1,(2,3,4,4)[operand]],['limit','execution_steps',WORK,at]]
        yield [],src.index('proc()'),events,['gap' if events else 'normal']
    else:
        at,site=src.index(t.kind+' i'),src.index('delete(xs)')
        yield [],src.index('proc()'),[],['fork',src.index('make(')]
        for ok in (True,False):
            events = [['successor',at,site,i<2] for i in range(min(n,3))]
            yield [ok],src.index('make('),events,['normal' if n<=2 else 'violation']


def predict(t):
    src,k,n = t.source(),t.kind,t.n
    known = not t.flags
    trace,events = [],[]
    gap, fallback, hit = False, None, False
    runs = linear(t,src) if k in ('work','depth','if','switch') else branches(t,src)
    for i,(path,origin,local,end) in enumerate(runs,1):
        events.append(['pending',i,path,sum(path),origin])
        if i <= PATHS:
            events.extend([['path',path],*local,['end',*end]])
            if end[0]=='violation':
                if k == 'candidate':
                    gap=True
                    continue
                hit=True
                trace=[src.index('a0[0]') if k=='witness' else
                       src.rindex('delete(xs)') if n==3 else src.index('delete(xs)')]
                break
            if end[0]!='gap':
                continue
        if known and fallback is None and not gap:
            events.append(['structural',src.index('proc()',src.index('main ::'))])
            fallback = k in ('complete','trap')
            if k == 'work':
                # The second analysis visits the body once. Eleven setup
                # nodes precede groups of five. An unfinished assignment
                # cannot be completed with work from the path evaluator.
                fallback = 11+5*n <= STRUCTURAL
                if not fallback:
                    at = src.index('n = n')+len('n = n + i\n')*((STRUCTURAL-11)//5)+4
                    events.append(['limit','structural_steps',STRUCTURAL,at])
            elif k == 'depth':
                at = src.index('{',src.index('p19 ::'))+2
                events.append(['limit','structural_depth',DEPTH,at])
            events.append(['struct-end',fallback,True])
            if fallback:
                break
        gap=True
        if i>PATHS:
            events.append(['limit','executions',PATHS,origin])
            break
    whole = known and not hit and not gap and not fallback
    decision = ['decision',known,hit,whole,bool(fallback)]
    events.append(decision)
    verdict = 'unsafe' if hit else 'safe' if whole or fallback else 'undetermined'
    limits = [] if fallback else sorted([e[1:] for e in events if e[0]=='limit'])
    # The isolated lifetime scan revisits this fixed loop body twice.
    # These fixtures straddle its separate 4,096-step cleanup cutoff.
    return dict(name=t.name, source=digest(src.encode()), status=3 if hit else 0,
                verdict=verdict, trace=trace, limits=limits, events=events,
                cleanup=int(k=='work' and n>=409), bypass_warning=k in ('switch','if') and n>2)


def capture(t,binary,observer):
    src=t.source()
    with tempfile.TemporaryDirectory(prefix='thor-limit-') as tmp:
        folder=Path(tmp).resolve()
        source=folder/'main.thor'
        source.write_bytes(src.encode())
        log=folder/'observed.jsonl'
        def invoke(exe,watch):
            env={k:v for k,v in os.environ.items() if not k.startswith('THOR_')}
            env.update(THOR_ROOT=str(ROOT),THOR_CACHE_DIR=str(folder/('watched' if watch else 'regular')))
            if watch:
                env.update(THOR_OBSERVE=str(log),THOR_OBSERVE_LIMITS='1')
            result=subprocess.run([exe,'vet','--unverified','--vet=lifetime,leak','-thread-count:1',
                                   '-json-errors',*t.flags,source],cwd=folder,env=env,text=True,
                                  capture_output=True,timeout=90)
            require(result.returncode in (0,3) and not result.stdout and source.read_bytes()==src.encode(),
                    t.name+' check failed '+result.stderr[:320])
            return [result.returncode,json.loads(result.stderr,object_pairs_hook=unique)]
        code,packet=invoke(binary,False)
        evidence.same([code,packet],invoke(observer,True),t.name+' observer changed diagnostics')
        r=packet['memory_safety']
        require(packet['error_count']==0 and Path(r['entry']).resolve()==source,'wrong project')
        require((r['verdict']=='undetermined')==bool(r['undetermined']) and
                r['undetermined_count']==len(r['undetermined']),'missing or stale reason')
        if t.kind=='work':
            evidence.same({'unverified':0,'definite':0},r['leaks'],'work cutoff reported as a leak')
        if t.flags:
            require(any('-no-bounds-check' in g['message'] for g in r['undetermined']),'startup condition missing')
        if t.kind in ('opaque','late'):
            require(any(g['pos'].get('offset')==src.index('typeid_of') for g in r['undetermined']),
                    'missing unknown operation')
        if t.kind=='candidate' and t.n<=4:
            require(any('unproved' in g['message'] for g in r['undetermined']),'missing feasibility gap')
        relevant={'pending','path','end','limit','spent','structural','struct-end','decision','successor'}
        events=[e for line in log.read_text().splitlines()
                if (e:=json.loads(line,object_pairs_hook=unique))[0] in relevant]
        limits=sorted([g['limit'],g['maximum'],g['pos']['offset']] for g in r['undetermined'] if 'limit' in g)
        if r['trace']:
            require(r['verdict']=='unsafe' and len(r['trace'])>=3,'incomplete witness')
        warning=t.kind in ('switch','if') and any(e.get('code')=='thor/lifetime-unknown'
            and e['pos']['offset']==src.index('delete(xs)') for e in packet['errors'])
        return dict(name=t.name,source=digest(src.encode()),status=code,verdict=r['verdict'],
                    trace=[e['pos']['offset'] for e in r['trace'][-1:]],limits=limits,events=events,
                    cleanup=r['cleanup_budget_stops'],bypass_warning=warning)


def challenges(t,row):
    # Preserve the verdict for most changes. The decision alone cannot
    # establish that both arms, or even the reported limit, were checked.
    def event(tag,last=False):
        indices=[i for i,e in enumerate(row['events']) if e[0]==tag]
        return indices[-1 if last else 0]

    if t.name=='complete-4':
        cut = event('pending',True)
        yield 'lost last path',['events'],row['events'][:cut]+row['events'][-1:]
        yield 'swapped continuation',['events',event('path',True),1],[True]*4
        yield 'lost queued sibling',['events',event('pending')+3,3],0
        yield 'normal became a gap',['events',event('end',True),1],'gap'
    if t.name=='complete-5':
        yield 'unspent execution',['events',event('pending',True),1],32
        yield 'missing fallback',['events'],[e for e in row['events'] if not e[0].startswith('struct')]
        yield 'incomplete fallback',['events',event('struct-end'),1],False
        yield 'partial path credited',['events',-1],['decision',True,False,True,False]
        yield 'obsolete limit',['limits'],[['executions',32,0]]
    if t.name=='late-5':
        yield 'dropped remainder',['limits'],[]
        yield 'wrong parent',['limits',0,2],0
        yield 'budget changed',['limits',0,1],33
        yield 'unchecked branch',['verdict'],'safe'
    if t.name=='candidate-2':
        yield 'hypothetical witness',['events',-1,2],True
        yield 'wrong exit code',['status'],3
    if t.name=='witness-3':
        yield 'missed witness',['verdict'],'undetermined'
        yield 'wrong read',['trace',0],0
    if t.name=='work-818':
        yield 'reset structural budget',['events',event('limit',True),2],8192
        yield 'early step stop',['events',event('spent'),1],16384
        yield 'unreported work limit',['limits'],row['limits'][:1]
        yield 'lost cleanup stop',['cleanup'],0
    if t.name=='depth-19':
        yield 'off by one depth',['events',event('spent'),2],80
        yield 'different depth site',['limits',0,2],0
    if t.name=='startup-1':
        yield 'unguarded startup',['events',-1,1],True
    if t.name=='switch-2':
        yield 'reinstated warning',['bypass_warning'],True
        yield 'missing jump',['events'],[e for e in row['events'] if e[0]!='successor']
    if t.name=='if-3':
        yield 'reached ignored',['events',event('successor',True),3],True
        yield 'suppressed lifetime',['bypass_warning'],False


def validate(t,row):
    evidence.same(predict(t),row,t.name+' search replay')


def audit(records):
    tests = schedule()
    counts,observations,refused = Counter(),Counter(),[]
    for t,row in zip(tests,records,strict=True):
        validate(t,row)
        counts[row['verdict']]+=1
        observations.update(e[0] for e in row['events'])
        for label,path,value in challenges(t,row):
            changed=deepcopy(row)
            dest=changed
            for key in path[:-1]:
                dest=dest[key]
            dest[path[-1]]=value
            try:
                validate(t,changed)
            except ValueError:
                refused.append(label)
            else:
                raise ValueError('accepted altered observation: '+label)
    require(len(refused)==len(set(refused))==28,'missing limit controls')
    return dict(programs=len(tests),commands=2*len(tests),counts=dict(counts),
                events=dict(observations),refused=refused)


def record(folder,binary,observer):
    def run(t):
        row=capture(t,binary,observer)
        validate(t,row)
        return row
    with (folder/'limits.jsonl').open('x') as out, ThreadPoolExecutor(2) as workers:
        for row in workers.map(run,schedule()):
            print(evidence.canonical(row),file=out,flush=True)


def check(folder):
    with (folder/'limits.jsonl').open() as lines:
        return audit(json.loads(line,object_pairs_hook=unique) for line in lines)
