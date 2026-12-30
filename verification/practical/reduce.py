"""Step 8. Shrink only inside a supported grammar and replay with a new workspace."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from . import checks as ch, differential, isolated, mutations, programs as g

HERE = Path(__file__).resolve().parent
SCOPE = HERE/'regressions/scope-diagnostic.json'
BAD = 'thor/fn-safety-unverified'


def minimize(original, proposals, preserves):
    """Greedy fixed point, with a strict length decrease and fresh final replay."""
    ch.require(preserves(original),'failure did not reproduce')
    current = original
    steps = []
    tried = {original}
    while True:
        for op,new in proposals(current):
            if not new or len(new)>=len(current) or new in tried:
                continue
            tried.add(new)
            if preserves(new):
                steps.append([op,len(current),len(new)])
                current = new
                break
        else:
            break
    ch.require(preserves(current),'inconsistent minimized replay')
    return current,steps


def subsets(seeds):
    # A seed supplies its complete, terminating producer, consumer and both
    # routes. Never delete a release, a type constraint or one route in isolation.
    width = (len(seeds)+1)//2
    while width:
        for i in range(0,len(seeds),width):
            yield 'drop-seeds',seeds[:i]+seeds[i+width:]
        width //= 2


def scope_proposals(text):
    # Only accept this grammar: one producer with a hidden slice and a read.
    # First prune clients, then remove unrelated operations in the producer.
    if 'give_0 :: fn(' not in text:
        return
    start = text.index('give_0 :: fn(')
    end = text.index('\n}\n',start)+3
    if text[end:].strip()!='main :: proc() {}':
        yield 'remove-callers',text[:end]+'main :: proc() {}\n'
    pattern = re.search(r'(?m)^    \{\n        (source := a\[[^]]*\])\n    }\n    observed := (source\[0\])$',text)
    if pattern:
        decl,read = pattern.groups()
        body = text[start:text.index('(',start)]
        yield 'retain-parameter-and-slice', ('package main\n'+body+'(a: []int) -> int {\n'
              '    { '+decl+' }\n    return '+read+'\n}\nmain :: proc() {}\n')
    if 'source := a[1:]' in text:
        yield 'simplify-view',text.replace('source := a[1:]','source := a[:]')
    if 'give_0 :: fn(a:' in text:
        # Preserve the disjoint scopes, declaration and read, including type.
        yield 'shorten-name',text.replace('give_0 :: fn(a:', 'f :: fn(a:')


def scoped_use(text):
    binding = re.search(r'(?m)^    \{\s*(source := a\[(?:1)?:\])\s*\}',text)
    use = re.search(r'(?m)^    (?:observed := |return )(source\[0\])$',text)
    ch.require(binding and use and binding.end()<use.start(),'wrong scope pattern')
    offset = use.start(1)
    site = text.count('\n',0,offset)+1,offset-text.rfind('\n',0,offset)
    repair = text[:binding.start()]+'    '+binding.group(1)+text[binding.end():]
    return site,repair


def diagnoses(binary, text, profile, *, repair=False):
    # Invalid programs are never run. Both cache histories must agree.
    with tempfile.TemporaryDirectory(prefix='thor-replay-') as name:
        directory=Path(name).resolve()
        source=directory/'main.thor'
        source.write_bytes(text.encode())
        target=directory/('candidate'+ch.EXE_SUFFIX)
        env=dict(os.environ,THOR_ROOT=str(ch.ROOT))
        env.pop('THOR_PROFILE',None)
        results=[]
        for _ in ch.HISTORIES:
            argv=[binary,'check' if repair else 'build',source,'--cache-dir',directory/'cache',
                  '--output-dir',directory/'out','--comptime=normal','-json-errors']
            if not repair:
                argv.extend(['-out:'+str(target),*ch.CONFIG['profiles'][profile]])
            p=subprocess.run(argv,capture_output=True,text=True,timeout=180,cwd=directory,env=env)
            if p.returncode!=int(not repair) or p.stdout or target.exists() or source.read_bytes()!=text.encode():
                return None
            packet=json.loads(p.stderr)
            errors=[e for e in packet['errors'] if e['type']=='error']
            if any(Path(e['pos']['file']).resolve()!=source for e in errors):
                return None
            results.append([(e['pos']['line'],e['pos']['column'],e.get('code'),e['msgs'][0])
                            for e in errors])
        return results[0] if results[0]==results[1] else None


def confirmed(records,site,prior):
    if not records:
        return False
    if prior:
        return (all(line==site[0] and code==BAD and 'unresolved type' in msg
                    for line,col,code,msg in records) and any(r[:2]==site for r in records))
    return (len(records)==1 and records[0][:3]==(*site,None)
            and 'Undeclared name: source' in records[0][3])


def scope_failure(text,fixed,prior=None):
    site,repair=scoped_use(text)
    if diagnoses(fixed,repair,'checked',repair=True)!=[]:
        return False
    for profile in ['checked','release']:
        if not confirmed(diagnoses(fixed,text,profile),site,False):
            return False
        if prior and not confirmed(diagnoses(prior,text,profile),site,profile=='release'):
            return False
    return True


def diff_signature(rows):
    # A failure moving to another program, route or kind is not a reduction.
    if not all(isinstance(v,dict) and not v.get('inconclusive') for v in rows.values()):
        return None
    messages = [v['failure'] for v in rows.values()]
    if len(set(messages))!=1:
        return None
    match=re.fullmatch(r'row (\d+): expected (.+), got (.+)',messages[0])
    return match.groups() if match else None


def run_case(seeds):
    case=differential.cases(seeds)[1]
    return ch.Job(case,'run','checked','normal')


def value_failure(seeds, fixed, wrong):
    job=run_case(seeds)
    actual=diff_signature(ch.observe(job,wrong))
    if not actual or ch.observe(job,fixed)!=dict.fromkeys(ch.HISTORIES,job.status):
        return None
    row,expected,received=actual
    index,route=divmod(int(row),2)
    if index>=len(seeds):
        return None
    return [seeds[index],route,expected,received]


def frame(destination):
    ch.require(not destination.exists(),'choose a fresh replay path')
    destination.parent.mkdir(parents=True,exist_ok=True)
    original=differential.negative(0,'out-of-scope').source
    saved=ch.load(SCOPE)
    ch.require(ch.digest(original.encode())==saved['original']['sha256'],'different original')
    fixed=ch.rust_binary().resolve()
    compiler=ch.digest(fixed.read_bytes())
    with isolated.workspace() as root:
        with isolated.prior_diagnostic(root) as prior:
            short,steps=minimize(original,scope_proposals,lambda t:scope_failure(t,fixed,prior))
            site,_=scoped_use(short)
            ch.require(steps and len(short)<len(original),'did not shrink diagnostic')
            print('scope',steps,flush=True)
        change=mutations.DEVELOPMENT[0]
        with isolated.replacing(root,change.file,change.old,change.new):
            wrong=isolated.compile_variant(root)
            seeds=(0,1,11)
            witness=value_failure(seeds,fixed,wrong)
            ch.require(witness,'missing deterministic output mismatch')
            single,pruned=minimize(seeds,subsets,lambda group:witness[0] in group
                                   and value_failure(group,fixed,wrong)==witness)
            ch.require(len(single)==1,'did not isolate runtime case')
            print('value',pruned,flush=True)
    ch.require(ch.digest(fixed.read_bytes())==compiler,'compiler changed')
    result=dict(version=1,host=ch.modes.host(),compiler=compiler,generator=g.VERSION,
                histories=ch.HISTORIES,policy='normal',mutations=mutations.manifest(),
                diagnostic=dict(seed=0,fault=saved['fault'],original=saved['original']['sha256'],
                    source=short,steps=steps,site=site,command='build',profiles=['checked','release'],
                    prior=BAD,fixed='Undeclared name: source'),
                output=dict(seeds=seeds,reduced=single,steps=pruned,witness=witness,
                            command='run',profile='checked',change=change.name,
                            signature=ch.identify((run_case(single),))))
    ch.save(destination,result)
    verify(destination)


def verify(path, *, execute=False):
    report=ch.load(path)
    ch.require(report['version']==1 and report['generator']==g.VERSION and
               report['host'] in ch.CONFIG['targets'] and report['histories']==list(ch.HISTORIES)
               and report['policy']=='normal' and report['mutations']==mutations.manifest(path),'stale replay')
    d=report['diagnostic']
    original=differential.negative(0,'out-of-scope').source
    ch.require((d['seed'],d['fault'],d['command'],d['profiles'],d['prior'],d['fixed'])==
               (0,'out-of-scope','build',['checked','release'],BAD,'Undeclared name: source')
               and ch.digest(original.encode())==d['original'],'wrong seed or diagnostic settings')
    t=original
    for op,before,after in d['steps']:
        candidate=[new for name,new in scope_proposals(t) if name==op]
        ch.require(len(candidate)==1 and len(t)==before>after==len(candidate[0]),'invalid reduction')
        t=candidate[0]
    ch.require(d['steps'] and t==d['source'] and list(scoped_use(t)[0])==d['site'],'stale source')
    v=report['output']
    seeds=tuple(v['seeds'])
    ch.require(seeds==(0,1,11) and v['profile']=='checked' and v['command']=='run'
               and v['change']==mutations.DEVELOPMENT[0].name,'wrong value settings')
    w=v['witness']
    ch.require(w[0] in seeds and w[1] in (0,1) and len(w)==4 and w[2]!=w[3],'wrong route')
    single,steps=minimize(seeds,subsets,lambda s:w[0] in s)
    job=run_case(single)
    ch.require(list(single)==v['reduced'] and v['steps']==steps and ch.identify((job,))==v['signature']
               and repr(job.case.lines[w[1]:w[1]+1])==w[2],'different output signature')
    if execute:
        # Reconstruct from trusted templates. Never run source supplied by a report.
        cc=ch.rust_binary().resolve()
        ch.require(scope_failure(t,cc),'fixed diagnostic regressed')
        ch.require(ch.observe(job,cc)==dict.fromkeys(ch.HISTORIES,job.status),'output regressed')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=('run','verify','replay'))
    parser.add_argument('path',type=Path)
    args=parser.parse_args()
    if args.action=='run':
        frame(args.path)
    else:
        verify(args.path,execute=args.action=='replay')
