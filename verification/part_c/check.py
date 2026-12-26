"""Offline Part C proof desk. Never publish proof modules or amend a release floor."""
import argparse
import concurrent.futures
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCK = HERE/'review.json'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MARK = re.compile(r'^--! (\S+) (leaf|join|proved|bridge|binding)(?: ([\w ]+))?\n(?:theorem|noncomputable def) (\w+)\b', re.M)
SLOT = re.compile(r'^  sorry$', re.M)
PREFIX = 'PartC.'
HEAD = '''import Kernel
import ThorC1ScanBoundary
import ThorShipBoundary
import ThorShipRecords
import ThorShipCall
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 3000
set_option autoImplicit false
namespace PartC
'''
FOOT = '\nend PartC\n'


def need(value, msg):
    if not value:
        raise ValueError(msg)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(obj):
    return (json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2)+'\n').encode()


def read(path):
    need(not path.is_symlink() and path.is_file(), f'missing or linked input {path}')
    return path.read_bytes()


def inputs():
    review = json.loads(read(ROOT/'docs/validation/translation-review.json'))
    paths = [ROOT/p for p in review['sources']]
    paths += [ROOT/'docs/validation'/('translation-'+x) for x in
              ['review.json','post.md','813.md','boundary.md','signatures.json','correspondence.json']]
    paths += [ROOT/'docs/language-rules.md', ROOT/'docs/language-spec.md', ROOT/'docs/semantics.json',
              ROOT/'tools/translation_premises.lean']
    paths += list((ROOT/'proofs').glob('*.lean'))
    paths += [HERE/x for x in ('Kernel.lean','check.py','work.json','test_check.py')]
    paths += list((HERE/'plan').glob('*'))
    hashes = {str(p.relative_to(ROOT)): digest(read(p)) for p in paths}
    compare({p:record['sha256'] for p,record in review['sources'].items()},
            {p:hashes[p] for p in review['sources']},'release sources')
    return hashes


def compare(expected, actual, what):
    if expected != actual:
        keys = sorted(k for k in set(expected)|set(actual)
                      if k not in expected or k not in actual or expected[k] != actual[k])
        raise ValueError(f'{what} changed: {", ".join(keys[:12])}. Restore reviewed files or request Astra review.')


def plan():
    parts, tasks = [], {}
    work = json.loads(read(HERE/'work.json'))
    for path in sorted((HERE/'plan').glob('*.lean.in')):
        s = read(path).decode()
        marks = list(MARK.finditer(s))
        recorded = [m[4] for m in marks if m[2]!='binding']
        need(len(marks)==s.count('--! ') and recorded==re.findall(r'^theorem (\w+)',s,re.M),
             f'{path.name}: record every theorem')
        for i, m in enumerate(marks):
            stage, kind, deps, name = m.groups()
            end = marks[i+1].start() if i+1 < len(marks) else len(s)
            body = s[m.start():end]
            need(name not in tasks and stage in work['steps'], f'unknown step or duplicate: {stage} {name}')
            deps = (deps or '').split()
            need(set(deps) <= tasks.keys(), f'{name}: expected earlier dependencies {set(deps)-tasks.keys()}')
            need(len(SLOT.findall(body)) == int(kind == 'leaf'), f'{name}: wrong number of proof holes')
            for reserved in ['binding','bridge']:
                need(body.count('  sorry -- '+reserved)==int(kind==reserved), f'{name}: unexpected reservation')
            tasks[name] = dict(step=stage,kind=kind,needs=deps,file=path.name,line=s.count('\n',0,m.start())+2)
        need(len(SLOT.findall(s)) == sum(1 for m in marks if m[2]=='leaf'), f'{path.name}: stray slot')
        parts.append(s)
    need(set(work['steps'])=={r['step'] for r in tasks.values()}, 'step without a theorem')
    slots = re.findall(r'^  --@ (\S+) (\S+)$','\n'.join(parts),re.M)
    reserved = {'ground'+''.join(k.title() for k in port.split('.')): stage for stage,port in slots}
    need(len(reserved)==len(slots),'duplicate production field')
    compare(reserved,{n:r['step'] for n,r in tasks.items() if r['kind']=='bridge' and n!='nativeRegister'},
            'production cases')
    return HEAD+'\n'.join(parts)+FOOT, tasks, work


def submissions(tasks, root=None):
    root = root or HERE/'solutions'
    if not root.exists():
        return {}
    need(root.is_dir() and not root.is_symlink(), 'bad solution directory')
    result = {}
    for p in sorted(root.iterdir()):
        if p.name == '.gitkeep':
            continue
        name = p.stem
        need(p.name==name+'.proof' and tasks.get(name,{}).get('kind')=='leaf', f'unknown or fixed proof {p.name}')
        s = read(p).decode().strip('\n')
        need(s.strip(), f'empty proof {p.name}')
        need(not re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|run_tac|run_elab|unsafe)\b',s),
             f'{p.name}: forbidden proof shortcut')
        result[name] = s
    return result


def assemble(src, tasks, bodies):
    ids = iter(n for n,r in tasks.items() if r['kind']=='leaf')
    def put(m):
        name = next(ids)
        if name not in bodies:
            return m[0]
        # Pass a single string to the Lean term parser. Never concatenate text as commands.
        text = bodies[name]
        need(all(c in '\n\t' or ord(c)>=32 for c in text), f'{name}: nonprintable body')
        return '  exact submitted% '+json.dumps(text,ensure_ascii=False)
    return SLOT.sub(put,src)


def check_rows(tasks, rows, bodies, pinned=None):
    need(rows.keys()==tasks.keys(), 'kernel omitted or added a task')
    status, inventory = {}, {}
    for name,r in tasks.items():
        row=rows[name]
        deps=set(row['deps'])
        need(deps<=status.keys(), f'{name}: unexpected forward dependency {deps-status.keys()}')
        axs=set(row['axioms'])
        need(row['isTheorem'] == (r['kind']!='binding'), f'{name}: wrong declaration kind')
        reserved = r['kind'] in ('binding','bridge')
        missing=reserved or (r['kind']=='leaf' and name not in bodies)
        if missing:
            need('sorryAx' in axs, f'{name}: expected the untouched hole')
        elif r['kind']=='leaf':
            need(deps<=set(r['needs']), f'{name}: undeclared dependency {deps-set(r["needs"])}')
            need('sorryAx' not in axs, f'{name}: depends on unfinished work')
        elif r['kind']=='join':
            need(set(r['needs'])<=deps, f'{name}: dropped required branch {set(r["needs"])-deps}')
        opened = {n for n in deps if status[n]!='proved'}
        need(axs <= AXIOMS | ({'sorryAx'} if missing or opened else set()), f'{name}: unexpected axiom {axs-AXIOMS}')
        need(('sorryAx' in axs)==bool(missing or opened), f'{name}: hidden or inconsistent admission')
        if r['kind']=='proved':
            need(not opened, f'{name}: verified support depends on open proof')
        inventory[name]=dict(**r, signature=digest(row['signature'].encode()),
                             fixedUses=sorted(deps) if r['kind']!='leaf' else [])
        status[name]='reserved' if reserved else 'open' if missing else 'conditional' if opened else 'proved'
    if pinned is not None:
        compare(pinned,inventory,'theorem signatures, assignments or composition')
    return inventory,status


def run(cmd, cwd, out, *, timeout=300):
    p=subprocess.run(cmd,cwd=cwd,env=dict(os.environ,LEAN_PATH=str(out)),
                     text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=timeout)
    if p.returncode:
        errors = [l for l in p.stdout.splitlines() if 'warning: declaration uses `sorry`' not in l]
        raise ValueError(f'{cmd[-1]} failed\n'+('\n'.join(errors))[:5500])
    return p.stdout


def elaborate(outline, names, root, out):
    run(['lean','-DwarningAsError=true','-o',str(root/'Kernel.olean'),'Kernel.lean'],HERE,out)
    (root/'Outline.lean').write_text(outline)
    search = str(root)+os.pathsep+str(out)
    try:
        messages=run(['lean','-o',str(root/'Outline.olean'),'Outline.lean'],root,search)
    except ValueError as exc:
        # Dynamic line numbers change when another body is inserted.
        def locate(m):
            earlier = [row[4] for row in MARK.finditer('\n'.join(outline.splitlines()[:int(m[1])]))]
            return m[0] + (' ['+earlier[-1]+']' if earlier else '')
        raise ValueError(re.sub(r'Outline\.lean:(\d+):\d+:',locate,str(exc))) from exc
    warnings=[l for l in messages.splitlines() if 'warning:' in l and 'declaration uses `sorry`' not in l]
    need(not warnings, '\n'.join(warnings[:15]))
    audit=read(ROOT/'tools/translation_premises.lean').decode()
    wanted=', '.join('`'+PREFIX+n for n in names)
    (root/'Audit.lean').write_text('import Outline\n'+audit+
        f'\nrun_meta CInventory.inspect [{wanted}] ThorPremiseAudit.signature\n')
    lines=run(['lean','-DwarningAsError=true','Audit.lean'],root,search)
    rows={}
    for l in lines.splitlines():
        if not l.startswith('TASK '):
            continue
        r=json.loads(l[5:])
        name=r['name'].removeprefix(PREFIX)
        need(name not in rows, f'duplicate kernel result {name}')
        r['deps']=[n.removeprefix(PREFIX) for n in r['deps']]
        rows[name]=r
    return rows


# Compile the resolved local imports once. No user proof or checker result
# enters this cache. A fresh audit rebuilds dependencies with warnings fatal.
CACHE = ROOT/'dist/validation/part-c-imports'


def version():
    return subprocess.check_output(['lean','--version'],text=True).strip()


def imports():
    files = {p.stem:p for p in (ROOT/'proofs').glob('*.lean')}
    def deps(src):
        return set(re.findall(r'^import +(\w+)',src,re.M)) & files.keys()
    stack = list(deps(HEAD))
    graph = {}
    while stack:
        key = stack.pop()
        if key not in graph:
            graph[key] = deps(read(files[key]).decode())
            stack.extend(graph[key])
    return {n: files[n] for n in graph}, graph


def import_key(files):
    sources = set(files.values())
    for p in files.values():
        sources.update((p.parent/n).resolve() for n in
                       re.findall('include_str'+r'\s+"([^"]+)"',read(p).decode()))
    return digest(canonical([version(), {str(p.relative_to(ROOT)):digest(read(p)) for p in sources}]))


def build_imports(files, graph, out):
    def build(n):
        p = files[n]
        run(['lean','-DwarningAsError=true','-o',str(out/(n+'.olean')),str(p.relative_to(ROOT))],ROOT,out)
    todo = graphlib.TopologicalSorter(graph)
    todo.prepare()
    jobs = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
        while todo.is_active():
            for n in todo.get_ready():
                jobs[pool.submit(build,n)] = n
            completed,_ = concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED)
            for job in completed:
                job.result()
                todo.done(jobs.pop(job))


def artifacts(cache, names):
    expected = {n+'.olean' for n in names}
    need({p.name for p in cache.iterdir()} - {'index.json'} == expected, 'unexpected import cache contents')
    return {name:digest(read(cache/name)) for name in expected}


def prepare(fresh=False, cache=CACHE):
    import fcntl
    files, graph = imports()
    key = import_key(files)
    cache.parent.mkdir(parents=True,exist_ok=True)
    with (cache.parent/(cache.name+'.lock')).open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        need(not cache.is_symlink(), 'linked import directory')
        if not fresh and (cache/'index.json').is_file():
            try:
                if json.loads(read(cache/'index.json')) == [key, artifacts(cache,files)]:
                    return cache
            except (ValueError, OSError):
                pass
        print(f'Building {len(files)} Lean imports for the proof outline…', file=sys.stderr, flush=True)
        with tempfile.TemporaryDirectory(dir=cache.parent,prefix='.part-c-') as d:
            out = Path(d)/'out'
            out.mkdir()
            build_imports(files,graph,out)
            need(import_key(files)==key, 'inputs changed during build')
            (out/'index.json').write_bytes(canonical([key,artifacts(out,files)]))
            if cache.exists():
                cache.rename(Path(d)/'previous')
            out.rename(cache)
        return cache


def coverage():
    p = subprocess.run([sys.executable, 'tools/check_semantics.py','--json'],
                       capture_output=True, cwd=ROOT, text=True, timeout=180)
    need(p.returncode==0, 'release inventory failed\n'+(p.stderr+p.stdout)[-2200:])
    return json.loads(p.stdout)


def routes(work, report):
    post = report['post_composition']
    facts = json.loads(read(ROOT/'docs/validation/translation-correspondence.json'))['facts']
    steps = work['steps']
    for step,item in steps.items():
        need(item['facts'] and set(item['facts']) <= facts.keys(), f'{step}: invalid fact')
        need((ROOT/item['reference']).is_file(),f'{step}: missing proof reference')
    owners = {f:[s for s,v in steps.items() if f in v['facts']] for f in facts}
    need(all(owners.values()),'unassigned production fact')
    obligations = {rid+'/'+oid: row for rid,rule in report['rules'].items()
                   for oid,row in rule['obligations'].items()}
    need({n for n,o in obligations.items() if o['model'] is None} == post['obligations'].keys(),
         'open and post-composition inventories disagree')
    def assign(key, row, inputs):
        need(inputs and set(inputs) <= facts.keys(), f'{key}: missing input')
        requested = set(row.get('next',[]))
        assigned = {step for fact in inputs for step in owners[fact]
                    if not requested or step.split('.')[0] in requested}
        missing = requested - {s.split('.')[0] for s in assigned}
        need(assigned and not missing, f'{key}: missing handoff {missing}')
        return sorted(assigned)
    def handoffs(section):
        return {k:assign(k,v,v['inputs']) for k,v in post[section].items()}
    return {
        'stepsByFact': owners,
        'bRequirements':{k:assign(k,v,[k]) for k,v in post['requirements'].items()},
        'open': handoffs('obligations'),
        'combinations': handoffs('combinations'),
        'scopes': digest(canonical([post,obligations])),
        'tickets': sorted([k.split('/',1)+[v['model'] or 'open'] for k,v in obligations.items()]
            + [['companion',key,f] for key,ob in post['obligations'].items() for f in ob['inputs']]
            + [['production',f,step] for f,ss in owners.items() for step in ss]
            + [['composition',k,f] for k,v in post['combinations'].items() for f in v['inputs']])
    }


def with_register(src, ledger):
    # The items are identifiers from the reviewed local manifest.
    marker = '-- INSERT REVIEWED REGISTER'
    need(src.count(marker)==1, 'missing or duplicate register')
    terms = []
    for ticket in ledger['tickets']:
        need(len(ticket)==3 and all(re.fullmatch(r'[A-Za-z0-9._/ -]+',x) for x in ticket),f'bad ticket {ticket}')
        terms.append('⟨'+','.join(map(json.dumps,ticket))+'⟩')
    need(terms and len(set(terms))==len(terms),'empty or duplicate ticket list')
    return src.replace(marker, 'def registered : List Ticket := [\n  '+',\n  '.join(terms)+']')


def ancestors(tasks, name, key):
    pending = [name]
    seen = set()
    while pending:
        n = pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(tasks[n][key])
    return seen


def audit_roots(tasks, rows):
    ports = {n for n,r in tasks.items() if r['kind'] in ('bridge','binding')}
    release = ancestors(rows,'releaseRoot','deps')
    primary = ancestors(rows,'production','deps')
    need(ports <= release, f'release root omitted {ports-release}')
    native = ports-{'nativeRegister','justifiesTicket'}
    need(native <= primary, f'production omitted {native-primary}')
    need(primary < release, 'production and register audits must remain distinct')


def preflight(expected):
    raw = read(LOCK)
    need(digest(raw) == expected,'review digest mismatch. Use the fingerprint from the handoff.')
    review = json.loads(raw)
    need(review['schema']==1 and review['lean']==version(), 'unexpected schema or Lean toolchain')
    compare(review['inputs'],inputs(),'reviewed files')
    src,tasks,work = plan()
    compare({k:{field:v[field] for field in ('kind','needs','file','step','line')}
             for k,v in review['tasks'].items()},tasks,'task inventory')
    return review,src,tasks,work


def waiting(tasks,bodies):
    ready = [n for n,row in tasks.items() if row['kind']=='leaf' and n not in bodies
             and all(x in bodies or tasks[x]['kind']=='proved' for x in row['needs'])]
    # Keep each chapter together when its lemmas live in different files.
    return sorted(ready,key=lambda n:tasks[n]['step'])


def enforce(kind,tasks,status):
    if kind=='check':
        return
    if kind in {'require-c','require-proofs'}:
        pending=[n for n,row in tasks.items() if row['kind']=='leaf' and status[n]!='proved'
                 and (kind=='require-proofs' or row['step'].startswith('C'))]
        need(not pending, f'{len(pending)} open proof bodies, starting with {", ".join(pending[:6])}')
        return
    need(kind=='require-complete','unknown completion check')
    need(all(v=='proved' for v in status.values()) and status['releaseRoot']=='proved',
         'Unproved production, review or proof obligations. This outline cannot authorize release.')
    raise ValueError('D5 independent release integration has not been approved.')


def verify(review,src,tasks,work,bodies,fresh):
    ledger = routes(work,coverage())
    compare(review['routing'],ledger,'B13 routes')
    draft = assemble(with_register(src,ledger),tasks,bodies)
    out = prepare(fresh)
    with tempfile.TemporaryDirectory(prefix='thor-proof-') as d:
        rows = elaborate(draft,tasks,Path(d),out)
    audit_roots(tasks,rows)
    _,status=check_rows(tasks,rows,bodies,review['tasks'])
    compare(review['inputs'],inputs(),'inputs during check')
    compare(bodies,submissions(tasks),'bodies during check')
    return status,rows


def summary(tasks, state):
    def total(f):
        return sum(f(n,row) for n,row in tasks.items())
    for stage in ('C','D'):
        part = [n for n,r in tasks.items() if r['step'].startswith(stage) and r['kind']=='leaf']
        print(f'{stage}    {sum(state[n]=="proved" for n in part)}/{len(part)} proof bodies checked'
              f'    {sum(state[n]=="submitted" for n in part)} submitted without checking in this run')
    print(' | '.join(f'{s} {total(lambda n,_: state[n]==s)}' for s in sorted(set(state.values()))))
    print('Development only. The production theorem and release approval remain open.')


def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--expect',required=True,help='review fingerprint supplied independently by the reviewer')
    ap.add_argument('command',choices=['status','next','show','check','require-c','require-proofs','require-complete'])
    ap.add_argument('name',nargs='?',help='declaration name for show')
    ap.add_argument('--fresh',action='store_true',help='rebuild all imported Lean modules')
    ap.add_argument('--json',action='store_true',help='emit machine-readable audit results')
    args=ap.parse_args(argv)
    review,src,tasks,work=preflight(args.expect)
    bodies=submissions(tasks)
    if args.command=='show':
        need(args.name in tasks,'supply a declaration from next or the task inventory')
        row=tasks[args.name]
        step=work['steps'][row['step']]
        file=HERE/'plan'/row['file']
        print(row['step'],step['title'],'—',step['reference'])
        print(step['direction'])
        print(file,'line',row['line'])
        print('Permitted earlier tasks',row['needs'])
        block = ''.join(read(file).decode().splitlines(keepends=True)[row['line']-1:])
        end = '\n  sorry' if row['kind']=='leaf' else '\n--! '
        print(block.split(end,1)[0].rstrip())
        if row['kind']=='leaf':
            print('Write tactics to',HERE/'solutions'/(args.name+'.proof'))
        return
    need(not args.name,'unexpected task name')
    ready=waiting(tasks,bodies)
    if args.command=='next':
        if not ready:
            print('No empty ready slots. Run require-proofs for a checked result.')
        else:
            s=tasks[ready[0]]['step']
            print(s,work['steps'][s]['title'])
            print(work['steps'][s]['direction'])
            print('Ready by file presence only:', ' '.join(n for n in ready if tasks[n]['step']==s))
        return
    checked=args.command!='status'
    if checked:
        status,rows=verify(review,src,tasks,work,bodies,args.fresh)
    else:
        rows={}
        status={n:('submitted' if n in bodies else 'open') if r['kind']=='leaf'
                else 'reserved' if r['kind'] in ('bridge','binding') else 'unchecked' for n,r in tasks.items()}
    if args.json:
        used = ancestors(rows,'releaseRoot','deps') if checked else set()
        details={n:dict(status=status[n],uses=rows[n]['deps'],axioms=rows[n]['axioms'],onReleasePath=n in used)
                 if checked else dict(status=status[n]) for n in tasks}
        data=dict(review=args.expect,checked=checked,ready=ready,release=False,tasks=details,
                  bodies={n:digest(body.encode()) for n,body in bodies.items()})
        sys.stdout.buffer.write(canonical(data))
    else:
        summary(tasks,status)
        if ready:
            print('Next:',', '.join(ready[:5]))
    if checked:
        enforce(args.command,tasks,status)


if __name__=='__main__':
    try:
        main()
    except (ValueError,KeyError,TypeError,OSError,subprocess.SubprocessError) as err:
        sys.exit('Part C check failed: '+str(err))
