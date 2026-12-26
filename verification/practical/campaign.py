"""Step 3. Generate source from a seed, execute the fixed sample, or check a report."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

from tests.native_paths import rust_binary, EXE_SUFFIX
from tools import translation_gate as gate
from . import programs as gen
from .modes import HISTORIES, host

HERE = Path(__file__).resolve().parent
SEEDS = range(96)
GROUP = 16
NEGATIVE = (0, 1, 11)  # direct, generic, and callback read in the producer
CONFIG = gate.load(gate.BASE/'translation-cases.json')['configurations']
DIAGNOSTICS = {
    'missing-cleanup': ('thor/fn-owner-cleanup', 'must be released or transferred'),
    'released-read': ('thor/fn-safety', 'released'),
    'released-result': ('thor/fn-safety', 'cannot return result'),
    'wrong-type': (None, "of type 'bool' to 'int'"),
    'out-of-scope': (None, 'Undeclared name: source'),
}


def invalid(seed, fault):
    p = gen.invalidate(gen.generate(seed),fault)
    try:
        gen.outcomes(p)
    except gen.Invalid as err:
        if str(err) == fault:
            return p
        raise
    raise ValueError('mutation is still valid')


def plan():
    for i in range(0,len(SEEDS),GROUP):
        yield tuple(SEEDS[i:i+GROUP]), ''
    for seed, fault in product(NEGATIVE,gen.FAULTS):
        yield (seed,), fault


def case(seeds, fault):
    if fault:
        gate.require(len(seeds)==1,'negative cases run alone')
        p = invalid(seeds[0],fault)
        return gen.source([p]), []
    programs = [gen.generate(seed) for seed in seeds]
    outputs = [row for p in programs for row in gen.outcomes(p)]
    return gen.source(programs), outputs


def key(seeds, fault):
    return f'{seeds[0]}/{fault or "valid"}'


def manifest():
    entries = {}
    for seeds, fault in plan():
        src, expected = case(seeds,fault)
        entries[key(seeds,fault)] = dict(seeds=list(seeds),fault=fault,
            source=gate.digest(src.encode()), observations=gate.fingerprint(expected))
    return dict(version=gen.VERSION, configuration=CONFIG, groups=entries,
                generator=gate.digest(Path(gen.__file__).read_bytes()),
                runner=gate.digest(Path(__file__).read_bytes()))


def expected_line(p, src):
    # Derive the original source site before calling Thor.
    fault = p.fault
    if fault == 'missing-cleanup':
        keep = p.producer[4].body[0].expr.tag
        text = ('a' if keep=='b' else 'b') + ' := fresh('
    elif fault == 'released-result':
        text = 'return ' + p.producer[4].body[-1].expr.tag
    elif fault == 'wrong-type':
        text = 'a := fresh(flag)'
    else:
        text = 'observed := '
    lines = src.splitlines()
    start = lines.index(f'give_{p.seed} :: fn(flag: bool) -> []int {{')
    return next(i+1 for i in range(start+1,len(lines)) if lines[i].strip().startswith(text))


def rejected(result, path, src, p):
    if result.returncode != 1:
        return False
    errors = json.loads(result.stderr)['errors']
    code, message = DIAGNOSTICS[p.fault]
    primary = [e for e in errors if e['type']=='error']
    if len(primary)!=1:
        return False
    item = primary[0]
    pos = item['pos']
    return (Path(pos['file']).resolve()==path and pos['line']==expected_line(p,src)
            and item.get('code')==code and message in item['msgs'][0])


def pair(compiler, seeds, fault, profile, policy):
    """Fresh workspace for each pair. Every build starts with no executable."""
    src, expected = case(seeds,fault)
    flags = CONFIG['profiles'][profile]
    with tempfile.TemporaryDirectory(prefix='thor-seeds-') as tmp:
        work = Path(tmp).resolve()
        path, binary = work/'main.thor', work/('result'+EXE_SUFFIX)
        path.write_bytes(src.encode())
        args = [compiler,'build',path,'--cache-dir',work/'cache','--output-dir',work/'out',
                '-out:'+str(binary),'--comptime='+policy,'-json-errors',*flags]
        env = dict(os.environ, THOR_ROOT=str(gate.ROOT))
        env.pop('THOR_PROFILE', None)
        options = dict(text=True,capture_output=True,cwd=work,env=env)
        rows = {}
        for history in HISTORIES:
            row = dict(status='failed')
            try:
                if binary.exists():
                    binary.unlink()
                build = subprocess.run(args, timeout=180, **options)
                row['exit'] = build.returncode
                if path.read_bytes()!=src.encode():
                    raise ValueError('compiler changed the input')
                if fault:
                    # Even an unexpected successful build must never run here.
                    p = invalid(seeds[0],fault)
                    if binary.exists() or not rejected(build,path,src,p):
                        raise ValueError('expected located rejection: '+build.stderr[:800])
                    row.update(status='rejected',line=expected_line(p,src))
                elif build.returncode or not binary.is_file():
                    raise ValueError('compilation failed: '+build.stderr[:800])
                else:
                    run = subprocess.run([binary],timeout=20,**options)
                    actual = run.stdout.splitlines()
                    if run.returncode or len(actual)!=len(expected) or run.stderr:
                        raise ValueError(f'runtime exit {run.returncode}, {len(actual)} rows, '+run.stderr[:600])
                    mismatches = [dict(seed=seeds[i//2],flag=gen.ROUTES[i%2],want=w,got=v)
                                  for i,(w,v) in enumerate(zip(expected,actual)) if w!=v]
                    if mismatches:
                        row['mismatches'] = mismatches
                    else:
                        row.update(status='passed', observations=gate.fingerprint(actual))
            except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
                row['error'] = str(exc).replace(str(work),'<workspace>')[:1000]
            rows[history] = row
    return rows


def schedule():
    for (seeds, fault), profile, policy in product(plan(), CONFIG['profiles'], CONFIG['modes']):
        yield seeds,fault,profile,policy


def run(path, jobs):
    compiler = rust_binary().resolve()
    gate.require(1<=jobs<=6,'choose 1 to 6 jobs')
    packet = dict(plan=manifest(),host=host(),compiler=gate.digest(compiler.read_bytes()),cells={})
    gate.require(path.suffix=='.jsonl' and not path.with_suffix('.json').exists(), 'choose a fresh .jsonl output')
    def task(args):
        seeds,fault,profile,policy = args
        return f'{key(seeds,fault)}/{profile}/{policy}', pair(compiler,*args)
    # Keep partial results and any failures. Never resume in a stale report.
    with path.open('x') as out, ThreadPoolExecutor(max_workers=jobs) as pool:
        for i,(name,cells) in enumerate(pool.map(task,schedule()),1):
            packet['cells'][name] = cells
            out.write(json.dumps([name,cells])+'\n')
            out.flush()
            if any(row['status']=='failed' for row in cells.values()):
                print(name,str(cells)[:480],flush=True)
            if i%20==0:
                print(i,'pairs complete',flush=True)
    gate.require(gate.digest(compiler.read_bytes())==packet['compiler'] and manifest()==packet['plan'],
                 'compiler or generator changed during measurement')
    gate.save(path.with_suffix('.json'),packet)
    return packet


def summarize(packet):
    """Never drop an unobserved batch or count a failed build as a valid run."""
    target = packet['host']
    gate.require(target in CONFIG['targets'], 'unreviewed host')
    spec = manifest()
    gate.require(packet['plan']==spec,'different seed schedule, generator or options')
    cells = packet['cells']
    tags = {s:gen.generate(s).features() for s in SEEDS}
    summary, failures = {}, []
    required = set()
    for seeds,fault,profile,policy in schedule():
        group = key(seeds,fault)
        name = f'{group}/{profile}/{policy}'
        required.add(name)
        gate.require(name in cells and cells[name].keys()==set(HISTORIES),'missing history for '+name)
        if fault:
            program = invalid(seeds[0],fault)
            location = expected_line(program,gen.source([program]))
        for history,row in cells[name].items():
            point = f'{profile}/{policy}/{history}'
            counts = summary.setdefault(point,dict(valid=Counter(),negative=Counter(),features={},faults={}))
            if row['status']=='failed':
                failures.append((name,history,row))
                gate.require(row.get('error') or row.get('mismatches'),'unexplained failure')
            elif fault:
                gate.require(row==dict(status='rejected',exit=1,line=location),'missing rejection in '+name)
            else:
                gate.require(row==dict(status='passed',exit=0,observations=spec['groups'][group]['observations']),
                             'observation mismatch in '+name)
            if fault:
                counts['faults'].setdefault(fault,Counter())[row['status']] += 1
                counts['negative'][row['status']] += 1
                continue
            bad = row.get('mismatches',[])
            ids = [(x['seed'],x['flag']) for x in bad]
            gate.require(not bad or (len(set(ids))==len(ids) and set(ids)<=set(product(seeds,gen.ROUTES))
                         and not row.get('error')), 'invalid mismatch list')
            for seed,flag in product(seeds,gen.ROUTES):
                # A build or runtime failure prevents all observations in the group.
                state = 'passed' if ids and (seed,flag) not in ids else row['status']
                counts['valid'][state] += 1
                for tag in tags[seed]:
                    counts['features'].setdefault(tag,Counter())[state] += 1
    gate.require(cells.keys()==required,'unexpected measurement')
    valid = sum((s['valid'] for s in summary.values()),Counter())
    negative = sum((s['negative'] for s in summary.values()),Counter())
    return dict(host=target,unrun=sorted(set(CONFIG['targets'])-{target}),valid=valid,
                negative=negative,by_configuration=summary,failures=failures)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group(required=True)
    actions.add_argument('--seed',type=int,help='emit this seed as standalone Thor source')
    actions.add_argument('--run',type=Path,help='record a new campaign at a fresh .jsonl path')
    actions.add_argument('--check',type=Path,help='reconcile a saved campaign .json')
    parser.add_argument('--fault',choices=gen.FAULTS,help='emit an invalid compile-only variant')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--details',action='store_true',help='print per-configuration feature counts')
    args = parser.parse_args()
    if args.seed is not None:
        text,_ = case((args.seed,),args.fault or '')
        print(text,end='')
        return
    if args.fault:
        parser.error('--fault requires --seed')
    packet = run(args.run,args.jobs) if args.run else gate.load(args.check)
    result = summarize(packet)
    if not args.details:
        result['configurations'] = len(result.pop('by_configuration'))
    print(json.dumps(result,indent=2))
    if result['failures']:
        raise SystemExit('One or more generated cases failed')


if __name__ == '__main__':
    main()
