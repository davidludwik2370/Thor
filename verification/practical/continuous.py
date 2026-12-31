"""Continuous bounded compiler comparisons. Replays regenerate inputs from a seed."""
import argparse
from collections import Counter
from dataclasses import replace
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import tempfile
from time import monotonic

from tests.native_paths import rust_binary
from tools.translation_gate import FLOOR, digest, fingerprint, load, require, save
from . import composition_run as controls, execution_compare as ex, memory_campaign as campaign
from . import memory_compare as memory, rotation as rot
from .modes import host

HERE = Path(__file__).resolve().parent
FAILURE_LIMIT = 3
FIXED_PLAN = '86fdc20875a860c9e703375b415a320eed8184aa41b684c0b694159c0a078b6f'


def row_difference(trial, state, expected, actual):
    """Keep the same route, output channel and cache state when removing neighbors."""
    rows = actual.splitlines()
    if len(rows) != len(expected):
        return [state, 'line-count', len(rows)-len(expected)]
    for i, (want, got) in enumerate(zip(expected,rows)):
        if want == got:
            continue
        seed = trial.cases[i//len(rot.gen.ROUTES)].seed
        prefix = [state, seed, i % len(rot.gen.ROUTES)]
        # Runtime fold, #run fold, observed value, transfer score and ordered effects.
        def fields(text):
            values, bar, trace = text.partition('|')
            nums = values.split(' ')
            if not bar or len(nums) != 3 or ',' not in trace:
                return [text]
            first, rest = trace.split(',', 1)
            return [*nums,first,rest]
        a,b = fields(want),fields(got)
        if len(a) != 5 or len(b) != 5:
            return prefix+['syntax',want,got]
        index = next(n for n in range(5) if a[n] != b[n])
        return prefix+[['runtime','folded','value','score','effects'][index],a[index],b[index]]
    require(not actual.endswith('\n'), 'no output difference')
    return [state,'newline']


def diagnostics(result, path=None, site=None):
    """Compare diagnostic kind and relative location, never the temporary directory."""
    try:
        errors = [item for item in json.loads(result.stderr)['errors'] if item['type']=='error']
    except (ValueError,TypeError,KeyError):
        errors = []
    if not errors:
        return [result.returncode, 'no-errors', re.sub(r'/(?:[^\s:]+/)+main\.thor','main.thor',
                                                        result.stderr[:400])]
    items = []
    for item in errors:
        pos = item.get('pos') or {}
        message = item.get('msgs') or ['']
        where = [pos.get('line'),pos.get('column')]
        if site and all(isinstance(n,int) for n in where):
            where = [Path(pos.get('file','')).resolve()==path,
                     where[0]-site['line'],where[1]-site['column']]
        items.append([item.get('code'),where,message[0][:350]])
    return [result.returncode,items]


def task_for(t, src, answers):
    return ex.Task(t.name,'run',t.profile,tuple(c.seed for c in t.cases),src,tuple(answers))


def observe(t, binary):
    src, answers = t.prepare()
    if t.scenario:
        entry = t.scenario.entries()[t.entry]
        with tempfile.TemporaryDirectory(prefix='thor-rotation-') as tmp:
            return memory.inspect_case(entry,Path(tmp).resolve(),binary,through_vet=t.vet)
    if t.reason:
        try:
            return controls.run_one(src,t.profile,None,answers,binary)
        except controls.RejectionDifference as exc:
            return dict(difference=diagnostics(exc.result,exc.path,answers))
    try:
        return ex.observe(task_for(t,src,answers),binary,None)
    except ex.ExecutionDifference as exc:
        result = exc.result
        if result.returncode:
            return dict(difference=[exc.state,'exit',*diagnostics(result)])
        return dict(difference=row_difference(t,exc.state,answers,result.stdout))


def discrepancy(t, result):
    """An unresolved proc verdict with an explanation remains a separate outcome."""
    if t.scenario:
        program = t.scenario.entries()[t.entry]
        require(result['name'] == program.name and result['command'] == t.command and
                result['expected'] == ('invalid' if program.fault else 'valid'), 'wrong memory case')
        issue = campaign.issue(program,result)
        verdict = result['result']
        if not issue and verdict == 'undetermined' and not t.name.startswith('rotating/'):
            issue = 'lost fixed decision'
        if not issue and (bool(result['trace']) != (verdict == 'unsafe')
                          or bool(result['errors']) != (verdict == 'refused')
                          or bool(result['reason']) != (verdict == 'undetermined')):
            issue = 'inconsistent evidence'
        if issue:
            # Legal reductions must also preserve both concrete fault paths.
            return [issue,result['result'],[p.fault for p in program.paths],
                    [[code,msg] for code,_,msg in result['errors']]]
        return None
    if 'difference' in result:
        require(result['difference'], 'empty difference')
        return [t.family,t.reason,t.profile,result['difference']]
    src, oracle = t.prepare()
    if t.reason:
        require(result == controls.evidence(src,t.profile,None,oracle), 'diagnostic evidence changed')
    else:
        ex.check_task(task_for(t,src,oracle),result)
    return None


def shrink(original, signature, run, budget=rot.BUDGET):
    """Recheck before and after shrinking. A timeout cannot count as reproduction."""
    require(signature and 0 <= budget <= rot.BUDGET, 'invalid minimization request')
    def same(t):
        return discrepancy(t,run(t)) == signature

    if not same(original):
        return dict(status='unstable',steps=[],trials=0)
    current, steps, tries = original, [], 0
    seen = {original.identity()['source']}
    while True:
        for op,candidate in rot.valid_reductions(current):
            key = candidate.identity()['source']
            if key in seen:
                continue
            if tries == budget:
                break
            tries += 1
            seen.add(key)
            if same(candidate):
                current = candidate
                steps.append(op)
                break
        else:
            status = 'fixed-point'
            break
        if tries == budget:
            status = 'bounded'
            break
    if not same(current):
        status = 'unstable'
    return dict(status=status,steps=steps,trials=tries)


def preserve(directory, trial, cycle, size, signature, run, index):
    """Failure packages are durable before attempting any extra compiler work."""
    folder = directory / f'failure-{index}'
    folder.mkdir()
    source, oracle = trial.prepare()
    (folder/'original.thor').write_bytes(source.encode())
    base = dict(version=rot.VERSION, cycle=cycle, size=size, name=trial.name,
                input=trial.identity(), oracle=oracle, signature=signature)
    save(folder/'original.json',base)
    if index > FAILURE_LIMIT:
        return 'saved'
    reduced = shrink(trial,signature,run)
    if reduced['status']=='unstable':
        save(folder/'unstable.json',reduced)
        return 'unstable'
    example = rot.replay_steps(trial,reduced['steps'])
    text, expected = example.prepare()
    (folder/'reduced.thor').write_bytes(text.encode())
    save(folder/'reduced.json',dict(base, **reduced, reduced=example.identity(), expected=expected))
    return reduced['status']


def restore(path):
    """Never execute arbitrary files from reports. Rebuild a known typed input."""
    data = load(path)
    require(data['version'] == rot.VERSION and data['signature'], 'generator version or failure changed')
    t = next((x for x in schedule(data['cycle'],data['size']) if x.name == data['name']),None)
    require(t and t.identity()==data['input'], 'changed plan')
    require(fingerprint(t.prepare()[1]) == fingerprint(data['oracle']), 'original prediction changed')
    if 'reduced' in data:
        require(data['status'] in ('fixed-point','bounded'), 'unstable witness')
        t = rot.replay_steps(t,data['steps'])
        require(t.identity()==data['reduced'], 'changed reduced input')
    text, prediction = t.prepare()
    require(path.with_suffix('.thor').read_bytes()==text.encode() and
            fingerprint(prediction)==fingerprint(data.get('expected',data['oracle'])), 'changed witness')
    return t,data['signature']


CORPUS = HERE/'regressions'/'continuous'


def retained(folder=CORPUS):
    recipes = load(folder/'cases.json')
    require(recipes and {p.stem for p in folder.glob('*.thor')} == recipes.keys(),
            'regression case list changed')
    for name,recipe in sorted(recipes.items()):
        trial = next(t for t in rot.plan(recipe['cycle'],recipe['size']) if t.name == recipe['name'])
        reduced = rot.replay_steps(trial,recipe['steps'])
        text, expected = reduced.prepare()
        require((folder/(name+'.thor')).read_bytes()==text.encode()
                and fingerprint(expected)==recipe['oracle'], 'changed regression '+name)
        yield replace(reduced,name='retained/'+name)


def confirm(path, binary, *, fixed):
    t, signature = restore(path)
    for _ in range(2):
        result = observe(t,binary)
        require(discrepancy(t,result) == (None if fixed else signature), 'different result')
        if fixed:
            require(result.get('result') != 'undetermined', 'fix remains unverified')
    return t


def retain(path, label, binary, folder=CORPUS):
    """An explicit review step. CI writes only disposable results."""
    require(re.fullmatch('[a-z][a-z0-9-]{0,63}',label), 'invalid regression label')
    source = folder/(label+'.thor')
    manifest = folder/'cases.json'
    cases = load(manifest)
    require(label not in cases and not source.exists(), 'regression already present')
    data = load(path)
    require('reduced' in data and not data['name'].startswith('retained/'), 'need a reduced seed case')
    trial = confirm(path,binary,fixed=True)
    text,expected = trial.prepare()
    cases[label] = dict(cycle=data['cycle'],size=data['size'],name=data['name'],steps=data['steps'],
                        oracle=fingerprint(expected))
    with source.open('xb') as out:
        out.write(text.encode())
    try:
        with tempfile.TemporaryDirectory(dir=folder) as tmp:
            staged = Path(tmp)/'cases.json'
            save(staged,cases)
            staged.replace(manifest)
    except BaseException:
        source.unlink(missing_ok=True)
        raise


def schedule(cycle,size):
    yield from rot.plan(cycle,size)
    yield from retained()


def coverage(trials, results):
    """Counts use separate domains. Never assign proof credit from a compiler observation."""
    rules = load(FLOOR)['rules']
    proved = opened = 0
    for item in rules.values():
        closed, pending = set(item['proved']), set(item['open'])
        require(closed.isdisjoint(pending) and closed|pending == set(item['obligations']),
                'invalid proof partition')
        proved += len(closed)
        opened += len(pending)
    support, runs, exclusions, outcomes = {}, set(), set(), Counter()
    tried_runs, tried_exclusions = set(), set()
    missed, exercised, subjects = [], set(), Counter()
    for t,row in zip(trials,results,strict=True):
        result = row['observed']
        subjects[t.name.split('/')[0]] += 1
        if t.reason:
            tried_exclusions.add((t.cases[0].seed % rot.WIDTH,t.reason))
        elif not t.scenario:
            tried_runs.update((case.seed % rot.WIDTH,t.profile) for case in t.cases)
        if row['problem']:
            missed.append(t.name)
            continue
        if t.scenario:
            outcomes[t.family+'/'+t.command+'/'+result['result']] += 1
            if result['result']=='undetermined':
                support[t.name] = result['reason']
            else:
                exercised.add('vet-verdict' if t.vet else 'fn-input')
            continue
        if t.reason:
            exclusions.add((t.cases[0].seed % rot.WIDTH,t.reason))
            exercised.add('tool-errors')
            outcomes['correct rejection'] += 1
            continue
        exercised.update(('phase-run','phase-cache','fn-result','fn-callback','fn-specialize',
                          'storage-clean','eval-defer','eval-exit','contract-take',
                          'contract-owns','contract-guard'))
        for case in t.cases:
            if case.config['exit']=='bare' or not case.direct:
                exercised.add('fn-named')
            runs.add((case.seed % rot.WIDTH,t.profile))
        outcomes['runtime paths'] += len(t.cases)*len(rot.gen.ROUTES)*2
    require(exercised <= rules.keys(), 'unknown coverage key')
    all_controls = sum(len(rot.gen.controls(rot.gen.generate(i))) for i in range(rot.WIDTH))
    return dict(model=dict(proved=proved,open=opened),
                production_open=len(load(HERE.parent/'phase3/production-inventory.json')['open_proofs']),
                exercised=dict(rules=sorted(exercised),results=dict(outcomes),
                               layouts=len({i for i,_ in runs}),profile_cells=len(runs),
                               rejection_cells=len(exclusions)),
                unsupported=dict(unresolved=support,model_only=list(rot.gen.MODEL_ONLY)),
                untested=dict(rules=sorted(rules.keys()-exercised),
                              profile_cells=rot.WIDTH*len(rot.PROFILES)-len(tried_runs),
                              rejection_cells=all_controls-len(tried_exclusions)),
                samples=dict(subjects), failures=missed)


def summarize(run, identity, rows):
    fixed = [item for item in identity if item['name'].startswith('fixed/')]
    require(fingerprint(fixed)==FIXED_PLAN, 'changed fixed regression inputs')
    trials = list(schedule(run['cycle'],run['size']))
    for t,row in zip(trials,rows,strict=True):
        require(t.identity()==row['input'], 'different plan or generated source for '+t.name)
        actual = discrepancy(t,row['observed'])
        require(actual == row['problem'], 'incorrect failure classification for '+t.name)
    return dict(run=run, manifest=fingerprint(identity), observations=fingerprint(rows),
                trials=len(trials), **coverage(trials,rows))


def inputs(cycle,size,binary):
    return dict(version=rot.VERSION,cycle=cycle,size=size,host=host(),
                compiler=digest(binary.read_bytes()),profiles=controls.FLAGS)


def markdown(summary):
    d = summary
    run = d['run']
    done, rest, gaps = d['exercised'], d['untested'], d['unsupported']
    return f"""## Continuous Thor comparisons

{run['size']} · cycle {run['cycle']} · {run['host']} · {len(d['failures'])} mismatches

| Scope | Count |
| --- | ---: |
| Proved model obligations in the reviewed inventory | {d['model']['proved']} |
| Open model obligations | {d['model']['open']} |
| Open production obligations | {d['production_open']} |
| Exercised rule keys in this sample | {len(done['rules'])} |
| Rule keys without dedicated evidence here | {len(rest['rules'])} |
| Exercised layout and profile pairs | {done['profile_cells']} |
| Untested layout and profile pairs | {rest['profile_cells']} |
| Exercised rejection cases | {done['rejection_cells']} |
| Untested rejection cases | {rest['rejection_cells']} |
| Unsupported compiler comparisons (model-only families) | {len(gaps['model_only'])} |
| Unresolved memory verdicts | {len(gaps['unresolved'])} |

An exercised rule has a successful probe in this sample. The proof counts
come from the existing model inventory and are independent of this run.
See summary.json for exact keys, unresolved reasons and failure names.
"""


def verified(directory,binary):
    report = load(directory/'summary.json')
    meta = report['run']
    require(meta==inputs(meta['cycle'],meta['size'],binary),'changed compiler or configuration')
    rows = [json.loads(line) for line in (directory/'observations.jsonl').read_text().splitlines()]
    identity = [r['input'] for r in rows]
    require(load(directory/'plan.json')==dict(run=meta,cases=identity),'changed input list')
    rebuilt = summarize(meta,identity,rows)
    require(fingerprint(rebuilt)==fingerprint(report) and
            (directory/'summary.md').read_text()==markdown(rebuilt),'changed report')
    require(not rebuilt['failures'], 'continuous comparison failed')
    return rebuilt,rows


def check(directory,binary):
    return verified(directory,binary)[0]


def combine(directories,binary):
    # Fold only complete runs from this host, revision and compiler. A retry
    # must agree on every observation and contributes no additional credit.
    require(directories,'no reports')
    samples, cycles = {}, set()
    for directory in directories:
        report, rows = verified(directory,binary)
        meta = report['run']
        cycle, size = meta['cycle'], meta['size']
        cycles.add(cycle)
        for t,row in zip(schedule(cycle,size),rows,strict=True):
            key = fingerprint(row['input'])
            if key in samples:
                require(samples[key][1] == row, 'inconsistent repeat '+t.name)
                continue
            if t.name.startswith('rotating/'):
                t = replace(t,name=t.name.replace('rotating/',f'rotating/{cycle}/{size}/'))
            samples[key] = (t,row)
    trials, rows = zip(*samples.values())
    return dict(run=dict(meta,size='combined',cycle=sorted(cycles)),
                trials=len(trials),**coverage(trials,rows))


def run(directory,cycle,size,binary):
    start = monotonic()
    meta = inputs(cycle,size,binary)
    trials = list(schedule(cycle,size))
    identity = [t.identity() for t in trials]
    require(len({t.name for t in trials}) == len(trials),'duplicate trial')
    directory.mkdir(parents=True, exist_ok=False)
    save(directory/'plan.json',dict(run=meta,cases=identity))
    rows, failures = [], 0
    print(f'{size} cycle {cycle}, {len(trials)} probes',flush=True)
    def execute(t):
        return observe(t,binary)
    with (directory/'observations.jsonl').open('x',encoding='utf8') as output:
        for t,key in zip(trials,identity,strict=True):
            try:
                observed = execute(t)
                problem = discrepancy(t,observed)
            except Exception as exc:
                # Preserve the input but never treat timeouts or harness errors as reproductions.
                (directory/'interrupted.thor').write_bytes(t.prepare()[0].encode())
                save(directory/'interrupted.json',dict(input=key,error=str(exc)[:1200]))
                raise
            record = dict(input=key,observed=observed,problem=problem)
            output.write(json.dumps(record)+'\n')
            output.flush()
            rows.append(record)
            if problem:
                failures += 1
                status = preserve(directory,t,cycle,size,problem,execute,failures)
                print(t.name,status,str(problem)[:300],flush=True)
            if len(rows)%50==0:
                print(len(rows),'checked',flush=True)
    require(meta==inputs(cycle,size,binary),'compiler changed during comparison')
    summary = summarize(meta,identity,rows)
    save(directory/'summary.json',summary)
    (directory/'summary.md').write_text(markdown(summary))
    check(directory,binary)
    print(f"{len(rows)} passed in {monotonic()-start:.1f}s",flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest='action',required=True)
    fresh = commands.add_parser('run')
    fresh.add_argument('directory',type=Path)
    fresh.add_argument('--size',choices=('fast','release'),default='fast')
    fresh.add_argument('--cycle',type=int,default=datetime.now(timezone.utc).date().toordinal())
    commands.add_parser('check').add_argument('directory',type=Path)
    commands.add_parser('combine').add_argument('directories',type=Path,nargs='+')
    replay = commands.add_parser('replay')
    replay.add_argument('path',type=Path)
    replay.add_argument('--expect-fixed',action='store_true')
    keep = commands.add_parser('retain')
    keep.add_argument('path',type=Path)
    keep.add_argument('label')
    args = cli.parse_args()
    binary = rust_binary().resolve()
    if args.action=='run':
        run(args.directory,args.cycle,args.size,binary)
    elif args.action=='check':
        print(markdown(check(args.directory,binary)))
    elif args.action=='combine':
        print(json.dumps(combine(args.directories,binary),indent=2))
    elif args.action=='retain':
        retain(args.path,args.label,binary)
    else:
        confirm(args.path,binary,fixed=args.expect_fixed)
        print('Fix confirmed' if args.expect_fixed else 'Mismatch reproduced')


if __name__=='__main__':
    main()
