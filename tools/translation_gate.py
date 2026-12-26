"""Core 7. Compare named capabilities, run release checks and publish their scope."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

if __package__:
    from . import check_semantics as spec
else:
    import check_semantics as spec

ROOT = spec.ROOT
BASE = ROOT / 'docs/validation'
FLOOR = BASE / 'translation-floor.json'
DOC = BASE / 'translation-status.md'
CORPUS = BASE / 'translation-corpus.json'
COMPILER = Path('rust/target/release/thor-rust')
RELEASE_MODULES = r'^tests\.(test_semantics|test_translation_\w+)\.'
CORE = r'^tests\.test_(semantics|translation_(boundary|correspondence|coverage|typed|flow|extensions|production|challenge|scope|gate))\.'
WORKLOADS = ('comptime_modes', 'parallel', 'scoped_owners')
require = spec.require


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=spec.unique)


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n', encoding='utf8')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(record):
    return digest(json.dumps(record, sort_keys=True, separators=(',', ':')).encode())


def inventory():
    data = subprocess.check_output([sys.executable, 'tools/check_semantics.py', '--json'], cwd=ROOT)
    return json.loads(data, object_pairs_hook=spec.unique)


def projects():
    result = {}
    for r in load(CORPUS)['projects']:
        key = r['project']
        require(re.fullmatch(r'(examples|local)/[\w-]+', key) and key not in result,
                f'invalid corpus identity {key}')
        require(r['translation'] in ('verified', 'unsupported'), f'invalid corpus baseline {key}')
        result[key] = r['translation']
    examples = {str(p.relative_to(ROOT)) for p in (ROOT/'examples').iterdir()
                if p.is_dir() and any(p.glob('*.thor'))}
    require(examples == {p for p in result if p.startswith('examples/')},
            'review the bundled project roster')
    return result


def replay_tests(report):
    return {g['replay']['test'] for rule in report['rules'].values()
            for g in rule['obligations'].values() if g['replay']}


def release_match(report):
    """Include every cited replay, even when it lives outside the translation suite."""
    extra = sorted(t for t in replay_tests(report) if not re.match(RELEASE_MODULES, t))
    if not extra:
        return RELEASE_MODULES
    return RELEASE_MODULES + '|^(?:' + '|'.join(map(re.escape, extra)) + ')$'


def snapshot(report, roster):
    """Capture identities. Never trade one missing proof for a new one elsewhere."""
    tests = test_names(release_match(report))
    missing = replay_tests(report) - set(tests)
    require(not missing, f'missing release replays: {sorted(missing)}')
    rules = {}
    for key, r in report['rules'].items():
        goals = r['obligations']
        ext = r['extensions']
        rules[key] = {
            'model': ext['kind'],
            'target': r['typed_replay'],
            'domain': fingerprint([r['spec'], r['reject'], ext['operation'], ext['limit']]),
            'theorems': sorted(ext['theorems']),
            'review': sorted(r['boundary']['review']),
            'obligations': sorted(goals),
            'open': {n: fingerprint([v['scope'], sorted(r['correspondence']['inputs'][n])])
                     for n,v in goals.items() if not v['model']},
            'proved': {n: fingerprint([v['scope'], v['model'], sorted(v['claims']),
                                       sorted(v['composition']), v['replay']])
                       for n,v in goals.items() if v['model']},
            'cases': sorted(r['boundary']['cases']),
            'tests': sorted(r['tests']),
        }
    links = report['correspondence']
    return dict(schema=2, rules=rules, theorems=sorted(report['theorems']),
                requirements={k:fingerprint(v) for k,v in links['facts'].items()},
                interfaces={k:dict(group=v, inputs=sorted(links['interfaces'][v]['inputs']))
                            for k,v in links['modules'].items()},
                fields={k:fingerprint(v) for k,v in links['fields'].items()},
                pilot=links['pilot'],
                assumptions={k:fingerprint(v) for k,v in report['boundary']['assumptions'].items()},
                cases={k:fingerprint(v) for k,v in report['extensions']['cases'].items()},
                projects=roster, tests=sorted(tests))


def preserve(old, new):
    require(type(old.get('schema')) is int and type(new.get('schema')) is int and
            old['schema'] in (1,2) and new['schema'] == 2,
            'unknown translation floor')
    # V1 predates the production review. Still enforce all its existing claims.
    if old['schema'] == 2:
        for part in ('requirements','interfaces','fields'):
            require(old.get(part) and new.get(part), f'missing {part} floor')
            for k,before in old[part].items():
                after = new[part].get(k)
                if part == 'interfaces':
                    require(after and before['group'] == after['group'] and
                            set(before['inputs']) <= set(after['inputs']), f'{k}: changed model interface')
                else:
                    require(before == after, f'{k}: changed production requirement in {part}')
        require(old.get('pilot') and old['pilot'] == new.get('pilot'), 'changed production pilot')
    for key in ('rules','assumptions','cases','projects','theorems','tests'):
        require(old[key] and new[key], f'empty {key} floor')
        missing = set(old[key]) - set(new[key])
        require(not missing, f'lost {key}: {sorted(missing)}')
    for kind in ('assumptions','cases'):
        for name, value in old[kind].items():
            require(value == new[kind][name], f'changed {kind} boundary for {name}')
    for key, before in old['rules'].items():
        after = new['rules'][key]
        for part in ('model','domain','review'):
            require(before[part] == after[part], f'{key}: changed {part} boundary')
        if before['target']:
            require(before['target'] == after['target'], f'{key}: lost typed replay scope')
        for part in ('theorems','obligations','cases','tests'):
            require(set(before[part]) <= set(after[part]), f'{key}: lost {part}')
        for goal, identity in before['proved'].items():
            require(after['proved'].get(goal) == identity, f'{key}/{goal}: lost or changed proof')
        if old['schema'] == 2:
            for goal, identity in before['open'].items():
                require(goal in after['proved'] or after['open'].get(goal) == identity,
                        f'{key}/{goal}: lost or changed open obligation')
    for name, status in old['projects'].items():
        require(status == 'unsupported' or status == new['projects'][name] == 'verified',
                f'{name}: linked translation regression')


def render(report):
    lines = ['# Translation coverage by rule', '',
             'Generated by [the release check](../../tools/translation_gate.py). '
             'See [how to read the evidence](translation-gate.md).', '',
             'Every row inherits the [global assumptions](translation-boundary.md). '
             'The review column identifies additional implementation dependencies. '
             'The typed model column gives the limit of the model or the reason a rule sits outside it. '
             'Only the named [production fragments](translation-production.md) support typed file replay. '
             'A file needs a successful check of its own. A listed fragment does not certify every use of its rule.', '',
             'The [case inventory](translation-extensions.md#case-inventory) describes every case. '
             'The final column lists explicit case restrictions and unresolved '
             '[obligations](../language-rules.md) for each rule.', '',
             '| Rule | Typed model and limit | Typed file replay | Review | Restricted cases and open obligations |',
             '| --- | --- | --- | --- | --- |']
    cases = report['extensions']['cases']
    for k,r in report['rules'].items():
        edge = r['boundary']
        restricted = [f"`{name}` ({cases[name]['restriction']})" for name in edge['cases']
                      if cases[name]['restriction']]
        gaps = [f"`{k}/{n}`" for n,g in r['obligations'].items() if not g['model']]
        ext = r['extensions']
        row = [f'[`{k}`](../language-rules.md#{k})', f"**{ext['kind']}** {ext['limit']}",
               r['typed_replay'] or 'Unsupported', ', '.join(edge['review']) or 'Global',
               ', '.join(restricted + gaps) or '—']
        lines.append('| ' + ' | '.join(s.replace('|',r'\|') for s in row) + ' |')
    return '\n'.join(lines)+'\n'


def check_tests(expected, results):
    seen = set()
    for r in results:
        ids = set(r['selected'])
        require(r['mode'] == 'native' and r['success'] is True and not r['failures']
                and not r['errors'] and not r['skipped'] and not r.get('archived')
                and ids and len(ids) == len(r['selected']) == r['tests']
                and set(r['test_seconds']) == ids, 'incomplete native test run')
        require(not seen.intersection(ids), 'repeated release test')
        seen.update(ids)
    require(seen <= set(expected), 'unexpected release test')
    missing = set(expected)-seen
    require(expected and not missing, f'missing release tests {sorted(missing)}')
    return len(seen)


def locations(roster, local):
    return {k: (ROOT/k if k.startswith('examples/') else local/k.split('/')[1]).resolve()
            for k in roster if local is not None or k.startswith('examples/')}


def check_matrix(rows, paths, roster, compiler, saved):
    expected = {str(path):key for key,path in paths.items()}
    require(expected and len(expected) == len(paths), 'empty or ambiguous corpus')
    observed = {}
    for row in rows:
        name = expected.pop(row['file'], None)
        require(name, f"unexpected or repeated project {row['file']}")
        require(row['compiler_sha256'] == compiler and row['iteration'] == 1
                and row['comptime'] == 'normal' and row.get('scope') == ('certificate' if saved else 'project')
                and ('certificate_bytes' in row) == saved, f'{name}: wrong replay configuration')
        if saved:
            meta = row.get('certificate', {})
            require(type(row['certificate_bytes']) is int and row['certificate_bytes'] > 0
                    and meta.get('profile') == 'checked' and meta.get('comptime') == 'normal'
                    and meta.get('schema') == 'thor-control-v1'
                    and re.fullmatch('[0-9a-f]{64}', meta.get('sha256','')),
                    f'{name}: missing or incorrect certificate')
        status = row['status']
        require(status in ('verified','unsupported'), f"{name}: {status} {row.get('detail')}")
        require(status == 'verified' or roster[name] == 'unsupported', f'{name}: lost linked support')
        if status == 'verified':
            theorem = 'ThorCertificate.preserve' if saved else 'ThorLink.project'
            require(row.get('theorem') == theorem and
                    all(type(row.get(k)) is int and row[k] >= 0 for k in ('checks','hits'))
                    and row['checks'] + row['hits'] > 0, f'{name}: invalid claim')
        else:
            require('theorem' not in row and isinstance(row.get('detail'), str)
                    and row['detail'].strip(), f'{name}: unexplained unsupported project')
        observed[name] = status
    require(not expected, f'missing projects: {list(expected.values())}')
    return observed


def corpus(out, roster, local):
    paths = locations(roster, local)
    compiler = digest((ROOT/COMPILER).read_bytes())
    results = []
    for name, options in [('linked', []), ('saved', ['--certificates'])]:
        path = out/(name+'.jsonl')
        p = subprocess.run([sys.executable, 'tools/translation_matrix.py', *options,
                            '--output', path, *paths.values()], cwd=ROOT)
        require(p.returncode in (0,2), f'{name} failed, see {path}')
        rows = [json.loads(line, object_pairs_hook=spec.unique) for line in path.read_text().splitlines()]
        result = check_matrix(rows, paths, roster, compiler, bool(options))
        require(p.returncode == (2 if 'unsupported' in result.values() else 0), 'matrix exit disagrees')
        results.append(result)
    require(results[0] == results[1], 'fresh and saved project verdicts disagree')
    return results[0]


def compiler_run(binary, root, source, cache, work):
    env = dict(os.environ, THOR_ROOT=str(root), THOR_CACHE_DIR=str(cache))
    env.pop('THOR_PROFILE', None)
    argv = [binary, 'build', source, '--cache-dir', cache, '--output-dir', work/'generated',
            '-out:'+str(work/'program'), '-thread-count:1']
    start = time.perf_counter()
    p = subprocess.run(argv, cwd=ROOT, env=env, capture_output=True, text=True, timeout=180)
    elapsed = time.perf_counter()-start
    require(p.returncode == 0 and (work/'program').is_file(), f'build failed: {argv} {p.stderr[-1800:]}')
    return elapsed


def score(pairs):
    require(len(pairs) >= 8 and len(pairs) % 2 == 0, 'need at least eight balanced pairs')
    for i, pair in enumerate(pairs):
        require(list(pair) == (['candidate','reference'] if i % 2 else ['reference','candidate'])
                and all(type(t) in (int,float) and 0 < t < float('inf') for t in pair.values()),
                'invalid build pair')
    ratio = statistics.median(p['candidate']/p['reference'] for p in pairs)
    return dict(pairs=pairs, median_seconds={k:statistics.median(p[k] for p in pairs)
                                            for k in ('reference','candidate')},
                overhead_percent=100*(ratio-1), passed=ratio <= 1.05)


def benchmark(reference, ref_root, pairs, output):
    require(pairs >= 8 and pairs % 2 == 0, 'need at least eight balanced pairs')
    binary = ROOT/COMPILER
    require(not binary.samefile(reference), 'supply a separate baseline executable')
    compilers = dict(reference=(reference,ref_root), candidate=(binary,ROOT))
    report = dict(method='Alternating pairs of ordinary builds, one Odin thread. Median paired ratio per cell.',
                  sha256={k:digest(p.read_bytes()) for k,(p,_) in compilers.items()},
                  workloads={}, limit_percent=5, passed=False)
    for name in WORKLOADS:
        source = ROOT/'examples'/name
        cells = report['workloads'][name] = {}
        with tempfile.TemporaryDirectory(prefix='thor-gate-') as tmp:
            base = Path(tmp)
            # Same path lengths and inputs. Prime the shared toolchain and
            # the independent warm caches. Never time deletion or setup.
            def run(which, cache):
                with tempfile.TemporaryDirectory(dir=tmp) as folder:
                    return compiler_run(*compilers[which], source, cache, Path(folder))
            for which in compilers:
                run(which,base/which)
            for label in ('cold','warm'):
                samples = []
                for i in range(pairs):
                    sample = {}
                    for which in (reversed(compilers) if i%2 else compilers):
                        if label == 'cold':
                            with tempfile.TemporaryDirectory(dir=tmp) as cache:
                                sample[which] = run(which, Path(cache))
                        else:
                            sample[which] = run(which,base/which)
                    samples.append(sample)
                cells[label] = score(samples)
                print(name, label, round(cells[label]['overhead_percent'],2), '%', flush=True)
                save(output, report)
    require(all(digest(p.read_bytes()) == report['sha256'][k] for k,(p,_) in compilers.items()),
            'compiler changed during timings')
    report['passed'] = all(c[t]['passed'] for c in report['workloads'].values() for t in ('cold','warm'))
    save(output,report)
    require(report['passed'], 'ordinary build regression above 5%')
    return report


def test_names(pattern):
    raw = subprocess.check_output([sys.executable,'tools/test_compiler.py','--list','--match',pattern],cwd=ROOT)
    names = json.loads(raw)['selected']
    require(names and len(set(names)) == len(names), 'ambiguous test inventory')
    return names


def reviewed(report, roster, previous=None):
    current = snapshot(report, roster)
    floor = load(FLOOR)
    if previous:
        old = load(previous)
        preserve(old, floor)
        preserve(old, current)
    preserve(floor, current)
    require(current == floor, 'review additions and refresh translation-floor.json')
    require(DOC.read_text(encoding='utf8') == render(report), 'outdated translation-status.md')
    return current


def run(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    sdk = args.sdk.resolve()
    reference = args.baseline.resolve()
    ref_root = args.baseline_root.resolve()
    roster = projects()
    report = inventory()
    before = reviewed(report, roster, args.previous_floor)
    save(out/'coverage.json', report)
    save(out/FLOOR.name, before)
    (out/'translation-status.md').write_text(render(report), encoding='utf8')
    proof_sources = fingerprint(load(BASE/'translation-review.json'))
    binary = digest((ROOT/COMPILER).read_bytes())
    for name, cmd in [
            ('reference', ['tools/check_language_reference.py', '--odin-root', sdk]),
            ('scope', ['tools/translation_scope.py','--sdk',sdk]),
            ('proofs', ['tools/check_vet_proof.py','--compiler',ROOT/COMPILER,
                        '--premises',out/'premises.json']),
            ('assertions', ['-m','unittest','tests.test_assertion_hygiene'])]:
        with (out/(name+'.log')).open('w') as log:
            subprocess.run([sys.executable,*cmd], stdout=log, stderr=subprocess.STDOUT, cwd=ROOT, check=True)
    match = CORE if args.core_only else release_match(report)
    selected = test_names(CORE) if args.core_only else before['tests']
    subprocess.run([sys.executable,'tools/test_compiler.py','--match',match,'--output',out/'tests.json'],
                   env=dict(os.environ,THOR_TEST_PREBUILT='1'),cwd=ROOT,check=True)
    count = check_tests(selected, [load(out/'tests.json')])
    results = corpus(out,roster,args.local_projects)
    require(all(roster[name] == status for name,status in results.items()),
            'newly supported projects need a reviewed corpus baseline')
    benchmark(reference,ref_root,args.pairs,out/'timings.json')
    require(binary == digest((ROOT/COMPILER).read_bytes()) and
            proof_sources == fingerprint(load(BASE/'translation-review.json')) and
            reviewed(inventory(),projects(),args.previous_floor) == before, 'release inputs changed')
    save(out/'summary.json', dict(mode='local-core' if args.core_only else 'release',
            compiler=binary, review=proof_sources, tests=count, linked_and_saved=results,
            counts=report['counts'], verified_scope='See translation-status.md', passed=True))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='action',required=True)
    propose = sub.add_parser('propose',help='write a review candidate outside the maintained inventory')
    propose.add_argument('output', type=Path)
    sub.add_parser('check',help='check the pinned floor and generated documentation')
    gate = sub.add_parser('run',help='fresh gate with no saved success inputs')
    gate.add_argument('--sdk',type=Path,required=True)
    gate.add_argument('--baseline',type=Path,required=True)
    gate.add_argument('--baseline-root',type=Path,required=True)
    gate.add_argument('--previous-floor',type=Path)
    gate.add_argument('--output',type=Path,required=True)
    gate.add_argument('--pairs',type=int,default=10)
    gate.add_argument('--local-projects',type=Path,help='also test the external local projects')
    gate.add_argument('--core-only',action='store_true',help='local development test selection only')
    args=cli.parse_args()
    if args.action == 'run':
        run(args)
    elif args.action == 'check':
        current = reviewed(inventory(),projects())
        print('Translation floor matches:',len(current['rules']),'rules,',len(current['tests']),'tests')
    else:
        args.output.mkdir(parents=True,exist_ok=False)
        report = inventory()
        save(args.output/FLOOR.name,snapshot(report,projects()))
        (args.output/DOC.name).write_text(render(report),encoding='utf8')


if __name__ == '__main__':
    main()
