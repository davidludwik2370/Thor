"""Reconcile a Step 2 measurement. No compilation, proof or vet verdict is inferred."""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import json
from pathlib import Path
import re

from tools import translation_gate as gate, check_vet_proof
from verification.phase3 import definition_audit
from . import batch, interactions, memory_audit, modes

HERE = Path(__file__).resolve().parent
require = gate.require
OUTCOMES = ('passed', 'failed', 'skipped', 'expected-failure', 'not-run')


def exact(names, expected, label):
    require(len(set(names)) == len(names) and set(names) == set(expected),
            'missing, duplicate or unexpected ' + label)


def test_outcomes(packet, roster):
    selected = roster['selected']
    exact(packet['selected'], selected, 'native test')
    exact([r['test'] for r in packet['archived']], [r['test'] for r in roster['archived']], 'archival test')
    require(packet['mode'] == 'native' and not packet.get('aborted'), 'wrong or aborted native suite')
    rows = packet['outcomes']
    exact(rows, selected, 'test outcome')
    exact(packet['test_seconds'], selected, 'test timing')
    require(packet['tests'] == len(selected) and set(rows.values()) <= set(OUTCOMES), 'bad native outcomes')
    # unittest may append a subtest label. A class setup failure is never a pass.
    for kind, status in [('errors', 'failed'), ('failures', 'failed'), ('skipped', 'skipped')]:
        for issue in packet[kind]:
            name = issue['test'].split(' ', 1)[0]
            require(rows.get(name) in ('failed', status), 'unaccounted '+kind+' in '+name)
    require(packet['success'] == ('failed' not in rows.values()), 'native status mismatch')
    return rows


def reconcile(packet, roster, rerun=None):
    """Keep the initial results for every repeated module, including passing siblings."""
    rows = test_outcomes(packet, roster)
    if rerun is None:
        return rows, {}
    for key in ('compiler', 'floor'):
        require(packet[key] == rerun[key], 'changed '+key+' in rerun')
    modules = {name.split('.')[1] for name, status in rows.items() if status == 'failed'}
    require(modules, 'no failed module to repeat')
    earlier = {n:v for n,v in rows.items() if n.split('.')[1] in modules}
    repeated = test_outcomes(rerun, dict(selected=list(earlier), archived=[]))
    return {**rows, **repeated}, earlier


def proofs(packet, report):
    keys = ('theorem', 'structure')
    rows = {k: packet[k] for k in keys}
    exact(rows['theorem'], report['theorems'], 'kernel premise')
    manifest = check_vet_proof.correspondence
    expected = gate.load(manifest.SIGNATURES)
    recomputed = check_vet_proof.premise_index(rows, gate.load(manifest.LEDGER))
    require(packet['signatures'] == recomputed == expected, 'review kernel signatures')
    return dict(declarations=len(rows['theorem']), structures=len(rows['structure']),
                signatures=gate.fingerprint(expected))


def compact_projects(root, paths, floor, compiler):
    replays, excluded = {}, {}
    names = {str(p):name for name,p in paths.items()}
    for kind in ('linked', 'saved'):
        rows = [json.loads(s, object_pairs_hook=gate.spec.unique)
                for s in (root/(kind+'.jsonl')).read_text().splitlines()]
        replays[kind] = gate.check_matrix(rows, paths, floor['projects'], compiler, kind == 'saved')
        for row in rows:
            if row['status'] == 'unsupported':
                detail = row['detail'].removeprefix(row['file']+'/')
                require(not detail.startswith('/') and '/Users/' not in detail, 'nonportable project detail')
                excluded.setdefault(names[row['file']], {})[kind] = detail
    require(replays['linked'] == replays['saved'], 'fresh and saved replays disagree')
    return replays['linked'], excluded


def inputs(floor, catalog, roster, report):
    paths = sorted(set(n.split('.')[1] for n in roster['selected']))
    sources = [definition_audit.REGISTER, definition_audit.REVIEW, definition_audit.SEMANTIC,
               definition_audit.INSPECTION, definition_audit.ORIGIN]
    return dict(floor=gate.fingerprint(floor), review=gate.digest((gate.BASE/'translation-review.json').read_bytes()),
                roster=gate.fingerprint(roster), interactions=gate.fingerprint(catalog),
                definitions=gate.fingerprint([gate.digest(p.read_bytes()) for p in sources]),
                tests=gate.fingerprint({m:gate.digest((gate.ROOT/'tests'/(m+'.py')).read_bytes()) for m in paths}),
                inventory=gate.fingerprint(report),
                runner=gate.fingerprint({f:gate.digest((HERE/f).read_bytes()) for f in [
                    'suite.py','roster.py','batch.py','modes.py','measure.py','interactions.py',
                    'memory_audit.py','../phase3/memory-inventory.md','../phase3/memory-audit.md',
                    '../phase3/audit/obligations.json','../phase3/b10/review.json',
                    'release_memory.py','release-regressions.json','memory_compare.py','memory_cases.py',
                    'memory_campaign.py','memory_cross.py','memory_mixed.py','memory_products.py',
                    'correspondence.py','correspondence_cases.py','correspondence_sites.py',
                    '../phase3/check.py','../phase3/definition_audit.py','../phase3/definition_map.py',
                    '../../tools/test_compiler.py',
                    '../lean_build.py','../tier_tests.py','../tier_memory.py','../replay_worker.py','../ReplayWorker.lean','../phase3/library.py','../../tools/test_tiers.py',
                    '../../tools/check_vet_source.py']}))


def capture(root, local, report, floor, roster, pins, rerun=None):
    compiler = gate.digest((gate.ROOT/gate.COMPILER).read_bytes())
    raw = gate.load(root/'native/tests.json')
    parts = sorted((root/'native').glob('part-[0-9].json'))
    if parts:
        require(batch.merge([gate.load(p) for p in parts]) == raw, 'inconsistent native shards')
    matrix = gate.load(root/'matrix.json')
    require(raw['compiler'] == matrix['compiler'] == compiler and raw['floor'] == pins['floor'],
            'different compiler or inventory')
    require(matrix['host'] == modes.host(), 'host mismatch')
    packet = gate.load(root/'premises.json')
    kernel = proofs(packet, report)
    memory_audit.review(report, packet)
    del packet
    log = (root/'proof.log').read_text()
    require(log.rstrip().endswith('Structured buffer proofs passed.'), 'incomplete kernel run')
    kernel['comparisons'] = comparisons(log.splitlines())
    outcomes, first = reconcile(raw, roster, gate.load(rerun) if rerun else None)
    projects, excluded = compact_projects(root, gate.locations(floor['projects'], local), floor, compiler)
    return dict(schema=1, date=datetime.now(timezone.utc).date().isoformat(), inputs=pins,
                tests=outcomes, first_attempt=first, matrix=matrix, kernel=kernel,
                projects=projects, unsupported=excluded)


def comparisons(lines):
    kinds = ['three-way verdicts','ownership samples','cleanup samples','composition cases','worker cases']
    rows = [s for s in lines if s.startswith('All ') and 'agree with Lean' in s]
    found = [re.match(r'^All [1-9][0-9]* (.+) agree with Lean\.', line) for line in rows]
    require(all(found), 'invalid Lean comparison')
    exact([m[1] for m in found], kinds, 'Lean comparison')
    return rows


def totals(names, outcomes):
    ids = sorted(set(names))
    return dict(total=len(ids), **Counter(outcomes[name] for name in ids))


def matrix_counts(matrix, config, rules):
    sources, expected = modes.programs()
    require(matrix['host'] in config['targets'] and re.fullmatch('[0-9a-f]{64}', matrix['compiler']),
            'unknown matrix host or compiler')
    require(matrix['plan'] == gate.fingerprint([config, sources, expected]), 'matrix plan changed')
    cells = matrix['cells']
    exact(cells, ['/'.join(c) for c in modes.cells(config)], 'mode cell')
    stats, traces, verdicts = defaultdict(Counter), Counter(), Counter()
    histories = defaultdict(Counter)
    samples = defaultdict(Counter)
    # A shape pair can use a family more than once. Count the observation
    # exactly once per rule and per family, with the full name of its cell.
    by_rule, by_family = defaultdict(dict), defaultdict(dict)
    def record(name, keys, state, count=1):
        for table, tags in ((by_rule, set(keys)), (by_family, {rules[k]['family'] for k in keys})):
            for tag in tags:
                table[tag].setdefault(name, Counter())[state] += count

    for command, profile, policy, history in modes.cells(config):
        name = '/'.join((command, profile, policy, history))
        row = cells[name]
        state = row['status']
        flags = modes.options(config, command, profile)
        reject = command == 'vet' and '-o:speed' in flags
        if state == 'unsupported':
            require(reject and row == dict(status='unsupported', reason='vet rejects -o', exit=2),
                    'unexpected exclusion '+name)
        elif state == 'passed':
            require(not reject and set(row) == ({'status','syntax_hits','verdict'} if command == 'vet'
                    else {'status','syntax_hits'}), 'invalid successful cell '+name)
            require(type(row['syntax_hits']) is int and row['syntax_hits'] >= 0, 'missing counter')
            if history == 'warm':
                first = cells['/'.join((command, profile, policy, 'cold'))]
                if first['status'] == 'passed':
                    histories[command]['pairs'] += 1
                    if row['syntax_hits'] > first['syntax_hits']:
                        histories[command]['more_hits'] += 1
            if command == 'vet':
                require(row['verdict'] == modes.expected_verdict(flags), 'wrong vet verdict '+name)
                verdicts[row['verdict']] += 1
        else:
            require(state in ('failed', 'skipped', 'not-run'), 'unknown cell outcome')
        stats[command][state] += 1
        if command == 'run':
            mismatches = row.get('mismatches', [])
            require(len(set(mismatches)) == len(mismatches) and set(mismatches) <= expected.keys()
                    and (not mismatches or state == 'failed'), 'unaccounted trace failure')
            bad = set(mismatches)
            for key in expected:
                outer, inner, *_ = key.split('/')
                outcome = 'passed' if bad and key not in bad else state
                traces[outcome] += 1
                samples[(outer, inner)][outcome] += 1
                record(name, modes.RULES['run'] + modes.KINDS[outer] + modes.KINDS[inner], outcome)
            excluded = len(modes.order.STATES)**2
            traces['excluded'] += excluded
            record(name, modes.RULES['run'] + modes.KINDS['collect'], 'excluded', excluded)
        else:
            record(name, modes.RULES[command], state)
    return dict(commands=dict(stats), traces=traces, verdicts=verdicts, histories=dict(histories),
                pairs={'/'.join(pair):v for pair,v in samples.items()},
                by_rule=dict(by_rule), by_family=dict(by_family),
                unrun_targets=sorted(set(config['targets']) - {matrix['host']}))


def coverage(report, audit, catalog, evidence):
    outcomes = evidence['tests']
    rules, families, contexts = {}, {}, {}
    grouped, by_context, by_rule = defaultdict(list), defaultdict(list), defaultdict(list)
    for label, row in catalog.items():
        by_context[row['context']].append(label)
        for key in row['rules']:
            by_rule[key].append(label)
    for key, row in report['rules'].items():
        family = audit['rules'][key]['family']
        grouped[family].append(key)
        goals = row['obligations']
        linked = {k:dict(**v['replay'], status=outcomes[v['replay']['test']])
                  for k,v in goals.items() if v['replay']}
        named = sorted(set(row['tests']) | {catalog[n]['test'] for n in by_rule[key]})
        rules[key] = dict(family=family, tests=named, results=totals(named, outcomes),
                          spec=row['spec'], limit=row['extensions']['limit'],
                          reader=audit['rules'][key]['reader'], reader_limits=audit['rules'][key]['reader_limits'],
                          scopes={k:dict(model=v['model'],scope=v['scope']) for k,v in goals.items()},
                          proved=[k for k,v in goals.items() if v['model']],
                          open=[k for k,v in goals.items() if not v['model']],
                          replays=linked, typed_domain=row['typed_replay'], model=row['extensions']['kind'],
                          interactions=by_rule[key], contexts=row['boundary']['cases'])
    for name, keys in sorted(grouped.items()):
        members = [rules[k] for k in keys]
        tests = {t for m in members for t in m['tests']}
        joint = {n for m in members for n in m['interactions']}
        families[name] = dict(rules=keys, tested=sum(bool(r['results'].get('passed')) for r in members),
            results=totals(tests, outcomes), typed=sum(bool(r['typed_domain']) for r in members),
            proved=sum(len(r['proved']) for r in members), open=sum(len(r['open']) for r in members),
            replay=Counter(x['status'] for r in members for x in r['replays'].values()),
            joint=totals([catalog[n]['test'] for n in joint],outcomes))
    for name, ctx in audit['contexts'].items():
        keys = sorted(ctx['projections'])
        labels = by_context[name]
        explicit = {t for t in labels if set(keys) <= set(catalog[t]['rules'])}
        # Shared citations are only leads. Even an explicit exercise of all
        # these rule IDs does not cover every form of a syntax category.
        shared = set.intersection(*(set(report['rules'][k]['tests']) for k in keys))
        contexts[name] = dict(rules=keys, restriction=ctx['restriction'], examples=labels,
            meaning=ctx['meaning'], forms=ctx['forms'], treatment=ctx['treatment'],
            common_tests=sorted(shared), all_labels_in_one_sample=sorted(explicit),
            results=totals([catalog[n]['test'] for n in labels],outcomes))
    inventory = audit['counts']
    require(sum(len(r['proved'])+len(r['open']) for r in rules.values()) == inventory['obligations'] and
            sum(len(r['open']) for r in rules.values()) == inventory['open'], 'obligation mismatch')
    exercises = {k:dict(row, status=outcomes[row['test']]) for k,row in catalog.items()}
    return dict(rules=rules, families=families, contexts=contexts, interactions=exercises, counts=inventory,
                command_witnesses=audit['commands'],
                matrix=matrix_counts(evidence['matrix'],audit['configurations'],rules),
                formal_joins=audit['combinations'], configuration=audit['configurations'],
                cases=audit['interaction_review']['counts'], production_claim=False)


def render(view, evidence, floor, roster):
    rows, families, matrix = view['rules'], view['families'], view['matrix']
    tests = evidence['tests']
    project = evidence['projects']
    corpus = Counter(k.split('/')[0] for k,v in project.items() if v == 'verified')
    links = {name for row in rows.values() for name in row['tests']}
    replay = [g for row in rows.values() for g in row['replays'].values()]
    kinds = Counter(g['mode'] for g in replay)
    targets = sum(f['typed'] for f in families.values())
    exercised = sum(f['tested'] for f in families.values())
    closed = sum(f['proved'] for f in families.values())
    remaining = sum(f['open'] for f in families.values())
    complete = sum(bool(r['proved']) and not r['open'] for r in rows.values())
    partial = sum(bool(r['proved'] and r['open']) for r in rows.values())
    interactions_ = view['interactions']
    groups = view['contexts']
    explicit = [g for g in groups.values() if g['examples']]
    samples = sum(bool(row['sample']) for row in interactions_.values())

    def labels(values):
        return ', '.join(f'`{n}`' for n in sorted(values)) or 'none'

    def ratio(counts):
        return f"{counts.get('passed',0)}/{counts['total']}"

    def summary(ids):
        counts = totals(ids, tests)
        return f"{ratio(counts)} passed" + ''.join(f", {counts.get(k,0)} {k}" for k in OUTCOMES[1:])

    def command(name):
        c = matrix['commands'][name]
        return (f"{c['passed']}/{sum(c.values())} passed, {c['unsupported']} unsupported, {c['failed']} failed"
                + ''.join(f", {c[k]} {k}" for k in ('skipped','not-run') if c[k]))

    lines = [
        '# Step 2 verification coverage', '',
        f"{evidence['date']} UTC · `{evidence['matrix']['host']}` · [Reproduce and query](README.md) · "
        "[Machine evidence](baseline.json) · [Roadmap](../phase3/practical-roadmap.md)", '',
        '## How much is exercised?', '',
        f"* **{exercised}/{len(rows)} rules** have at least one passing linked test. "
        f"{len(families)} families, {len(links)} distinct linked methods. A method may test rejection or the model alone.",
        f"* **Native selection** — {summary(tests)}. This includes the release selection "
        f"({summary(floor['tests'])}). {len(roster['archived'])} historical Python tests excluded. "
        f"{len(tests)-len(links)} methods have no direct rule mapping in this measurement.",
        f"* **Scoped proofs** — {closed}/{closed+remaining} model obligations proved, {remaining} open. "
        f"Of {len(rows)} rules, {complete} have every listed obligation proved, {partial} have some proved "
        f"and {len(rows)-complete-partial} have none. "
        f"The Lean audit checked {evidence['kernel']['declarations']:,} theorem entries. "
        "The [conditional handoff](../phase3/conditional-step-b.md) still has its observer and 28 production proof slots open.",
        f"* **Translation checks** — {sum(g['status']=='passed' for g in replay)}/{len(replay)} obligation-to-replay links passed "
        f"through {len(set(g['test'] for g in replay))} distinct methods. "
        "Links by mode — " + ', '.join(f'{v} {k}' for k,v in sorted(kinds.items())) + '. '
        f"Typed output replay has a restricted domain for {targets} rules. The other {len(rows)-targets} are unsupported by that checker. "
        "A particular file needs its own successful replay.",
        f"* **Projects** — {sum(corpus.values())}/{len(project)} verified in the linked project model "
        f"({corpus['examples']} bundled, {corpus['local']} local), {list(project.values()).count('unsupported')} unsupported. "
        "Fresh and saved replays agree. These are separate from vet safety and typed file replay.", '',
        '## Where coverage is thin', '',
        '* Rules without a proved model obligation — ' + labels(k for k,r in rows.items() if not r['proved']) + '.',
        '* Rules without a reviewed joint exercise — ' + labels(k for k,r in rows.items() if not r['interactions']) + '.',
        '* Families without an obligation linked to replay — ' + labels(k for k,f in families.items() if not f['replay']) + '.',
        '* Families outside the dedicated command matrix — ' + labels(families.keys() - matrix['by_family'].keys()) + '.',
        '', '## Rule families', '',
        'Each ratio uses its own denominator. Tests count distinct methods in the family. '
        'Joint counts only the reviewed interactions below. Replay counts obligations with a linked test. '
        'Typed counts rules with some typed replay support. Proofs cover the scopes in the '
        '[rule table](../../docs/validation/translation-status.md). A dash means no assigned sample.', '',
        '| Family | Rules tested | Tests passed | Joint passed | Replay passed | Typed | Model proofs | Open |',
        '| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |',
    ]
    for key, f in families.items():
        n = len(f['rules'])
        rr = f['replay']
        lines.append(f"| {key} | {f['tested']}/{n} | {ratio(f['results'])} | "
                     f"{ratio(f['joint']) if f['joint']['total'] else '—'} | "
                     f"{str(rr['passed'])+'/'+str(sum(rr.values())) if rr else '—'} | "
                     f"{f['typed']}/{n} | {f['proved']}/{f['proved']+f['open']} | {f['open']} |")
    inventory = view['counts']
    lines += ['', '## Interactions', '',
        f"The register maps {inventory['grammar_forms']} grammar forms and {inventory['operators']} operators "
        f"to reviewed contexts. It records {inventory['occurrences']} form occurrences and "
        f"{inventory['projections']} context-to-rule links. These are inventory counts only.", '',
        f"Of {len(groups)} reviewed contexts, {sum(bool(g['restriction']) for g in groups.values())} carry restrictions. "
        f"{len(explicit)} have explicit joint samples here. {len(groups)-len(explicit)} have no explicit sample assigned. "
        "An assigned sample can address just part of a context. "
        f"Across {sum(view['cases'].values())} multi-rule language contexts the formal reader has "
        f"{view['cases']['shared']} shared citations, {view['cases']['separate']} separate sets and "
        f"{view['cases']['uncited']} with missing citations. Citations alone earn no joint test credit.", '',
        f"The {len(interactions_)} selected exercises include {samples} bounded generators "
        f"and touch {sum(bool(row['interactions']) for row in rows.values())}/{len(rows)} rules. "
        'Each status counts one test method. Sample sizes describe the inputs and must not be summed as tests. '
        'All seven full composition obligations remain open.', '',
        '| Area | Joint exercise | Context | Sample | Result |', '| --- | --- | --- | --- | --- |']
    for name, row in sorted(interactions_.items(), key=lambda item: item[1]['area']):
        file = row['test'].split('.')[1]
        lines.append(f"| {row['area']} | [{name}](../../tests/{file}.py) | `{row['context']}` | "
                     f"{row['sample'] or 'Regression'} | {tests[row['test']]} |")
    traces = matrix['traces']
    lines += ['', '## Operating modes', '',
        'The dedicated matrix crosses five profiles, four compile-time policies and two cache histories on this Mac. '
        f"It targets {len(matrix['by_rule'])} rules in {len(matrix['by_family'])} families. "
        'All other families lack a dedicated matrix sample. No configuration credit is inferred from the general suite.', '',
        f"* **Run** — {command('run')}. {traces['passed']:,}/{sum(traces.values())-traces['excluded']:,} "
        f"ordered value and trace observations matched. {traces['excluded']:,} additional inputs excluded because "
        'directly nesting a comprehension in a comprehension is outside the generator domain.',
        f"* **Build** — {command('build')}. The compiled binary must print 42 after callback evaluation in `#run`.",
        f"* **Vet** — {command('vet')}. {matrix['verdicts']['safe']} safe and {matrix['verdicts']['undetermined']} undetermined "
        'verdicts matched the owner fixture. Unchecked vet omits the optimizer flag. The release request tests its explicit rejection. '
        'An expected undetermined response earns CLI test credit only.', '',
        '| Profile | Policy | Run traces | Build | Vet |', '| --- | --- | ---: | --- | --- |']
    config = view['configuration']
    per_row = len(modes.programs()[1])*len(modes.HISTORIES)
    for profile in config['profiles']:
        for policy in config['modes']:
            def states(cmd):
                names = [f'{cmd}/{profile}/{policy}/{h}' for h in modes.HISTORIES]
                return [evidence['matrix']['cells'][k] for k in names]
            def values(cmd):
                return ' / '.join(r.get('verdict',r['status']) if r['status']=='passed' else r['status']
                                  for r in states(cmd))
            count = sum(matrix['by_rule']['eval-order'][f'run/{profile}/{policy}/{h}']['passed']
                        for h in modes.HISTORIES)
            lines.append(f'| {profile} | {policy} | {count}/{per_row} | {values("build")} | {values("vet")} |')
    pairs = sum(matrix['histories'].values(),Counter())
    lines += ['', 'Each row includes cold then warm. Cold starts with a fresh Thor cache directory. Warm repeats the request there. '
              f"Warm invocations recorded more syntax hits in {pairs['more_hits']}/{pairs['pairs']} successful pairs. "
              'A cold command can reuse syntax internally. The histories do not imply all caches missed or hit. '
              'The unsupported vet requests stop before compilation.', '',
              'Profile flags in addition to the policy and history settings', '']
    lines += [f"* `{k}` — " + (' '.join(f"`{v}`" for v in vals) or 'defaults')
              for k,vals in config['profiles'].items()]
    lines += ['',
              'Unrun target configurations — ' + ', '.join(matrix['unrun_targets']) + '.', '',
              '## Lean model comparisons', '']
    lines += ['* ' + s for s in evidence['kernel']['comparisons']]
    lines += ['', '## Project replays', '',
              'Each project counts once. Both checks must agree on its status. '
              'An unsupported result identifies the first limit encountered in project replay. '
              'It says nothing about whether the application builds or passes vet.', '']
    for kind in ('examples','local'):
        only = {k:v for k,v in project.items() if k.startswith(kind+'/')}
        lines += [f"* **{kind}** — {corpus[kind]}/{len(only)} verified. "
                  + labels(k.split('/')[1] for k,v in only.items() if v=='verified') + '.']
    lines += ['', '| Unsupported project | First limit |', '| --- | --- |']
    for name, reasons in sorted(evidence['unsupported'].items()):
        detail = reasons['linked']
        if detail != reasons['saved']:
            detail += ' / saved replay — ' + reasons['saved']
        lines.append(f"| `{name}` | " + detail.replace('|',r'\|').replace('\n',' ') + ' |')
    if evidence['first_attempt']:
        first = evidence['first_attempt']
        lines += ['', '## Repeated checks', '',
                  f"Repeated {len(first)} methods across the affected modules on the same compiler. "
                  'Counts above use the latest outcome once per method. Changed or initially unsuccessful results follow.', '']
        lines += [f'* `{t}` — {v} → {tests[t]}' for t,v in sorted(first.items()) if v!='passed' or v!=tests[t]]
    excluded = [f'* `{t}` — {status}' for t,status in sorted(tests.items()) if status != 'passed']
    excluded += [f"* `{r['test']}` — archived" for r in roster['archived']]
    if excluded:
        lines += ['', '## Unsuccessful and excluded methods', '', *excluded]
    return '\n'.join(lines)+'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['capture','check','show'])
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--rerun', type=Path, help='explicit complete repeat of the modules with failed tests')
    parser.add_argument('--local-projects', type=Path)
    parser.add_argument('--output', type=Path, default=HERE)
    parser.add_argument('--key', help='show one rule, family, interaction or context')
    args = parser.parse_args()
    report = gate.inventory()
    audit = definition_audit.audit(report)
    floor = gate.reviewed(report, gate.projects())
    roster = batch.lists(floor)
    catalog = interactions.catalogue(audit, roster['selected'])
    pins = inputs(floor, catalog, roster, report)
    path = args.output/'baseline.json'
    if args.action == 'capture':
        if not args.raw or not args.local_projects:
            parser.error('capture requires --raw and --local-projects')
        evidence = capture(args.raw, args.local_projects, report, floor, roster, pins, args.rerun)
    else:
        if args.rerun:
            parser.error('--rerun only applies to capture')
        evidence = gate.load(path)
    require(evidence['schema'] == 1 and evidence['inputs'] == pins, 'stale evidence, remeasure')
    require(evidence['projects'] == floor['projects'], 'project coverage changed, review the floor')
    exact(evidence['unsupported'], [k for k,v in floor['projects'].items() if v=='unsupported'],
          'unsupported project')
    for reasons in evidence['unsupported'].values():
        require(reasons.keys()=={'linked','saved'} and all(v.strip() for v in reasons.values()),
                'missing project exclusion reason')
    require(evidence['kernel']['signatures'] == gate.fingerprint(gate.load(check_vet_proof.correspondence.SIGNATURES))
            and evidence['kernel']['declarations'] == len(report['theorems']), 'stale proof inventory')
    exact(evidence['tests'], roster['selected'], 'selected tests')
    require(set(evidence['tests'].values()) <= set(OUTCOMES), 'unknown method status')
    first = evidence['first_attempt']
    if first:
        modules = {n.split('.')[1] for n,v in first.items() if v=='failed'}
        exact(first, [n for n in roster['selected'] if n.split('.')[1] in modules], 'repeated module')
        require(set(first.values()) <= set(OUTCOMES), 'bad first attempt')
    comparisons(evidence['kernel']['comparisons'])
    view = coverage(report,audit,catalog,evidence)
    summary = dict(families=view['families'], matrix=view['matrix']['commands'],
                   traces=view['matrix']['traces'], production_claim=False)
    if args.action != 'capture':
        require(evidence['summary'] == summary, 'stale summary')
    if args.action == 'show':
        view.update(tests=evidence['tests'], projects=evidence['projects'], unsupported=evidence['unsupported'])
        if args.key:
            for section in ('rules','families','interactions','contexts'):
                if args.key in view[section]:
                    record = view[section][args.key]
                    cells = view['matrix'].get({'rules':'by_rule','families':'by_family'}.get(section,''), {})
                    if section == 'rules':
                        record = dict(record,tests={n:evidence['tests'][n] for n in record['tests']})
                    view = dict(section=section, record=record, matrix=cells.get(args.key,{}))
                    break
            else:
                parser.error('unknown key '+args.key)
        print(json.dumps(view,indent=2,ensure_ascii=False))
        return
    text = render(view,evidence,floor,roster)
    doc = args.output/'baseline.md'
    if args.action == 'capture':
        args.output.mkdir(parents=True, exist_ok=True)
        gate.save(path,dict(evidence,summary=summary))
        doc.write_text(text)
    require(doc.read_text() == text, 'stale displayed baseline')
    print('Native outcomes',dict(Counter(evidence['tests'].values())))
    print('CLI matrix',view['matrix']['commands'])
    if any(v != 'passed' for v in evidence['tests'].values()) or any(
            r['status'] not in ('passed','unsupported') for r in evidence['matrix']['cells'].values()):
        raise SystemExit('Review non-passing cases above')


if __name__ == '__main__':
    main()
