"""Cross-check live and saved translations of the fixed Stage 4 sources."""
import argparse
from dataclasses import replace
from itertools import combinations
from pathlib import Path
import platform
import re
import subprocess
from tempfile import TemporaryDirectory

from tools import translation_project as project
from tools import translation_gate as gate, translation_matrix as matrix, verify_translation as verifier
from .independent_cases import AREAS
from .indexing_cases import CASES, SURVEY, fixture, index_sites, sites

require = gate.require
COMPILER = gate.ROOT / gate.COMPILER
MODES = {'linked': 'ThorLink.project', 'saved': 'ThorCertificate.preserve'}


def inventory():
    catalog = gate.load(gate.ROOT / 'docs/semantics.json')['rules']
    return {r['id']: gate.fingerprint(r) for r in catalog}


def digest_files(case):
    return {k: gate.digest(v.encode()) for k, v in case.sources().items()}


def observation(row):
    # Compact only after replay. Keep every group role, the checked input
    # and output identities, and the separate status of library assumptions.
    record = {k: row[k] for k in ('status', 'scope', 'detail', 'checks', 'hits')}
    if 'theorem' in row:
        record['theorem'] = row['theorem']
    if row['status'] != 'verified':
        # The saved reader may already have opened a certificate. Only
        # publish its replay evidence after the whole project succeeds.
        return record
    files = {}
    for name, file in row['files'].items():
        groups = file['accounting']
        files[name] = dict(source=file['source_sha256'], target=file['odin_sha256'],
                           families=file['families'], ledger=gate.fingerprint(groups),
                           roles=[g['role'] for g in groups['target']])
    interfaces = row['interfaces']
    record.update(files=files, resolution=row['resolution'], boundary=interfaces['boundary'],
                  interfaces=interfaces['evidence_sha256'], bindings=interfaces['bindings'])
    if 'certificate' in row:
        record['certificate'] = {k: row['certificate'][k] for k in ('sha256', 'schema', 'steps', 'profile')}
    return record


def check_case(case, rows):
    require(set(rows) == set(MODES), f'{case.name}: incomplete replay')
    for mode, row in rows.items():
        tag = f'{case.name} {mode}'
        require(row['scope'] == ('project' if mode == 'linked' else 'certificate'), tag + ': wrong scope')
        if case.outside:
            # Ignore only a temporary directory and the paired reader prefix.
            # A later occurrence of the expected text must not mask a different stop.
            detail = row['detail'].removeprefix('unresolved paired analysis: ')
            # Permit parentheses in the checkout path, but never swallow an
            # earlier source location before another copy of the message.
            detail = re.sub(r'^(?:[A-Za-z]:)?[/\\][^:\r\n]*[/\\](?=main\.thor\()', '', detail)
            require(row['status'] == 'unsupported' and detail == case.outside
                    and 'theorem' not in row and 'certificate' not in row,
                    tag + ': review changed boundary ' + row['detail'])
            continue
        require(row['status'] == 'verified' and row.get('theorem') == MODES[mode]
                and all(type(row[k]) is int and row[k] >= 0 for k in ('checks', 'hits'))
                and row['checks'] + row['hits'] > 0, tag + ': ' + row['detail'])
        if mode == 'saved':
            cert = row['certificate']
            require(type(cert['steps']) is int and cert['steps'] > 0 and cert['schema'] == 'thor-control-v1'
                    and cert['profile'] == 'checked' and re.fullmatch('[0-9a-f]{64}', cert['sha256']),
                    tag + ': saved witness missing')
        files = row['files']
        require({k: v['source'] for k, v in files.items()} == digest_files(case), tag + ': source drift')
        require(all(re.fullmatch('[0-9a-f]{64}', f[k]) for f in files.values() for k in ('target', 'ledger')),
                tag + ': incomplete output')
        resolution = row['resolution']
        require(resolution['status'] == 'checked' and files.keys() == resolution['files'].keys(),
                tag + ': unresolved names or types')
        main = resolution['files']['main.thor']
        for key, expected in index_sites(case).items():
            require(type(main.get(key)) is int and main[key] == expected,
                    tag + f': expected {expected} {key}')
        if 'index-call' in case.families.split():
            order = main.get('index_schedule')
            require(case.schedule and order == list(case.schedule),
                    tag + ': missing or changed index evaluation schedule')
            calls = sum(event.endswith('()') for event in case.schedule)
            require(type(main.get('calls')) is int and main['calls'] >= calls,
                    tag + ': missing scheduled calls')
        if 'generic' in case.areas.split():
            require(any(type(x.get('calls')) is int and x['calls'] > 0 for x in resolution['files'].values()),
                    tag + ': no typed call')
        if 'instance-read' in case.families.split():
            reads = resolution['files']['main.thor'].get('read_instances')
            expected = [[list(site) for site in call] for call in case.reads]
            require(expected and len(expected) == len(case.lengths) and reads == expected
                    and all(call and all(type(n) is int for n, _ in call) for call in reads),
                    tag + ': missing or changed specialized read')
        if case.lengths:
            observed = resolution['files']['main.thor'].get('extent_instances')
            require(observed == [list(row) for row in case.lengths] and
                    all(type(n) is int for values in observed for n in values),
                    tag + ': incorrect per-call array lengths')
        for family, count in (('aggregate-literal', 'initializers'), ('iteration', 'iteration_binders'),
                              ('read-path', 'indices'), ('indexed-slice', 'sections'),
                              ('indexed-write', 'indexed_stores'), ('computed-length', 'extents'),
                              ('symbolic-length', 'extents')):
            for name, file in files.items():
                if family in file['families']:
                    n = resolution['files'][name].get(count)
                    require(type(n) is int and n > 0, tag + ': missing ' + count)
        if case.lengths:
            # Repeated calls can reuse declaration sites. One call cannot
            # have more length columns than there are sites in the project.
            sites = [file.get('extents', 0) for file in resolution['files'].values()]
            require(all(type(n) is int and n >= 0 for n in sites)
                    and max(map(len, case.lengths)) <= sum(sites), tag + ': missing length sites')
        for what in ('families', 'roles'):
            actual = {val for file in files.values() for val in file[what]}
            missing = set(getattr(case, what).split()) - actual
            require(not missing, f'{tag}: missing {what} {sorted(missing)}')
        require(row['boundary'] == 'trusted-implementations' and re.fullmatch('[0-9a-f]{64}', row['interfaces']),
                tag + ': interface boundary')
        for key in case.external.split():
            binding = row['bindings'].get(key, {})
            require(key in resolution['external'] and binding.get('status') == 'trusted'
                    and binding.get('package') == key.partition('::')[0] and binding.get('contract'),
                    tag + ': missing external contract ' + key)
    if not case.outside:
        for key in ('files', 'resolution', 'interfaces', 'bindings'):
            require(rows['linked'][key] == rows['saved'][key], f'{case.name}: saved {key} differs')


def changed_outputs(case, path, original, session):
    """Require kernel rejection of the modified bundle, never a parser error."""
    if not case.changes:
        return {}
    unit = project.collect(COMPILER, path, verifier.Unit)
    for key, evidence in original['files'].items():
        require(unit.evidence[key]['odin_sha256'] == evidence['target'], 'mutation baseline changed')
    key = 'main.thor'
    raw = unit.pairs[key][-1]
    plan = unit.plans[key]
    results, checks = {}, []
    for i, (label, before, after) in enumerate(case.changes):
        require(raw.count(before) == 1 and before != after, f'{label}: expected one edit site')
        candidate = raw.replace(before, after)
        target = project.canon(candidate, True, expanded=plan.expanded)
        require([w.text for w in target] != [w.text for w in plan.target], f'{label}: token-neutral edit')
        altered = replace(unit, plans={**unit.plans, key: replace(plan, target=target)})
        checks.append(f'namespace Mutation{i}\n' + altered.code(negative=True) + f'end Mutation{i}\n')
        results[label] = dict(change=gate.fingerprint([before, after]), original=project.sha(raw),
                              modified=project.sha(candidate), claim='¬ ThorLink.Linked')
    session.script.write_text(project.HEADER + ''.join(checks), encoding='utf8')
    session(str(session.script))
    unit.snapshot.check()
    return results


def local_sites(session=None):
    """With a session, require actual extraction and one kernel replay of all sites."""
    records, pairs = [], []
    for name, form, source, expected in sites():
        if session is not None:
            with TemporaryDirectory(prefix='thor-sites-') as tmp:
                entry = Path(tmp).resolve()/'main.thor'
                entry.write_bytes(source.encode())
                unit = verifier.extract(COMPILER, entry)
                group = unit.read()
                require(unit.raw == source and [p.rule for p in group] == expected,
                        f'{name} {form}: changed local sites')
                pairs.extend(group)
        records.append(dict(name=name, form=form, source=gate.digest(source.encode()), rules=expected))
    if session is not None:
        session.script.write_text(verifier.replay_script(pairs), encoding='utf8')
        session(str(session.script))
    return records


def survey_coverage(rows):
    by_name = {row['name']: row for row in rows}
    result = {}
    for key, old in SURVEY.items():
        name = fixture(key)
        row = by_name.get(name)
        require(row and row['inputs'] == {'main.thor': gate.digest(old['source'].encode())},
                key + ': wrong survey source')
        current = row['replays']['linked']['status']
        require((current == 'verified') == bool(row['rejected']), key + ': survey control gap')
        require(old['status'] != 'verified' or current == 'verified', key + ': lost baseline success')
        if old['status'] == 'verified':
            actual = row['replays']['linked']['files']['main.thor']['families']
            require(set(old['families']) <= set(actual), key + ': lost baseline families')
        result[key] = dict(fixture=name, before=old['status'], now=current, rejected=len(row['rejected']))
    return result


def coverage(rows):
    # Keep a denominator even for rules with no fixtures in this panel.
    rules = inventory()
    index = {k: {'exercised': [], 'unsupported': []} for k in rules}
    areas = {k: [] for k in AREAS}
    joint = {}
    changes = 0
    require(len(rows) == len(CASES) and len({c.name for c in CASES}) == len(rows), 'incomplete case list')
    for case, data in zip(CASES, rows):
        require(data['name'] == case.name and data['inputs'] == digest_files(case), 'case identity drift')
        require(data.get('compiler_check') == 'accepted', case.name + ': missing source check')
        check_case(case, data['replays'])
        require(data['areas'] == case.areas.split() and data['rules'] == case.rules.split(),
                case.name + ': mislabeled combination')
        controls = data['rejected']
        require(len(controls) == len(case.changes) and controls.keys() == {x[0] for x in case.changes},
                case.name + ': missing controls')
        modified = set()
        for name, old, new in case.changes:
            item = controls.get(name, {})
            baseline = data['replays']['linked']['files']['main.thor']['target']
            require(item.get('change') == gate.fingerprint([old, new]) and item.get('original') == baseline
                    and item.get('claim') == '¬ ThorLink.Linked' and item.get('modified') != baseline
                    and re.fullmatch('[0-9a-f]{64}', item.get('modified', '')),
                    case.name + ': missing rejection ' + name)
            require(item['modified'] not in modified, case.name + ': repeated changed output')
            modified.add(item['modified'])
        changes += len(controls)
        facets = set(case.areas.split())
        require(facets and facets <= areas.keys(), case.name + ': unknown area')
        ids = set(case.rules.split())
        require(ids and ids <= rules.keys(), case.name + ': unknown rule')
        for name in ids:
            index[name]['unsupported' if case.outside else 'exercised'].append(case.name)
        if case.outside:
            continue
        for area in facets:
            areas[area].append(case.name)
        # Count only co-occurrence in one verified program, never a product
        # of marginal counts. Keep whole-case sets as well as rule pairs.
        for pair in combinations(sorted(ids), 2):
            joint.setdefault(' + '.join(pair), []).append(case.name)
    pairs = {' + '.join(p): sorted(set(areas[p[0]]) & set(areas[p[1]])) for p in combinations(AREAS, 2)}
    require(all(pairs.values()), 'missing area combinations')
    return dict(rules=index, rule_pairs=joint, areas=areas, area_pairs=pairs, rejected=changes,
                survey=survey_coverage(rows))


def audit(report, compiler):
    require(report['schema'] == 2 and report['compiler'] == compiler and report['inventory'] == inventory(),
            'stale compiler or rule inventory')
    require(report['plan'] == gate.fingerprint([vars(c) for c in CASES]), 'changed translation fixtures')
    require(report.get('local_sites') == local_sites(), 'incomplete local indexing evidence')
    result = coverage(report['cases'])
    require(result == report['coverage'], 'translation coverage differs from evidence')
    return dict(verified=sum(not c.outside for c in CASES), unsupported=sum(bool(c.outside) for c in CASES),
                rejected=result['rejected'], rules=sum(bool(r['exercised']) for r in result['rules'].values()),
                total_rules=len(result['rules']), rule_pairs=len(result['rule_pairs']),
                area_pairs=len(result['area_pairs']), local_pairs=sum(len(s['rules']) for s in report['local_sites']),
                survey_verified=sum(s['now'] == 'verified' for s in result['survey'].values()),
                survey_total=len(result['survey']))


def run(output):
    data = dict(schema=2, compiler=gate.digest(COMPILER.read_bytes()), inventory=inventory(),
                plan=gate.fingerprint([vars(c) for c in CASES]), cases=[])
    output.parent.mkdir(parents=True, exist_ok=True)
    require(not output.exists(), f'report path already exists: {output}')
    gate.save(output, data)
    # Match the linked reader's macOS preflight scheduling. Leave the
    # emission and certificate commands unchanged.
    scheduling = ['-thread-count:1'] if platform.system() == 'Darwin' else []
    with verifier.kernel(verifier.PROJECT_MODELS) as engine:
        session = matrix.Replay(engine)
        data['local_sites'] = local_sites(session)
        gate.save(output, data)
        for case in CASES:
            with TemporaryDirectory(prefix='thor-stage4-') as base:
                root = Path(base).resolve()
                path = root/'app'
                for name, source in case.sources().items():
                    dest = path/name
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.write_bytes(source.encode())
                row = dict(name=case.name, inputs=digest_files(case), areas=case.areas.split(),
                           rules=case.rules.split(), replays={}, rejected={})
                data['cases'].append(row)
                # Even the unsupported inputs must remain legal language
                # examples. This is a prerequisite, never evidence of linkage.
                result = subprocess.run([COMPILER, 'check', path, *scheduling], cwd=path, capture_output=True,
                                        text=True, timeout=120)
                if result.returncode:
                    row['compiler_check'] = dict(exit=result.returncode, stdout=result.stdout, stderr=result.stderr)
                    gate.save(output, data)
                    raise ValueError(f'{case.name}: input no longer checks, see {output}')
                row['compiler_check'] = 'accepted'
                for mode in MODES:
                    result = matrix.one(session, COMPILER, path, 'normal', certificates=mode == 'saved')
                    row['replays'][mode] = observation(result)
                    gate.save(output, data)
                check_case(case, row['replays'])
                row['rejected'] = changed_outputs(case, path, row['replays']['linked'], session)
                print(case.name, row['replays']['linked']['status'], len(row['rejected']), flush=True)
                gate.save(output, data)
    data['coverage'] = coverage(data['cases'])
    audit(data, gate.digest(COMPILER.read_bytes()))
    gate.save(output, data)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('run', 'check'))
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.action == 'run':
        run(args.output)
    print(audit(gate.load(args.output), gate.digest(COMPILER.read_bytes())))
