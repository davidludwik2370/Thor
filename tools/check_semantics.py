#!/usr/bin/env python3
"""Check the Thor rule inventory and refresh the readable edition.

Definitions and theorem names are checked by check_vet_proof.py in the Lean
environment itself. Discovery here checks test identity, never test success.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / 'docs/semantics.json'
DOC = ROOT / 'docs/language-rules.md'
MARKER = '<!-- Generated from semantics.json by tools/check_semantics.py -->'
IDENT = r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)+'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    data = {}
    for name, value in pairs:
        require(name not in data, f'duplicate JSON field {name}')
        data[name] = value
    return data


def read():
    packet = json.loads(INDEX.read_text(encoding='utf-8'), object_pairs_hook=unique)
    require(set(packet) == {'schema', 'rules'} and type(packet['schema']) is int
            and packet['schema'] == 2, 'unknown inventory schema')
    return packet['rules']


def native_tests():
    result = subprocess.check_output([sys.executable, str(ROOT/'tools/test_compiler.py'), '--list'],
                                     cwd=ROOT)
    return set(json.loads(result)['selected'])


# The cross-cutting obligations have no separate tour entry. Deleting one
# requires a deliberate change to this list as well as the inventory.
CORE = frozenset("""
program-selection program-odin program-migration names-scope names-location
eval-order eval-choice eval-exit eval-defer eval-trap storage-generation
storage-access storage-clean vet-verdict vet-edit tool-errors
contract-check contract-guard contract-worker contract-shared
emit-resources emit-private emit-conversion emit-assignment emit-readonly
emit-policy emit-sdk emit-tracing emit-certificate
""".split())


def check(rules, tests, readme):
    tour = readme.split('## Thor extensions\n', 1)[-1].split('## Reading the examples\n', 1)[0]
    features = set(re.findall(r'^- \[.*?\]\(#([^)]+)\)', tour, re.M))
    clauses = set(re.findall(r'^\| `\.(\w+)', readme.split('#### Clause reference', 1)[-1]
                              .split('**Conditional transfer.', 1)[0], re.M))
    require('## Thor extensions\n' in readme and '## Reading the examples\n' in readme and
            '#### Clause reference' in readme, 'missing README headings')
    require(features and clauses, 'missing feature or clause index')
    seen, covered = set(), set()
    for rule in rules:
        key = rule['id']
        require(re.fullmatch('[a-z]+(?:-[a-z]+)+', key) and key not in seen, f'invalid or repeated ID {key}')
        seen.add(key)
        require(set(rule) <= {'id','section','rule','feature','tests','bounded','lean','kind','open','reject'}, f'{key}: unknown field')
        require(rule.get('kind') in {'project','lowering','control','resolution','storage','phase',
                                     'static','library','tool','edit'}, f'{key}: missing rule classification')
        require(isinstance(rule.get('reject'), str) and rule['reject'].strip()
                and rule['reject'] != rule['rule'], f'{key}: missing rejection condition')
        todo = rule.get('open')
        require(isinstance(todo, dict) and
                all(re.fullmatch(r'[a-z]+(?:-[a-z]+)*', name) for name in todo) and
                all(isinstance(t, str) and t.strip() for t in todo.values()) and
                len(set(todo.values())) == len(todo), f'{key}: missing or duplicate open obligations')
        require(rule['section'].strip() and rule['rule'].strip(), f'{key}: empty rule')
        for link in re.findall(r'\]\(([^)#]+)', rule['rule']):
            require((DOC.parent/link).is_file(), f'{key}: broken link {link}')
        if 'feature' in rule:
            covered.add(rule['feature'])
        refs = rule['tests']
        require(isinstance(refs, list) and refs and len(set(refs)) == len(refs), f'{key}: invalid test list')
        require(set(refs) <= tests, f'{key}: unknown native tests {sorted(set(refs) - tests)}')
        if 'bounded' in rule:
            finite = rule['bounded']
            require(set(finite) == {'domain', 'tests'} and finite['domain'].strip() and
                    finite['tests'] and set(finite['tests']) <= set(refs),
                    f'{key}: finite check requires a domain and linked cases')
        obligations = set(todo)
        for model in rule.get('lean', []):
            require(set(model) <= {'definition','claims','scope','validation','obligation','composition'},
                    f'{key}: unknown evidence')
            label = model.get('obligation', '')
            require(re.fullmatch(r'[a-z]+(?:-[a-z]+)*', label) and label not in obligations,
                    f'{key}: missing or repeated obligation {label}')
            obligations.add(label)
            require(re.fullmatch(IDENT, model['definition']) and model['scope'].strip(), f'{key}: unscoped model')
            require(isinstance(model['claims'], list) and len(set(model['claims'])) == len(model['claims']) and
                    all(re.fullmatch(IDENT, n) for n in model['claims']), f'{key}: invalid theorem names')
            if 'validation' in model:
                v = model['validation']
                require(set(v) == {'mode', 'test'} and model['claims'] and v['mode'] in ('source','odin','program','project') and v['test'] in refs,
                        f'{key}: replay needs both a theorem and a matching test')
            if 'composition' in model:
                names = model['composition']
                require(isinstance(names, list) and names and len(set(names)) == len(names)
                        and set(names) <= set(model['claims']), f'{key}: unlinked composition claim')
        # A goal can move from open work to evidence without changing its ID.
        # The review manifest separately pins the full set, including splits.
        require({'extent', 'interaction'} <= obligations, f'{key}: missing extent or interaction review')
    require(CORE <= seen, f'missing core rules {sorted(CORE - seen)}')
    require(features == covered, f'feature coverage mismatch {sorted(features ^ covered)}')
    for clause in clauses:
        key = 'contract-' + clause.replace('_', '-')
        require(any(r['id'] == key and '.'+clause in r['rule'] for r in rules),
                f'missing ownership clause {clause}')


def lean_names(rules):
    evidence = [e for r in rules for e in r.get('lean', [])]
    definitions = sorted({e['definition'] for e in evidence})
    claims = sorted({c for e in evidence for c in e['claims']})
    require(all(re.fullmatch(IDENT, n) for n in definitions + claims), 'invalid Lean inventory name')
    return definitions, claims


def render(rules, template):
    require(template.count(MARKER) == 1, 'missing or repeated rule marker')
    lines = [template.split(MARKER)[0].rstrip(), '', MARKER, '']
    section = None
    for rule in rules:
        if section != rule['section']:
            section = rule['section']
            lines += ['## ' + section, '']
        key = rule['id']
        links = []
        if 'feature' in rule:
            links.append(f"[Example](../README.md#{rule['feature']})")
        files = dict.fromkeys(t.split('.')[1] for t in rule['tests'])
        links.extend(f'[{mod[5:]}](../tests/{mod}.py)' for mod in files)
        lines += ['### ' + key, '', rule['rule'], '', '**Reject the derivation if**  ' + rule['reject'][0].lower() + rule['reject'][1:] + '.', '', ' · '.join(links), '']
        if 'bounded' in rule:
            lines += ['**Finite check**  ' + rule['bounded']['domain'], '']
        for e in rule.get('lean', []):
            tag = {'source':'Source replay', 'odin':'Odin replay', 'program':'Whole-program replay', 'project':'Project replay'}.get(
                e.get('validation', {}).get('mode'), 'Model theorem' if e['claims'] else 'Model only')
            names = ' · '.join('`'+n+'`' for n in [e['definition'], *e['claims']])
            lines += [f"**{tag}** (`{key}/{e['obligation']}`)  {e['scope']} {names}", '']
        lines += ['**Open obligations**', '']
        lines.extend(f'- `{key}/{part}` {text}.' for part, text in rule['open'].items())
        lines.append('')
    return '\n'.join(lines)


def assignments(rules, roadmap=None):
    """Stage 1 covers everything, stage 11 is a separate delivery decision."""
    if roadmap is None:
        roadmap = (ROOT/'docs/validation/translation-completion.md').read_text(encoding='utf-8')
    headers = list(re.finditer(r'(?m)^### (\d+)\. |^## Companion work and release checks$', roadmap))
    ids = [int(h[1]) if h[1] else 'companion' for h in headers]
    require(ids == [*range(1, 12), 'companion'], 'expected stages 1 through 11 and companion work')
    result = {}
    for i, (header, stage) in enumerate(zip(headers, ids)):
        stop = headers[i+1].start() if i+1 < len(headers) else len(roadmap)
        groups = [part for part in roadmap[header.end():stop].split('\n\n') if part.startswith('This covers ')]
        require(len(groups) == int(stage not in (1, 11)), f'stage {stage}: unexpected assignment blocks')
        for group in groups:
            for name in re.findall(r'`([a-z][-a-z]+)`', group):
                require(name not in result, f'{name}: duplicate roadmap assignment')
                result[name] = stage
    require(set(result) == {r['id'] for r in rules}, 'missing or unknown roadmap assignment')
    return result


def main():
    if __package__:
        from . import translation_coverage as coverage, translation_boundary as boundary
        from . import translation_extensions as extensions
        from . import translation_correspondence as correspondence, translation_steps as steps, translation_post as post
    else:
        import translation_coverage as coverage
        import translation_boundary as boundary
        import translation_extensions as extensions
        import translation_correspondence as correspondence, translation_steps as steps, translation_post as post
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='refresh readable inventories without accepting source changes')
    parser.add_argument('--json', action='store_true', help='print the full cross-reference as JSON')
    parser.add_argument('--rule', help='print the evidence, open work and source locations of one rule')
    parser.add_argument('--run', action='store_true', help='run all referenced native tests, requiring no skips')
    opts = parser.parse_args()
    if opts.run and (opts.rule or opts.json):
        parser.error('--run always runs the full inventory and cannot be combined with --rule or --json')
    rules = read()
    check(rules, native_tests(), (ROOT/'README.md').read_text(encoding='utf-8'))
    review = coverage.load_review()
    report = coverage.inventory(rules, review=review)
    by_id = report['rules']
    for key, stage in assignments(rules).items():
        by_id[key]['stage'] = stage
    report['counts'] = coverage.counts(by_id.values())
    report['connections'] = coverage.connections(by_id.values())
    boundary.attach(report, rules, review)
    extensions.attach(report)
    correspondence.attach(report, review)
    report['composition_work'] = steps.ledger(report)
    report['post_composition'] = post.inventory(report)
    post_doc = post.render(report['post_composition'])
    plan = steps.DOC.read_text(encoding='utf8')
    revised = steps.render(report['composition_work'], plan)
    if opts.rule and opts.rule not in by_id:
        parser.error(f'unknown rule {opts.rule}')
    old = DOC.read_text(encoding='utf-8')
    new = render(rules, old)
    summary = coverage.render(report)
    previous = boundary.DOC.read_text(encoding='utf-8')
    ledger = boundary.render(report, previous)
    prior = extensions.DOC.read_text(encoding='utf-8')
    operations = extensions.render(report, prior)
    before = correspondence.DOC.read_text(encoding='utf8')
    requirements = correspondence.render(report, before)
    if opts.write:
        DOC.write_text(new, encoding='utf-8')
        coverage.SUMMARY.write_text(summary, encoding='utf-8')
        boundary.DOC.write_text(ledger, encoding='utf-8')
        extensions.DOC.write_text(operations, encoding='utf-8')
        correspondence.DOC.write_text(requirements, encoding='utf-8')
        post.DOC.write_text(post_doc, encoding='utf8')
        steps.DOC.write_text(revised, encoding="utf-8")
    require(post.DOC.is_file() and post.DOC.read_text(encoding='utf8') == post_doc,
            'outdated translation-post.md, run tools/check_semantics.py --write')
    require(opts.write or plan == revised,
            "outdated translation-813.md, run tools/check_semantics.py --write")
    require(opts.write or new == old, 'outdated language-rules.md, run tools/check_semantics.py --write')
    require(coverage.SUMMARY.read_text(encoding='utf-8') == summary,
            'outdated translation-coverage.md, run tools/check_semantics.py --write')
    require(opts.write or previous == ledger,
            'outdated translation-boundary.md, run tools/check_semantics.py --write')
    require(opts.write or prior == operations,
            'outdated translation-extensions.md, run tools/check_semantics.py --write')
    require(opts.write or before == requirements,
            'outdated translation-correspondence.md, run tools/check_semantics.py --write')
    if opts.rule:
        by_id[opts.rule]['post_composition'] = {
            tag: row for tag, row in report['post_composition']['obligations'].items()
            if tag.startswith(opts.rule+'/')}
    if opts.rule or opts.json:
        print(json.dumps(by_id[opts.rule] if opts.rule else report, ensure_ascii=False, indent=2))
        return
    cases = sorted({t for r in rules for t in r['tests']})
    print(f'{len(rules)} rules, {len(cases)} linked tests. Run tools/check_vet_proof.py for Lean checks.')
    print('Scoped obligations:', report['counts'])
    print('Typed boundary:', len(report['boundary']['assumptions']), 'assumptions,',
          report['boundary']['case_count'], 'case contracts (review only).')
    links = report['correspondence']
    print('Production review:', len(links['facts']), 'requirements,', len(links['modules']),
          'modules,', len(links['sites']), 'sites (review only).')
    if opts.run:
        import tempfile
        with tempfile.TemporaryDirectory(prefix='thor-rules-') as tmp:
            output = Path(tmp)/'results.json'
            pattern = '^(?:' + '|'.join(map(re.escape, cases)) + ')$'
            subprocess.run([sys.executable, str(ROOT/'tools/test_compiler.py'), '--match', pattern,
                            '--output', str(output)], cwd=ROOT, check=True)
            report = json.loads(output.read_text(encoding='utf-8'))
            require(report['success'] and not report['skipped'] and
                    report['tests'] == len(cases) and sorted(report['selected']) == cases,
                    'incomplete test run, check required dependencies including Lean')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, ValueError, TypeError) as error:
        sys.exit(f'Language inventory error: {error}')
