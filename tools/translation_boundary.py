"""Core 1. Cross-reference the trust boundary without awarding proof credit."""
from collections import Counter
from copy import deepcopy
import json
import re

if __package__:
    from . import check_semantics as spec
    from .scope_ast import catalog, checks
else:
    import check_semantics as spec
    from scope_ast import catalog, checks

ROOT = spec.ROOT
BASE = ROOT/'docs/validation'
LEDGER = BASE/'translation-boundary.json'
CASES = BASE/'translation-cases.json'
DOC = BASE/'translation-boundary.md'
MARKER = '<!-- Core 1 inventory from translation-boundary.json -->'
require = spec.require

# A missed assumption is not a retirement. Changing these classes needs an
# explicit review of the theorem and the caller-facing scope.
KINDS = {
    'specification': ('intent',),
    'external': ('logic', 'toolchain', 'platform', 'native'),
    'temporary': ('selection', 'syntax', 'binding', 'types', 'static', 'host', 'runtime',
                  'workers', 'dispatch', 'printing', 'cache', 'delivery'),
    'evidence': ('adapter', 'audit'),
}
ROLES = ('input', 'core', 'static', 'delivery', 'companion')
SPECIAL = {
    'boundary/native-asm': 'opaque', 'syntax/external': 'external-contract',
    'boundary/bad': 'rejection', 'effect/unclassified': 'unsupported',
    'boundary/tags': 'classify-first', 'invoke/publish': 'companion',
    'derive/encoding': 'check-representation',
}
FIELDS = {'Info': {'frame', 'metadata'}, 'Output': {'projection', 'positions', 'selection', 'separate'}}


def load(path):
    return json.loads(path.read_text(encoding='utf8'), object_pairs_hook=spec.unique)


def packet_fields(source, name):
    """Read the two simple Odin wire structs. Reject unfamiliar syntax."""
    bodies = re.findall(r'^' + name + r' :: struct \{\n(.*?)^\}', source, re.M | re.S)
    require(len(bodies) == 1, f'review native {name} record')
    result = []
    for line in bodies[0].splitlines():
        entry = re.fullmatch(r'\s*(\w+(?:,\s*\w+)*):\s+[^,{`]+(?:`[^`]+`)?\s*,', line)
        require(entry, f'review native {name} field {line!r}')
        result.extend(x.strip() for x in entry[1].split(','))
    return result


def partition(label, groups, expected):
    require(all(isinstance(v, list) and v and all(isinstance(x, str) for x in v)
                for v in groups.values()), f'{label}: missing assignments')
    actual = Counter(x for v in groups.values() for x in v)
    require(all(n == 1 for n in actual.values()) and actual == Counter(expected),
            f'{label}: missing, duplicate or unknown assignment {sorted(actual.keys() ^ set(expected))}')
    return {key: group for group, values in groups.items() for key in values}


def validate(ledger, cases, rules, review, source):
    require(set(ledger) == {'schema','assumptions','origins','fields','roles','surfaces'} and
            type(ledger['schema']) is int and ledger['schema'] == 1, 'unexpected trust ledger schema')
    registry = ledger['assumptions']
    kinds = {key:k for k,ids in KINDS.items() for key in ids}
    require(kinds.keys() == registry.keys(), 'unreviewed or missing assumption')
    for key, row in registry.items():
        require(set(row) == {'kind','claim','review','retire'} and row['kind'] == kinds[key]
                and all(isinstance(t, str) and t.strip() for t in row.values())
                and len(set(row.values())) == len(row), f'{key}: invalid assumption or retirement')
    require(type(cases['schema']) is int and cases['schema'] == 2 and
            cases['assumptions'] == [list(a) for a in catalog.ASSUMPTIONS],
            'stale scope assumptions')
    for group, expected in [('origins', {a[0] for a in cases['assumptions']}),
                            ('surfaces', set(review['groups']))]:
        rows = ledger[group]
        require(set(rows) == expected, f'{group}: missing or extra group')
        for k, refs in rows.items():
            require(isinstance(refs, list) and refs and len(set(refs)) == len(refs)
                    and set(refs) <= registry.keys(), f'{group}/{k}: invalid assumptions')
        require({a for refs in rows.values() for a in refs} == registry.keys(),
                f'{group}: orphaned assumption')
    require(set(ledger['fields']) == set(FIELDS), 'missing packet record')
    for record, groups in ledger['fields'].items():
        require(set(groups) == FIELDS[record], f'{record}: unreviewed packet grouping')
        partition(record, groups, packet_fields(source, record))
    require(set(ledger['roles']) == set(ROLES), 'unknown boundary role')
    ids = {r['id']: r for r in rules}
    roles = partition('rules', ledger['roles'], list(ids))
    require(set(cases['judgments']) == ids.keys(), 'stale rule list')
    for key, rule in ids.items():
        expected = dict(rule=rule['rule'], reject=rule['reject'], open=rule['open'],
                        obligations=review['goals'][key])
        require(cases['judgments'][key] == expected, f'{key}: stale case judgment')
    # Reconstruct every alternative, including the linked open obligations.
    contracts = checks.contracts(review, deepcopy(cases['grammar']), ids)
    require(contracts == cases['contracts'] and SPECIAL.keys() <= contracts.keys(),
            'stale or unclassified case contract')
    return roles


def attach(report, rules, review):
    ledger, cases = load(LEDGER), load(CASES)
    roles = validate(ledger, cases, rules, review, (ROOT/'frontend/main.odin').read_text(encoding='utf8'))
    # These are conservative review paths. A source group may have several
    # rules. They are not hypotheses inferred from Lean theorem statements.
    for key, row in report['rules'].items():
        groups = sorted({review['sources'][p]['group'] for p in row['sources']})
        linked = [name for name, case in cases['contracts'].items() if key in case['rules']]
        row['boundary'] = dict(role=roles[key], groups=groups, cases=linked,
            restrictions={name:SPECIAL[name] for name in linked if name in SPECIAL},
            review=sorted({a for g in groups for a in ledger['surfaces'][g]}))
    report['boundary'] = dict(ledger, restrictions=SPECIAL, case_count=len(cases['contracts']),
                              configurations=cases['configurations'], sdk=cases['sdk']['revision'])


def render(report, template):
    require(template.count(MARKER) == 1, 'missing or repeated trust ledger marker')
    ledger = report['boundary']
    rows = report['rules']
    lines = [template.split(MARKER)[0].rstrip(), '', MARKER, '', '## Reviewed inventory', '',
             f"{len(rows)} rules, {report['counts']['obligations']} scoped obligations, "
             f"{ledger['case_count']} cases and {len(ledger['surfaces'])} implementation groups.",
             'Each obligation inherits its rule’s review path. Each case combines the paths of all',
             'applicable rules. These assignments confer no proof credit. See the',
             '[machine-readable ledger](translation-boundary.json) for the group mapping.', '']
    for kind, keys in KINDS.items():
        lines += ['### ' + kind.capitalize(), '',
                  '| ID | Assumption | How to challenge it | Retirement or retained boundary |',
                  '| --- | --- | --- | --- |']
        for key in keys:
            a = ledger['assumptions'][key]
            lines.append(f"| `{key}` | {a['claim']} | {a['review']} | {a['retire']} |")
        lines.append('')
    lines += ['### Rule assignments', '']
    for role in ROLES:
        keys = ledger['roles'][role]
        refs = ', '.join(f'[{key}](../language-rules.md#{key})' for key in keys)
        lines += [f'**{role.capitalize()} ({len(keys)})**', '', refs, '']
    return '\n'.join(lines)
