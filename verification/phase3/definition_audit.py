"""Definitions-first audit of the reviewed language and its independent readers.

No production or proof credit follows from a successful join. Kernel checking
is performed by check.py. Ordinary command comparisons are in test_pilot.
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re

from . import definition_map

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REGISTER = ROOT / 'docs/validation/translation-cases.json'
REVIEW = HERE / 'definition-review.md'
SEMANTIC = HERE / 'semantic-review.md'
INSPECTION = HERE / 'audit.lean.in'
ORIGIN = HERE / 'P3GeneralOrigin.lean'
MIXED = HERE / 'P3GeneralMixedRule.lean'

# These are dispositions, not a blanket exclusion list. In particular the
# older "unsupported" label also covers legal native undefined values.
SPECIAL = {
    'boundary/bad': 'Reject recovered syntax. Report the original location.',
    'boundary/tags': 'Classify the tag and its operands before selecting an operation.',
    'boundary/native-asm': 'Preserve the native boundary. Effects inside assembly need an external contract.',
    'syntax/external': 'Preserve the foreign interface and keep its call effects explicit.',
    'syntax/unsafe': 'Apply native behavior without assuming initialized storage.',
    'spelling/unsupported-step': 'Reject increment or decrement. Infix ++ still denotes concatenation.',
    'role/unsupported-step': 'Reject decrement. Distinguish two negations by tokenization.',
    'spelling/undefined': 'Inherit native undefined initialization. Never manufacture zero.',
    'role/undefined': 'Keep the undefined value distinct from a defined value or decrement.',
    'options/vet': 'Apply selected native advice without credit for proving safety.',
    'options/analysis': 'Preserve requested analysis and its failure and output conventions.',
    'invoke/publish': 'Account for ordered tool invocation separately from expression semantics.',
    'derive/encoding': 'Check the representation and identity of encoded values.',
    'effect/analysis': 'Require safe on all executions or a concrete unsafe witness. Otherwise retain uncertainty.',
    'effect/editing': 'Preserve behavior in every relevant configuration and retain unresolved uses.',
    'effect/unclassified': 'Recover a concrete form. Missing evidence stays open for valid input.',
    'operator/native': 'Use the selected native operand conversions and operator semantics.',
    'flag/MatrixRowMajor': 'Inherit native row-major layout.',
    'flag/MatrixColumnMajor': 'Inherit native column-major layout.',
}
LIBRARIES = {
    'print': 'Keep argument effects, formatting and output ordering.',
    'table': 'Track table storage and nested reads during layout and rendering.',
    'inspect': 'Preserve reflected spellings and target layout.',
    'parse': 'Use the selected integer width, error behavior and failure convention.',
    'text': 'Retain view lifetimes and allocate only the specified owned results.',
    'io': 'Account for input, output, partial reads and errors under the same environment.',
    'clone': 'Separate the supported deep graph from shallow references.',
    'range': 'Visit the signed progression in order and preserve its ownership.',
    'unicode': 'Keep byte and Unicode scalar conversions distinct.',
    'random': 'Preserve the permitted outcomes and order of draws, including seeding.',
}
SPECIAL.update({'basic/' + name: text for name, text in LIBRARIES.items()})

# The reason for restricting a context is part of its review. In particular,
# an unclassified effect cannot silently become a trusted native operation.
RESTRICTION_GROUPS = {
    'library-contract': tuple('basic/' + name for name in LIBRARIES),
    'rejection': ('boundary/bad',),
    'opaque': ('boundary/native-asm',),
    'classify-first': ('boundary/tags',),
    'check-representation': ('derive/encoding',),
    'companion': ('effect/analysis', 'effect/editing', 'invoke/publish', 'options/analysis', 'options/vet'),
    'unsupported': ('effect/unclassified', 'role/undefined', 'role/unsupported-step',
                    'spelling/undefined', 'spelling/unsupported-step'),
    'foreign-or-native': ('flag/MatrixColumnMajor', 'flag/MatrixRowMajor', 'operator/native', 'syntax/unsafe'),
    'external-contract': ('syntax/external',),
}
RESTRICTIONS = {name: kind for kind, rows in RESTRICTION_GROUPS.items() for name in rows}

# Composition requires agreement on the *same* inputs to both parts.
# These are representative roots, not proofs of the seven implications.
JOINS = {
    'project / helper': 'Services.Tests.calls Application.writtenOrder',
    'project / storage': 'Cell.accesses Safety.attempted',
    'project / host': 'Source.noRuntimeRetry Staging.transitive',
    'project / permissions': 'Authority.protectedWrite Agreement.onEveryExit',
    'worker / shared state': '.Workers.mustWait .Tickets.guardRights',
    'scalar / project': 'Resolved.Core.Tests.composed Reference.ClosedTests.sourcePrograms Reference.preparedProgram Reference.fixedMeaning',
    'source / target': 'Related.duty Source.noFallback completeExactly',
}
COMMANDS = {
    'build': 'Reference.Surface.duties Reference.Surface.Tests.commandResult Reference.fixedMeaning Reference.ordinary Source.Package.commands Source.rejectEarly .Provision.Process.built',
    'run': 'Reference.Surface.duties Reference.Surface.Tests.commandResult Reference.fixedMeaning Reference.ordinary Source.Package.commands Source.noRuntimeRetry .Provision.Process.run',
    'vet': 'Reference.Surface.duties Reference.Surface.Tests.commandResult Reference.fixedMeaning Reference.ordinary Source.Package.commands Accesses.vetted .Provision.Process.vetted',
}


def require(test, what):
    if not test:
        raise ValueError('definition audit: ' + what)


def same_keys(left, right, label):
    diff = sorted(set(left) ^ set(right))
    require(not diff, f'{label} mismatch {diff}')


def distinct(xs, label):
    require(xs and len(set(xs)) == len(xs), f'empty or duplicate {label}')


def roots(inspect):
    # Only count entries of the main checked list. A spelling in commentary
    # or a later list of requested dependencies is insufficient.
    start = 'private def commandRoots : List Name := [``Production.Standard.Provision.exercised,'
    require(inspect.count(start) == 1, 'ambiguous root register')
    # Chunk the long Lean literals to bound code generator recursion.
    # Reject other expressions instead of counting names in unrelated lists.
    text, end, _ = inspect[inspect.index(start):].partition('\n@[noinline] private def commandInputs : List Name')
    # Keep the definitions small enough for Lean's code generator. The
    # dependency walk must consume exactly the groups parsed here.
    divider = '\n@[noinline] private def commandMore : List Name := '
    parts = text.strip().removeprefix('private def commandRoots : List Name := ').split(divider)
    require(end and len(parts) <= 2 and inspect.count(divider) == len(parts) - 1,
            'malformed root register')
    for part in parts:
        items = re.sub(r'\]\s*\+\+\s*\[', ',', part.strip())
        require(re.fullmatch(r'\[\s*``Production\.[\w.]+(?:\s*,\s*``Production\.[\w.]+)*\s*\]', items),
                'malformed root register')
    roots_expr = 'commandRoots ++ commandMore' if len(parts) == 2 else 'commandRoots'
    require(inspect.count(f'  let mut todo := {roots_expr}\n  let mut seen : NameSet') == 1,
            'disconnected root register')
    return set(re.findall(r'``(Production\.[\w.]+)', text))


def evidence(names, known):
    resolved = []
    for name in names.split():
        if name.startswith('/'):
            full = 'Production.' + name[1:]
        elif name.startswith('.'):
            full = 'Production.Standard' + name
        else:
            full = 'Production.Standard.General.' + name
        require(full in known, f'unregistered witness {full}')
        resolved.append(full)
    distinct(resolved, 'witness list')
    return resolved


def notes(text, known):
    rows = {}
    for line in text.splitlines():
        if not line.startswith('|') or line.startswith(('| Rule |', '| ---')):
            continue
        fields = [s.strip() for s in line.split('|')]
        require(len(fields) == 5 and not fields[0] and not fields[-1], 'review row')
        _, key, names, condition, _ = fields
        require(key not in rows and condition, f'duplicate or incomplete row {key}')
        rows[key] = dict(witnesses=evidence(names, known), premise=condition)
    return rows


def check_projection(key, entry, case, rules, opens):
    require(entry['meaning'] and case['meaning'] == entry['meaning'], f'meaning of {key}')
    distinct(entry['forms'], f'forms of {key}')
    distinct(entry['rules'], f'rules of {key}')
    same_keys(entry['rules'], case['projections'], f'projections of {key}')
    expected = set()
    for rule in entry['rules']:
        require(rule in rules, f'unassigned rule {rule} at {key}')
        linked = {o for o in opens if o.startswith(rule + '/')}
        expected.update(linked)
        p = case['projections'][rule]
        require(p['operation'] and sorted(p['obligations']) == sorted(linked),
                f'projection obligations of {key}/{rule}')
    require(sorted(entry['obligations']) == sorted(expected), f'obligations of {key}')
    require((case['restriction'] or None) == RESTRICTIONS.get(key), f'unreviewed restriction at {key}')


def grammar(manifest, cases, rules):
    g = manifest['grammar']
    syntax = {}
    for context, row in cases.items():
        if context.startswith('syntax/'):
            for form in row['forms']:
                require(form not in syntax, f'multiple syntax contexts for {form}')
                syntax[form] = context
    same_keys(syntax, g['forms'], 'syntax')
    forms = {}
    for key, node in g['forms'].items():
        distinct(node['rules'], key)
        context = syntax[key]
        require(set(node['rules']) <= set(cases[context]['rules']), f'lost rule on {key}')
        forms[key] = dict(context=context, **node)
    for kind, prefix in (('operators', 'operator/'), ('flags', 'flag/')):
        destinations = {}
        for context, row in cases.items():
            if context.startswith(prefix):
                for token in row['forms']:
                    require(token not in destinations, f'ambiguous {kind} role {token}')
                    destinations[token] = context
        same_keys(g[kind], destinations, kind)
        for key, row in g[kind].items():
            assigned = cases[destinations[key]]['rules']
            same_keys(assigned, row if kind == 'flags' else row['rules'], kind + '/' + key)
    roles = {key.split('/', 1)[1] for key in cases if key.startswith('role/')}
    same_keys(roles, g['punctuation'], 'punctuation roles')
    for key, node in g['punctuation'].items():
        role = cases['role/' + key]
        require(sorted(role['forms']) == sorted(node['tokens']), f'spellings of {key}')
        same_keys(role['rules'], node['rules'], 'punctuation/' + key)
    for kind in ('operators', 'flags', 'punctuation'):
        for token, record in g[kind].items():
            links = record if kind == 'flags' else record['rules']
            distinct(links, kind + '/' + token)
            require(set(links) <= set(rules), f'unknown rule on {token}')
    for source in (g['native'], manifest['sdk']['nodes']):
        for name, dest in source.items():
            distinct(dest, name)
            require(set(dest) <= (forms.keys() | cases.keys()), f'unknown native projection {name}')
    return forms

def vocabulary(text, rules):
    # This one Lean literal deliberately uses JSON-compatible string syntax.
    # Inspect the declaration itself, not a quoted identifier elsewhere.
    literals = re.findall(r'^def ruleIds : List String :=\s*(\[[^\]]*\])\s*$', text, re.M)
    require(len(literals) == 1, 'expected one ruleIds declaration')
    names = json.loads(literals[0])
    require(all(isinstance(k, str) for k in names), 'malformed rule ID')
    distinct(names, 'Lean rule IDs')
    same_keys(names, rules, 'Lean rule IDs')


def non_source_rules(text, assigned):
    """A shipping or command duty cannot stand in for a source constructor."""
    literals = re.findall(r'^def outside : List String :=\s*(\[[^\]]*\])\s*$', text, re.M)
    require(len(literals) == 1, 'expected one outside declaration')
    excluded = json.loads(literals[0])
    require(all(isinstance(k, str) for k in excluded), 'malformed non-source rule ID')
    distinct(excluded, 'non-source rule IDs')
    expected = {key for key, r in assigned.items() if r['area'] in ('command', 'implementation')}
    same_keys(excluded, expected, 'non-source rule IDs')


def semantic_review(text, records, contexts, known):
    """Separate language and command questions from reader and shipping work.

    Index whole contexts, including ones with just one language rule.
    The index is independent of how far the executable readers can run.
    """
    sections = {'## Language': 'language', '## Command policy': 'command',
                '## Later implementation correspondence': 'implementation'}
    by_family = defaultdict(list)
    for key, rule in records.items():
        by_family[rule['family']].append(key)
    families = {}
    area = None
    for line in text.splitlines():
        if line.startswith('## '):
            require(line in sections, 'unknown semantic section ' + line)
            area = sections[line]
        if not line.startswith('|') or line.startswith(('| Family |', '| ---')):
            continue
        fields = [s.strip() for s in line.split('|')]
        require(len(fields) == 6 and not fields[0] and not fields[-1] and all(fields[1:-1]),
                'incomplete semantic review row')
        _, family, names, boundary, question, _ = fields
        require(family in by_family and family not in families,
                'unknown or duplicate semantic family ' + family)
        rules = sorted(by_family[family])
        sources = set()
        for key in rules:
            rule = records[key]
            expected = 'language' if rule['reader'] in ('partial', 'source') else rule['reader']
            require(area == expected, 'wrong semantic section for ' + key)
            sources.update(rule['witnesses'])
        witnesses = evidence(names, known)
        for ref in witnesses:
            require(ref in sources, f'{family} does not cite {ref}')
            require(not ref.startswith('Production.Standard.General.Reference.Surface.'),
                    'reader citation in semantic review of ' + family)
        families[family] = dict(area=area, rules=rules, boundary=boundary,
                                question=question, witnesses=witnesses, contexts=[])
    same_keys(families, by_family, 'semantic families')

    # Keep the actual grouping. A list of pairs would lose the third rule
    # in a context with two cooperating features and a command policy.
    grouped = {}
    for name, row in sorted(contexts.items()):
        participants = defaultdict(list)
        for key in sorted(row['projections']):
            participants[records[key]['family']].append(key)
        grouped[name] = dict(participants)
        for family in participants:
            families[family]['contexts'].append(name)
    return dict(families=families, contexts=grouped)


def surface_links(records):
    """Index direct citations of the general source reader, without awarding coverage."""
    prefix = 'Production.Standard.General.Reference.Surface.'
    cited, uncited, families = {}, {}, {}
    for key, rule in sorted(records.items()):
        refs = [name for name in rule['witnesses'] if name.startswith(prefix)]
        group = families.setdefault(rule['family'], {'cited': [], 'uncited': []})
        if refs:
            cited[key] = refs
            group['cited'].append(key)
        else:
            uncited.setdefault(rule['reader'], []).append(key)
            group['uncited'].append(key)
    # A language rule can have several direct witnesses. Count rows once,
    # and keep the separate command and implementation work visible.
    counts = Counter(rule['reader'] for rule in records.values())
    by_area = {area: dict(rows=n, cited=n - len(uncited.get(area, ())),
                          uncited=len(uncited.get(area, ())))
               for area, n in sorted(counts.items())}
    return dict(cited=cited, uncited_by_area=uncited, families=families,
                rows_by_area=by_area)


def interaction_review(contexts, records, cited):
    """Keep whole contexts together. Neither a pair nor separate rule citations
    establish that a shared expression has a complete interpretation.
    """
    groups = {}
    missing = defaultdict(list)
    counts = dict(uncited=0, separate=0, shared=0)
    for name, context in sorted(contexts.items()):
        rules = sorted(k for k in context['projections'] if records[k]['reader'] == 'partial')
        if len(rules) < 2:
            continue
        absent = [key for key in rules if not cited.get(key)]
        for key in absent:
            missing[key].append(name)
        shared = set.intersection(*(set(cited.get(key, ())) for key in rules))
        kind = 'uncited' if absent else 'shared' if shared else 'separate'
        counts[kind] += 1
        groups[name] = dict(language_rules=rules, uncited=absent, common_citations=sorted(shared),
                            citation_kind=kind)
    return dict(contexts=groups, by_uncited_rule=dict(sorted(missing.items())), counts=counts)


def assemble(report, manifest, review, inspect):
    """Cross-check independent inputs. Never upgrade an open obligation."""
    known = roots(inspect)
    rule_notes = notes(review, known)
    rules = report['rules']
    same_keys(rule_notes, rules, 'review')
    vocabulary(ORIGIN.read_text(encoding='utf8'), rules)
    assigned = definition_map.assign(rules)
    non_source_rules(MIXED.read_text(encoding='utf8'), assigned)
    same_keys(manifest['judgments'], rules, 'judgments')
    post = report['post_composition']
    open_rows = post['obligations']
    missing = {key + '/' + name for key, rule in rules.items()
               for name, row in rule['obligations'].items() if row['model'] is None}
    same_keys(missing, open_rows, 'open obligations')

    for key, row in rules.items():
        judgment = manifest['judgments'][key]
        require(judgment['rule'] == row['spec'] and judgment['reject'] == row['reject'],
                'stale meaning or rejection of ' + key)
        require(row['tests'], 'no example link for ' + key)
        require(sorted(judgment['obligations']) == sorted(row['obligations']),
                'lost obligation of ' + key)
        for scope in ('extent', 'interaction'):
            require(scope in judgment['open'] and scope in row['obligations'] and
                    row['obligations'][scope]['scope'] == judgment['open'][scope],
                    'missing or stale ' + scope + ' for ' + key)
        for name, item in row['obligations'].items():
            ident = key + '/' + name
            if ident in missing:
                require(item['scope'] == open_rows[ident]['scope'], 'stale scope of ' + ident)
                require(not item['claims'] and not item['composition'], 'claim without model ' + ident)

    cases = manifest['contracts']
    contexts = report['extensions']['cases']
    same_keys(cases, contexts, 'contexts')
    distinct([name for group in RESTRICTION_GROUPS.values() for name in group], 'restriction groups')
    same_keys(SPECIAL, RESTRICTIONS, 'restriction reasons')
    same_keys(SPECIAL, [key for key, row in contexts.items() if row['restriction']], 'restrictions')
    forms = grammar(manifest, cases, rules)
    by_rule = defaultdict(list)
    by_gap = defaultdict(list)
    for key, row in cases.items():
        check_projection(key, row, contexts[key], rules, missing)
        for rule in row['rules']:
            by_rule[rule].append(key)
        for gap in row['obligations']:
            by_gap[gap].append(key)
    same_keys(by_rule, rules, 'unreachable rules')
    same_keys(by_gap, missing, 'unreachable gaps')

    # Include explicit context pairs rather than multiplying all language
    # forms by each other. This is a register of reviewed compositions,
    # not the universe of syntactically possible trees.
    joins = post['combinations']
    same_keys(joins, JOINS, 'cross-feature combinations')
    for name, row in joins.items():
        distinct(row['inputs'], 'shared inputs of ' + name)
        require(set(row['inputs']) <= post['requirements'].keys(), 'unknown joint input of ' + name)
        require(row['gap'], 'missing shared premise of ' + name)
    records = {}
    for key, rule in rules.items():
        records[key] = dict(**rule_notes[key], family=assigned[key]['family'],
            reader=assigned[key]['area'], reader_limits=assigned[key]['remaining'],
            references=assigned[key]['references'], contexts=sorted(by_rule[key]),
            meaning=rule['spec'], rejection=rule['reject'], examples=rule['tests'],
            obligations=rule['obligations'])

    counts = dict(rules=len(records), families=len({v['family'] for v in records.values()}),
                  grammar_forms=len(forms), operators=len(manifest['grammar']['operators']),
                  contexts=len(contexts), occurrences=sum(len(v['forms']) for v in cases.values()),
                  projections=sum(len(v['rules']) for v in cases.values()),
                  obligations=sum(len(v['obligations']) for v in rules.values()),
                  open=len(missing), restrictions=len(SPECIAL), combinations=len(joins),
                  reader=dict(Counter(v['reader'] for v in records.values())))
    links = surface_links(records)
    return dict(schema=1, counts=counts, production_credit=False,
        semantic_review=semantic_review(SEMANTIC.read_text(encoding='utf8'), records, contexts, known),
        surface_links=links, interaction_review=interaction_review(contexts, records, links['cited']),
        rules=records, forms=forms, inherited=manifest['grammar']['native'],
        sdk_nodes=manifest['sdk']['nodes'], operators=manifest['grammar']['operators'],
        flags=manifest['grammar']['flags'], punctuation=manifest['grammar']['punctuation'],
        configurations=manifest['configurations'],
        contexts={k: dict(**v, forms=cases[k]['forms'], treatment=SPECIAL.get(k))
                  for k, v in contexts.items()},
        open={k: dict(**v, contexts=sorted(by_gap[k])) for k, v in open_rows.items()},
        combinations={k: dict(**v, witnesses=evidence(JOINS[k], known)) for k, v in joins.items()},
        commands={k: evidence(v, known) for k, v in COMMANDS.items()})


def audit(report):
    return assemble(report, json.loads(REGISTER.read_text(encoding='utf8')),
                    REVIEW.read_text(encoding='utf8'), INSPECTION.read_text(encoding='utf8'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true', help='write the complete review to stdout')
    args = parser.parse_args()
    from . import check
    check.verify_files()
    check.foundation()
    report = audit(check.base.coverage())
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        c = report['counts']
        print('{rules} rules in {families} families. {grammar_forms} grammar forms, '
              '{contexts} contexts, {occurrences} occurrences, {projections} rule links.'.format(**c))
        areas = Counter(row['area'] for row in report['semantic_review']['families'].values())
        print(f"Review questions by family cover {areas['language']} language, "
              f"{areas['command']} command and {areas['implementation']} implementation families. "
              "Reader progress is separate.")
        links = report['surface_links']
        families = sum(bool(group['cited']) for group in links['families'].values())
        print(f"{len(links['cited'])} rule rows across {families} families cite the general source reader. "
              "These are partial witnesses.")
        for area, row in links['rows_by_area'].items():
            label = 'language' if area == 'partial' else area
            print(f"{label.capitalize()} rows with a direct citation "
                  f"{row['cited']}/{row['rows']} ({row['uncited']} without).")
        groups = report['interaction_review']
        print(f"{len(groups['contexts'])} contexts involve multiple language rules. "
              "{uncited} have uncited rows, {separate} have separate citations, "
              "{shared} have a shared citation. None of these counts proves composition.".format(
                  **groups['counts']))
        print('{open} open of {obligations} baseline obligations. '
              '{combinations} cross-feature combinations still need joint proofs.'.format(**c))
        print('No release credit. Run the Lean checker and ordinary command comparisons separately.')


if __name__ == '__main__':
    main()
