"""Review map from language obligations to steps, bridges and open Lean fields.

This map is for navigating the work. Only the Lean check establishes
dependencies of the assembled term. No entry constitutes release evidence.
"""
from copy import deepcopy
import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verification.phase3 import check, tasks, bridges, definition_map

# Some reviewed steps are inside a larger proof or require a later audit.
# Record those cases, including the absence of an independent proof field.
SUPPORT = {
    'C1.6': ('selection', 'imageUnique', 'command'),
    'C4.1': ('actualExecution', 'writerOrigins'),
    'C4.2': ('actualExecution', 'coldAgreement'),
    'C4.3': ('coldAgreement', 'actualExecution'),
    'C4.4': ('writerOrigins', 'actualExecution'),
    'C6.1': ('reading', 'acceptedExample', 'rejectedExample'),
    'C6.4': ('inspectMandatoryExit', 'invalidGeneration'),
    'C6.5': ('reading', 'invalidGeneration'),
    'C7.4': ('normalLaunch', 'launchAgreement', 'generationSettings', 'generationReads'),
    'C7.5': ('imageUnique', 'selection', 'mapped', 'command'),
}
REVIEW = {
    'D3': 'Audit processor, source and target interpretations against independently fixed inputs.',
    'D4': 'Close Work.Realizes for those inputs and apply Work.discharge.',
    'D5': 'Review and install the closed root in a separate release change.',
}


# These branches terminate for every possible driver. The proof uses the
# original domain and the effective store, never a guessed project limit.
LOAD_PROGRESS = {
    'load'+tag+'Progress': 'Production.Load.progresses {parts} .'+tag.lower()
    for tag in ['Replies', 'Files', 'Toolchain', 'Assemble']
}


LOAD_PROOFS = {
    **LOAD_PROGRESS,
    'loadToolchainExit': 'Production.Load.Bound.noToolchainHalt construction.checked.failure _ _ _',
}

SUPPLIED = {
    **LOAD_PROOFS,
    'command': ('Production.Publication.Mirror.Envelope.command (p := {parts}) '
                '(binder := construction.binder) (m := construction.planner) '
                '(api := construction.adapter) rfl rfl rfl rfl'),
}

# This is the reviewed specialization used by the generated proof.
# The general equivalence theorem keeps the original, free driver.
BINDING = {
    'type': 'Production.Standard.Sheet.Assembly (Production.Standard.Extension.finish remainingSource) installation',
    'remaining': ['binder', 'planner', 'front', 'codec'],
    'derived': {'checked': 'Production.Load.Bound.withImports (Production.Standard.Flow.Realize.rules (Production.Standard.Extension.finish remainingSource))',
                'driver': 'Production.Load.Bound.driver construction.checked.failure',
                'resolve': 'Production.Inspection.resolve construction.binder',
                'translate': 'Production.Publication.Mirror.compile (Production.Publication.Mirror.Envelope.attach construction.planner)',
                'assets': 'Production.Publication.Resources.assets',
                'native': 'installation.services construction.front',
                'remap': 'Production.Delivery.Child.Remap.rebuild',
                'declarations': 'Production.Delivery.Child.Decl.index',
                'diagnostics': 'Production.Delivery.Child.Services.diagnostics',
                'decoder': 'Production.Delivery.Child.Output.decode',
                'adapter': 'Production.Delivery.Child.integration construction.native',
                'backend': 'Production.Delivery.Routing.Flags.bind construction.adapter'},
}


def statements(header, expected, label):
    """Read the same declarations Lean checks, preserving binder order."""
    text = check.base.read(check.HERE/'P3Standard.lean').decode()
    _, marker, rest = text.partition(header)
    check.need(marker and marker not in rest, 'missing '+label+' obligations')
    items = {}
    for line in rest.strip('\n').split('\n\n',1)[0].splitlines():
        if line.startswith('    '):
            check.need(items, 'missing field header')
            items[key] += ' ' + line.strip()
        else:
            key, sep, statement = line.strip().partition(' : ')
            check.need(sep and key not in items, 'malformed '+label+' field')
            items[key] = statement
    check.need(list(items) == expected, label+' field drift')
    return items


def standard_statements():
    return statements('structure Adequate (book : Book) (s : Origins.Specification) : Prop where',
                      ['literals','domain','settings','valid','invalid'], 'source')


def command_statements():
    return statements('structure CommandLaws (book : Book) (t : Tools) : Prop where',
                      ['build','run','vet','reject','rewrites'], 'command')


def inventory(tail, review, table, work, report):
    expected = check.base.routes(work, report)
    check.base.compare(review['routing'], expected, 'production routes')
    steps = work['steps']
    need = check.need
    bridge = bridges.projections()
    slots = {}
    for field, claim, statement in tasks.statements(tail, table):
        need(field not in slots and (claim == 'commandRoot' or claim in bridge),
             'unexpected proof field ' + field)
        slots[field] = {'claim': claim, 'type': statement}
    need(len(slots) == 67, 'unexpected proof count')
    for key, proof in LOAD_PROOFS.items():
        kind = 'AdvancesFinish' if key in LOAD_PROGRESS else 'TerminalSound'
        need(key in slots and slots[key]['type'].startswith(kind+' (implementation p).load '),
             'invalid loader field '+key)
        slots[key]['proof'] = proof
    need(slots.get('command', {}).get('type') == (
        'OnRoute p fun a x r => (p.backend.request a.platform r.emitted).1.action = '
        '.transpile ↔ generation x'), 'changed production command field')
    slots['command']['proof'] = SUPPLIED['command']
    # In particular, D3 and D5 must never be classified as implemented
    # just because the Lean kernel checked the conditional result.
    links = {}
    for name, item in steps.items():
        related = sorted(n for n in bridge if table[n]['step'] == name)
        fields = set(SUPPORT.get(name, ()))
        fields.update(k for k, v in slots.items() if v['claim'] in related)
        if name in ('C6.2', 'C6.3'):
            fields.update(k for k in slots if k.endswith('Progress'))
        if name == 'C6.2':
            fields.update(k for k in slots if k.endswith('Exit'))
        if name.startswith('C3.'):
            fields.update(('assemblyFiles', 'assemblyMeaning'))
        need(fields <= slots.keys(), 'unknown field for ' + name)
        need(fields or related or name in REVIEW, 'orphan step ' + name)
        links[name] = dict(title=item['title'], direction=item['direction'],
                           bridges=related, fields=sorted(fields), review=REVIEW.get(name))
    need(set(bridge) == {b for link in links.values() for b in link['bridges']},
         'detached production bridge')
    need(set(slots) == {f for link in links.values() for f in link['fields']},
         'detached proof field')
    post = report['post_composition']
    obligations_file = check.ROOT / 'docs/validation/translation-correspondence.json'
    requirements = json.loads(check.base.read(obligations_file))['facts']
    facts = {}
    for key, names in expected['stepsByFact'].items():
        need(names and all(k in links for k in names), 'unrouted fact ' + key)
        facts[key] = {**requirements[key], 'steps': names, 'review': post['requirements'].get(key)}
    combinations = {}
    for label, combo in post['combinations'].items():
        combinations[label] = {**combo, 'steps': expected['combinations'][label]}
        need(combo['inputs'] and set(combo['inputs']) <= facts.keys(),
             'missing inputs for ' + label)
    rules = {}
    gaps = set()
    for rule, item in report['rules'].items():
        obligations = {}
        for kind, goal in item['obligations'].items():
            key = rule + '/' + kind
            open_case = not goal['model']
            need(open_case == (key in expected['open']), 'changed open status ' + key)
            missing = None
            if open_case:
                gaps.add(key)
                missing = post['obligations'][key]
                need(missing['inputs'] and set(missing['inputs']) <= facts.keys(),
                     'unrouted source rule ' + key)
                assigned = {step for fact in missing['inputs'] for step in facts[fact]['steps']}
                route = expected['open'][key]
                need(route and set(route) <= assigned, 'changed assignment ' + key)
                missing = {**missing, 'steps': route}
            obligations[kind] = dict(model=goal['model'], lemmas=goal['claims'],
                                     scope=goal['scope'], outstanding=missing)
        rules[rule] = dict(rule=item['spec'], reject=item['reject'], obligations=obligations)
    need(gaps == set(post['obligations']) == set(expected['open']), 'open register incomplete')
    for key, assignment in definition_map.assign(rules).items():
        rules[key]['definition_review'] = assignment
    return dict(schema=21, construction=deepcopy(BINDING), production_proved=False, target='Production.Standard.Correct',
                fixed_inputs=['Production.Standard.Flow.Source','Production.Standard.Provision.Process.Station'],
                closure='Production.Standard.Obligations',
                reference='Production.Standard.Reviewed.standard',
                model_target='Production.Statement.Full',
                source_fields=standard_statements(), command_fields=command_statements(),
                fields=slots, steps=links, facts=facts, combinations=combinations, rules=rules)


def status(plan):
    """Separate missing definitions from proof effort. Never infer closure."""
    from verification.phase3 import worksheet
    check.need(plan.get('production_proved') is False, 'review the production status separately')
    groups = {key: [] for key in ('partial', 'source', 'implementation', 'command')}
    families = set()
    rows = {k: v['definition_review'] for k, v in plan['rules'].items()}
    check.need(rows == definition_map.assign(rows), 'stale definition review')
    for name, row in sorted(rows.items()):
        groups[row['area']].append(name)
        families.add(row['family'])
    fields = len(list(worksheet.entries(plan)))
    holes = worksheet.render(plan, draft=True).count('by sorry')
    check.need(holes + len(SUPPLIED) == fields, 'unaccounted draft term')
    explanations = {
        'partial': 'rules with a restricted source definition',
        'source': 'rules with no source reading yet',
        'implementation': 'compiler operations to connect',
        'command': 'command policies to finish',
    }
    lines = [
        'Phase 3 is open. This is a definition inventory, separate from proof completion.',
        f"{fields} worksheet fields, {fields - holes} supplied terms, {holes} draft proof holes.",
        'A proof-only handoff still requires every independent input and assembly definition.',
        'A restricted reading can still leave other forms and combinations undefined.',
        'For a concrete request see P3ActiveSource.classified (source selection only).',
        'P3ActiveSource proves eventual classification on every entry and dependence on missing rules for floating-point output.',
        'Independent inputs still needed — ' + ', '.join(plan['fixed_inputs']),
        'Assembly inputs still needed — ' + ', '.join(plan['construction']['remaining']),
        f'{len(rows)} registered rules in {len(families)} families. Counts are unweighted.',
    ]
    for area, rules in groups.items():
        lines.append(f'{len(rules)} {explanations[area]}')
        if rules:
            lines.append('  ' + ', '.join(rules))
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--status', action='store_true',
                        help='summarize definition gaps and the current proof worksheet')
    args = parser.parse_args()
    _, tail, review, table, work = check.foundation()
    result = inventory(tail,review,table,work,check.base.coverage())
    if args.status:
        print(status(result))
    else:
        print(json.dumps(result,ensure_ascii=False,sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
