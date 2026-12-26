"""B0. Derive a work ledger from reviewed obligations without awarding proof credit."""
import argparse
import json
from pathlib import Path

if __package__:
    from . import translation_assumptions as assumptions, translation_boundary as boundary
else:
    import translation_assumptions as assumptions
    import translation_boundary as boundary

DOC = boundary.BASE/'translation-813.md'
MARKER = '<!-- 8.13B requirements -->'
require = boundary.require

# The first requirement list partitions B. The second list preserves cross-step
# dependencies, including earlier classifications and later native handoffs.
STEPS = (
    ('Parsed occurrences and feature roles', 'dispatch.all',
     'syntax.packet syntax.edits syntax.events syntax.arena intent.grammar selection.guards',
     'ThorGrammarClosure.packet ThorGrammarSource.reader ThorCompositeSelection.covered',
     'Replace the supplied use list with the ordered declarations and feature occurrences of the parsed files. Preserve file identity, nesting, roles, origins, disabled alternatives and selection errors.',
     'Drop or duplicate a declaration, swap equal-span roles, change a disabled guard, confuse unpacking with power or silently accept an opaque node.'),
    ('Procedure and expression construction', 'dispatch.expressions',
     'syntax.packet dispatch.all dispatch.flow',
     'ThorExpressionLink.link ThorRegionProof.finalized ThorInvokeProgram.recursion',
     'Build procedures and expression trees from those occurrences. Recover the source syntax and operand order from the result. Preserve short-circuiting, effects and error sites.',
     'Swap operands, erase an effect, evaluate a skipped operand, move an initializer into its own scope or substitute a different body.'),
    ('Resolution, type inference and overloads', 'binding.names binding.calls types.values',
     'selection.files selection.sdk dispatch.expressions',
     'ThorFrontUnified.bindings ThorElabCall.selected ThorProjectProgram.admission',
     'Derive lexical, promoted and imported identities, candidate ordering, conversions, substitutions and result types. Show the graph agrees with the source environment.',
     'Change visibility, bind through shadowing, reuse a stale type, change a tied overload or specialize a default in the caller scope.'),
    ('Mandatory checks and permission graphs', 'static.local static.effects static.contracts',
     'binding.callbacks types.storage static.diagnostics',
     'ThorPermitProgram.composition ThorCompositeProject.installed ThorPermitOwners.preservation',
     'Generate permission facts, contract obligations and complete exit paths from each body and its callers. Prove the mandatory decisions, including required rejection.',
     'Delete an exit, trust a missing callback target, invert a success guard, drop cleanup or mutate an immutable binding through an alias.'),
    ('Compile-time requests and materialization', 'host.demand host.execution host.material',
     'selection.request cache.host binding.calls',
     'ThorCompositeStage.replay ThorCompositeEvidence.whole ThorStageProgram.histories',
     'Derive job order, settings, resource inputs, residual choices and complete keys from the selected bodies. Connect results and fresh backing ranges to every occurrence.',
     'Omit a required branch, conflate equal sites, reuse a result across specializations, turn a failure into a residual or share fresh backing.'),
    ('Layouts, allocations and alias classes', 'types.layout types.storage runtime.ownership',
     'dispatch.places static.local host.material',
     'ThorCompositeStorage.stores ThorPermitOwners.preservation ThorPlaceComposition.canonical',
     'Construct frame layouts and initial owner identities from types and values. Maintain the heap relation across allocation, relocation, writes, promotion, failure and destruction.',
     'Change alignment, resurrect a retired generation, treat overlapping views as independent, move an allocation to a different owner or forget a relocation.'),
    ('Bindings, assignments and control flow', 'dispatch.local dispatch.places dispatch.flow',
     'dispatch.expressions static.local types.layout',
     'ThorCompositeClients.declaration ThorRegionProof.finalized ThorPlaceComposition.canonical',
     'Instantiate local, expression and destination proofs at every use. Compose nested branches, jumps, loops, return snapshots and unwind stacks with the same live store.',
     'Write before capturing all destinations, reorder overlapping stores, lose a labeled exit, change a named result snapshot or unwind a suspended operation.'),
    ('Calls, callbacks, specialization and recursion', 'binding.callbacks dispatch.calls',
     'binding.calls static.contracts types.layout',
     'ThorCompositeMachine.allLevels ThorInvokeHistory.histories ThorElabProgram.faithful',
     'Construct every reachable invocation, default and callback from the bound graph. Relate captures, frames, results, traps, recursive edges and all execution prefixes.',
     'Read a reassigned callback too late, suppress a nil trap, alter caller metadata, swap a specialization or treat a divergent callee as returning.'),
    ('Generated helpers and libraries', 'runtime.format runtime.numeric runtime.collections runtime.libraries workers.schedule workers.shared',
     'runtime.ownership dispatch.calls native.operations',
     'ThorHelperCode.emitted ThorHelperWorkers.execution ThorHelperProgram.composition',
     'Instantiate helper operations, representations, storage adapters, library behavior and worker preconditions for every selected invocation within the stated runtime boundary.',
     'Change rounding, lose temporary cleanup, reorder a collection, publish a short allocation, duplicate a worker result or drop a failed-start fallback.'),
    ('Required target regions', 'printing.origins',
     'dispatch.all printing.text delivery.outputs',
     'ThorCompositeDelivery.admission ThorCompositeDelivery.strict ThorCompositePublication.located',
     'Construct the ordered required regions from the translated bodies. Account for every output byte, source origin and generated site, including dormant and retained code.',
     'Remove a region, reuse a matching expression at another site, supply a stale origin, overlap marks or insert an unaccounted declaration.'),
    ('Independent target interpretation', 'printing.text printing.names',
     'printing.origins syntax.bytes delivery.handoff',
     'ThorPrintExecution.execution ThorCompositeDelivery.execution ThorPrintBoundary.projectRead',
     'Decode every emitted construct, binding and helper from target bytes and prove execution agrees with the corresponding lowered operations in every context.',
     'Change grouping, shadow a temporary, reorder a defer, alter a type, ignore trailing text or dispatch a missing region through an abstract fallback.'),
    ('Cumulative composition and premise audit', 'intent.behavior dispatch.scalar',
     'dispatch.all intent.grammar intent.availability audit.inventory',
     'ThorBoundary.compose ThorCompositeBehavior.correct ThorCompositeEvidence.whole ThorScalarDriver.production',
     'Derive one behavior theorem from independently defined parsed source and target meanings, including scalar paths. Discharge every internal B interface premise and list the precise production and external obligations left for C and D.',
     'Require an already successful comparison, drop an unsupported form, equate programs with unequal prefixes, permit a wrong ABI or hide an unchecked handler in a function argument.'),
)


def ledger(report, steps=STEPS):
    """Each route may touch many steps. Keep routes outside B as well."""
    links = report['correspondence']
    facts = links['facts']
    duties = assumptions.partition(assumptions.DUTIES, facts, 'whole-language requirements')
    required = {k for k,stage in duties.items() if stage == '8.13b'}
    require(len(steps) == 12, 'expected B1 through B12')
    owners, entries = {}, {}
    for number, (title, keys, other, reuse, result, mutations) in enumerate(steps,1):
        name = 'B'+str(number)
        goals, shared, roots = keys.split(), other.split(), reuse.split()
        require(all(s.strip() for s in (title, keys, other, reuse, result, mutations)), name+': missing criterion')
        require(len(set(goals+shared)) == len(goals+shared) and set(shared) <= facts.keys(),
                name+': duplicate or unknown dependency')
        require(len(roots) == len(set(roots)) and set(roots) <= report['theorems'].keys(),
                name+': missing or duplicate prior proof')
        for goal in goals:
            require(goal in required and goal not in owners, name+': incorrect primary owner for '+goal)
            owners[goal] = name
        entries[name] = dict(title=title, owns=goals, shared=shared, reuse=roots,
                             conclusion=result, mutations=mutations, routes=[])
    require(set(owners) == required, 'unassigned composition requirements')
    inputs = {}
    for key,fact in facts.items():
        fields = sorted(s+'.'+f for s,group in links['fields'].items() for f,ks in group['links'].items() if key in ks)
        inputs[key] = dict(stage=duties[key], owner=owners.get(key), requires=fact['requires'],
                           sites=fact['sites'], fields=fields)
    routes = {}
    for rule, row in report['rules'].items():
        for goal, obligation in row['obligations'].items():
            if obligation['model']:
                continue
            tag = rule+'/'+goal
            keys = row['correspondence']['inputs'][goal]
            require(keys and set(keys) <= facts.keys(), 'unclassified open route '+tag)
            pending = {owners[k] for k in keys if k in owners}
            route = [name for name in entries if name in pending]
            for name in route:
                entries[name]['routes'].append(tag)
            routes[tag] = dict(inputs=keys, steps=route, other=[k for k in keys if k not in owners])
    require(len(routes) == report['counts']['open'], 'inconsistent open obligation count')
    return dict(steps=entries, requirements=inputs, routes=routes)


def render(data, template):
    require(template.count(MARKER) == 1, 'missing or duplicate B roadmap marker')
    rows = data['steps']
    total = len(data['routes'])
    outside = sum(not x['steps'] for x in data['routes'].values())
    lines = [template.split(MARKER)[0].rstrip(), '', MARKER, '', '## B · Composition work in order', '',
             'Generated with `python3 tools/check_semantics.py --write` from the',
             '[ownership ledger](../../tools/translation_steps.py) and [production sites](translation-correspondence.md).',
             f"Of {total} open obligations, {total-outside} have at least one B input and {outside} depend entirely",
             'on work outside B. The counts below overlap. Each step must also',
             'instantiate its previously proved interfaces in the common translation.', '']
    for name, item in rows.items():
        keys = ', '.join('`'+x+'`' for x in item['owns'])
        uses = ', '.join('[`'+x+'`](../../proofs/'+x.partition('.')[0]+'.lean)' for x in item['reuse'])
        lines.extend([f"### {name} · {item['title']}", '', item['conclusion'], '',
                      f"Owns {keys}. This touches {len(item['routes'])} open obligations.", '',
                      'Reuse '+uses+'.', '', '**Counterexamples.** '+item['mutations'], ''])
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('step', nargs='?', choices=['B'+str(i) for i in range(1,13)])
    parser.add_argument('--json', action='store_true')
    opt = parser.parse_args()
    if __package__:
        from . import translation_gate
    else:
        import translation_gate
    data = translation_gate.inventory()['composition_work']
    if opt.step:
        entry = data['steps'][opt.step]
        keys = set(entry['owns']+entry['shared'])
        routes = {k:data['routes'][k] for k in entry['routes']}
        keys.update(x for r in routes.values() for x in r['inputs'])
        data = dict(steps={opt.step:entry}, routes=routes,
                    requirements={k:v for k,v in data['requirements'].items() if k in keys})
    if opt.json:
        print(json.dumps(data,indent=2))
        return
    for key,item in data['steps'].items():
        print(key, item['title'], '·', len(item['routes']), 'open routes')
        if opt.step:
            print(item['conclusion'])
            for goal in item['owns']+item['shared']:
                row = data['requirements'][goal]
                print(goal, '·', row['requires'])
                print('  '+'\n  '.join(row['sites']))
            print(' '.join(item['routes']))


if __name__ == '__main__':
    main()
