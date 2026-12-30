"""Compile the rest of the reviewed library for the scope audit."""
import concurrent.futures
import graphlib
import heapq
import os
import re
from verification.part_c import check as base


# Peak process footprints from the Mac release audit. A scheduling hint
# never changes the graph, proof inputs, or what Lean has to check.
# The biggest reductions use 6-8 GiB on their own. Give them the full
# proof pool, and keep the remaining large reductions mutually exclusive.
SOLO = frozenset('''
    P3ConstantCases P3GeneralMixedPublicationControls P3GeneralLoanCases
'''.split())
LARGE = SOLO | frozenset('''
    P3GeneralIntersections P3GeneralContractLimits P3RichCases P3StageCases
    P3DriverCases P3PackageCases P3SyntaxTests P3VetConfigSource
    P3GeneralEmbeddedCases P3GeneralFloatCases P3GeneralMixedControls
    P3GeneralProductControls P3MissingCases P3GeneralFormatCases
    P3GeneralLexicalLimits P3InspectionCases P3EnvelopeCases P3SourceRouteTests
    P3GeneralAggregateDeliveryLimits P3GeneralViewCases P3GeneralRowGrowthCases
    P3GeneralContractEarlier P3GeneralMixedJoinedControls P3GeneralTextHeaderLimits
    P3GeneralBigLimits P3GeneralTextCases P3GeneralDebtCases P3GeneralTraceGrowthCases
'''.split())


def schedule(graph, build, workers, costs=None):
    """Build once per module, prioritizing the longest remaining import chains."""
    base.need(workers >= 1, 'at least one Lean worker required')
    base.need(all(set(deps) <= graph.keys() for deps in graph.values()), 'unknown import')
    order = list(graphlib.TopologicalSorter(graph).static_order())
    # Include each module's own cost. Expensive leaf proofs should not
    # all be left to the very end just because nothing imports them.
    costs = costs or {}
    height = dict.fromkeys(order, 0)
    for name in reversed(order):
        height[name] += costs.get(name, 1)
        for dep in graph[name]:
            height[dep] = max(height[dep], height[name])
    todo = graphlib.TopologicalSorter(graph)
    todo.prepare()
    waiting, heavy, active = [], [], {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        while todo.is_active():
            for name in todo.get_ready():
                heapq.heappush(heavy if name in LARGE else waiting, (-height[name], name))
            while len(active) < workers:
                if not SOLO.isdisjoint(active.values()):
                    break
                if heavy and LARGE.isdisjoint(active.values()) and (not waiting or heavy[0] < waiting[0]):
                    if active and heavy[0][1] in SOLO:
                        break  # Drain active work before the next large reduction.
                    _, name = heapq.heappop(heavy)
                elif waiting:
                    _, name = heapq.heappop(waiting)
                else:
                    break
                active[pool.submit(build, name)] = name
            done, _ = concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED)
            for job in done:
                job.result()
                todo.done(active.pop(job))


def dependencies(sources):
    """Inputs are in reviewed order. Generated modules obey that order too."""
    graph = {}
    for name, source in sources.items():
        deps = set(re.findall(r'^import[ \t]+(\w+)', source, re.M)) & sources.keys()
        base.need(deps <= graph.keys(), f'{name} imports a later module: {sorted(deps - graph.keys())}')
        graph[name] = deps
    return graph


def extension():
    modules = {f.stem: f for f in (base.ROOT/'proofs').glob('*.lean')}
    existing, _ = base.imports()
    return {m: set(re.findall(r'^import +(\w+)', base.read(f).decode(), re.M)) &
            (modules.keys()-existing.keys()) for m, f in modules.items() if m not in existing}


def compile_imports(root, search, graph, workers):
    def compile_one(name):
        base.run(['lean', '-DwarningAsError=true', '-o', str(root/(name+'.olean')),
                  f'proofs/{name}.lean'], base.ROOT, search)

    schedule(graph, compile_one, workers)


def extra(root, search, workers=4):
    # Phase 2 owns its bounded cache. Only create missing modules here.
    graph = extension()
    compile_imports(root, search, graph, workers)
    return len(graph)


def rows(review, report):
    """Join the three reviewed identifiers, never just a family name."""
    phase = {}
    for name, t in review['tasks'].items():
        if not t['file'].startswith('13-'):
            phase.setdefault(t['step'], []).append('PartC.'+name)
    routing = review['routing']
    keys = [tuple(t) for t in routing['tickets']]
    known = set(keys)
    base.need(len(known) == len(keys) == 1190, 'damaged ticket set')
    for k in keys:
        family, subject, support = k
        children, proofs = [], []
        if family == 'production':
            proofs = sorted(phase[support])
        elif family in ('companion', 'composition'):
            children = [('production', support, step) for step in routing['stepsByFact'][support]]
        else:
            item = report['rules'][family]['obligations'][subject]
            base.need(support == (item['model'] or 'open'), f'{k}: wrong model')
            if support == 'open':
                full = family+'/'+subject
                children = [('companion',full,f) for f in
                            report['post_composition']['obligations'][full]['inputs']]
            else:
                proofs = item['claims']
        base.need((proofs or children) and set(children) <= known, f'{k}: missing evidence')
        base.need(all(re.fullmatch(r"[A-Za-z0-9_.']+",p) for p in proofs), 'bad theorem label')
        yield k, proofs, children


def index_module(review, report):
    # Named definitions keep the largest expression small and ensure that
    # each proof is shared even when used by many different obligations.
    entries = list(rows(review, report))
    claims = sorted({p for _,ps,_ in entries for p in ps})
    ref = {p:'lemma'+str(i) for i,p in enumerate(claims)}
    key = {k:'ticket'+str(i) for i,(k,_,_) in enumerate(entries)}
    code = ['import P3Register'] + ['import '+m for m in sorted(extension())]
    code += ['namespace Production.Register', 'open PartC',
             'set_option maxRecDepth 8192', 'set_option maxHeartbeats 4000000']
    for p in claims:
        code.append(f'def {ref[p]} : Claim := modelLemma% {p}')
    for k in key:
        code.append(f'def {key[k]} : Ticket := ⟨"'+ '","'.join(k)+'"⟩')
    names = []
    for i,(k,ps,inputs) in enumerate(entries):
        name = 'row'+str(i)
        names.append(name)
        code.append(f'def {name} : Row := ⟨{key[k]},[' + ','.join(ref[p] for p in ps)+
                    '],['+','.join(key[q] for q in inputs)+']⟩')
    code.append('def rows : List Row := [\n  '+',\n  '.join(names)+']')
    code.append(base.with_register('-- INSERT REVIEWED REGISTER',review['routing']))
    code += ['theorem exactKeys : rows.map Row.key = registered := by rfl',
             """theorem allLinked : ∀ r ∈ rows, r.claims ≠ [] ∨ r.needs ≠ [] := by
  have computed : rows.all (fun r => !r.claims.isEmpty || !r.needs.isEmpty) = true := by
    decide +kernel
  intro r mem
  simpa using List.all_eq_true.mp computed r mem""",
             'end Production.Register']
    return '\n'.join(code)+'\n'
