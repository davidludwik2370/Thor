"""Compile the rest of the reviewed library for the scope audit."""
import concurrent.futures
import graphlib
import os
import re
from verification.part_c import check as base


def extension():
    modules = {f.stem: f for f in (base.ROOT/'proofs').glob('*.lean')}
    existing, _ = base.imports()
    return {m: set(re.findall(r'^import +(\w+)', base.read(f).decode(), re.M)) &
            (modules.keys()-existing.keys()) for m, f in modules.items() if m not in existing}


def extra(root, search):
    # Phase 2 owns its bounded cache. Only create missing modules here.
    graph = extension()

    def compile_one(name):
        base.run(['lean', '-DwarningAsError=true', '-o', str(root/(name+'.olean')),
                  f'proofs/{name}.lean'], base.ROOT, search)

    ready = graphlib.TopologicalSorter(graph)
    ready.prepare()
    jobs = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        while ready.is_active():
            for name in ready.get_ready():
                jobs[pool.submit(compile_one, name)] = name
            results, _ = concurrent.futures.wait(jobs, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in results:
                future.result()
                ready.done(jobs.pop(future))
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
