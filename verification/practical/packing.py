"""Larger release fixtures, built from the same independent program descriptions.

Only combine rows whose individual observations are checked. A vet verdict
describes the whole package, so each vet input keeps its original boundary.
Keep single-fault diagnostics and the standalone 16-seed campaign intact.
"""
from dataclasses import replace
from itertools import chain

from . import bounded, campaign, checks as ch, differential, programs as g, rewrites


def chunks(items, size):
    for start in range(0, len(items), size):
        yield items[start:start+size]


def comparison(name, entries):
    # The seed is only a suffix on emitted procedure names. Apply each
    # rewrite to the original tree first, then give it a disjoint suffix.
    programs, expected, edits = [], [], []
    for index, (rules, seed) in enumerate(entries):
        original = g.generate(seed)
        program = replace(rewrites.rewrite(original, rules), seed=index)
        programs.append(program)
        expected.extend(g.outcomes(original))
        edits.append(rewrites.spell(program, rules))
    text = g.source(programs)
    for old, new in edits:
        ch.require(text.count(old)==1, 'ambiguous packed rewrite site')
        text = text.replace(old, new)
    if any('specialize' in rules for rules, _ in entries):
        text += rewrites.SPECIAL
    return ch.Case(name, name, text, tuple(expected))


def fixtures(suite):
    """Yield a batch name, original row identities, row width and a subset renderer."""
    if suite == 'differential':
        seeds = tuple(chain.from_iterable(group for group, fault in campaign.plan() if not fault))
        for group in chunks(seeds, 48):
            for index in (0, 1):
                name = 'pack-'+('odin-' if index==0 else 'thor-')+str(group[0])
                def render(ids, index=index, name=name):
                    return replace(differential.cases(ids)[index], name=name)
                yield name, group, 2, render
    elif suite == 'rewrites':
        for i, group in enumerate(chunks(tuple(rewrites.variants(False)), 5)):
            name = f'pack-rewrite-{i}'
            rows = {('+'.join(rules) or 'identity')+'/'+str(seed):(rules,seed)
                    for rules in group for seed in rewrites.SEEDS}
            def render(ids, rows=rows, name=name):
                return comparison(name, [rows[key] for key in ids])
            yield name, tuple(rows), 2, render
    elif suite == 'bounded':
        # A row includes both outcomes. Keep the original arm indices
        # for reduction, and give procedures distinct names across families.
        for i, group in enumerate(chunks(tuple(bounded.products()), 6)):
            name = f'pack-good-{i}'
            rows = {}
            for j, (family, probes) in enumerate(group):
                for k, probe in enumerate(probes):
                    if probe.errors:
                        continue
                    old = probe.text[0].split()[0]
                    new = f'group{j}_{old}'
                    rows[f'{family}/{k}'] = replace(probe,
                        text=(new+probe.text[0][len(old):], *probe.text[1:]),
                        calls=tuple(call.replace(old+'(', new+'(') for call in probe.calls))
            def render(ids, rows=rows, name=name):
                return bounded.assemble(name, name, [rows[key] for key in ids])
            yield name, tuple(rows), 1, render
    else:
        raise ValueError('unknown comparison suite')


def plan(suite):
    # Start costly optimized builds early so the smaller checks fill gaps
    # at the end. Profiles, policies and cold/warm histories are unchanged.
    profiles = sorted(ch.PROFILES, key=lambda p:p not in ('release','unchecked'))
    for name, ids, width, render in fixtures(suite):
        case = render(ids)
        ch.require(len(set(ids))==len(ids) and len(case.lines)==len(ids)*width,
                   'incomplete packed rows')
        if suite == 'differential':
            commands = ['odin'] if name.startswith('pack-odin-') else ['build','run','transpile']
            yield from ch.jobs(case, commands, profiles, ch.CONFIG['modes'])
        else:
            yield from ch.jobs(case, ['run'], profiles)
    if suite == 'differential':
        yield from (job for job in differential.plan() if not job.case.lines)
    elif suite == 'rewrites':
        for case in rewrites.guard_cases():
            yield from ch.jobs(case, ['run'])
    else:
        for family, probes in bounded.products():
            bad = [p for p in probes if p.errors]
            # Do not merge across diagnostic families. assemble rebases every
            # source location and checks.diagnostic consumes each exactly once.
            case = bounded.assemble(family+'-bad-all', family, bad)
            yield from ch.jobs(case, ['build'])
