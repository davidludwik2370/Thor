"""Core 8.12a. Review links from model inputs to ordinary compiler sites.

No member of this inventory is a proof of native correspondence. The kernel
separately exports the actual types and premises for review.
"""
from pathlib import Path
import re

if __package__:
    from . import translation_boundary as boundary
else:
    import translation_boundary as boundary

ROOT = boundary.ROOT
LEDGER = boundary.BASE/'translation-correspondence.json'
SIGNATURES = boundary.BASE/'translation-signatures.json'
DOC = LEDGER.with_suffix('.md')
MARKER = '<!-- Core 8.12a inventory -->'
require = boundary.require

# The retained boundary cannot absorb an unproved implementation step.
STAGES = {
    'external': {'8.13d'}, 'specification': {'8.13a', '8.13b', '8.13c'},
    'temporary': {'8.12'+letter for letter in 'cdefgh'},
    'evidence': {'8.12h', '8.13d'},
}
PILOT = {'selection', 'syntax', 'binding', 'types', 'static', 'dispatch',
         'printing', 'cache', 'delivery', 'intent'}


def refs(values, allowed, label):
    require(isinstance(values, list) and values and all(isinstance(x, str) and x for x in values)
            and len(values) == len(set(values)) and (allowed is None or set(values) <= allowed),
            f'{label}: missing, duplicate or unclassified reference')


def site(location, sources, cache):
    """Locate a unique declaration in a reviewed input. Coordinates are for navigation."""
    path, _, name = location.partition('#')
    require(path in sources and sources[path]['group'] != 'proof', f'unreviewed site {location}')
    if not name:
        require(path == location and path in {'thor', 'thor-rust', 'cli/help.json', '.cargo/config.toml',
                                              'rust/Cargo.toml', 'rust/Cargo.lock'},
                f'missing declaration at {location}')
        return dict(file=path, line=1)
    require(re.fullmatch(r'\w+', name), f'bad declaration at {location}')
    if path not in cache:
        cache[path] = (ROOT/path).read_text(encoding='utf8')
    suffix = Path(path).suffix
    if suffix == '.rs':
        pattern = rf'^[ \t]*(?:pub(?:\([^)]*\))? +)?fn +{name}\b'
    elif suffix in ('.odin', '.thor'):
        pattern = rf'^{name}\s*::\s*(?:#\w+\s+)?(?:proc|fn)\b'
    else:
        require(suffix == '.py', f'unsupported declaration at {location}')
        pattern = rf'^def +{name}\('
    src = cache[path]
    hits = list(re.finditer(pattern, src, re.M))
    require(len(hits) == 1, f'missing or ambiguous declaration at {location}')
    return dict(file=path, line=1+src.count('\n', 0, hits[0].start()))


def validate(data, report, review):
    require(set(data) == {'schema','facts','interfaces','routes','pilot','fields'} and
            type(data['schema']) is int and data['schema'] == 1, 'unexpected correspondence schema')
    registry = report['boundary']['assumptions']
    sources = review['sources']
    facts, interfaces = data['facts'], data['interfaces']
    sites, cache, covered = {}, {}, set()
    for key, fact in facts.items():
        owner = key.split('.')[0]
        require(re.fullmatch(r'[a-z]+\.[a-z]+', key) and owner in registry and
                set(fact) == {'stage','requires','sites'} and isinstance(fact['requires'], str)
                and fact['requires'].strip(), f'{key}: invalid production requirement')
        kind = registry[owner]['kind']
        require(fact['stage'] in STAGES[kind], f'{key}: invalid retirement stage')
        refs(fact['sites'], None, key)
        for location in fact['sites']:
            sites[location] = site(location, sources, cache)
        if kind in ('temporary','specification'):
            require(any(sites[x]['file'].startswith(('rust/', 'frontend/', 'runtime/'))
                        and '#' in x and sources[sites[x]['file']]['group'] != 'audit'
                        for x in fact['sites']), f'{key}: no production site')
        covered.add(owner)
    require(covered == registry.keys(), f'missing assumption classes {sorted(registry.keys()-covered)}')
    require({f['stage'] for f in facts.values()} == set.union(*STAGES.values()),
            'missing correspondence stage')

    for name, row in data['fields'].items():
        require(set(row) == {'scope','links'} and row['scope'] in ('all','propositions')
                and row['links'], f'{name}: invalid structure scope')
        for field, inputs in row['links'].items():
            refs(inputs, facts.keys(), f'{name}.{field}')
    proofs = {Path(p).stem for p,r in sources.items() if r['group'] == 'proof'}
    modules = {}
    for name, row in interfaces.items():
        require(set(row) == {'modules','inputs','examples'}, f'{name}: unexpected interface fields')
        refs(row['inputs'], facts.keys(), name)
        refs(row['modules'], proofs, name)
        refs(row['examples'], report['theorems'].keys(), name)
        for mod in row['modules']:
            require(mod not in modules, f'{mod}: duplicate model assignment')
            modules[mod] = name
        for thm in row['examples']:
            require(Path(report['theorems'][thm]['file']).stem in row['modules'],
                    f'{name}: unrelated theorem {thm}')
    require(modules.keys() == proofs, f'unclassified model modules {sorted(proofs-modules.keys())}')

    # Explicitly assign the residual obligations, including one-off splits.
    # A new model or a new gap must trigger review of its old route.
    rules = report['rules']
    missing = {k+'/'+n for k,r in rules.items() for n,o in r['obligations'].items() if not o['model']}
    routes = {}
    for row in data['routes']:
        refs(row['rules'], rules.keys(), 'routes')
        require(len(row) > 1, 'empty obligation route')
        for goal, inputs in row.items():
            if goal == 'rules':
                continue
            refs(inputs, facts.keys(), goal)
            require(any(registry[x.split('.')[0]]['kind'] in ('temporary','evidence') for x in inputs),
                    f'{goal}: missing implementation requirement')
            for k in row['rules']:
                ref = k+'/'+goal
                require(ref not in routes, f'duplicate route for {ref}')
                routes[ref] = inputs
    require(routes.keys() == missing, f'production route mismatch {sorted(routes.keys() ^ missing)}')
    used = {x for row in interfaces.values() for x in row['inputs']} | {x for xs in routes.values() for x in xs}
    require(set(facts)-used <= {'logic.kernel','toolchain.execution'}, f'orphan requirements: {sorted(set(facts)-used)}')
    pilot = data['pilot']
    require(set(pilot) == {'rules','inputs'}, 'unexpected pilot fields')
    refs(pilot['rules'], rules.keys(), 'pilot')
    refs(pilot['inputs'], facts.keys(), 'pilot')
    require(PILOT <= {k.split('.')[0] for k in pilot['inputs']} and
            {'intent.availability','intent.behavior','dispatch.all','delivery.handoff'} <= set(pilot['inputs'])
            and {'binding-immutable','fn-input','fn-result','eval-order','eval-exit'} <= set(pilot['rules']),
            'missing pilot path or end condition')
    return modules, routes, sites


def check_fields(structures, fields):
    """Cover each proof-valued constructor input and selected full interfaces."""
    for name, row in structures.items():
        full = name in fields and fields[name]['scope'] == 'all'
        links = fields[name]['links'] if name in fields else {}
        expected = [b['name'] for b in row['binders'] if full or b['proposition']]
        require(len(expected) == len(set(expected)) and set(expected) == links.keys(),
                f'{name}: review constructor fields {sorted(links.keys() ^ set(expected))}')
        for b in row['binders']:
            if b['name'] in links:
                b['requirements'] = links[b['name']]
    require(fields.keys() <= structures.keys(),
            f'unknown proof structures {sorted(fields.keys()-structures.keys())}')


def build_inputs(compiler, sources):
    """Cross-check the syntax walk against the native build identity inputs."""
    paths = {}
    for kind in ('includes', 'dependencies'):
        for name, digest in compiler[kind].items():
            path = Path(name)
            require(name in sources and sources[name]['sha256'] == digest,
                    f'unreviewed or stale build input {name}')
            require(name in {'rust/Cargo.toml', 'rust/Cargo.lock', 'cli/help.json'} or
                    (path.is_relative_to('rust/src') and path.suffix == '.rs') or
                    (path.is_relative_to('rust/data') and path.suffix == '.json'),
                    f'outside compiler identity: {name}')
            paths[name] = kind
    return paths


def attach(report, review):
    data = boundary.load(LEDGER)
    modules, routes, sites = validate(data, report, review)
    embedded = build_inputs(boundary.load(boundary.CASES)['compiler'], review['sources'])
    signatures = boundary.load(SIGNATURES)
    require(modules.keys() == signatures.keys() and
            all(re.fullmatch('[0-9a-f]{64}', v) for v in signatures.values()),
            'missing or invalid signature review')
    families = data['interfaces']
    for row in report['theorems'].values():
        row['interface'] = modules[Path(row['file']).stem]
    # Keep conservative group reviews distinct from curated primary links.
    # A rule query is self-contained, including locations for each primary link.
    for key, rule in report['rules'].items():
        inputs = {}
        for goal, item in rule['obligations'].items():
            if not item['model']:
                inputs[goal] = routes[key+'/'+goal]
                continue
            owners = {report['theorems'][thm]['interface'] for thm in item['claims']}
            inputs[goal] = sorted({x for name in owners for x in families[name]['inputs']})
        direct = sorted({x for xs in inputs.values() for x in xs})
        rule['correspondence'] = dict(inputs=inputs, requirements={
            x: dict(data['facts'][x], locations=[sites[s] for s in data['facts'][x]['sites']])
            for x in direct})
    report['correspondence'] = dict(data, modules=modules, sites=sites, signatures=signatures,
        build_inputs=embedded,
        groups={g:sorted(x for x in data['facts'] if x.split('.')[0] in ids)
                for g,ids in report['boundary']['surfaces'].items()})


def render(report, template):
    require(template.count(MARKER) == 1, 'missing or repeated correspondence marker')
    c = report['correspondence']
    totals = report['counts']
    lines = [template.split(MARKER)[0].rstrip(), '', MARKER, '', '## Review index', '',
             f"{len(c['facts'])} requirements across {len(report['boundary']['assumptions'])} assumption classes. "
             f"{len(c['modules'])} proof modules in {len(c['interfaces'])} groups. "
             f"{len(c['sites'])} distinct implementation and review locations. "
             f"{sum(len(row['links']) for row in c['fields'].values())} field assignments "
             f"across {len(c['fields'])} structures. "
             f"{totals['open']} of {totals['obligations']} obligations have explicit open routes.",
             '', '| Requirement | Review by | What has to hold | Starting points |',
             '| --- | --- | --- | --- |']
    for name, row in sorted(c['facts'].items(), key=lambda pair: (pair[1]['stage'], pair[0])):
        points = []
        for ref in row['sites']:
            loc = c['sites'][ref]
            label = Path(loc['file']).name + '.' + ref.split('#')[1] if '#' in ref else ref
            points.append(f"[`{label}`](../../{loc['file']}#L{loc['line']})")
        lines.append(f"| `{name}` | {row['stage']} | {row['requires']} | {', '.join(points)} |")
    lines += ['', '## Model inputs to review', '',
              'The examples link into each group. Consult the JSON inventory for every module.',
              '', '| Group | Example theorems | Primary requirements |', '| --- | --- | --- |']
    for name, row in c['interfaces'].items():
        examples = []
        for n in row['examples']:
            t = report['theorems'][n]
            examples.append(f"[`{n}`](../../{t['file']}#L{t['line']})")
        lines.append(f"| {name} | {', '.join(examples)} | {', '.join(row['inputs'])} |")
    return '\n'.join(lines)+'\n'
