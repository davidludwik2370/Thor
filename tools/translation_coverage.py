"""Review the translation surface and attribute evidence to *scoped* obligations.

No compiler binary, Cargo dependencies or Lean build are needed to list gaps.
The separate kernel audit checks declaration identity and proof dependencies.
"""
import hashlib
import json
from pathlib import Path
import re
from collections import defaultdict

if __package__:
    from . import check_semantics as spec
else:
    import check_semantics as spec

ROOT = spec.ROOT
REVIEW = ROOT/'docs/validation/translation-review.json'
SUMMARY = ROOT/'docs/validation/translation-coverage.md'
require = spec.require


def audit_inputs(root):
    """Review machinery must not earn translation credit or escape review."""
    for path in ('tools/check_semantics.py', 'tools/check_language_reference.py',
                 'tools/check_vet_proof.py', 'tools/check_vet_source.py',
                 'tools/translation_premises.lean', 'tools/translation_assumptions.py', 'tools/translation_correspondence.py',
                 'docs/validation/translation-correspondence.json', 'docs/validation/translation-signatures.json',
                 'tools/translation_coverage.py', 'tools/translation_scope.py', 'tools/translation_steps.py',
                 'tools/translation_post.py',
                 'tools/translation_boundary.py', 'tools/translation_extensions.py', 'tools/test_compiler.py',
                 'tools/translation_gate.py', 'tests/test_semantics.py', 'tests/index_odin_observer.py',
                 'rust/examples/frontend_observer.rs',
                 'docs/validation/translation-floor.json', 'docs/validation/translation-corpus.json',
                 'docs/validation/grammar-audit/Gap.lean',
                 'docs/validation/grammar-audit/cases.json',
                 '.github/workflows/portable-release.yml', '.github/workflows/patch-release.yml',
                 '.github/workflows/refresh-installer.yml',
                 'docs/validation/translation-boundary.json', 'docs/validation/translation-cases.json',
                 'docs/semantics.json', '.github/workflows/translation.yml'):
        yield root/path
    for pattern in ('test_translation_*.py', 'translation_*.lean'):
        yield from (root/'tests').glob(pattern)
    # Replay evidence can also live in feature-specific test modules.
    floor = root/'docs/validation/translation-floor.json'
    if floor.is_file():
        names = json.loads(floor.read_bytes(), object_pairs_hook=spec.unique)['tests']
        for name in names:
            module = re.match(r'^tests\.(test_\w+)\.', name)
            require(module, f'unrecognized release test module: {name}')
            yield root/'tests'/(module[1]+'.py')
    for pattern in ('*.py', 'src/**/*.rs', 'Cargo.toml', 'Cargo.lock'):
        yield from (root/'tools/scope_ast').glob(pattern)


def inputs(root):
    """Closed file set. A new emitter in an existing module also changes its pin."""
    for directory, pattern in [('rust/src', '*.rs'), ('frontend', '*.odin'),
                               ('runtime', '*.odin'), ('runtime', '*.thor'),
                               ('proofs', '*.lean')]:
        yield from (root/directory).rglob(pattern)
    yield root/'rust/build.rs'
    yield from (root/'rust/data').rglob('*.json')
    for path in ('rust/Cargo.toml', 'rust/Cargo.lock', '.cargo/config.toml',
                 'cli/help.json', 'thor', 'thor-rust'):
        if (root/path).is_file():
            yield root/path
    audits = set(audit_inputs(root))
    yield from (path for path in audits if path.is_file())
    for pattern in ('translation_*.py', 'pass_sites.py', 'verify_translation.py', 'program_accounting.py'):
        for path in (root/'tools').glob(pattern):
            if path not in audits:
                yield path


def fingerprints(root):
    return {f.relative_to(root).as_posix():
            hashlib.sha256(f.read_bytes().replace(b'\r\n', b'\n')).hexdigest()
            for f in sorted(inputs(root))}


def declarations(root):
    """Named, handwritten lemmas in the repository's Lean declaration style.

    This index is for navigation. check_vet_proof audits all module constants,
    including generated and private ones, independently of this index.
    """
    result = {}
    for p in sorted((root/'proofs').rglob('*.lean')):
        stack = []
        for n, line in enumerate(p.read_text(encoding='utf8').splitlines(), 1):
            if line.startswith('namespace '):
                stack.append(line.split()[1])
            elif line.startswith('end ') and stack and line.split()[1] == stack[-1]:
                stack.pop()
            decl = re.match(r"^\s*(private )?(?:theorem|lemma) ([\w.']+)", line)
            if decl:
                name = '.'.join([*stack, decl[2]])
                require(name not in result, f'conflicting theorem {name}')
                result[name] = dict(file=p.relative_to(root).as_posix(), line=n,
                                    private=bool(decl[1]), obligations=[])
        require(not stack, f'unclosed Lean namespace in {p.name}')
    return result


def load_review():
    return json.loads(REVIEW.read_text(encoding='utf8'), object_pairs_hook=spec.unique)


def changes(recorded, actual):
    return [f'{p} {actual.get(p, "removed")}' for p in sorted(recorded.keys() | actual.keys())
            if recorded.get(p) != actual.get(p)]


def render_branches(body, plan, start):
    """Locate every labelled probe and the remaining outer fallback decisions."""
    branches = []
    labels = []
    calls = []
    phase = None
    for i, line in enumerate(body.splitlines(), start):
        if line.startswith('        render_plan::'):
            phase = line.split('::')[1].split('!')[0]
            extra = ', native_type_operand' if phase == 'typed' else ''
            require(line == f'        render_plan::{phase}! {{ kind.as_str(), node.op.as_str(), self.source.thor{extra};',
                    'unexpected render dispatch operands')
            calls.append(phase)
        elif phase:
            if line == '        }':
                phase = None
            elif match := re.fullmatch(r'            (\w+) \{', line):
                labels.append(match[1])
                branches.append(i)
        elif re.match(r'^        (?:if |let (?:switch_arg|mut inserts|readonly_data) =)', line):
            branches.append(i)
    names = re.findall(r'^        (\w+) \$\1:block$', plan, re.M)
    require(calls == ['early', 'typed'] and phase is None and names and labels == names
            and len(names) == len(set(names)), 'unexpected render dispatch order or missing handler')
    return branches


def check_surface(review, root, keys):
    require(set(review) == {'schema','sources','groups','dispatch','supporting','goals','syntax','functions'} and
            type(review['schema']) is int and review['schema'] == 1, 'unexpected review schema')
    indexed = review['sources']
    drift = changes({p: meta['sha256'] for p, meta in indexed.items()}, fingerprints(root))
    require(not drift, 'translation surface changed, review obligations before updating pins\n' +
            '\n'.join(drift))
    groups = review['groups']
    audits = {p.relative_to(root).as_posix() for p in audit_inputs(root)}
    require({p for p,r in indexed.items() if r['group'] == 'audit'} == audits
            and groups.get('audit') == [] and groups.get('proof') == [],
            'review audit inputs separately from production and proof evidence')
    require({p for p,r in indexed.items() if r['group'] == 'proof'} ==
            {p for p in indexed if p.startswith('proofs/')} and
            {p for p,r in indexed.items() if r['group'] == 'ancillary'} ==
            {'rust/src/help.rs', 'rust/src/project_template.rs'} and groups.get('ancillary') == [],
            'unclassified production path in a reserved group')
    used, links = set(), defaultdict(list)
    for path, row in indexed.items():
        require(set(row) == {'sha256','group'}, f'bad source record for {path}')
        group = row['group']
        require(group in groups, f'{path}: missing group {group}')
        used.add(group)
        for key in groups[group]:
            links[key].append(path)
    require(used == set(groups), 'unreferenced review group')
    for group, rules in groups.items():
        require(isinstance(rules, list) and (rules or group in ('proof', 'ancillary', 'audit'))
                and len(set(rules)) == len(rules)
                and set(rules) <= keys, f'{group}: unknown or duplicate rule')
    require(set(links) == keys, f'rules without source links {sorted(keys-set(links))}')
    kinds = (root/'rust/src/kind.rs').read_text(encoding='utf8')
    declarations = re.findall(r'^kinds!\s*\{([^}]+)\}', kinds, re.M)
    require(len(declarations) == 1, 'review the Kind declaration format')
    syntax = review['syntax']
    tags = {s.strip() for s in declarations[0].split(',') if s.strip()}
    require(tags == set(syntax), f'syntax tag drift {sorted(tags ^ set(syntax))}')
    for tag, refs in syntax.items():
        require(refs and set(refs) <= keys and len(set(refs)) == len(refs),
                f'{tag}: missing or invalid rule link')
    # This ordered index locates the outer choices of the central dispatcher.
    # The file pins also cover nested arms, macros, helpers and inline changes.
    src = (root/'rust/src/lower.rs').read_text(encoding='utf8')
    functions = re.findall(r'^(?:    )?(?:pub(?:\([^)]*\))? +)?fn +(\w+)', src, re.M)
    require(sorted(functions) == sorted(review['functions']), 'unclassified lower.rs function')
    for name, refs in review['functions'].items():
        require(refs and set(refs) <= keys and len(set(refs)) == len(refs),
                f'{name}: invalid lowering rule link')
    modules = re.findall(r'^#\[path = "(\w+\.rs)"\]', src, re.M)
    for module in modules:
        row = indexed.get('rust/src/' + module)
        require(row and groups[row['group']], f'{module}: unclassified lowering module')
    begin = src.index('    fn render_inner(')
    body = src[begin:src.index('    fn child_contexts(', begin)]
    plan = (root/'rust/src/render_plan.rs').read_text(encoding='utf8')
    branches = render_branches(body, plan, 1+src[:begin].count('\n'))
    require([b['line'] for b in review['dispatch']] == branches,
            'unclassified render_inner branch or moved source location')
    for b in review['dispatch']:
        require(set(b) == {'line','rules'} and b['rules'] and set(b['rules']) <= keys
                and len(b['rules']) == len(set(b['rules'])),
                f'invalid render_inner attribution at {b["line"]}')
    return links, modules


def inventory(rules, root=ROOT, review=None):
    review = load_review() if review is None else review
    keys = {r['id'] for r in rules}
    links, modules = check_surface(review, root, keys)
    require(set(review['goals']) == keys, 'missing or unreviewed rule obligations')
    theorem = declarations(root)
    rows = {}
    for rule in rules:
        key = rule['id']
        work = {}
        for e in rule.get('lean', []):
            name = e['obligation']
            for claim in e['claims']:
                require(claim in theorem, f'{key}: theorem absent from declaration index {claim}')
                theorem[claim]['obligations'].append(f'{key}/{name}')
            # Keep dimensions independent. A replay test may use only a
            # projection. Neither a test nor an abstract lemma proves linkage.
            work[name] = dict(scope=e['scope'], model=e['definition'], claims=e['claims'],
                              composition=e.get('composition', []), replay=e.get('validation'))
        for name, scope in rule['open'].items():
            require(name not in work, f'{key}: ambiguous obligation {name}')
            work[name] = dict(scope=scope, model=None, claims=[], composition=[], replay=None)
        require(sorted(work) == sorted(review['goals'][key]), f'{key}: obligation inventory changed')
        rows[key] = dict(kind=rule['kind'], section=rule['section'], spec=rule['rule'], reject=rule['reject'],
                         tags=[tag for tag, refs in review['syntax'].items() if key in refs],
                         functions=[fn for fn, refs in review['functions'].items() if key in refs],
                         sources=links[key], branches=[b['line'] for b in review['dispatch']
                                                      if key in b['rules']],
                         tests=rule['tests'], obligations=work)
    for role, names in review['supporting'].items():
        require(role in ('model-helper','private-helper','vet-only','source-check'),
                f'unknown proof role {role}')
        for name in names:
            require(name in theorem and not theorem[name]['obligations'] and 'role' not in theorem[name],
                    f'unrecognized or double-counted supporting theorem {name}')
            require(theorem[name]['private'] == (role == 'private-helper'), f'{name}: visibility changed')
            theorem[name]['role'] = role
    missing = [n for n,t in theorem.items() if not t['obligations'] and 'role' not in t]
    require(not missing, f'unclassified named theorems {missing}')
    return dict(schema=1, rules=rows, theorems=theorem,
                surface=dict(files=len(review['sources']), tags=len(review['syntax']),
                             functions=len(review['functions']), modules=len(modules),
                             dispatcher=len(review['dispatch'])))


def counts(rows):
    rows = list(rows)
    goals = [g for r in rows for g in r['obligations'].values()]
    return dict(rules=len(rows), obligations=len(goals),
                model=sum(g['model'] is not None for g in goals),
                theorem=sum(bool(g['claims']) for g in goals),
                replay=sum(bool(g['replay']) for g in goals),
                composition=sum(bool(g['composition']) for g in goals),
                open=sum(g['model'] is None for g in goals))


def connections(rows):
    """Partition scoped theorems by evidence on that same obligation."""
    result = dict(both=0, output_only=0, composition_only=0, neither=0)
    for row in rows:
        for g in row['obligations'].values():
            if not g['claims']:
                continue
            replay = g['replay']
            output = replay and replay['mode'] in ('odin', 'program', 'project')
            if g['composition']:
                key = 'both' if output else 'composition_only'
            else:
                key = 'output_only' if output else 'neither'
            result[key] += 1
    return result


def render(report):
    rows, claims = report['rules'], report['theorems']
    used = sum(bool(t['obligations']) for t in claims.values())
    source = report['surface']
    linked = connections(rows.values())
    missing = [key for key, row in rows.items() if not counts([row])['theorem']]
    modes = [g['replay']['mode'] for row in rows.values() for g in row['obligations'].values() if g['replay']]
    lines = ['# Translation verification by obligation', '',
        'Generated by `tools/check_semantics.py --write` from the [rule inventory](../semantics.json)',
        'and [implementation review](translation-review.json). See the [review procedure](translation-review.md)',
        'and [typed boundary](translation-boundary.md).',
        '', '**No whole-language completeness claim.** Each row counts scoped obligations.',
        'A model is a named definition. A theorem applies only to its stated scope.',
        'Replay links a reader test to that scope. Composition identifies a reviewed context theorem.',
        'These columns overlap. Open items are separate known gaps without a matching model here.',
        'A test link identifies which test to run. None of these counts measures a percentage of correctness.',
        '', f'{used} of {len(claims)} handwritten theorems have direct rule links. The remaining',
        f'{len(claims)-used} are classified separately and earn no translation credit.',
        'Compiler-generated declarations are included in the kernel audit only.', '',
        f"Review covers {source['files']} files, {source['tags']} syntax tags, {source['functions']} functions in",
        f"`lower.rs`, {source['modules']} lowering modules and {source['dispatcher']} outer dispatch choices.",
        'These links locate code to review. They do not prove that the reader captures every branch.', '',
        f"Replay links comprise {modes.count('source')} source checks, {modes.count('odin')} Odin site checks,",
        f"{modes.count('program')} program checks and {modes.count('project')} project checks. Each number",
        'counts scoped obligations with that kind of link. One test can support several obligations.', '',
        '| Area | Rules | Obligations | Model | Theorem | Replay | Composition | Open |',
        '| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |']
    kinds = sorted({r['kind'] for r in rows.values()})
    for k in [*kinds, 'Total']:
        metrics = counts(r for r in rows.values() if k == 'Total' or r['kind'] == k)
        lines.append('| '+k+' | '+' | '.join(map(str,metrics.values()))+' |')
    lines += ['', '## Connecting proofs to output', '',
              'Each theorem-backed obligation appears once here. Source-only replay',
              'does not check emitted Odin. Both links must concern the same obligation,',
              'even if other obligations for its rule have stronger evidence.', '',
              '| Evidence | Composition link | No composition link |',
              '| --- | ---: | ---: |',
              f"| Output replay | {linked['both']} | {linked['output_only']} |",
              f"| No output replay | {linked['composition_only']} | {linked['neither']} |", '',
              'Even the top left cell can have unproved assumptions about the operands,',
              'the reader or the surrounding program.', '',
              f'## Rules without a linked theorem ({len(missing)})', '',
              ', '.join(f'[{key}](../language-rules.md#{key})' for key in missing) or 'None',
              '', '## Individual rules', '',
              'Select a rule to see its precise claims, tests and outstanding work.',
              'The last column lists known gaps beyond the scoped proofs.', '',
              '| Rule | Area | Theorem | Replay | Composition | Open work |',
              '| --- | --- | ---: | ---: | ---: | --- |']
    for key, row in rows.items():
        m = counts([row])
        gaps = '<br>'.join(g['scope'].replace('|', r'\|') for g in row['obligations'].values() if not g['model'])
        lines.append(f"| [{key}](../language-rules.md#{key}) | {row['kind']} | {m['theorem']} | "
                     f"{m['replay']} | {m['composition']} | {gaps} |")
    return '\n'.join(lines)+'\n'
