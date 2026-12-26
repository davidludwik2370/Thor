"""Checks for Stage 1. A case names a contract, never a verified translation."""
from collections import Counter
import hashlib
import json
import re
import subprocess

from . import catalog as cat


def require(ok, why):
    if not ok:
        raise ValueError(why)


def partition(label, expected, rows):
    """Exactly one primary disposition per alternative. Cross-links may overlap."""
    members = [m for _, group, _, _ in rows for m in group.split()]
    difference = set(expected) ^ set(members)
    duplicates = [k for k, n in Counter(members).items() if n != 1]
    require(not difference and not duplicates,
            f'{label} changed: review {sorted(difference)}, duplicate {duplicates}')


def sdk_files(sdk):
    base = sdk/'core/odin'
    return ((base/'ast/ast.odin').read_text(encoding='utf8'),
            (base/'tokenizer/token.odin').read_text(encoding='utf8'))


def sdk_declarations(ast, tokenizer):
    # Fail on unrecognized syntax inside either declaration rather than
    # dropping future variants with an overly permissive extraction regexp.
    def names(code, header, end, prefix):
        text = re.sub(r'//[^\n]*', '', code)
        require(text.count(header) == 1, f'review SDK declaration {header}')
        block = text.split(header)[1]
        require(end in block, f'incomplete SDK declaration {header}')
        parts = block.split(end, 1)[0].strip().rstrip(',').split(',')
        require(all(re.fullmatch(re.escape(prefix)+r'\w+', s.strip()) for s in parts),
                f'unknown SDK declaration syntax {header}')
        return [s.strip()[len(prefix):] for s in parts]
    require(set(re.findall(r'^(Any_\w+) :: union', ast, re.M)) == set(cat.SDK_UNIONS),
            'SDK syntax unions changed')
    for key, expected in cat.SDK_UNIONS.items():
        require(names(ast, key+' :: union {', '}', '^') == expected, f'SDK {key} variants changed')
    tokens = names(tokenizer, 'Token_Kind :: enum u32 {', 'COUNT,', '')
    require(tokens == cat.SDK_TOKENS, 'SDK Token_Kind names or order changed')
    body = re.sub(r'//[^\n]*', '', tokenizer).split('Token_Kind :: enum u32 {')[1]
    tail = body.split('COUNT,',1)[1].split('}',1)
    require(len(tail)==2 and ''.join(tail[0].split())=='B_Custom_Keyword_Begin=COUNT+1,',
            'review SDK Token_Kind custom range')
    for old, new in cat.ALIASES.items():
        require(re.search(rf'^{old}\s*::\s*{new}\s*$', ast, re.M), f'SDK alias changed: {old}')


def vocabulary(text):
    marker = 'tokens := [Token_Kind.COUNT]string {'
    require(text.count(marker) == 1, 'review token spelling declaration')
    body = text.split(marker)[1].split('\n}', 1)[0]
    values = json.loads('[' + body.strip().rstrip(',') + ']')
    require(len(values) == len(cat.SDK_TOKENS), 'token count changed')
    return dict(zip(cat.SDK_TOKENS, values))


def sdk_check(sdk, vocab, names, reference):
    revision = subprocess.run(['git','-C',str(sdk),'rev-parse','HEAD'], text=True,
                              capture_output=True, check=False)
    require(revision.returncode == 0 and revision.stdout.strip() == reference.PIN,
            'expected an Odin source checkout at the reviewed revision')
    ast, tokenizer = sdk_files(sdk)
    sdk_declarations(ast, tokenizer)
    require(vocab == vocabulary(tokenizer), 'Thor token spellings differ from selected SDK')
    discovered = reference.inventory(sdk)
    require(discovered == names, 'selected SDK attributes, directives or file options differ from review')


def documented(text):
    result = {}
    for key in ('attr','dir','file','feature','vet','analysis'):
        labels = re.findall(r'<a id="'+key+r'-([^"]+)"></a>', text)
        require(labels and len(labels) == len(set(labels)), f'missing or duplicate {key} anchors')
        result[key] = set(labels)
    partition('annotation', {prefix+n for k, prefix in [('attr','@('), ('dir','#'), ('file','#+')]
                             for n in result[k]}, cat.ANNOTATIONS)
    for key in ('feature','vet','analysis'):
        partition(key, result[key], [row for row in cat.OPTIONS if row[0].split('-')[0] == key])
    return result


def precedence(parser, vocab, ranks):
    marker = 'token_precedence :: proc('
    require(parser.count(marker) == 1, 'review precedence declaration')
    source = parser.split(marker)[1].split('\n}', 1)[0]
    require(source.endswith('\n\t}\n\treturn 0'), 'review parser precedence fallback')
    source = source.rsplit('\n\t}', 1)[0]
    seen = set()
    for case in re.split(r'(?m)^\s*case ', source)[1:]:
        labels, body = case.split(':', 1)
        code = ''.join(body.split())
        for name in labels.split(','):
            key = name.strip().removeprefix('.')
            require(key in vocab, f'unrecognized precedence token {key}')
            op = vocab[key]
            require(op in ranks and op not in seen, f'unexpected or duplicate precedence {op}')
            seen.add(op)
            expected = f'return{ranks[op]}'
            if op in {'++', '**'}:
                expected = 'ifp.thor{' + expected + '}return0'
            elif op in {'..', '..<', '..='}:
                expected = 'if!p.allow_range{return0}' + expected
            elif op in {'in', 'not_in'}:
                expected = 'ifp.expr_level<0&&!p.allow_in_expr{return0}' + expected
            require(code == expected, f'parser precedence or guard changed for {op}')
    require(seen == set(ranks), f'missing parser precedence for {set(ranks) - seen}')


def dialect(path, data, scan):
    tokens = [x for x in scan(data, thor=False) if not x.trivia]
    locations = [data.count(b'\n', 0, x.start)+1 for i, x in enumerate(tokens)
                 if i and x.text == 'thor' and tokens[i-1].text == '.']
    expected = Counter(list(cat.DIALECT.get(path, {})))
    if path == 'frontend/parser/parser.odin':
        expected[193] += 1  # p.tok.thor = p.thor reads and sets a mode.
    require(Counter(locations) == expected, f'dialect switch changed: {path} {locations}')


def parser_edits(parser):
    edits = re.findall(r'\bEdit\s*\{([^}]+)\}', parser)
    require(len(edits) == len(cat.EDITS), 'parser edit inventory changed')
    # Check the offsets at the call sites as well as the edits in the plan.
    compact = ''.join(parser.split())
    for fragment in (
        'thor_record_owner(p,name.pos.offset,marker.pos.offset,marker.pos.offset+len(marker.text))',
        'is_mutable,immutable=thor_record_separator(p,names[0].pos.offset,sep)',
        'start:=sep.pos.offsetfinish:=start+len(sep.text)',
        'append(&p.scoped,[3]int{name,start,finish})',
        'append(&p.declaration_separators,[3]int{name,start,finish})',
    ):
        require(compact.count(fragment) == 1, f'parser edit origin changed: {fragment}')
    sites = {
        'field-permission': 'tok.pos.offset,end_pos(directive).offset,',
        'metadata': 'separator.pos.offset,end_pos(gt).offset,',
        'procedure': 'start=start,end=start+2,text=',
        'scoped': 'start,finish,',
        'immutable': 'start,finish,',
    }
    for raw, (name, replacement, _, _) in zip(edits, cat.EDITS):
        start, quote, tail = raw.partition('"')
        require(''.join(start.split()) == sites[name] and (quote + tail).rstrip() == json.dumps(replacement),
                f'parser edit changed: {name}')


def frontend(root, vocab, grammar, scan, ranks):
    parser = (root/'frontend/parser/parser.odin').read_text(encoding='utf8')
    precedence((root/'frontend/parser/precedence.odin').read_text(encoding='utf8'), vocab, ranks)
    parser_edits(parser + (root/'frontend/parser/local_plan.odin').read_text(encoding='utf8'))
    for path in sorted((root/'frontend').rglob('*.odin')):
        if not path.name.endswith('_test.odin'):
            dialect(path.relative_to(root).as_posix(), path.read_bytes().replace(b'\r\n', b'\n'), scan)
    partition('reader form', grammar['forms'], cat.FORMS)
    native = grammar['native']
    sdk = [cat.ALIASES.get(n, n) for n in cat.SDK_NODES]
    require(len(set(sdk)) == len(sdk) and set(native) <= set(sdk), 'unknown SDK node or duplicate alias')
    partition('native alternatives', set(sdk)-set(native), cat.EXCEPTIONS)
    return {n: native.get(cat.ALIASES.get(n,n)) or ['boundary/'+k for k, names, _, _ in cat.EXCEPTIONS
                                                     if n in names.split()] for n in cat.SDK_NODES}


def routes(review):
    old = {b['line']: b['rules'] for b in review['dispatch']}
    require(set(old) | set(cat.ADDITIONAL) == set(cat.ROUTES), 'incomplete dispatch rule links')
    return {line: list(dict.fromkeys(old.get(line, []) + cat.ADDITIONAL.get(line, [])))
            for line in cat.ROUTES}


def rust_case_ids():
    return {(key, name): key+'/'+case for key, rows in cat.RUST_CASES.items()
            for case, members, _, _ in rows for name in members.split()}


def rust_key(kind):
    role, _, name = kind.partition(':')
    if role in ('definition', 'nested'):
        role = 'invoke'
    return role, name


def rust_inputs(root, review, events):
    raw, definitions, included = {}, {}, {}
    stats = Counter()
    observed = []
    allowed = rust_case_ids()
    local = {'kinds': 'rust/src/kind.rs', 'run': 'rust/src/publishing/deps.rs',
             'same_prefix': 'rust/src/permissioncache.rs', 'known': 'rust/src/semantics.rs'}
    local.update({name: 'rust/src/render_plan.rs' for name in ('early', 'typed')})
    for path, fn, kind, span in events:
        if kind == 'dispatch' and path == 'rust/src/lower.rs':
            observed.append(int(span.split(':')[0]))
        require(kind != 'opaque', f'opaque syntax {path}:{span}')
        role, sep, name = kind.partition(':')
        if not sep:
            continue
        if role == 'definition':
            require(name not in definitions and local.get(name) == path, f'unknown macro definition {name}')
            definitions[name] = path
        elif role == 'include':
            item = ((root/path).parent/name).resolve().relative_to(root.resolve()).as_posix()
            require(item in review['sources'], f'unreviewed embedded input {item}')
            included[item] = digest(root/item)
        else:
            key = rust_key(kind)
            require(key in allowed, f'unreviewed {role} {name} in {path}')
            if name.startswith('render_plan::'):
                require(role == 'invoke' and path == 'rust/src/lower.rs' and fn == 'render_inner',
                        f'unreviewed dispatch macro {name}')
            if key[0] == 'invoke' and name in local:
                require(local[name] == path, f'unreviewed use of local macro {name}')
        stats[kind] += 1
    require(observed == list(cat.ROUTES), f'ordered dispatch statements changed: {observed}')
    require(definitions == local, 'local macro definitions changed')
    require(stats['invoke:include_str'] + stats['nested:include_str'] == sum(
        count for name, count in stats.items() if name.startswith('include:')), 'unaccounted embedded input')
    for key, rows in cat.RUST_CASES.items():
        partition(key, {n for role,n in map(rust_key, stats) if role == key}, rows)
    for path in ('rust/Cargo.toml', 'rust/Cargo.lock'):
        raw[path] = digest(root/path)
    return dict(sites=dict(sorted(stats.items())), definitions=definitions,
                includes=included, dependencies=raw)


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b'\r\n', b'\n')).hexdigest()


def basic_declarations(data, scan):
    tokens = [x.text for x in scan(data, thor=True) if not x.trivia]
    depth, names = 0, []
    for index, token in enumerate(tokens):
        if token == '::' and not depth:
            names.append(tokens[index - 1])
        depth += (token == '{') - (token == '}')
        require(depth >= 0, 'unbalanced basic body')
    require(depth == 0 and len(names) == len(set(names)), 'unbalanced or duplicate basic declaration')
    partition('basic declaration', names, cat.LIBRARY)


def clauses(readme, source):
    table = readme.split('#### Clause reference', 1)[-1].split('**Conditional transfer.', 1)[0]
    partition('documented ownership clause', re.findall(r'^\| [\x60](\.\w+)', table, re.M), cat.CLAUSES)
    operations = set(re.findall(r'"(\w+)"\s*=>\s*Access::', source))
    operations.update(re.findall(r'\boperation\s*==\s*"(\w+)"', source))
    partition('implemented ownership clause', {'.'+name for name in operations}, cat.CLAUSES)


def contracts(review, grammar, rules):
    rows = {}
    def add(key, members, refs, meaning):
        require(key not in rows and refs and set(refs) <= set(rules) and meaning.strip(),
                f'missing or duplicate case contract {key}')
        rows[key] = dict(forms=members, rules=list(dict.fromkeys(refs)), meaning=meaning)
    for category, items in [('boundary', cat.EXCEPTIONS), ('syntax', cat.FORMS), ('spelling', cat.SPELLINGS),
                            ('annotation', cat.ANNOTATIONS), ('options', cat.OPTIONS), *cat.RUST_CASES.items(),
                            ('policy', cat.POLICIES),
                            ('clause', cat.CLAUSES), ('effect', cat.EFFECTS), ('basic', cat.LIBRARY)]:
        for name, members, links, meaning in items:
            add(category+'/'+name, members.split(), links.split(), meaning)
    operators = grammar['operators']
    partition('operator', operators, [(k,m,'',desc) for k,(m,desc) in cat.OPERATORS.items()])
    for name, (members, meaning) in cat.OPERATORS.items():
        forms = members.split()
        add('operator/'+name, forms, [key for op in forms for key in operators[op]['rules']], meaning)
    require(set(grammar['flags']) == set(cat.FLAGS), 'review parser flags')
    for name, links in grammar['flags'].items():
        add('flag/'+name, [name], links, cat.FLAGS[name])
    require(set(grammar['punctuation']) == set(cat.ROLES), 'review punctuation roles')
    for name, role in grammar['punctuation'].items():
        add('role/'+name, role['tokens'], role['rules'], cat.ROLES[name])
    for name, text, links, meaning in cat.EDITS:
        add('edit/'+name, [text or 'erase'], links.split(), meaning)
    route_rules = routes(review)
    for line, (name, meaning) in cat.ROUTES.items():
        add('render/'+name, [f'lower.rs:{line}'], route_rules[line], meaning)
    for path, names in cat.DIALECT_IDENTITIES.items():
        require(names.keys() <= cat.DIALECT.get(path, {}).keys(), f'stale dialect identity in {path}')
    for path, locations in cat.DIALECT.items():
        for line, links in locations.items():
            add(cat.dialect_case(path, line), [f'{path}:{line}'], links.split(),
                'Keep this choice specific to the source dialect and restore the surrounding mode.')
    for key, owner in rows.items():
        if key.startswith('syntax/'):
            for name in owner['forms']:
                values = grammar['forms'][name]
                values['rules'] = list(dict.fromkeys(values['rules'] + owner['rules']))
            owner['rules'] = list(dict.fromkeys(
                r for name in owner['forms'] for r in grammar['forms'][name]['rules']))
    covered = {r for row in rows.values() for r in row['rules']}
    require(covered == set(rules), f'missing case contract for {sorted(set(rules)-covered)}')
    for key in covered:
        pending = rules[key]['open']
        require(rules[key]['rule'].strip() and rules[key]['reject'].strip() and
                'extent' in pending and set(pending) <= set(review['goals'].get(key, []))
                and all(text.strip() for text in pending.values()), f'incomplete judgment for {key}')
    for row in rows.values():
        row['obligations'] = [key+'/'+goal for key in row['rules'] for goal in rules[key]['open']]
    return rows
