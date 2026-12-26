#!/usr/bin/env python3
"""Audit control decisions in the compiler, frontend and bundled runtime.

Source coordinates identify review obligations, not completed proofs. The
manifest covers both the list of decisions and the code choosing them. Use
--show to inspect a file, --rule to trace a rule, --propose to stage a diff.
"""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
import hashlib
from itertools import product
import string
import json
from pathlib import Path
import re
import subprocess

if __package__:
    from . import check_semantics as spec, translation_coverage as coverage
    from . import check_language_reference as reference
    from .scope_ast import checks, catalog, language
    from .translation_artifacts import MODES, PROFILES, TARGETS
    from .translation_structure import FAMILY, PREC, SYNTHETIC
    from .translation_lex import OP, scan_source
else:
    import check_semantics as spec
    import translation_coverage as coverage
    import check_language_reference as reference
    from scope_ast import checks, catalog, language
    from translation_artifacts import MODES, PROFILES, TARGETS
    from translation_structure import FAMILY, PREC, SYNTHETIC
    from translation_lex import OP, scan_source

ROOT = spec.ROOT
BASE = ROOT / 'docs/validation/translation-cases.json'
require = spec.require

# Native AST cases and parser overlays are different inventories. Some
# overlays do not introduce a Kind. Other is accepted only after classification.
FLAGS = {
    'PureFunction': ['fn-input', 'fn-result', 'fn-named'],
    'PureFunctionType': ['fn-callback'], 'ImplicitReturn': ['fn-tail'],
    'MatrixRowMajor': ['program-odin'], 'MatrixColumnMajor': ['program-odin'],
}
OPERATOR = {
    **{op: ['program-odin','eval-order'] for op in ('&~','<<','>>','%%')},
    **{op: ['program-odin','eval-order','collection-set'] for op in ('|','~','&')},
    **{op: ['program-odin','eval-order','number-big'] for op in ('<','<=','>','>=')},
    **{op: ['program-odin','eval-order','number-big','collection-set'] for op in ('==','!=')},
    **{op: ['expr-struct','number-big','program-odin'] for op in ('+','/','%')},
    '-': ['expr-struct','number-big','program-odin','collection-set'],
    '**': ['expr-power'], '++': ['expr-concat'], '*': ['expr-repeat','expr-struct','number-big','program-odin'],
    'in': ['expr-membership', 'expr-interval', 'expr-constraint', 'collection-set'],
    'not_in': ['expr-membership', 'expr-interval', 'expr-constraint', 'collection-set'],
    'if': ['expr-ternary'], '?': ['expr-ternary'], 'when': ['phase-policy'],
    'or_else': ['optional-list'], '&&': ['eval-choice'], '||': ['eval-choice'],
    '..': ['expr-interval'], '..<': ['expr-interval'], '..=': ['expr-interval'],
}


# Separate operator spelling from context. For example, ** may be
# exponentiation or the prefix unpack operator, and ~ also marks owners.
def punctuation():
    groups = {
        'group': ('( ) [ ] { } , ;', ['program-odin','eval-order']),
        'prefix': ('! + - & ^ ~', ['program-odin','storage-access','number-big']),
        'suffix': ('^', ['program-odin','storage-access']),
        'unsupported-step': ('--', ['tool-errors']),
        'undefined': ('---', ['program-odin']),
        'member': ('. ->', ['names-scope','call-site']),
        'declaration': (': :: := :> ~', ['binding-immutable','scope-owner','call-default']),
        'directive': ('@ # $', ['contract-check','emit-policy','call-type','phase-run']),
        'write': ('= += -= *= /= %= %%= &= |= ~= &~= <<= >>= &&= ||= **=',
                  ['emit-assignment','eval-order','expr-struct','expr-power','collection-set','number-big']),
        'expand': ('**', ['program-odin','eval-order']),
    }
    roles = {k: dict(tokens=ops.split(), rules=refs) for k,(ops,refs) in groups.items()}
    unknown = set(PREC) ^ set(OPERATOR)
    require(not unknown, f'unclassified expression operators {sorted(unknown)}')
    spellings = {op for op in PREC if not op[0].isalpha()}
    spellings.update(op for row in roles.values() for op in row['tokens'])
    tokens = {word for n in (1,2,3) for word in map(''.join, product(string.punctuation, repeat=n))
              if OP.fullmatch(word)}
    require(tokens == spellings, f'unclassified punctuation {sorted(tokens ^ spellings)}')
    return roles


def grammar(review, root=ROOT):
    tags = review['syntax']
    expected = set(tags) - {'Other'}
    require(expected == set(FAMILY), f'unreviewed grammar tags {sorted(expected ^ set(FAMILY))}')
    rows = {k: dict(family=FAMILY[k], rules=tags[k]) for k in sorted(FAMILY)}
    output = (root/'frontend/main.odin').read_text()
    walk = output.split('switch n in node.derived {',1)[1].split('index := len(state.out.nodes)',1)[0]
    cases = re.split(r'(?m)^    case ',walk)[1:]
    native = {}
    for case in cases:
        lhs, body = case.split(':',1)
        names = re.findall(r'\^ast\.(\w+)', lhs)
        choices = re.findall(r'info\.kind\s*=\s*"(\w+)"|else\s+"([A-Z]\w+)"', body)
        kinds = sorted({a or b for a,b in choices})
        if names == ['Branch_Stmt']:
            require(not kinds and 'info.op = n.tok.text' in body and 'info.roles["label"] = span(n.label)' in body,
                    'review untagged branch operation and label')
            kinds = ['Branch']
        require(names and kinds and set(kinds) <= expected, f'unknown frontend alternative {lhs} {kinds}')
        for name in names:
            require(name not in native, f'duplicate AST variant {name}')
            native[name] = kinds
    overlays = set()
    for p in (root/'frontend/parser').glob('*.odin'):
        text = p.read_text()
        overlays.update(re.findall(r'Feature\s*\{\s*kind\s*=\s*"(\w+)"',text))
        for line in text.splitlines():
            if re.search(r'\b(?:kind|feature_kind)\s*:?=\s*"[A-Z]',line):
                overlays.update(re.findall(r'"([A-Z]\w+)"',line))
    require(overlays == set(FLAGS) | set(SYNTHETIC) | {'CompileSwitch', 'ComprehensionBody'},
            f'unreviewed parser overlay {sorted(overlays)}')
    emitted = {k for v in native.values() for k in v} | overlays | {'Comment','SelectorCall'}
    require(expected == emitted - set(FLAGS), f'unaccounted AST tags {expected ^ (emitted-set(FLAGS))}')
    return dict(forms=rows, native=native, flags={k:v.copy() for k,v in FLAGS.items()}, punctuation=punctuation(),
                operators={op: dict(rank=rank, rules=OPERATOR[op].copy())
                           for op,rank in PREC.items()})


def rust_cases(root, files):
    # Keep the review crate out of the shipping build. Its lockfile uses
    # the same versions as rust/Cargo.lock. No crate is needed for a build.
    proc = subprocess.run(['cargo','run','--quiet','--locked','--manifest-path',
                           'tools/scope_ast/Cargo.toml','--target-dir','rust/target/scope',
                           '--',*files], cwd=root, stdout=subprocess.PIPE, text=True, check=True)
    for line in proc.stdout.splitlines():
        path, fn, kind, span = line.split('\t')
        yield path, fn, kind, span


def odin_cases(path, data):
    # Token positions, not a line regexp. Quoted strings and nested comments
    # cannot invent cases. Include conditional expressions and compile-time when.
    tokens = [t for t in scan_source(data, thor=path.endswith('.thor')) if not t.trivia]
    fn = '<module>'
    frames = []
    pending = None
    for i, t in enumerate(tokens):
        if path.startswith('frontend/') and i and t.text == 'thor' and tokens[i-1].text == '.':
            yield path, fn, 'dialect', f'byte-{t.start}-{t.end}'
        if path == 'runtime/basic/basic.thor' and not frames and t.text == '::' and i:
            name = tokens[i-1]
            yield path, name.text, 'binding', f'byte-{name.start}-{name.end}'
        if t.text in ('proc','fn') and i >= 2 and tokens[i-1].text == '::':
            pending = tokens[i-2].text
        if t.text == '{':
            frames.append(fn)
            fn = pending or fn
            pending = None
        elif t.text == '}' and frames:
            fn = frames.pop()
            pending = None
        elif t.text == ';':
            pending = None
        if t.text in ('proc','fn','switch','case','if','else','when','for','return',
                      'or_return','or_break','or_continue','or_else','or_panic','?',
                      'break','continue','fallthrough','&&','||','#'):
            yield path, pending or fn, t.text, f'byte-{t.start}-{t.end}'


def subjects(path, fn, line, review, routes):
    if path == 'rust/src/scalar.rs' or (path == 'rust/src/project.rs' and fn in ('start', 'scalar_file')):
        return ['program-selection','program-odin','names-scope','binding-immutable','fn-tail',
                'fn-input','fn-result','eval-order','eval-exit','emit-policy']
    if path == 'rust/src/lower.rs':
        if fn == 'render_inner':
            for start in reversed(routes):
                if start <= line:
                    return routes[start]
        if fn in review['functions']:
            return review['functions'][fn]
    if path == 'rust/src/access.rs':
        if 'assignment' in fn:
            return ['emit-assignment','index-sequence','eval-order','storage-access']
        if fn == 'access':
            return ['index-sequence','index-view','storage-access','eval-order','eval-trap']
    if path == 'frontend/main.odin' and fn == 'visit':
        return ['program-odin','names-location']
    if path in catalog.DIALECT and line in catalog.DIALECT[path]:
        return catalog.DIALECT[path][line].split()
    group = review['sources'][path]['group']
    return review['groups'][group]


def span_text(lines, span):
    first, left, last, right = map(int, re.split('[:-]', span))
    if first == last:
        return lines[first-1][left:right]
    return lines[first-1][left:] + ''.join(lines[first:last-1]) + lines[last-1][:right]


def collect(root, review, cases, inspect=None):
    counts = Counter()
    hashes = defaultdict(hashlib.sha256)
    current = None
    routes = checks.routes(review)
    rust_ids = checks.rust_case_ids()
    basic_ids = {name: 'basic/'+key for key,members,_,_ in catalog.LIBRARY for name in members.split()}
    rust_links = {(role, name): refs.split() for role, items in catalog.RUST_CASES.items()
                  for _, members, refs, _ in items for name in members.split()}
    basic_links = {name: refs.split() for _, members, refs, _ in catalog.LIBRARY for name in members.split()}
    for path, fn, kind, span in cases:
        if path != current:
            current = path
            if path.endswith('.rs'):
                lines = (root/path).read_text(encoding='utf8').splitlines(keepends=True)
            elif path in catalog.DIALECT:
                data = (root/path).read_bytes().replace(b'\r\n', b'\n')
                newlines = [i for i,c in enumerate(data) if c == 10]
        line = None
        if path.endswith('.rs'):
            line = int(span.split(':')[0])
        elif path in catalog.DIALECT:
            line = bisect_left(newlines, int(span.split('-')[1])) + 1
        rules = subjects(path,fn,line,review,routes)
        if path == 'runtime/basic/basic.thor':
            rules = basic_links.get(fn, rules)
        if ':' in kind:
            rules = list(dict.fromkeys(rules + rust_links.get(checks.rust_key(kind), [])))
        require(rules or review['sources'][path]['group']=='ancillary', f'no rules for {path}/{fn}')
        tag = f'{path}/{fn}/{kind}@{span}'
        if path.endswith('.rs'):
            # Include the choice, even when a changed predicate occupies
            # exactly the same span. Column indices count Unicode scalars.
            fragment = span_text(lines, span)
            tag += '/' + hashlib.sha256(fragment.encode()).hexdigest()[:16]
        if inspect:
            ids = []
            if path == 'rust/src/lower.rs' and fn == 'render_inner':
                start = next((n for n in reversed(routes) if n <= line), None)
                if start:
                    ids.append('render/'+catalog.ROUTES[start][0])
            if path == 'runtime/basic/basic.thor' and fn in basic_ids:
                ids.append(basic_ids[fn])
            if line in catalog.DIALECT.get(path, {}):
                ids.append(catalog.dialect_case(path, line))
            if checks.rust_key(kind) in rust_ids:
                ids.append(rust_ids[checks.rust_key(kind)])
            inspect(tag, path, rules, ids)
        hashes[path].update((tag+' '+','.join(rules)+'\n').encode())
        counts[path] += 1
    return {p: [counts[p], h.hexdigest()] for p,h in sorted(hashes.items())}


def generate(review, rules, inspect=None, sdk=None):
    rust, odin = [], []
    for p in sorted(review['sources']):
        if review['sources'][p]['group'] == 'audit':
            continue
        if p.endswith('.rs'):
            rust.append(p)
        elif p.endswith(('.odin','.thor')) and not p.endswith('_test.odin'):
            odin.append(p)
    extra = []
    def decisions():
        for row in rust_cases(ROOT,rust):
            if ':' in row[2] or row[2] in ('opaque','dispatch'):
                extra.append(row)
            yield row
        for path in odin:
            data = (ROOT/path).read_bytes().replace(b'\r\n',b'\n')
            yield from odin_cases(path,data)
    table = collect(ROOT,review,decisions(),inspect)
    missing = set(rust+odin)-set(table)
    require(not missing, f'implementation files without review sites: {sorted(missing)}')
    grammar_rows = grammar(review)
    pin = json.loads((ROOT/'rust/data/noalloc-io-sdk.json').read_text(encoding='utf8'))
    require((pin.get('revision') or pin['reviewed_sdk_revision']) == reference.PIN,
            'review language reference against selected SDK')
    checks.basic_declarations((ROOT/'runtime/basic/basic.thor').read_bytes(), scan_source)
    checks.clauses((ROOT/'README.md').read_text(encoding='utf8'),
                   (ROOT/'rust/src/memory_claim.rs').read_text(encoding='utf8'))
    vocab = checks.vocabulary((ROOT/'frontend/tokenizer/token.odin').read_text(encoding='utf8'))
    names = checks.documented(reference.REFERENCE.read_text(encoding='utf8'))
    if sdk:
        checks.sdk_check(sdk, vocab, names, reference)
        language.sdk(sdk, vocab)
    language.check_visitor((ROOT/'frontend/main.odin').read_text(encoding='utf8'),
                           (ROOT/'frontend/parser/thor_expressions.odin').read_text(encoding='utf8'))
    language.check_rust((ROOT/'rust/src/kind.rs').read_text(encoding='utf8'), grammar_rows['forms'])
    nodes = checks.frontend(ROOT, vocab, grammar_rows, scan_source, PREC)
    compiler = checks.rust_inputs(ROOT, review, extra)
    cases = checks.contracts(review, grammar_rows, rules)
    require(set(cases['policy/fold']['forms']) == set(MODES), 'review compile-time modes')
    for group in ('forms','operators','flags','punctuation'):
        for label, item in grammar_rows[group].items():
            refs = item if group=='flags' else item['rules']
            require(refs and set(refs) <= set(rules), f'{label}: unrecognized scope link')
    judgments = {key:dict(rule=r['rule'], reject=r['reject'], open=r['open'], obligations=review['goals'][key])
                 for key,r in rules.items()}
    return dict(schema=2, grammar=grammar_rows, decisions=table, contracts=cases, judgments=judgments,
                sdk=dict(revision=reference.PIN, nodes=nodes, unions=catalog.SDK_UNIONS, tokens=vocab),
                compiler=compiler, assumptions=[list(row) for row in catalog.ASSUMPTIONS],
                configurations=dict(profiles={k:list(v) for k,v in PROFILES.items()}, modes=list(MODES), targets=TARGETS))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--show',help='source path relative to the repository')
    parser.add_argument('--rule')
    parser.add_argument('--json-lines', action='store_true',
                        help='stream the selected decision sites with their obligation references')
    parser.add_argument('--propose',type=Path,help='write a new file for review')
    parser.add_argument('--sdk',type=Path,help='cross-check selected Odin source checkout')
    parser.add_argument('--case',help='inspect one stage 1 contract and its rejection conditions')
    parser.add_argument('--list-cases',action='store_true',help='list case IDs, optionally filtered by --rule')
    args = parser.parse_args()
    if args.case and (args.list_cases or args.show or args.json_lines or args.rule or args.propose):
        parser.error('--case only combines with --sdk')
    if args.list_cases and (args.show or args.json_lines or args.propose):
        parser.error('--list-cases only combines with --sdk and --rule')
    review = coverage.load_review()
    rules = {r['id']:r for r in spec.read()}
    coverage.check_surface(review, ROOT, set(rules))
    stages = spec.assignments(rules.values())
    if args.rule:
        require(args.rule in rules, 'unknown rule')
        if not args.json_lines and not args.list_cases:
            print(rules[args.rule]['rule'])
            print('Reject if',rules[args.rule]['reject'])
    if args.show:
        require(args.show in review['sources'], 'unknown source file')
    def show(tag, path, refs, ids):
        if (not args.show or args.show == path) and (not args.rule or args.rule in refs):
            if args.json_lines:
                print(json.dumps(dict(site=tag, file=path, cases=ids, stages={r:stages[r] for r in refs},
                                      obligations=[r+'/'+goal for r in refs for goal in review['goals'][r]],
                                      group=review['sources'][path]['group'])))
            else:
                print(tag, *refs)
    sites = (args.show or args.rule or args.json_lines) and not args.list_cases
    data = generate(review, rules, show if sites else None, args.sdk)
    if args.propose:
        with args.propose.open('x', encoding='utf8') as out:
            json.dump(data, out, indent=2)
            out.write('\n')
    else:
        baseline = json.loads(BASE.read_text(encoding='utf8'), object_pairs_hook=spec.unique)
        require(baseline == data, 'control or grammar coverage changed, inspect --show and review --propose')
        language.check(data)
    if args.list_cases:
        for name, row in data['contracts'].items():
            if not args.rule or args.rule in row['rules']:
                print(name, ' '.join(row['forms']))
        return
    if args.case:
        require(args.case in data['contracts'], f'unknown case {args.case}')
        row = data['contracts'][args.case]
        print(json.dumps(dict(case=args.case, **row, judgments={
            key:dict(stage=stages[key], **data['judgments'][key], tests=rules[key]['tests'])
            for key in row['rules']}), indent=2, ensure_ascii=False))
        return
    if args.json_lines:
        return
    print(len(data['judgments']), 'rules,', len(data['grammar']['forms']), 'grammar tags,',
          sum(n for n,_ in data['decisions'].values()),
          'implementation sites in', len(data['decisions']), 'files,', len(data['contracts']),
          'case contracts')


if __name__ == '__main__':
    main()
