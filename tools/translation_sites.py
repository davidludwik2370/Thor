"""Structural reader for integer expression lowerings.

Source positions come from 'thor ast'. Recheck the source operators against
the bytes. Match an entire Odin unit including the surrounding native tokens,
type witnesses, helper definitions, capture modes, calls and private imports.
The resulting site pairs are checked by proofs/ThorTranslation.lean.
"""
from dataclasses import dataclass, replace
import json
import re


class Outside(ValueError):
    """No rule applies. Never count a skipped site as agreement."""


class Mismatch(ValueError):
    """An admitted operation is missing, changed or has unexplained code."""


def require(ok, detail):
    if not ok:
        raise Outside(detail)


def match(ok, detail):
    if not ok:
        raise Mismatch(detail)


REL = {'<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge', '!=': 'ne', '==': 'eq'}
INTEGER = r'(?:u?int|[iu](?:8|16|32|64|128))'
SEQUENCE = re.compile(r'\[(\d*)\]' + INTEGER)
PREFIX = re.compile(r'__thor_[0-9a-f]{12}_')
HELPER = re.compile(r'__(access|address|range_contains|switch)_(\d+)_(\d+)(_query)?')
# Longest token first. Preserve statement boundaries, including a newline
# after return. Only the verifier itself can introduce a pattern variable.
TOKEN = re.compile(
    r"'(?:\\.|[^'\\\n])'|"
    r'«\d+»|"(?:\\.|[^"\\\n])*"|//[^\n]*|[ \t\r]+|\n|'
    r'[a-zA-Z_]\w*|\d+(?:\.\d+)?|\.\.[<=]?|::|:=|:>|->|'
    r'&&|\|\||==|!=|<=|>=|<<=?|>>=?|&~=?|%%=?|[-+*/%&|^]=|\*\*|'
    r'[-+=*/%&^|~!<>(){}\[\].,?:;$@#]'
)
END = re.compile(r'[\w"]|[\])}^]')


def tokens(code, pattern=False):
    parts = []
    i = 0
    while i < len(code):
        m = TOKEN.match(code, i)
        require(m and not code.startswith('/*', i), f'unrecognized token near {code[i:i+22]!r}')
        word, i = m[0], m.end()
        if word == '\n':
            if (
                parts
                and (END.fullmatch(parts[-1][-1]) or parts[-1].endswith("»"))
                and parts[-1] not in ('case', 'in', 'not_in', 'defer')
            ):
                parts.append(';')
        elif not word.isspace() and not word.startswith('//'):
            require(pattern or not word.startswith('«'), 'reserved pattern character')
            parts.append(word)
    return parts


def compact(s):
    return ''.join(tokens(s))


def boolean(x):
    return str(x).lower()


def rel(op):
    require(op in REL, f'unsupported comparison {op}')
    return '.' + REL[op]


def literal(s):
    return re.fullmatch(r'-?(?:0|[1-9]\d{0,37})', compact(s))


def site(span):
    return str(span[0])


def span(n):
    return (n['start'], n['end'])


@dataclass(frozen=True)
class Pair:
    offset: int
    rule: str
    source: str
    target: str
    model: str = "ThorTranslation"
    extent: tuple[int, int] | None = None
    parent: tuple[int, int] | None = None

    def theorem(self):
        # No raw identifiers, paths, literals or diagnostics are Lean code.
        # Only numbers and fixed constructors may cross this boundary.
        for term in (self.source, self.target):
            require(
                re.fullmatch(r'[.a-zA-Z0-9 ,()\[\]-]+', term) and '--' not in term,
                'noncanonical replay term',
            )
        if self.model != 'ThorTranslation':
            require(
                self.model in ('ThorExpr', 'ThorSets', 'ThorControl', 'ThorStorage', 'ThorResolve', 'ThorPhase'),
                'unknown replay model',
            )
            return (
                f'example : {self.model}.Sound ({self.source}) ({self.target}) := '
                f'{self.model}.replay _ _ (by decide +kernel)\n'
            )
        return (
            f'example (i : Inputs) : target i ({self.target}) = source i ({self.source}) :=\n'
            f'  validated _ _ (by decide +kernel) i\n'
            f'example (visible : List Nat) (a b : Inputs) (h : Operands visible a b) :\n'
            f'    ThorSemantics.Sim (ThorSemantics.Agree visible) (source a ({self.source})) '
            f'(target b ({self.target})) := validated_sim h _ _ (by decide +kernel)\n'
        )


class Pattern:
    """Match private names modulo consistent fresh renaming, never by erasing them."""

    def __init__(self):
        self.fields = {}
        self.bound = {}
        self.private = set()

    def var(self, regex, label, expected=None):
        key = f'«{len(self.fields)}»'
        self.fields[key] = (regex, label, expected)
        return key

    def comparison(self, expected):
        return self.var(r'<=|>=|==|!=|<|>', 'comparison', expected)

    def observed(self, pair):
        # Read operators and folded indices back out of the matched Odin tokens.
        # No unmatched variable or arbitrary target text can enter the proof.
        def value(m):
            token = self.bound[m[0]]
            return rel(token) if token in REL else str(int(token))

        return replace(pair, target=re.sub(r'«\d+»', value, pair.target))

    def check(self, code, actual, where):
        expected = tokens(code, True)
        for i, wanted in enumerate(expected):
            got = actual[i] if i < len(actual) else '<end>'
            if wanted in self.fields:
                regex, label, fixed = self.fields[wanted]
                match(re.fullmatch(regex, got), f'{where}: invalid {label}, found {got!r}')
                if fixed is not None:
                    match(got == fixed, f'{where}: {label} should be {fixed}, found {got}')
                elif wanted not in self.bound:
                    match(got not in self.private, f'{where}: reused private binding {got}')
                    self.private.add(got)
                wanted = self.bound.setdefault(wanted, got)
            match(
                got == wanted,
                f'{where}: expected {wanted!r}, found {got!r} after '
                + ' '.join(actual[max(0, i - 4) : i]),
            )
        match(
            len(actual) == len(expected),
            f'{where}: unaccounted emitted tokens ' + ' '.join(actual[len(expected) : len(expected) + 6]),
        )


def split_unit(odin):
    # Private labels are never allowed in input symbols or in quoted text.
    prefixes = set(PREFIX.findall(odin))
    match(len(prefixes) <= 1, 'ambiguous private namespace')
    prefix = next(iter(prefixes), '')
    ts = tokens(odin)
    for i, tok in enumerate(ts):
        if prefix and tok.startswith('"' + prefix + 'expression_error_'):
            ts[i] = '"__' + tok[len(prefix) + 1 :]
        if tok.startswith('__'):
            match(prefix and tok.startswith(prefix), f'unrecognized private name {tok}')
            ts[i] = '__' + tok[len(prefix) :]
    helpers, rest, scopes, uses = {}, [], [], []
    i = 0
    while i < len(ts):
        if HELPER.fullmatch(ts[i]) and ts[i + 1 : i + 3] == ['::', 'proc']:
            name = ts[i]
            match(name not in helpers, 'duplicate helper ' + name)
            depth = 0
            for j in range(i + 1, len(ts)):
                if ts[j] == '{':
                    depth += 1
                if ts[j] == '}':
                    depth -= 1
                    if depth == 0:
                        break
            else:
                raise Mismatch('unclosed helper ' + name)
            match(ts[j + 1 : j + 2] == [';'], 'missing declaration boundary for ' + name)
            match(scopes and rest[-1] in ('{', ';'), f'{name}: misplaced declaration')
            helpers[name] = (tuple(scopes), ts[i : j + 1])
            uses.extend((t, tuple(scopes)) for t in ts[i + 1 : j] if HELPER.fullmatch(t))
            i = j + 1
            if ts[i : i + 1] == [';']:
                i += 1
        else:
            if ts[i] == '{':
                scopes.append((len(rest), None))
            elif ts[i] == '}':
                match(scopes, 'unexpected closing brace')
                scopes.pop()
            elif ts[i] == 'case' and scopes:
                scopes[-1] = (scopes[-1][0], len(rest))
            elif HELPER.fullmatch(ts[i]):
                uses.append((ts[i], tuple(scopes)))
            rest.append(ts[i])
            i += 1
    match(not scopes, 'unterminated scope')
    for name, use in uses:
        match(name in helpers, 'missing helper ' + name)
        scope = helpers[name][0]
        match(use[: len(scope)] == scope, f'{name}: call outside declaration scope')
    return helpers, rest


@dataclass(frozen=True)
class Binding:
    indirect: bool
    typ: str


class Reader:
    def __init__(self, raw, packet, odin, path, mode='normal'):
        self.mode = mode
        require(
            raw.isascii()
            and '__' not in raw
            and not re.search(r'#(?!(?:ro|mut|run|runtime|switch)\b)|[@`\x00«»]', raw),
            'expected ASCII source without unmodeled directives, reserved identifiers or raw literals',
        )
        self.raw, self.path = raw, path
        require(len(packet['sources']) == 1, 'expected one input file')
        f = packet['sources'][0]['frontend']
        self.metadata(f)
        require(
            not any(
                f[k]
                for k in (
                    'excluded',
                    'diagnostics',
                    'file_tags',
                )
            ),
            'unsupported source metadata',
        )
        self.ns = f['nodes']
        require(0 < len(self.ns) < 4096, 'source outside the structural reader limit')
        root = self.ns[0]
        require(
            root['kind'] == 'File' and root['parent'] == -1 and span(root) == (0, len(raw)),
            'source does not match the file node',
        )
        self.pattern = Pattern()
        self.helpers, self.unit = split_unit(self.prepare(odin))
        self.checked, self.pairs, self.rules = {}, [], {}
        self.active_insertions = set()
        self.coverage = {}
        self.active_site = None
        self.enclosing = {}
        self.locals, self.returns, self.globals, self.headers = {}, {}, {}, {}
        self.names, self.children = {}, {}
        self.default = self.sequence = self.meta = False
        for j, n in enumerate(self.ns):
            require(not j or 0 <= n['parent'] < j, 'invalid AST parent')
            require(0 <= n['start'] <= n['end'] <= len(raw), 'invalid AST span')
            require(not n['bounds_check'] and not n['partial'], 'unsupported directive')
            self.children.setdefault(n['parent'], []).append(j)
            self.names.setdefault(span(n), []).append(j)
        self.resolve()
        self.discover()

    def text(self, bounds):
        return self.raw[slice(*bounds)]

    def location(self, start):
        return (self.raw.count('\n', 0, start) + 1, start - self.raw.rfind('\n', 0, start))

    def at(self, bounds, kind=None):
        ns = [
            self.ns[j]
            for j in self.names.get(tuple(bounds), ())
            if kind is None or self.ns[j]['kind'] == kind
        ]
        require(ns, f'unknown source span {bounds}')
        return ns[0]

    def proc(self, n):
        while n['parent'] >= 0:
            if n['kind'] == 'Procedure':
                parent = self.ns[n['parent']]
                if parent['kind'] == 'Field' and self.child(parent, 'default') == span(n):
                    return ''
                require(
                    parent['kind'] == 'Declaration' and parent['parent'] == 0,
                    'local and anonymous procedures need a separate capture proof',
                )
                return self.text(parent['lists']['names'][0])
            n = self.ns[n['parent']]
        return ''

    def resolve(self):
        for n in self.ns:
            kind = n['kind']
            if kind == 'Procedure':
                name = self.proc(n)
                if not name:
                    continue
                start = self.ns[n['parent']]['start']
                self.headers[name] = tokens(self.raw[start : n['roles']['body'][0] + 1])
                signature = self.text(n['roles']['type'])
                self.returns[name] = compact(signature.split('->', 1)[1]) if '->' in signature else ''
            if kind not in ('Declaration', 'Field'):
                continue
            names = n['lists']['names']
            declared = compact(self.text(n['roles']['type']))
            proc = self.proc(n)
            if kind == 'Field' and not proc:
                continue
            for index, bounds in enumerate(names):
                typ = declared
                name = self.text(bounds)
                if name == '_' or (kind == 'Field' and bounds[0] == n['roles']['type'][0]):
                    continue
                require(
                    name not in ('len', 'bool', 'type_of', 'typeid', 'true', 'false')
                    and not re.fullmatch(INTEGER, name),
                    'shadowed native primitive ' + name,
                )
                table = self.locals.setdefault(proc, {}) if proc else self.globals
                require(name not in table, 'shadowed declaration ' + name)
                value = n['lists'].get('values', [])
                value = self.text(value[index]) if index < len(value) else ''
                inferred = SEQUENCE.match(value)
                if not typ and inferred and value[inferred.end() :].lstrip().startswith('{'):
                    typ = inferred[0]
                if not typ and (view := re.fullmatch(r'(\w+)\[.*:.*\]', value)):
                    base = table.get(view[1], self.globals.get(view[1]))
                    if base and re.match(r'^\[\d*\]', base.typ):
                        typ = re.sub(r'^\[\d*\]', '[]', base.typ)
                if not typ and literal(value):
                    typ = 'int'
                table[name] = Binding(kind == 'Declaration' and n['mutable'], typ)
        for local in self.locals.values():
            require(not set(local).intersection(self.globals), 'local shadows a file binding')

    def child(self, n, role):
        return tuple(n['roles'][role])

    def discover(self):
        for j, n in enumerate(self.ns):
            kind = n['kind']
            if kind == 'Binary' and n['op'] in ('in', 'not_in'):
                interval = self.at(n['roles']['right'])
                while interval['kind'] == 'Paren':
                    interval = self.at(interval['roles']['expr'])
                if interval['op'] not in ('..', '..<', '..='):
                    self.rules[span(n)] = ('membership', j)
                    continue
                self.rules[span(n)] = ('interval', j)
            elif kind in ('Index', 'Slice'):
                keys = [self.child(n, r) for r in (('index',) if kind == 'Index' else ('low', 'high'))]
                if any(k[0] >= 0 and not re.fullmatch(r'\d+', compact(self.text(k))) for k in keys):
                    self.rules[span(n)] = ('access', j)
            elif kind in ('Switch', 'SwitchExpr'):
                if kind == 'Switch':
                    require(
                        self.child(n, 'init')[0] < 0 and self.child(n, 'label')[0] < 0,
                        'switch initializer or label',
                    )
                    hits = [m for _, patterns, _ in self.arms(n) for m in patterns]
                else:
                    hits = [m for c in n['cases'] for m in c['matches']]
                if any(self.at(m)['kind'] == 'CaseComparison' for m in hits):
                    self.rules[span(n)] = ('switch', j)
        self.extensions()
        require(self.rules, 'no supported expression transformation in this unit')

    def prepare(self, odin):
        return odin

    def metadata(self, f):
        require(not f['edits'], 'unsupported source edit')

    def extensions(self):
        pass

    def finish(self, program):
        return program

    def render(self, bounds, env=None, query=False):
        """Preserve every token outside the named rewrite sites."""
        env = env or {}
        start, end = bounds
        slots = [(a, b) for a, b in self.rules if start <= a and b <= end]
        # Disjoint top-level spans. A nested span is checked when its parent
        # accounts for the operand, both in witnesses and actual evaluation.
        out = []
        inserted = set()
        for a, b in sorted(slots, key=lambda ab: (ab[0], ab[0] != ab[1], -ab[1])):
            if a < start or (a == b and (a == end or query or a in self.active_insertions)):
                continue
            if a == b:
                inserted.add(a)
                self.active_insertions.add(a)
            out.append(self.replace(start, a, env))
            kind, j = self.rules[a, b]
            saved = self.active_site
            self.active_site = None if query else (a, b)
            if not query and kind != 'keyword':
                self.enclosing[(a, b)] = saved
            out.append(getattr(self, kind)(self.ns[j], env, query))
            self.active_site = saved
            start = b
        self.active_insertions.difference_update(inserted)
        out.append(self.replace(start, end, env))
        return ''.join(out)

    def replace(self, a, b, env):
        if not env:
            return self.raw[a:b]
        parts = []
        for n in self.ns:
            if n['kind'] == 'Ident' and n['name'] in env and a <= n['start'] and n['end'] <= b:
                parts.append((n['start'], n['end'], n['name']))
        result = []
        for lo, hi, name in sorted(parts):
            result.extend([self.raw[a:lo], env[name][0]])
            a = hi
        return ''.join(result) + self.raw[a:b]

    def frame(self, n, env):
        local = self.locals.get(self.proc(n), {})
        inner, params, args = {}, [], []
        for ident in self.ns:
            name = ident['name']
            if (
                ident['kind'] != 'Ident'
                or name not in local
                or name in inner
                or ident['start'] < n['start']
                or ident['end'] > n['end']
            ):
                continue
            ref = local[name].indirect
            k = len(inner)
            params.append(f'__capture_{k}: $__Capture_{k}')
            args.append(env[name][1] if name in env else f'&({name})' if ref else name)
            var = f'__capture_{k}'
            inner[name] = (f'({var}^)' if ref else f'({var})', var)
        return inner, params, args

    def helper(self, n, name, params, args, result, body):
        if not params:
            params.append('$__Site: bool')
            args.append('true')
        if name not in self.checked:
            match(name in self.helpers, f'missing helper {name}')
            proc = self.proc(n)
            require(proc, 'expected a procedure-local helper')
            scope, declaration = self.helpers[name]
            pos = scope[0][0] + 1
            header = self.headers[proc]
            match(
                self.unit[pos - len(header) : pos] == header,
                f'{name}: wrong enclosing procedure, expected {proc}',
            )
            code = name + ' :: proc "odin"(' + ','.join(params) + ') -> ' + result + ' {\n' + body + '\n}'
            self.pattern.check(code, declaration, name)
            self.checked[name] = span(n)
        return name + '(' + ','.join(args) + ')'

    def certify(self, pair):
        # A type witness is not an execution. Correlate each record with
        # the active rewrite, even if two sites begin at the same byte.
        key = self.active_site
        match(key is not None and key not in self.coverage, 'duplicate or unowned site')
        pair = replace(pair, extent=key, parent=self.enclosing[key])
        self.coverage[key] = pair
        self.pairs.append(pair)

    def record(self, n, rule, src, dst, query):
        if not query:
            self.certify(Pair(n['start'], rule, src, dst))

    def operand_type(self, n, operand):
        word = compact(self.text(operand))
        key = self.locals.get(self.proc(n), {}).get(word, self.globals.get(word))
        if key:
            return key.typ
        if literal(word):
            return 'int'
        term = self.at(operand)
        if term['kind'] == 'Call' and (call := re.match(r'(\w+)\(', word)):
            return 'int' if call[1] == 'len' else self.returns.get(call[1], call[1])
        if term['kind'] in ('Index', 'Slice'):
            base = self.operand_type(n, self.child(term, 'expr'))
            if re.match(r'^\[\d*\]', base):
                return re.sub(r'^\[\d*\]', '[]' if term['kind'] == 'Slice' else '', base)
        if term['kind'] == 'Paren' or (term['kind'] == 'Unary' and term['op'] in ('-', '+')):
            return self.operand_type(n, self.child(term, 'expr'))
        if term['kind'] == 'Binary' and term['op'] in ('+', '-', '*', '/', '%'):
            self.integer(n, self.child(term, 'left'))
            self.integer(n, self.child(term, 'right'))
            return 'int'
        return ''

    def integer(self, n, operand):
        typ = self.operand_type(n, operand)
        require(
            re.fullmatch(INTEGER, typ),
            f'expected an integer operand at {self.location(operand[0])}, found {typ!r}',
        )
        return self.text(operand)

    def interval(self, n, env, query):
        rhs = self.at(n['roles']['right'])
        while rhs['kind'] == 'Paren':
            rhs = self.at(rhs['roles']['expr'])
        x, a, b = bounds = [self.child(n, 'left'), self.child(rhs, 'left'), self.child(rhs, 'right')]
        raw = [self.integer(n, s) for s in bounds]
        neg, closed = n['op'] == 'not_in', rhs['op'] == '..='
        require(
            compact(self.text(span(n)))
            == compact(raw[0]) + n['op'] + compact(self.text(n['roles']['right']))
            and compact(self.text(span(rhs))) == compact(raw[1]) + rhs['op'] + compact(raw[2]),
            'interval operands disagree with source',
        )
        low = self.pattern.comparison('>=')
        high = self.pattern.comparison('<=' if closed else '<')
        self.default = True

        def common(values):
            value, lo, hi = values
            return f'(true ? ({value}) : (true ? ({lo}) : ({hi})))'

        def predicate(values):
            value, lo, hi = values
            return ('!' if neg else '') + f'(({value}) {low} ({lo}) && ({value}) {high} ({hi}))'

        flags = f'{boolean(closed)} {boolean(neg)}'
        if all(literal(s) for s in raw):
            args = ' '.join(f'({int(compact(s))})' for s in raw)
            self.record(
                n,
                'expr-interval',
                f'.constant {flags} {args}',
                f'.literal {boolean(neg)} {args} {low} {high}',
                query,
            )
            typ = common(raw)
            return f'((type_of(__default_value(({typ})==({typ}))) == bool) && ({predicate(raw)}))'
        inner, params, args = self.frame(n, env)
        values = [self.render(s, inner, query) for s in bounds]
        typ = common([self.render(s, inner, True) for s in bounds])
        temp = [self.pattern.var(r'__owned_value_\d+', 'interval temporary') for _ in bounds]
        result = self.pattern.var(r'__owned_range_result_\d+', 'interval result')
        body = ''.join(
            f'{key}: type_of(__default_value({typ})) = {value}\n' for key, value in zip(temp, values)
        )
        body += f'{result} := {predicate(temp)}\nreturn {result}'
        ids = ' '.join(map(site, bounds))
        self.record(
            n,
            'expr-interval',
            f'.interval {flags} {ids}',
            f'.saved {boolean(neg)} {ids} {low} {high}',
            query,
        )
        return self.helper(n, self.name('range_contains', n, query), params, args, 'bool', body)

    @staticmethod
    def name(kind, n, query):
        return f"__{kind}_{n['start']}_{n['end']}" + ('_query' if query else '')

    def access(self, n, env, query):
        element = n['kind'] == 'Index'
        base = self.child(n, 'expr')
        bounds = [self.child(n, key) for key in (('index',) if element else ('low', 'high'))]
        typ = self.operand_type(n, base)
        array = SEQUENCE.fullmatch(typ)
        require(array, f'unsupported sequence type {typ!r} at {self.location(base[0])}')
        size = int(array[1]) if array[1] else None
        parent = self.ns[n['parent']]
        write = element and (
            (parent['kind'] == 'Assignment' and list(span(n)) in parent['lists']['lhs'])
            or (parent['kind'] == 'Unary' and parent['op'] == '&')
        )
        stem = f'{boolean(write)} {site(base)}'
        raw = [self.integer(n, s) if s[0] >= 0 else '' for s in bounds]
        require(
            compact(self.text(span(n))) == compact(self.text(base) + '[' + ':'.join(raw) + ']'),
            'sequence operands disagree with source',
        )
        if element and size is not None and literal(raw[0]):
            val = int(compact(raw[0]))
            normalized = size + val if val < 0 else val
            require(0 <= normalized < size, 'invalid constant subscript')
            normalized = self.pattern.var(r'\d+', 'folded index', str(normalized))
            self.record(
                n,
                'index-sequence',
                f'.fixed {stem} {size} ({val})',
                f'.direct {stem} {size} {normalized}',
                query,
            )
            return f'({self.render(base,env,query)})[{normalized}]'

        inner, params, args = self.frame(n, env)
        self.sequence = True
        p = f"__access_{n['start']}_"
        original = self.render(base, inner, query)
        fixed = size is not None
        if fixed:
            require(
                compact(self.text(base)) in self.locals.get(self.proc(n), {}),
                'only named arrays have a verified address',
            )
        value = p + 'base' + ('^' if fixed else '')
        body = p + 'base := ' + (f'&({original})' if fixed else original) + '\n'
        endpoints = []
        for k, bound in enumerate(bounds):
            if bound[0] < 0:
                endpoints.append('')
                continue
            body += p + f'bound_{k} := ' + self.render(bound, inner, query) + '\n'
            line, col = self.location(bound[0])
            loc = '{' + json.dumps(str(self.path)) + f',{line},{col},"{self.proc(n)}"' + '}'
            endpoints.append(f'__sequence.normalize(len({value}),{p}bound_{k},{loc},checked=true)')
        body += 'return ' + ('&' if write else '') + '(' + value + ')[' + ':'.join(endpoints) + ']'
        if write and not fixed:
            dead = self.pattern.var(r"__expression_error_" + str(n['start']) + r"_\d+_end", 'dead branch')
            body = 'when false {return ' + dead + '} else {' + body + '}'
        operand = self.render(base, env, True)
        if element:
            witness = f'type_of(__sequence.element({operand}))'
            ids = stem + ' ' + site(bounds[0])
            self.record(n, 'index-sequence', '.element ' + ids, '.subscript ' + ids, query)
        else:
            self.default = True
            witness = f'type_of(__default_value(({operand})[:0]))'
            ids = (
                site(base) + ' ' + ' '.join(f'(some {site(s)})' if s[0] >= 0 else 'none' for s in bounds)
            )
            self.record(n, 'index-view', '.slice ' + ids, '.section ' + ids, query)
        params.append('$__Result: typeid')
        args.append(('^' if write else '') + witness)
        name = self.name('address' if write else 'access', n, query)
        call = self.helper(n, name, params, args, '__Result', body)
        return '(' + call + ')^' if write else call

    def arms(self, n):
        if n['kind'] == 'SwitchExpr':
            for c in n['cases']:
                require(not c['statements'], 'statement in a switch expression arm')
                yield c['start'], c['matches'], [c['result']]
        else:
            body, = [j for j in self.names[self.child(n, 'body')] if self.ns[j]['kind'] == 'Block']
            for j in self.children.get(body, ()):
                arm = self.ns[j]
                yield arm['start'], arm['lists']['types'], arm['lists']['body']

    def switch(self, n, env, query):
        expr = n['kind'] == 'SwitchExpr'
        selector = self.child(n, 'selector' if expr else 'expr')
        self.integer(n, selector)
        inner, params, args = self.frame(n, env) if expr else (env, [], [])
        saved = self.pattern.var(r'__owned_switch_selector_\d+', 'saved switch selector')
        body = saved + ' := ' + self.render(selector, inner, query) + '\n'
        validation, cases, sources, targets, results = [], [], [], [], []
        default = 0
        for pos, patterns, statements in self.arms(n):
            checks = []
            if not patterns:
                require(default == 0, 'repeated default')
                default = pos
            for bounds in patterns:
                term = self.at(bounds)
                comparison = term['kind'] == 'CaseComparison'
                operand = self.child(term, 'expr') if comparison else bounds
                op = term['op'] if comparison else '=='
                self.integer(n, operand)
                if comparison:
                    require(
                        compact(self.text(bounds)) == op + compact(self.text(operand)),
                        'invalid comparison operator',
                    )
                value = self.render(operand, inner, query)
                if not comparison:
                    validation.append('case ' + value + ':')
                emitted = self.pattern.comparison(op)
                checks.append(f'(({saved}) {emitted} ({value}))')
                sources.append(f'({rel(op)}, {site(operand)}, {pos})')
                targets.append(f'({emitted}, {site(operand)}, {pos})')
            cases.append('case ' + ','.join(checks) + ':')
            for stmt in statements:
                if expr:
                    require(stmt[0] >= 0, 'skipped switch result')
                    self.integer(n, stmt)
                    results.append(stmt)
                cases.append(('return ' if expr else '') + self.render(stmt, inner, query))
        if default:
            validation.append('case:')
        body += 'if false {switch ' + saved + ' {\n' + '\n'.join(validation) + '\n}}\n'
        body += 'switch {\n' + '\n'.join(cases) + '\n}'

        def data(arms):
            return f'{site(selector)} [' + ', '.join(arms) + f'] {default}'

        self.record(
            n, 'switch-compare', '.selection ' + data(sources), '.dispatch ' + data(targets), query
        )
        if not expr:
            return '{\n' + body + '\n}'
        require(default and results, 'switch value requires a default')
        parent = self.ns[n['parent']]
        if parent['kind'] == 'Return':
            witness = self.returns[self.proc(n)]
        else:
            self.default = True
            alternatives = []
            for result in results:
                value = self.render(result, env, True)
                if self.at(result)['kind'] == 'Call':
                    self.meta = True
                    value = (
                        '(__meta.type_proc_return_type(type_of(__meta.procedure_of(' + value + ')),0)){}'
                    )
                alternatives.append(value)
            typ = alternatives.pop()
            for earlier in reversed(alternatives):
                typ = f'(false ? ({earlier}) : ({typ}))'
            witness = f'type_of(__default_value({typ}))'
        params.append('$__Result_0: typeid')
        args.append(witness)
        return self.helper(n, self.name('switch', n, query), params, args, '(__Result_0)', body)

    def after_default(self, program):
        return program

    def trailing(self):
        return ''

    def read(self):
        program = self.render((0, len(self.raw))).rstrip()
        program = self.finish(program)
        if self.default:
            program += '\n@(private="file")\n__default_value :: proc "contextless" (value: $T) -> T {return value}'
        program = self.after_default(program)
        if self.meta or '__meta' in self.unit:
            program += '\nimport __meta "base:intrinsics"'
        modules = set(getattr(self, 'modules', set()))
        if self.sequence:
            modules.add('sequence')
        if getattr(self, 'pure', False) or getattr(self, 'materialized', False):
            program += '\nimport __builtin "base:builtin"'
        for name in sorted(modules):
            program += f'\nimport __{name} "__thor_runtime:{name}"'
        program += self.trailing()
        self.pattern.check(program + '\n', self.unit, 'surrounding program')
        match(set(self.helpers) == self.checked.keys(), 'unreferenced helper declarations')
        required = {bounds for bounds, (kind, _) in self.rules.items() if kind != 'keyword'}
        match(
            required == self.coverage.keys() and len(required) == len(self.pairs),
            'missing or repeated source operations',
        )
        return sorted(map(self.pattern.observed, self.pairs), key=lambda p: p.offset)
