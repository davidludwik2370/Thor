"""Source-led proposals for the project translation kernel.

A residual expression must be in the shared scalar grammar. Never fall back
to comparing whole files after a failed derivation. All native words are
also repeated in the destination productions inside Lean.
"""

from dataclasses import dataclass, field
import re
import json
import hashlib

if __package__:
    from .translation_identity import StagedLength
    from .translation_dispatch import closed, integer, fits
    from .translation_text import compress
    from .translation_lex import line_column
    from .translation_program import Cursor, quote
    from .program_accounting import Word, scan, ledger, sdk_probes
    from .translation_sites import Outside, Mismatch, require, match, REL
else:
    from translation_identity import StagedLength
    from translation_dispatch import closed, integer, fits
    from translation_text import compress
    from translation_lex import line_column
    from translation_program import Cursor, quote
    from program_accounting import Word, scan, ledger, sdk_probes
    from translation_sites import Outside, Mismatch, require, match, REL


def ls(items):
    return '[' + ','.join(items) + ']'


def words(items):
    return ls(map(quote, items))


def boolean(x):
    return 'true' if x else 'false'


def canon(raw, target=False, *, less=None, expanded=False):
    result = []
    for w in scan(raw, target=target, allow_plain=True, less=less, expanded=expanded):
        # A ternary may wrap immediately before its colon. Only remove a
        # scanner-inserted newline, never an explicit source semicolon.
        if (not target and w.text == ':' and result and result[-1].text == ';'
                and result[-1].start == result[-1].end):
            for prior in reversed(result[:-1]):
                if prior.text in (';', '{', '}'):
                    break
                if prior.text == '?':
                    result.pop()
                    break
        if w.text == '}' and result and result[-1].text not in ('{', ';', ':'):
            result.append(Word(';', w.start, w.start))
        result.append(w)
    if target and 'repeat_' in raw:
        return compress(result)
    return result


def split(xs, op):
    depth = 0
    for j, x in enumerate(xs):
        if x in ('(', '['):
            depth += 1
        elif x in (')', ']'):
            depth -= 1
        elif x == op and not depth:
            return j
    return -1


def name(x):
    return (
        bool(x)
        and not x.startswith('__')
        and (x[0].isalpha() or x[0] == '_')
        and all(c.isalpha() or c.isdecimal() or c == '_' for c in x)
    )


LIBRARIES = {
    'base:intrinsics',
    'thor:intrinsics',
    'thor:basic',
    'thor:app',
    'thor:pure',
    'thor:format',
    'thor:big',
    'thor:sets',
    'core:fmt',
    'core:strings',
    'core:sys/info',
    'core:slice',
    'core:time',
    'core:math',
    'core:math/rand',
    'core:os',
    'core:mem',
    'core:testing',
    'core:math/bits',
    'core:encoding/endian',
    'core:unicode/utf8',
    'core:mem/virtual',
    'core:thread',
    'core:strconv',
}
EXPOSED = {
    'thor:basic': ('print', 'sorted', 'sum', 'deepclone', 'deepfree', '_int', '_i64', '_uint', '_u64', '_i32', '_f64', '_bool'),
    'core:time': ('now', 'since', 'duration_seconds'),
    'core:strings': ('has_prefix', 'has_suffix', 'contains', 'index', 'last_index'),
    'core:fmt': ('print', 'println', 'printf', 'eprint', 'eprintln', 'eprintf'),
    'core:math': ('sqrt', 'sin', 'cos', 'tan', 'round', 'hypot', 'to_radians'),
}


def int_slice(xs):
    return (
        len(xs) >= 7
        and xs[:4] == ['[', ']', 'int', '{']
        and xs[-2:] == [';', '}']
        and len(xs) % 2 == 1
        and all(x.isdecimal() for x in xs[4:-2:2])
        and all(x == ',' for x in xs[5:-2:2])
    )


def plain_value(xs):
    # One native untyped record literal with no nested braces.
    if xs.count('{') == xs.count('}') == 1:
        k = xs.index('{')
        j = xs.index('}')
        if j > k and xs[j - 1] == ';' and (k == 0 or xs[k - 1] == ','):
            return xs[:k] + xs[k + 1 : j - 1] + xs[j + 1 :]
    return xs


def inherited(xs, offset):
    # Only shared primitives. No directives, mutable heap/pointer operations,
    # implicit coercion syntax, computed indices or hidden blocks. The
    # caller checks literal subscripts and slice syntax separately.
    for x in xs:
        if x in (
            'fn',
            'or_else',
            'or_panic',
            'or_return',
            'switch',
            'when',
            'for',
            'if',
            'in',
            'not_in',
            'delete',
            'free',
            'make',
            'new',
            'defer',
            'return',
            'break',
            'continue',
            'panic',
            'foreign',
            'asm',
            'transmute',
            'cast',
            'context',
            'auto_cast',
        ):
            raise Outside(f'source byte {offset}, unsupported shared expression {x!r}')
        if (
            name(x)
            or re.fullmatch(r'[0-9]+(?:\.[0-9]+)?|"(?:[^"\\]|\\[nrt"\\])*"', x)
            or x
            in (
                '(',
                ')',
                '.',
                ',',
                ':',
                ':=',
                '=',
                '+',
                '-',
                '*',
                '+=',
                '-=',
                '*=',
                '==',
                '!=',
                '>',
                '>=',
                '<',
                '<=',
                '||',
                '&&',
                '!',
            )
        ):
            continue
        raise Outside(f'source byte {offset}, unmodeled operator {x!r}')
    return words(xs)


@dataclass
class Symbols:
    providers: dict = field(default_factory=dict)
    strings: set = field(default_factory=set)
    forwards: dict = field(default_factory=dict)
    formulas: dict = field(default_factory=dict)
    choices: dict = field(default_factory=dict)
    rows: dict = field(default_factory=dict)
    clones: set = field(default_factory=set)
    text_functions: set = field(default_factory=set)
    comparators: dict = field(default_factory=dict)
    dependent: set = field(default_factory=set)
    packed: set = field(default_factory=set)
    source_unit: object = None
    package: str = "main"


def comparator(proc, heading):
    # Only the bound element type may be free. A comparison may use
    # neither outer storage nor the default argument under construction.
    match = re.fullmatch(
        r'proc \( (\w+) : \$ (\w+) / \[ \] \$ (\w+) , (\w+) := proc \( (\w+) , (\w+) : \3 \) -> bool \{ return \5 (<|>|<=|>=) \6 ; \} (, )?\) -> \[ \] \3',
        ' '.join(heading),
    )
    if not match:
        return None
    data, coll, elem, formal, x, y, op, comma = match.groups()
    require(
        len({data, coll, elem, formal, x, y}) == 6 and all(name(w) for w in (data, coll, elem, formal, x, y)),
        'ambiguous comparator binding',
    )
    digest = hashlib.sha256(
        json.dumps([[proc], [formal], None], ensure_ascii=False, separators=(',', ':')).encode()
    ).hexdigest()
    helper = '__default_' + digest[:16]
    fields = ' '.join(map(quote, [proc, data, coll, elem, formal, x, y, op, helper]))
    return f'(.mk {fields} {boolean(bool(comma))})'


def record_fields(tokens):
    # A named field may take an address, a literal subscript or a slice
    # of named storage. No calls, computed indices or negative indexing.
    if tokens[-1:] != [';']:
        return False
    start = 0
    for i, token in enumerate(tokens):
        if token not in (',', ';'):
            continue
        if i == start:
            return token == ';' and start > 0
        if i < start + 3 or not name(tokens[start]) or tokens[start+1] != '=':
            return False
        value = tokens[start+2:i]
        start = i + 1
        if len(value) == 1 and value[0].startswith('"'):
            continue
        address = value[0] == '&'
        if address:
            value = value[1:]
        if not value or not name(value[0]):
            return False
        if len(value) > 1:
            if value[1] != '[' or value[-1] != ']':
                return False
            index = value[2:-1]
            if not address and index[-1:] == [':']:
                index = index[:-1]
                if not index:
                    continue
            if len(index) != 1 or not index[0].isdecimal():
                return False
    return start == len(tokens)


def array_prefix(xs, start, families, *, parameter=False):
    """Recognize only type-position brackets. Typed replay later resolves
    every name, operator, length and element against the actual syntax tree.
    """
    i = start
    while xs[i:i+1] == ['[']:
        require(']' in xs[i+1:], 'unterminated array type')
        end = xs.index(']', i+1)
        length = xs[i+1:end]
        if length[:1] == ['$']:
            require(parameter and len(length) == 2 and name(length[1]), 'invalid length binder')
            families.add('symbolic-length')
        elif length:
            depth, expect = 0, True
            for word in length:
                if expect and word == '(':
                    depth += 1
                elif expect and word in ('+', '-'):
                    continue
                elif expect and (name(word) or re.fullmatch(r'[0-9](?:_?[0-9])*', word)):
                    expect = False
                elif not expect and word == ')' and depth:
                    depth -= 1
                elif not expect and word in ('+', '-', '*'):
                    expect = True
                else:
                    raise Outside('expected integer array length')
            require(not expect and not depth, 'incomplete integer array length')
            if len(length) > 1:
                families.add('computed-length')
        i = end + 1
    return i


def literal_table(xs, families=None):
    """A complete, inert typed initializer. Only the length can compute.

    Scan once with an explicit stack. Commas and braces inside quoted strings
    belong to the string token. A field label does not count as a value.
    """
    if not xs or xs[-1] != '}':
        return False
    features = set()
    try:
        i = array_prefix(xs, 3 if xs[:3] == ['[', '?', ']'] else 0, features)
    except Outside:
        return False
    if i >= len(xs) or not name(xs[i]):
        return False
    i += 1
    if xs[i:i+1] == ['(']:
        # Type application only. The paired reader requires a type constructor.
        i += 1
        while i < len(xs) and name(xs[i]):
            i += 1
            if xs[i:i+1] == [')']:
                i += 1
                break
            if xs[i:i+1] != [',']:
                return False
            i += 1
        else:
            return False
    if xs[i:i+1] != ['{']:
        return False
    i += 1
    frames = [None]
    while i < len(xs) and frames:
        if xs[i] == '}':
            frames.pop()
            i += 1
        else:
            # An element is positional, a named record field, or an
            # enumerated index. Reject mixed forms in a single initializer.
            kind = 'item'
            if name(xs[i]) and xs[i+1:i+2] == ['=']:
                kind, i = 'field', i+2
            elif xs[i] == '.' and xs[i+2:i+3] == ['='] and name(xs[i+1]):
                kind, i = 'index', i+3
            if frames[-1] not in (None, kind) or i >= len(xs):
                return False
            frames[-1] = kind
            if xs[i] == '{':
                frames.append(None)
                i += 1
                continue
            if xs[i] in ('true', 'false') or xs[i].startswith('"'):
                i += 1
            else:
                i += int(xs[i] == '-')
                if i >= len(xs) or not re.fullmatch(r'(?:[0-9]+(?:\.[0-9]+)?|\.[0-9]+)', xs[i]):
                    return False
                i += 1
        if not frames:
            if i == len(xs) and families is not None:
                families.update(features)
            return i == len(xs)
        if xs[i:i+1] == [',']:
            i += 1
            if xs[i:i+1] != [';']:
                continue
        if xs[i:i+2] != [';', '}']:
            return False
        i += 1
    return False


def typed_elements(rhs):
    if len(rhs) < 6 or rhs[:2] != ['[', ']'] or not name(rhs[2]) or rhs[3] != '{' or rhs[-2:] != [';', '}']:
        return False
    return all(
        name(x)
        or x in ('{', '}', ',', ';', '-')
        or re.fullmatch(r'\d+(?:\.\d+)?|"(?:[^"\\]|\\[nrt"\\])*"', x)
        for x in rhs[4:-2]
    )


class Reader(Cursor):
    def __init__(self, raw, nodes, mode, symbols):
        super().__init__(canon(raw))
        self.raw, self.nodes, self.mode = raw.encode('utf8'), nodes, mode
        self.path = ''
        self.initializers = None
        self.expression_sites = None
        self.families = set()
        self.source_unit = symbols.source_unit
        self.providers = symbols.providers
        self.package_path = symbols.package
        self.caller_defaults = any(
            n['kind'] == 'Directive' and n['name'] in ('caller_location', 'caller_expression') for n in nodes
        )
        self.enum_reads = set()
        self.big_names = set()
        self.spare_big = False
        self.use_meta = False
        self.spare_builtin = False
        self.named = ''
        self.switch_count = 0
        self.numbers = set()
        self.iterators = set()
        self.pure = False
        self.formulas, self.choices, self.rows = symbols.formulas, symbols.choices, symbols.rows
        self.odin = None
        self.root = ''
        self.runtime_dir = ''
        self.basic_id = 0
        self.basic_names = set()
        self.use_basic_default = False
        self.imports = []
        self.forwards = symbols.forwards
        self.text_constants = symbols.strings
        self.text_parameters = set()
        self.repeat_sites = {}
        self.clones = symbols.clones
        self.text_functions = symbols.text_functions
        self.owners = set()
        self.views = set()
        self.dependent = symbols.dependent
        self.packed = symbols.packed
        self.comparators = symbols.comparators
        self.intrinsic = ''

    def peek(self, n=1):
        return self.words[self.i + n].text if self.i + n < len(self.words) else None

    def until(self, stop, *, allow_do=False, for_header=False):
        start = self.i
        pending = []
        close = {'(': ')', '[': ']', '{': '}'}
        while pending or (self.next != stop and not (allow_do and self.next == 'do')):
            x = self.next
            if x is None or x == ';' and not pending and not for_header:
                self.fail(pending[-1] if pending else stop)
            if x in close:
                pending.append(close[x])
            elif x in (')', ']', '}'):
                if not pending or pending.pop() != x:
                    self.fail('matching delimiter')
            self.i += 1
        return [w.text for w in self.words[start : self.i]]

    def node_at(self, u, start, length, kinds):
        if self.expression_sites is None:
            self.expression_sites = {}
            for j, node in enumerate(u.ns):
                if node['kind'] in ('Ident', 'Index', 'Selector', 'Call', 'Assignment', 'Slice',
                                    'ArrayType', 'Unary', 'Binary', 'Paren'):
                    self.expression_sites.setdefault((node['start'], node['end']), []).append(j)
        lo, hi = self.words[start].start, self.words[start+length-1].end
        hits = [n for n in self.expression_sites.get((lo, hi), ()) if u.kinds[n] in kinds]
        require(len(hits) == 1, f'source byte {lo}, expected a unique typed expression')
        return hits[0]

    @staticmethod
    def capture_ref(side, u, node):
        source, owner, _ = side.calls.value(u.use(node).resolve())
        require(source is u and u.kinds[owner] in ('Field', 'Declaration', 'Range'), 'index capture mode')
        if u.kinds[owner] == 'Range':
            return False
        if u.kinds[owner] == 'Declaration':
            return u.ns[owner]['mutable']
        group = u.ns[owner]['parent']
        return u.role(u.ns[group]['parent'], 'results') == group

    @staticmethod
    def index_term(side, u, bound, families, *, reader=None):
        """Derive the typed tree from source roles, before looking at any helper.

        The ledger checks the leaves and punctuation against the original file.
        Check binding power too: flattening the wrong tree could spell the same
        unparenthesized expression. A right child at equal precedence must be
        grouped. Only native int and the reviewed arithmetic are admitted.
        """
        ops = {'+': ('plus', 1), '-': ('minus', 1), '*': ('times', 2)}

        def read(unit, i, minimum=0, constants=frozenset()):
            n, k = unit.ns[i], unit.kinds[i]
            why = f'source byte {n["start"]}, expected a native int subscript'
            if k == 'Literal':
                word = unit.t.spelling((n['start'], n['end']))
                require(re.fullmatch(r'0|[1-9][0-9]{0,18}', word), why)
                return f'(.literal {word})', int(word)
            if k == 'Paren':
                code, value = read(unit, unit.role(i, 'expr'), 0, constants)
                families.add('index-arithmetic')
                return f'(.group {code})', value
            if k == 'Unary':
                require(n['op'] in ('+', '-'), why)
                code, value = read(unit, unit.role(i, 'expr'), 3, constants)
                neg = n['op'] == '-'
                families.add('index-arithmetic')
                return f'(.sign {boolean(neg)} {code})', -value if neg and value is not None else value
            if k == 'Binary':
                op = n['op']
                if op not in ops:
                    between = unit.t.between(n['roles']['left'][1], n['roles']['right'][0])
                    at = between[0].start if len(between) == 1 and between[0].text == op else None
                    raise Outside(f'{unit.location(i, offset=at)} unsupported subscript operator {op!r}')
                tag, rank = ops[op]
                match(rank >= minimum, f'source byte {n["start"]}, subscript precedence differs')
                left, x = read(unit, unit.role(i, 'left'), rank, constants)
                right, y = read(unit, unit.role(i, 'right'), rank + 1, constants)
                value = None
                if x is not None and y is not None:
                    value = x + y if op == '+' else x - y if op == '-' else x * y
                families.add('index-arithmetic')
                return f'(.binary .{tag} {left} {right})', value

            if k == 'Index':
                require(reader is not None and not constants and unit is u, why)
                base, key = (unit.role(i, tag) for tag in ('expr', 'index'))
                array = side.calls.infer(unit, base).body()
                element = side.calls.infer(unit, i).body()
                require(unit.kinds[base] == 'Ident' and array.kind == 'fixed'
                        and element.kind == 'atom' and element.args[0] == 'int', why)
                arg, literal = read(unit, key)
                if literal is not None:
                    require(-array.args[0] <= literal < array.args[0], why + ' in the inner array')
                var = quote(unit.ns[base]['name'])
                ref = boolean(Reader.capture_ref(side, unit, base))
                loc = reader.location(unit.ns[key]['start'])
                families.update(('nested-bound', 'read-path'))
                site = (f"(.mk {var} {ref} {array.args[0]} {n['start']} {n['end']} "
                        f"{loc} {boolean(reader.has_builtin)})")
                return f'(.lookup {site} {arg})', None
            if k == 'Call':
                callee = unit.role(i, 'callee')
                args = n['lists']['args']
                require(not constants and unit.kinds[callee] == 'Ident' and len(args) <= 1, why)
                source, owner, value = side.calls.value(unit.use(callee).resolve())
                require(value is not None and source.kinds[value] == 'Procedure' and not source.scope[owner],
                        'expected a direct index procedure')
                fn = quote(unit.ns[callee]['name'])
                families.add('index-call')
                if not args:
                    return f'(.call {fn})', None
                arg = unit.child(i, args[0])
                ty = side.calls.infer(unit, arg).body()
                require(ty.kind == 'atom' and ty.args[0] == 'int', why)
                code, _ = read(unit, arg)
                return f'(.invoke {fn} {code})', None

            fields = []
            while unit.kinds[i] == 'Selector':
                fields.append(unit.ns[unit.role(i, 'field')]['name'])
                i = unit.role(i, 'expr')
            require(unit.kinds[i] == 'Ident', why)
            ident = quote(unit.ns[i]['name'])
            key = unit.use(i).resolve()
            source, owner, value = side.calls.value(key)
            if source.kinds[owner] == 'Declaration' and not source.ns[owner]['mutable']:
                # Only :: binds a constant. In particular :> is still a
                # runtime capture, even if its initializer looks constant.
                require(not fields and value is not None and key not in constants, why)
                _, number = read(source, value, 0, constants | {key})
                require(number is not None and -(1 << 63) <= number < 1 << 63, why)
                families.add('index-constant')
                return f'(.constant {ident} ({number}))', number
            require(not constants and (source.scope[owner] or source.kinds[owner] == 'Field'), why)
            ref = Reader.capture_ref(side, unit, i)
            return f'(.ref {ident} {boolean(ref)} {words(reversed(fields))})', None

        return read(u, bound)

    def path_operand(self, xs, start, *, destination=False):
        """Derive helpers only from the source tree, never from target names."""
        lo = self.words[start].start
        why = f'source byte {lo}, expected a typed signed read path'
        require(xs and name(xs[0]) and self.source_unit, why)
        side, u = self.source_unit(self.path)
        root = self.node_at(u, start, 1, ('Ident',))
        j, steps = 1, []
        while True:
            fields = []
            while j+1 < len(xs) and xs[j] == '.' and name(xs[j+1]):
                fields.append(xs[j+1])
                j += 2
            if fields:
                self.families.add('read-field')
            if j == len(xs):
                break
            require(xs[j] == '[' and ']' in xs[j+1:], why)
            depth = 1
            end = j
            while depth:
                end += 1
                require(end < len(xs), why)
                depth += (xs[end] == '[') - (xs[end] == ']')
            inner = xs[j+1:end]
            require(inner, why)
            site = self.node_at(u, start, end+1, ('Index',))
            base, bound = u.role(site, 'expr'), u.role(site, 'index')
            collection = side.calls.infer(u, base).body()
            element = side.calls.infer(u, site).body()
            if collection.kind == 'indexed':
                require(j == 1 and end == len(xs)-1, why)
                self.enum_reads.add(lo)
                return None
            if collection.kind == 'fixed':
                count = f'(some {collection.args[0]})'
            else:
                require(collection.kind == 'header' and collection.args[0] in ('slice', 'DynamicArrayType')
                        and element.kind == 'atom' and element.args[0] == 'int' and end == len(xs)-1, why)
                count = 'none'
            term, constant = self.index_term(side, u, bound, self.families, reader=self)
            if constant is not None:
                require(-(1 << 63) <= constant < 1 << 63, 'subscript outside native int')
                if collection.kind == 'fixed':
                    size = collection.args[0]
                    require(-size <= constant < size, 'constant subscript outside fixed array')
            finish = self.words[start+end].end
            location = self.location(self.words[start+j+1].start)
            steps.append(f'(.mk {words(fields)} {finish} {term} {count} {location})')
            j = end + 1
        require(steps, why)
        final = self.node_at(u, start, len(xs), ('Index', 'Selector'))
        ty = side.calls.infer(u, final).body()
        require(ty.kind == 'atom' and ty.args[0] in ('int', 'bool'), why)
        if len(steps) > 1:
            self.families.add('nested-read')
        self.families.add('read-path')
        ref = self.capture_ref(side, u, root)
        bit = ty.args[0] == 'bool'
        path = (f'(.mk {lo} {quote(xs[0])} {boolean(ref)} {ls(steps)} {words(fields)} '
                f'{boolean(bit)} {boolean(self.has_builtin)})')
        if destination:
            require(ref and not bit and not fields and collection.kind == 'fixed',
                    f'source byte {lo}, expected a writable fixed integer destination')
            return path
        return f'(.path {path})', bit, collection.kind == 'header' and constant is None

    def indexed_write(self, xs, start):
        """Account for all places and all right-hand values as a single operation."""
        ops = {'=': 'none', '+=': '(some .plus)', '-=': '(some .minus)', '*=': '(some .times)'}
        cut = next((i for i, x in enumerate(xs) if x in ops), -1)
        if (cut < 4 or xs[1] != '[' or xs[0] in self.owners or not name(xs[0])
                or not self.computed(xs[:cut])):
            return None
        if self.odin is None:
            return '.empty'
        side, u = self.source_unit(self.path)
        assignment = self.node_at(u, start, len(xs), ('Assignment',))
        node = u.ns[assignment]
        why = f'source byte {node["start"]}, expected fixed integer destinations and one value per place'
        lhs, rhs = node['lists']['lhs'], node['lists']['rhs']
        require(node['op'] == xs[cut] and len(lhs) == len(rhs) and (len(lhs) == 1 or xs[cut] == '='), why)
        if cut == 4 and name(xs[2]):
            dest = u.child(assignment, lhs[0])
            source, owner, _ = side.calls.value(u.use(u.role(dest, 'index')).resolve())
            # As in element(), a range binder keeps the native access.
            # Other occurrences with the same spelling may be shadowed.
            if source.kinds[owner] == 'Range':
                return None
        offsets = {w.start: start+i for i, w in enumerate(self.words[start:start+len(xs)])}

        def item(span, write):
            j = u.child(assignment, span)
            at = offsets[span[0]]
            tokens = [w.text for w in u.t.between(*span)]
            if u.kinds[j] == 'Index':
                require(tokens[0] not in self.owners, why)
                path = self.path_operand(tokens, at, destination=write)
                require(path is not None and (write or not path[1]), why)
                return path if write else path[0]
            require(not write, why)
            ty = side.calls.infer(u, j).body()
            require(ty.kind == 'atom' and ty.args[0] == 'int', why)
            self.index_term(side, u, j, set())
            return f'(.plain {words(tokens)})'

        places = [item(span, True) for span in lhs]
        values = [item(span, False) for span in rhs]
        self.families.add('indexed-write')
        return f'(.indexedWrite (.mk {ls(places)} {ops[xs[cut]]} {ls(values)}))'

    def indexed_slice(self, xs, start):
        """Read actual endpoint roles. Distinguish an omission from a bound equal to zero."""
        if (len(xs) < 7 or not name(xs[0]) or xs[1] != ('=' if xs[0] == '_' else ':=')
                or not name(xs[2]) or xs[3] != '[' or xs[-1] != ']' or ':' not in xs[4:]
                or xs[2] in self.owners or '?' in xs):
            return None
        if self.odin is None:
            return '.empty'
        side, u = self.source_unit(self.path)
        node = self.node_at(u, start+2, len(xs)-2, ('Slice', 'Index'))
        at = u.ns[node]['start']
        why = f'source byte {at}, expected a signed slice of a native int sequence'
        last = None
        if u.kinds[node] == 'Index':
            last = node
            node = u.role(node, 'expr')
        require(u.kinds[node] == 'Slice', why)
        root = u.role(node, 'expr')
        require(u.kinds[root] == 'Ident', why)
        ref = self.capture_ref(side, u, root)
        receiver = side.calls.infer(u, root).body()
        result = side.calls.infer(u, node).body()
        require(result.kind == 'header' and result.args[0] == 'slice'
                and result.args[2].body().kind == 'atom' and result.args[2].body().args[0] == 'int', why)
        if receiver.kind == 'fixed':
            require(ref, why)
            count = f'(some {receiver.args[0]})'
        else:
            require(receiver.kind == 'header' and receiver.args[0] in ('slice', 'DynamicArrayType'), why)
            count = 'none'

        def bound(site, role):
            if u.ns[site]['roles'][role] == [-1, -1]:
                return 'none', False
            key = u.role(site, role)
            ty = side.calls.infer(u, key).body()
            require(ty.kind == 'atom' and ty.args[0] == 'int', why)
            term, value = self.index_term(side, u, key, self.families, reader=self)
            require(value is None or -(1 << 63) <= value < 1 << 63, why)
            where = self.location(u.ns[key]['start'])
            return f"(some (.mk [] {u.ns[site]['end']} {term} none {where}))", value is None or value < 0

        low, left = bound(node, 'low')
        high, right = bound(node, 'high')
        if not left and not right:
            return None  # Native full and constant positive slices have no helper.
        entry = 'none'
        if last is not None:
            entry, _ = bound(last, 'index')
            self.families.add('read-path')
        self.families.add('indexed-slice')
        return (f"(.indexedSlice {quote(xs[0])} (.mk {at} {u.ns[node]['end']} {quote(xs[2])} "
                f"{boolean(ref)} {count} {low} {high} {entry} {boolean(self.has_builtin)}))")

    @staticmethod
    def computed(xs):
        # Keep simple literal loads in shared expressions, including call
        # arguments. A shifted literal such as 1+i must still be checked.
        return any(xs[j] == '[' and not (j+2 < len(xs) and xs[j+2] == ']' and
                   (xs[j+1].isdecimal() or xs[j+1].startswith('"'))) for j in range(len(xs)))

    def indexed_guard(self, xs, start):
        if not self.computed(xs) or ':' in xs:
            return None
        if self.odin is None:
            return '.atom []'  # Discovery only. A resolved pass must construct every read.
        comparisons = [(split(xs, rel), rel) for rel in REL if rel in xs]
        comparisons = [(i, rel) for i, rel in comparisons if i >= 0]
        why = f'source byte {self.words[start].start}, expected a scalar indexed condition'
        if not comparisons:
            value = self.path_operand(xs, start)
            if value is None:
                return None
            require(value[1], why)
            test = f'(.flag {value[0]})'
        else:
            require(len(comparisons) == 1, why)
            i, rel = comparisons[0]
            args = []
            for part, at in ((xs[:i], start), (xs[i+1:], start+i+1)):
                require(part, why)
                if '[' in part:
                    value = self.path_operand(part, at)
                    if value is None:
                        return None
                    require(not value[1], why)
                    args.append(value[0])
                else:
                    if not re.fullmatch(r'-?[0-9]+', ''.join(part)):
                        require(name(part[0]) and len(part) % 2 == 1
                                and all(v == '.' for v in part[1::2]) and all(map(name, part[::2])), why)
                        side, u = self.source_unit(self.path)
                        j = self.node_at(u, at, len(part), ('Ident', 'Selector'))
                        ty = side.calls.infer(u, j).body()
                        require(ty.kind == 'atom' and ty.args[0] == 'int', why)
                    args.append(f'(.plain {words(part)})')
            test = f'(.compare .{REL[rel]} {args[0]} {args[1]})'
        self.families.add('indexed-guard')
        return test

    def guard(self, xs, start):
        if not xs:
            self.fail('guard')
        for op, ctor in [('||', 'either'), ('&&', 'both')]:
            j = split(xs, op)
            if j >= 0:
                self.families.add('short-circuit')
                return f'(.{ctor} {self.guard(xs[:j], start)} {self.guard(xs[j + 1 :], start + j + 1)})'
        if xs[0] == '!' and self.computed(xs) and not any(split(xs, rel) >= 0 for rel in REL):
            return f'(.negate {self.guard(xs[1:], start+1)})'
        if xs[0] == '(' and xs[-1] == ')' and split(xs[1:-1], ')') == -1:
            depth = 0
            for k, x in enumerate(xs):
                depth += (x == '(') - (x == ')')
                if depth == 0:
                    break
            if k == len(xs) - 1:
                return f'(.paren {self.guard(xs[1:-1], start + 1)})'
        loc = self.words[start].start
        if (
            len(xs) == 11
            and xs[3] == 'in'
            and xs[7] in ('..<', '..=')
            and all(name(xs[j]) and xs[j + 1 : j + 3] == ['(', ')'] for j in (0, 4, 8))
        ):
            self.families.add('range')
            return (
                f'(.interval {loc} {self.words[start + 10].end} {boolean(xs[7] == "..=")} '
                f'{quote(xs[0])} {quote(xs[4])} {quote(xs[8])})'
            )
        return self.indexed_guard(xs, start) or self.shared(xs, start, guard=True)

    def shared(self, xs, start, *, guard=False):
        loc = self.words[start].start
        # Native integer slice literals, full slices and literal subscripts
        # and single identifier or enum keys remain part of the shared
        # expression. Nonliteral keys require an indexed type in the pair.
        # Keep indexed writes on the dedicated storage path. A parallel
        # store of literal values to distinct fixed indices of the same
        # owner is inherited verbatim, with no computed places or effects.
        i = next((j for j, x in enumerate(xs) if x in ('=', '+=', '-=', '*=')), None)
        if i is not None and '[' in xs[:i]:
            indices = xs[2:i:5]
            values = xs[i + 1 :: 2]
            plain = (
                not guard
                and xs[i] == '='
                and i == 5 * len(indices) - 1
                and xs[0] in self.owners
                and len(indices) == len(values) > 1
                and len(set(indices)) == len(indices)
                and all(v.isdecimal() for v in indices + values)
                and all(xs[k : k + 4] == [xs[0], '[', xs[k + 2], ']'] for k in range(0, i, 5))
                and xs[4:i:5] == [','] * (len(indices) - 1)
                and xs[i + 2 :: 2] == [','] * (len(indices) - 1)
            )
            single = (
                not guard
                and i == 4
                and xs[0] not in self.owners
                and name(xs[0])
                and xs[1] == '['
                and (xs[2].isdecimal() or xs[2].startswith('"'))
                and xs[3] == ']'
            )
            indexed = (not guard and i == 4 and name(xs[0]) and xs[0] not in self.owners
                       and xs[1] == '[' and name(xs[2]) and xs[3] == ']')
            if indexed and self.odin is not None:
                side, u = self.source_unit(self.path)
                end = self.words[start + 3].end
                nodes = [k for k, n in enumerate(u.ns) if n['kind'] == 'Index'
                         and (n['start'], n['end']) == (loc, end)]
                require(len(nodes) == 1, f'source byte {loc}, expected an indexed place')
                side.calls.infer(u, nodes[0])
                base = u.role(nodes[0], 'expr')
                require(side.calls.infer(u, base).body().kind in ('fixed', 'indexed'),
                        f'source byte {loc}, indexed store needs a fixed array')
                self.enum_reads.add(loc)
            require(plain or single or indexed, f'source byte {loc}, unsupported indexed assignment')
        shared = []
        j = 0
        while j < len(xs):
            if xs[j] == '[' and xs[j : j + 4] == ['[', ']', 'int', '{'] and '}' in xs[j:]:
                end = xs.index('}', j) + 1
                require(int_slice(xs[j:end]), f'source byte {loc}, unsupported slice literal')
                shared.append('literal')
                j = end
            elif j > 0 and xs[j - 1] == ']' and xs[j] == '[' and j+2 < len(xs) and xs[j+1].isdecimal() and xs[j+2] == ']':
                # Continue a chain of inherited fixed literal reads.
                j += 3
            elif j > 0 and name(xs[j - 1]) and xs[j] == '[' and ']' in xs[j:]:
                end = xs.index(']', j)
                inner = xs[j + 1 : end]
                if inner and ':' not in inner and not inner[0].isdigit() and not inner[0].startswith('"') and self.odin is not None:
                    require(
                        self.words[start + j - 1].start in self.enum_reads,
                        f'source byte {loc}, computed subscript needs a type witness',
                    )
                if (
                    len(inner) == 1
                    and (inner[0] == ':' or inner[0].isdigit() or inner[0].startswith('"') or name(inner[0]))
                    or len(inner) == 2
                    and (
                        inner[0] == ':'
                        and inner[1].isdigit()
                        or inner[1] == ':'
                        and inner[0].isdigit()
                        or inner[0] == '.'
                        and name(inner[1])
                    )
                    or len(inner) == 3
                    and name(inner[0])
                    and inner[1] == '.'
                    and name(inner[2])
                ):
                    j = end + 1
                else:
                    raise Outside(f'source byte {loc}, unsupported index expression')
            elif xs[j] in ('/', '%'):
                # Inherited scalar division/remainder with a positive
                # constant divisor. Never treat an overloaded operator as
                # native arithmetic just because it has the same spelling.
                why = f'source byte {loc}, expected simple integer division with a positive literal divisor'
                require(j > 0 and j+1 < len(xs) and name(xs[j-1])
                        and re.fullmatch('[1-9][0-9]{0,8}', xs[j+1]), why)
                if self.odin is not None:
                    side, u = self.source_unit(self.path)
                    a, b = self.words[start+j-1].start, self.words[start+j+1].end
                    nodes = [k for k,n in enumerate(u.ns) if n['kind'] == 'Binary'
                             and n['op'] == xs[j] and (n['start'],n['end']) == (a,b)]
                    require(len(nodes) == 1, why)
                    lhs = u.role(nodes[0], 'left')
                    require(fits(int(xs[j+1]), side.calls.infer(u, lhs)), why)
                shared.append('scalar_op')
                j += 1
            elif xs[j] == '&' and j + 1 < len(xs) and name(xs[j+1]) and (
                    j == 0 or xs[j-1] in ('=', ':=', '==', '!=', '(', ',')):
                # Address of a place. The paired pass checks write permission
                # and the original base, selectors and index remain in xs.
                j += 1
            else:
                shared.append(xs[j])
                j += 1
        inherited(shared, loc)
        return self.external(xs, start) or f'(.atom {words(xs)})'

    def external(self, xs, start):
        # Restrict selections to direct calls. Qualification is lexical and
        # file-local. Do not redirect a member access or a shadowed name.
        loc = self.words[start].start
        pieces, last = [], 0
        delim = next((i for i, x in enumerate(xs) if x in (':=', ':')), 0)
        bindings = set(xs[:delim:2]) if delim % 2 and all(x == ',' for x in xs[1:delim:2]) else set()
        for i, x in enumerate(xs):
            if i < last or (i and xs[i - 1] == '.') or x in self.shadow or (i < delim and x in bindings):
                continue
            qualified = x in self.basic_names and xs[i + 1 : i + 4] == ['.', 'sorted', '(']
            if qualified:
                prefix = f'.qualifiedSorted {quote(x)}'
                x, path, end = 'sorted', 'thor:basic', i
                i += 2
            elif x in self.selected:
                ordinal, path = self.selected[x]
                prefix, end = f'.sorted {ordinal}', i
            else:
                continue
            require(xs[i + 1 : i + 2] == ['('], f'source byte {loc}, expected a direct imported call')
            if end > last:
                pieces.append(f'(.native {words(xs[last:end])})')
            if x == 'sorted' and path == 'thor:basic':
                require(
                    i + 3 < len(xs)
                    and xs[-1] == ')'
                    and xs[i + 2 : -1]
                    and (len(xs[i + 2 : -1]) == 1 and name(xs[i + 2]) or int_slice(xs[i + 2 : -1])),
                    f'source byte {loc}, expected sorted with one slice argument',
                )
                self.families.add('library-default')
                self.use_basic_default = True
                require(self.basic_id is not None, 'missing checked basic package')
                pieces.append(f'({prefix} {self.basic_id} {words(xs[i + 2 : -1])})')
                last = len(xs)
            else:
                pieces.append(f'(.member {ordinal} {quote(path)} {quote(x)})')
                last = i + 1
        self.shadow.update(bindings)
        if not pieces:
            return None
        if last < len(xs):
            pieces.append(f'(.native {words(xs[last:])})')
        return f'(.imported {ls(pieces)})'

    def optional(self, xs, start):
        j = xs.index('or_else')
        pos = self.words[start + j].start

        def check(condition):
            require(condition, f'source byte {pos}, expected optional call and matching result list')

        check(xs[j + 1 : j + 2] == ['('] and xs[-1] == ')')
        if xs[0] == 'return':
            i, assign, lhs = 1, '', ['return']
        else:
            i = next((k + 1 for k, x in enumerate(xs[:j]) if x in ('=', ':=', ':>')), 0)
            check(i >= 2)
            assign, lhs = xs[i - 1], xs[: i - 1]
            check(len(lhs) % 2 and all(map(name, lhs[::2])) and all(x == ',' for x in lhs[1::2]))
        call = xs[i:j]
        check(len(call) >= 3 and name(call[0]) and call[-1] == ')' and '(' in call)
        inherited(call, pos)
        k = next(
            (
                k
                for k, n in enumerate(self.nodes)
                if n['kind'] == 'FallbackList' and n['start'] == self.words[start + j + 1].start
            ),
            None,
        )
        check(k is not None)
        parts = [[]]
        depth = 0
        for x in xs[j + 2 : -1]:
            if x == ',' and depth == 0:
                parts.append([])
                continue
            parts[-1].append(x)
            depth += (x in ('(', '{')) - (x in (')', '}'))
            check(depth >= 0)
        check(not depth and len(parts) > 1 and (not assign or len(parts) == len(lhs[::2])))
        slots = []
        for index, part in enumerate(parts):
            check(part and (part == ['_']) == (bool(assign) and lhs[2 * index] == '_'))
            if part == ['_']:
                slots.append('none')
                continue
            inherited(plain_value(part), pos)
            slots.append(f'(some {words(part)})')
        self.families.add('optional-list')
        return f'(.fallback (.mk {k} {words(lhs)} {quote(assign)} {words(call)} {ls(slots)} {boolean(self.has_builtin)}))'

    def location(self, off):
        line, col = line_column(self.raw, off)
        return words([quote(str(self.path)), ',', str(line), ',', str(col), ',', quote(self.current)])

    def instance_read(self, rhs, start):
        """A computed read returned directly from an array parameter.
        Resolve the extent at its own declaration. Equal concrete lengths do
        not make two binders interchangeable.
        """
        side, u = self.source_unit(self.path)
        root = self.node_at(u, start, 1, ('Ident',))
        ty = side.calls.infer(u, root).body()
        if ty.kind != 'sized':
            return None
        why = 'expected a generic array parameter with a bound extent'
        unit, owner, _ = side.calls.value(ty.args[0])
        parent = unit.ns[owner]['parent']
        require(unit is u and u.kinds[owner] == 'PolyType' and u.kinds[parent] == 'ArrayType'
                and u.role(parent, 'len') == owner and not self.capture_ref(side, u, root), why)
        _, field, _ = side.calls.value(u.use(root).resolve())
        require(u.kinds[field] == 'Field' and u.role(field, 'type') == parent, why)
        site = self.node_at(u, start, len(rhs), ('Index',))
        require(u.role(site, 'expr') == root, why)
        side.calls.infer(u, site)
        bound = u.role(site, 'index')
        n = u.ns[bound]
        off = n['start']
        marker = 'none'
        if u.kinds[bound] == 'Binary' and n['op'] == '-':
            left = u.role(bound, 'left')
            if u.kinds[left] == 'Ident' and u.use(left).resolve() == ty.args[0]:
                ids = re.findall(r'"__thor_[0-9a-f]{12}_expression_error_' + str(off)
                                 + r'_[0-9]+_end"', self.odin)
                require(len(ids) == 1, 'expected one extent subtraction site')
                marker = f'(some {quote(ids[0])})'
                bound = u.role(bound, 'right')
                self.families.add('index-arithmetic')
        term, _ = self.index_term(side, u, bound, self.families)
        self.families.update(('instance-read', 'read-path'))
        return (f'(.instanceReturn (.mk {u.ns[site]["start"]} {u.ns[site]["end"]} {quote(rhs[0])} '
                f'{quote(u.ns[owner]["name"])} {term} {marker} {self.location(off)} {boolean(self.has_builtin)}))')

    def subscript(self, xs, start):
        # Keep inherited enumerated indices distinct from signed offsets.
        # A target helper is never evidence that normalization is required.
        cut = 1 if xs[0] == 'return' else 2
        discard = xs[:2] == ['_', '=']
        if not (cut == 1 or discard or len(xs) > 1 and name(xs[0]) and xs[1] == ':='):
            return None
        rhs = xs[cut:]
        if not (len(rhs) >= 4 and name(rhs[0]) and rhs[1] in ('[', '.') and '[' in rhs
                and ':' not in rhs and (rhs[-1] == ']' or rhs[-2] == '.')):
            return None
        if not self.computed(rhs):
            return None  # Unchanged nonnegative literal reads also work for symbolic sizes.
        if self.odin is None:
            return '.empty'  # Only discovery. Resolve again using both syntax trees.
        if cut == 1 and rhs[1] == '[' and self.source_unit:
            instance = self.instance_read(rhs, start+cut)
            if instance is not None:
                return instance
        value = self.path_operand(rhs, start+cut)
        if value is None:
            return None
        path, bit, view = value
        require(not bit, 'expected an integer result for an indexed read')
        result = '' if cut == 1 else xs[0]
        if not (view and not discard and len(rhs) == 4 and name(rhs[2])):
            return f'(.readValue {quote(result)} {path})'
        # Retain the original simple slice witness and its existing proof.
        side, u = self.source_unit(self.path)
        base = self.node_at(u, start+cut, 1, ('Ident',))
        bound = self.node_at(u, start+cut+2, 1, ('Ident',))
        lo, hi = self.words[start+cut].start, self.words[start+len(xs)-1].end
        self.families.add('subscript')
        return (
            f'(.subscript (.mk {lo} {hi} {quote(rhs[0])} {quote(rhs[2])} '
            f'{boolean(self.capture_ref(side, u, base))} {boolean(self.capture_ref(side, u, bound))} '
            f'{quote(result)} {self.location(self.words[start+cut+2].start)}))'
        )

    def array_or_view(self, xs, start):
        if len(xs) >= 5 and xs[1:3] == [':=', '['] and xs[-1] == ']' and name(xs[0]):
            vals = xs[3:-1]
            if (
                len(vals) % 2
                and all(x == ',' for x in vals[1::2])
                and all(re.fullmatch(r'0|[1-9][0-9]{0,8}', x) for x in vals[::2])
            ):
                self.families.add('array')
                return f'(.array {quote(xs[0])} {words(vals[::2])})'
        # The surrounding call may only have a simple, effect-free prefix.
        for i in range(len(xs) - 4):
            if (
                name(xs[i])
                and xs[i + 1 : i + 3] == ['[', ':']
                and name(xs[i + 3])
                and xs[i + 4] == ']'
                and xs[i + 3] != xs[i]
            ):
                off = self.words[start + i].start
                before, after = xs[:i], xs[i + 5 :]
                converted = before[-2:] == ['string', '(']
                args = before[4:-2] if converted else before[4:]
                require(
                    before[:4] in (['fmt', '.', 'printf', '('], ['fmt', '.', 'println', '('])
                    and len(args) % 2 == 0
                    and all(x == ',' for x in args[1::2])
                    and all(name(x) or x.startswith('"') for x in args[::2])
                    and after == [')'] * (2 if converted else 1),
                    f'source byte {off}, unsupported context for a slice endpoint',
                )
                inherited(before + after, off)
                self.families.add('slice-high')
                return (
                    f'(.high (.mk {off} {self.words[start + i + 4].end} {quote(xs[i])} '
                    f'{quote(xs[i + 3])} {words(before)} {words(after)} {self.location(self.words[start + i + 3].start)}))'
                )
        return None

    def owned_format(self, xs, start):
        a, b = self.words[start + 2].start, self.words[start + 3].end
        text = xs[3][1:-1]
        fields, captures = [], []
        last = 0
        for m in re.finditer(r'\{(string\(([A-Za-z_]\w*)\)|[A-Za-z_]\w*)\}', text):
            literal = text[last : m.start()]
            x = m[2] or m[1]
            require(
                not re.search(r'[{}]', literal) and name(x) and x not in captures,
                f'source byte {a}, expected plain fields with distinct captures',
            )
            cap = 'none'
            if x not in self.constants:
                cap = f'(some {len(captures)})'
                captures.append(x)
            fields.append(f'(.mk {quote(literal)} {quote(x)} {boolean(bool(m[2]))} {cap})')
            last = m.end()
        tail = text[last:]
        require(
            fields and captures and not re.search(r'[{}]', tail),
            f'source byte {a}, unsupported format or static string',
        )
        self.families.add('owned-format')
        return f'(.format (.mk {a} {b} {quote(xs[0])} {ls(fields)} {quote(tail)}))'

    def text_line(self, xs, start):
        if self.pure or not xs or not ('*' in xs or '+' in xs):
            return None
        bounds = self.words[start : start + len(xs)]
        lo, hi = bounds[0].start, bounds[-1].end
        starts = {w.start: i for i, w in enumerate(bounds)}
        ends = {w.end: i + 1 for i, w in enumerate(bounds)}
        known = self.text_constants | self.text_parameters
        trees = {}
        covered = set()
        repeats = {}
        # Walk children first. A nested helper can only depend on an
        # already checked subexpression, never on a free helper name.
        for n in reversed(self.nodes):
            where = a, b = n['start'], n['end']
            if not (lo <= a < b <= hi and a in starts and b in ends):
                continue
            terms = xs[starts[a] : ends[b]]
            if (
                n['kind'] in ('Ident', 'Literal')
                and len(terms) == 1
                and (terms[0] in known or terms[0].startswith('"'))
            ):
                trees[where] = f'(.leaf {quote(terms[0])})'
            elif n['kind'] == 'Paren':
                inner = tuple(n['roles']['expr'])
                if inner in trees:
                    trees[where] = f'(.group {trees[inner]})'
                    covered.add(inner)
            elif n['kind'] == 'Binary' and n['op'] in ('+', '*'):
                left, right = (tuple(n['roles'][side]) for side in ('left', 'right'))
                if n['op'] == '+':
                    if left in trees and right in trees:
                        trees[where] = f'(.join {trees[left]} {trees[right]})'
                        covered.update((left, right))
                    continue
                if left not in trees and right not in trees:
                    continue
                swapped = right in trees
                base, count = (right, left) if swapped else (left, right)
                at, z = count
                require(
                    count not in trees and at in starts and z in ends and ends[z] == starts[at] + 1,
                    f'source byte {a}, expected a single integer repetition count',
                )
                value = xs[starts[at]]
                bits, literal = 128, 'none'
                if value.isascii() and value.isdecimal():
                    require(len(value) <= 39 and str(int(value)) == value, 'noncanonical count')
                    bits = max(1, int(value).bit_length())
                    literal = f'(some {value})'
                else:
                    require(name(value), 'unsupported constant repetition count')
                label = f'__repeat_{a}_{b}'
                site = f'(.mk {quote(label)} [] {words([value])} {boolean(swapped)} {bits} {at} {literal})'
                trees[where] = f'(.repeatOf {site} {trees[base]})'
                covered.add(base)
                repeats[where] = swapped
        constant = xs[1:2] == ['::'] and (bounds[2].start, hi) in trees
        if not repeats and not constant:
            return None
        self.repeat_sites.update(repeats)
        pieces = []
        cursor = 0
        for a, b in sorted(trees.keys() - covered):
            if not constant and not any(a <= x and y <= b for x, y in repeats):
                continue
            i, j = starts[a], ends[b]
            require(cursor <= i, 'overlapping constant expressions')
            if i > cursor:
                pieces.append(f'(.native {words(xs[cursor:i])})')
            pieces.append(f'(.constant {trees[a, b]})')
            cursor = j
        if cursor < len(xs):
            pieces.append(f'(.native {words(xs[cursor:])})')
        rest = xs[2:] if xs[1:2] == ['::'] else xs[1:] if xs[0] == 'return' else xs
        inherited(rest, lo)
        self.families.add('repetition' if repeats else 'concatenation')
        return f'(.textLine {ls(pieces)})'

    def view_binding(self, xs, start):
        cut = next((j for j, x in enumerate(xs) if x in (':=', ':>')), 0)
        if not cut:
            return None
        lhs, rhs = xs[:cut], xs[cut + 1 :]
        if cut % 2 != 1 or not all(name(x) for x in lhs[::2]) or lhs[1::2] != [','] * (cut // 2):
            return None
        at = start + cut + 1
        freeze = xs[cut] == ':>'
        term = None
        if (
            cut == 1
            and len(rhs) == 9
            and rhs[0] == '['
            and rhs[2] in ('*', '+', '-')
            and (rhs[3] == rhs[1] or rhs[3].isdecimal())
            and name(rhs[1])
            and name(rhs[7])
            and rhs[4:7] == ['for', rhs[1], 'in']
            and rhs[8] == ']'
        ):
            a, b = self.words[at].start, self.words[at + 8].end
            term = (
                f'(.mapSlice (.mk {a} {b} {quote(lhs[0])} {boolean(freeze)} {quote(rhs[7])} '
                f'{quote(rhs[1])} {quote(rhs[2])} {quote(rhs[3])} {self.location(self.words[at + 1].start)} '
                f'{self.location(a)}))'
            )
            self.families.add('slice-builder')
        elif 'or_panic' in rhs and cut >= 3:
            wrap = rhs[0] == '(' and rhs[-1] == ')'
            val = rhs[1:-1] if wrap else rhs
            at += int(wrap)
            require(
                len(val) == 5
                and name(val[0])
                and name(val[2])
                and val[1::2] == ['(', ')']
                and val[-1] == 'or_panic',
                'or_panic needs a single captured argument',
            )
            a, b = self.words[at].start, self.words[at + 4].end
            call = self.raw[a : self.words[at + 3].end].decode()
            msg = json.dumps(f'unexpected failure\n  expression: {call}\n  procedure: {self.current}')
            term = (
                f'(.panicResults (.mk {a} {b} {words(lhs)} {quote(xs[cut])} {quote(val[0])} '
                f'{quote(val[2])} {boolean(wrap)} {quote(msg)} {self.location(a)}))'
            )
            self.families.add('optional-status')
        elif (
            cut == 1
            and not freeze
            and len(rhs) == 6
            and rhs[:4] == ['slice', '.', 'clone', '(']
            and name(rhs[4])
            and rhs[5] == ')'
            and self.has_slice
            and 'slice' not in self.shadow
        ):
            self.families.add('library-location')
            term = f'(.located {words(xs[:-1])} {self.location(self.words[at].start)})'
        elif rhs[:6] == ['make', '(', '[', ']', 'int', ','] and (
            len(rhs) == 8
            and rhs[6].isdigit()
            and rhs[7] == ')'
            or len(rhs) == 11
            and rhs[6:8] == ['len', '(']
            and name(rhs[8])
            and rhs[9:] == [')', ')']
        ):
            term = f'(.readBinding {words(lhs)} {words(rhs)} false)' if freeze else f'(.atom {words(xs)})'
        elif (
            len(rhs) == 5
            and name(rhs[0])
            and rhs[1] == 'when'
            and rhs[2] in ('true', 'false')
            and rhs[3] == 'else'
            and name(rhs[4])
        ):
            term = f'(.readBinding {words(lhs)} {words(rhs)} false)' if freeze else f'(.atom {words(xs)})'
        elif (
            len(rhs) > 7
            and rhs[:2] == ['[', ']']
            and name(rhs[2])
            and rhs[3:5] == ['{', '{']
            and rhs[-4:] == [';', '}', ';', '}']
            and all(x in ('{', '}', ',', '=', ';') or name(x) or x.isdecimal() for x in rhs[4:])
        ):
            term = f'(.readBinding {words(lhs)} {words(rhs)} false)' if freeze else f'(.atom {words(xs)})'
        if term:
            self.shadow.update(lhs[::2])
            if freeze:
                self.families.add('permissions')
        return term

    def dependent_call(self, xs, start, jobs, spread):
        off = self.words[start + 2].start
        i = next((i for i, n in enumerate(self.nodes) if n['kind'] == 'Call' and n['start'] == off), None)
        require(i is not None and name(xs[0]), f'source byte {off}, expected a call binding')
        self.shadow.add(xs[0])
        if self.odin is None:
            return '.empty'  # inspection pass only
        side, u = self.source_unit(self.path)
        sig, positions = side.calls.dispatch(u, i).selected()
        require(positions == ((0,), (1,)), 'dependent arguments changed order')
        callback = u.child(i, u.ns[i]['lists']['args'][1])
        generic = not closed(side.calls.infer(u, callback))
        formal = sig.params[1].ty
        require(
            formal.kind == 'header' and formal.args[0].startswith(('fn/', 'proc/')), 'expected callback type'
        )
        results = list(dict(formal.args[2].fields())['results'].fields())
        require(results, 'callback has no results')
        labels = []
        if len(results) > 1:
            ty = side.calls.infer(u, i)
            require(ty.kind == 'structureOf', 'multi-result type witness needs a record')
            labels = [n for n, _ in ty.args[0].fields()]
            require(len(labels) == len(results), 'callback result label count')
        return f'(.packedCall (.mk {i} {quote(xs[0])} {quote(xs[2])} {words(jobs)} {quote(xs[-2])} {words(labels)} {boolean(spread)} {boolean(generic)}))'

    def fields(self, xs, start):
        # Determine the operation from the typed Thor operands. A missing
        # helper must not make record arithmetic look like a scalar operation.
        ops = {'+': 'plus', '-': 'minus', '*': 'times'}
        update = len(xs) == 3 and xs[1] in ('+=', '-=', '*=')
        cut = 0 if update else 1 if xs[:1] == ['return'] else 2
        if (
            len(xs) != cut + 3
            or not name(xs[cut])
            or not name(xs[-1])
            or (cut == 2 and xs[1] not in (':=', '='))
            or (not update and xs[-2] not in ops)
        ):
            return None
        lo, hi = self.words[start + cut].start, self.words[start + len(xs) - 1].end
        if self.odin is None:
            return None
        side, u = self.source_unit(self.path)

        def operand(at):
            w = self.words[start + at]
            ids = [
                j
                for j, n in enumerate(u.ns)
                if u.kinds[j] == 'Ident' and (n['start'], n['end']) == (w.start, w.end)
            ]
            require(len(ids) == 1, 'record arithmetic needs a resolved operand')
            return side.calls.infer(u, ids[0])

        t = operand(cut)
        if t.body().kind != 'structureOf':
            return None
        require(t == operand(len(xs) - 1), 'record operands must have the same resolved type')
        fields = []
        for k, ty in t.body().args[0].fields():
            if k == '_':
                continue
            require(integer(ty), 'expected a native integer field')
            fields.append(f'({quote(k)},.mk {8 * ty.args[1] - 1} {boolean(not ty.args[0].startswith("u"))})')
        require(fields, 'record arithmetic without data fields')
        ids = re.findall(r'"__thor_[0-9a-f]{12}_expression_error_' + str(lo) + r'_[0-9]+_end"', self.odin)
        match(len(ids) == 1, 'missing record arithmetic diagnostic')
        if cut == 2 and xs[1] == ':=':
            self.shadow.add(xs[0])
        self.families.add('fields')
        op = ops[xs[-2].removesuffix('=')]
        return (
            f'(.fields (.mk {ls(fields)} .{op} {words(xs[:cut])} {quote(xs[cut])} '
            f'{quote(xs[-1])} {boolean(update)} {lo} {hi} {quote(ids[0])}))'
        )

    def power(self, xs, start):
        if '**=' not in xs and '**' not in xs:
            return None
        update = xs[1:2] == ['**=']
        cut = 1 if xs[:1] == ['return'] else 2
        if not update and cut == 2 and xs[1:2] not in ([':='], ['='], ['::']):
            return None
        if self.odin is None:
            return '.empty'  # dependency inspection only
        require(self.source_unit, 'power needs source type evidence')
        lo, hi = self.words[start + cut].start, self.words[start + len(xs) - 1].end
        side, u = self.source_unit(self.path)
        nodes = [
            i
            for i, n in enumerate(u.ns)
            if (n['start'], n['end']) == (lo, hi)
            and u.kinds[i] in ('Ident', 'Literal', 'Unary', 'Binary', 'Paren', 'Call')
        ]
        if len(nodes) != 1:
            return None
        node = nodes[0]
        if not update and not any(
            u.kinds[j] == 'Binary' and u.ns[j]['op'] == '**' for j in (node, *u.t.descendant_indices(node))
        ):
            return None  # prefix expansion

        def closed_power(j):
            n = u.ns[j]
            if n['kind'] == 'Literal':
                raw = u.t.spelling((n['start'], n['end']))
                require(
                    raw.isascii() and raw.isdecimal() and len(raw) <= 19 and str(int(raw)) == raw,
                    'expected a canonical integer literal',
                )
                return f'(.lit {raw})', int(raw)
            if n['kind'] == 'Binary' and n['op'] == '**':
                x, y = closed_power(u.role(j, 'left')), closed_power(u.role(j, 'right'))
                if x and y:
                    require(y[1] <= 63 and x[1].bit_length() * y[1] <= 128, 'outside closed power budget')
                    return f'(.pow {x[0]} {y[0]})', x[1] ** y[1]
            return None

        def read(j):
            n = u.ns[j]
            k = u.kinds[j]
            tree = closed_power(j)
            if tree:
                return f'(.literal {tree[0]})', None, tree[1]
            if k == 'Paren' or k == 'Unary' and n['op'] == '-':
                inner, ty, value = read(u.role(j, 'expr'))
                tag = 'neg' if k == 'Unary' else 'group'
                require(ty, 'closed grouping needs a separate witness')
                return f'(.{tag} {inner})', ty, value
            if k == 'Binary' and n['op'] == '**':
                x, tx, a = read(u.role(j, 'left'))
                y, ty, b = read(u.role(j, 'right'))
                typ = tx or ty
                require(
                    typ and (not tx or not ty or tx == ty) and all(v is None or fits(v, typ) for v in (a, b)),
                    'power operands need coercion',
                )
                return f'(.pow {x} {y})', typ, None
            require(k in ('Ident', 'Call'), 'unexpected power operand')
            tokens = [w.text for w in u.t.between(n['start'], n['end'])]
            inherited(tokens, lo)
            ty = side.calls.infer(u, j)
            require(integer(ty), 'expected a native integer power')
            return f'(.atom {words(tokens)})', ty, None

        expr, ty, value = read(node)
        location = 'none'
        if update:
            assignment = u.ns[node]['parent']
            require(
                u.kinds[assignment] == 'Assignment' and name(xs[0]), 'power assignment needs a single place'
            )
            target = u.child(assignment, u.ns[assignment]['lists']['lhs'][0])
            left = side.calls.infer(u, target)
            require(integer(left) and (not ty or left == ty), 'incompatible power assignment')
            ty = left
            location = f'(some {self.words[start].start})'
        if ty is None:
            ty = side.calls.infer(u, node)
        require(
            integer(ty) and (value is None or fits(value, ty)),
            'constant power exceeds the native operand type',
        )
        if cut == 2 and xs[1] == ':=':
            self.shadow.add(xs[0])
        high = 8 * ty.args[1] - 1
        signed = boolean(not ty.args[0].startswith('u'))
        self.families.add('power')
        return (
            f'(.power (.mk (.mk {high} {signed}) {words(xs[:1] if update else xs[:cut])} {expr} {location}))'
        )

    def caller(self, xs, start):
        # Derive metadata from the selected candidate, never by matching
        # emitted argument labels or string constants.
        cut = 2 if len(xs) > 2 and xs[1] == ':=' and name(xs[0]) else int(xs[0] == 'return')
        call = xs[cut:]
        if (
            len(call) < 3
            or call[1] != '('
            or call[-1] != ')'
            or not name(call[0])
            or self.odin is None
            or not self.source_unit
        ):
            return None
        if not self.caller_defaults:
            return None
        lo, hi = self.words[start + cut].start, self.words[start + len(xs) - 1].end
        side, u = self.source_unit(self.path)
        i = next(
            (i for i, n in enumerate(u.ns) if u.kinds[i] == 'Call' and (n['start'], n['end']) == (lo, hi)),
            None,
        )
        if i is None:
            return None
        ref = u.role(i, 'callee')
        if u.kinds[ref] != 'Ident' or u.reference(ref).resolve() not in u.work.definitions:
            return None
        sig, slots = side.calls.dispatch(u, i).selected()
        captures = []
        for j, (p, slot) in enumerate(zip(sig.params, slots, strict=True)):
            if slot or not p.fallback:
                continue
            default = p.fallback.removeprefix(':> ')
            if default == '# caller_location':
                capture = '.location'
            elif default == '# caller_expression':
                capture = '.whole'
            elif m := re.fullmatch(r'# caller_expression \( (\w+) \)', default):
                target = [k for k, t in enumerate(sig.params[:j]) if t.name == m[1]]
                require(len(target) == 1 and len(slots[target[0]]) <= 1, 'ambiguous caller input')
                actual = slots[target[0]]
                capture = '(.actual ' + (f'(some {actual[0]})' if actual else 'none') + ')'
            else:
                continue
            captures.append(f'({quote(p.name)}, {capture})')
        if not captures:
            return None
        entries = []
        for pair in u.ns[i]['lists']['args']:
            arg = u.child(i, pair)
            label = []
            if u.kinds[arg] == 'FieldValue':
                label = [u.t.spelling(u.ns[arg]['roles']['field']), '=']
                arg = u.role(arg, 'value')
            expr = [t.text for t in u.t.between(u.ns[arg]['start'], u.ns[arg]['end'])]
            require(
                len(expr) % 2
                and all(name(t) or t.isdecimal() or re.fullmatch(r'"[^"\\]*"', t) for t in expr[::2])
                and all(t in ('+', '-', '*', '/') for t in expr[1::2]),
                'caller spelling needs a formatting proof',
            )
            inherited(expr, lo)
            entries.append(f'(.mk {words(label)} {words(expr)})')
        self.families.add('caller-metadata')
        if cut == 2:
            self.shadow.add(xs[0])
        return f'(.caller (.mk {words(xs[:cut])} {quote(call[0])} {ls(entries)} {ls(captures)} {self.location(lo)}))'

    def route(self, env, q, fn, seen):
        """Recover only closed single-return integer declarations from source.
        Lean rechecks each edge, signature, body and intermediate range."""
        key = env.get(q), fn
        if key in seen or key not in self.providers or len(seen) >= 32:
            return None
        imports, decl = self.providers[key]
        if len(decl) < 18:
            return None
        x = decl[4]
        if decl[:12] != [fn, '::', 'proc', '(', x, ':', 'int', ')', '->', 'int', '{', 'return'] or decl[-3:] != [';', '}', ';']:
            return None
        rhs = decl[12:-3]
        head = f'{quote(q)} {quote(fn)} {quote(x)}'
        child = None
        if len(rhs) >= 6 and rhs[1] == '.' and rhs[3] == '(' and rhs[-1] == ')' and rhs[0] != x:
            child = self.route(imports, rhs[0], rhs[2], seen | {key})
            if child is None:
                return None
            rhs = rhs[4:-1]
        if child and rhs == [x]:
            return f'(.pass {head} none {child})'
        if len(rhs) != 3 or rhs[1] not in ('+', '*') or x not in (rhs[0], rhs[2]):
            return None
        if rhs == [x, '*', x]:
            op = '.square'
        else:
            left = rhs[0] != x
            n = rhs[0 if left else 2]
            if not re.fullmatch('0|[1-9][0-9]{0,9}', n):
                return None
            calc = 'add' if rhs[1] == '+' else 'mul'
            op = f'(.{"left" + calc.title() if left else calc} {n})'
        if child:
            return f'(.pass {head} (some {op}) {child})'
        return f'(.leaf {head} {op})'

    def qualified_fold(self, xs):
        if (self.odin is None or self.mode not in ('aggressive', 'override')
                or 'type_proc_return_type' not in self.odin or len(xs) < 11
                or xs[:2] != ['fmt', '.'] or xs[2] not in ('println', 'print')
                or xs[3] != '(' or xs[-1] != ')' or 'fmt' in self.shadow):
            return None
        calls = xs[4:-1]
        if len(calls) % 7 != 6 or any(t != ',' for t in calls[6::7]):
            return None
        args = []
        for i in range(0, len(calls), 7):
            q, dot, fn, opening, arg, closing = calls[i:i+6]
            if ((dot, opening, closing) != ('.', '(', ')') or q in self.shadow
                    or not re.fullmatch('0|[1-9][0-9]{0,9}', arg)):
                return None
            route = self.route(dict(self.imports), q, fn, set())
            if not route:
                return None
            args.append(f'(.mk {route} {arg})')
        return f'(.folded {words(xs[:4])} {words(xs[-1:])} {ls(args)})'

    def graph_call(self, xs, start):
        at = xs.index(':=') + 1 if ':=' in xs else 0
        if len(xs) < at + 4 or xs[at] in self.shadow:
            return None
        x = xs[at]
        if x not in ('deepclone', 'deepfree') or x not in self.selected:
            return None
        ordinal, path = self.selected[x]
        if path != 'thor:basic':
            return None
        arg = xs[at+2:-1]
        require(xs[at+1] == '(' and xs[-1] == ')' and (
            len(arg) == 1 and name(arg[0]) or
            len(arg) == 2 and arg[0] == '&' and name(arg[1])
        ), 'expected one graph root')
        prefix = xs[:at]
        if at:
            require(at % 2 == 0 and all(name(s) for s in prefix[::2]) and
                    all(s == ',' for s in prefix[1:-1:2]), 'expected graph result bindings')
            self.shadow.update(prefix[::2])
        loc = self.location(self.words[start+at].start)
        self.families.add('library-location')
        return f'(.imported [(.native {words(prefix)}),(.graph {ordinal} {quote(x)} {words(arg)} {loc})])'

    def runtime_call(self, xs, start):
        # Only a direct top-level call can receive this location. A
        # parameter or earlier local binding may hide the import.
        at = xs.index(':=') + 1 if ':=' in xs else 0
        if (len(xs) < at + 6 or xs[at] not in self.big_names or xs[at] in self.shadow
                or xs[at+1] != '.' or xs[at+3] != '(' or xs[-1] != ')'):
            return None
        member = xs[at+2]
        needs_location = member in ('parse_integer', 'parse_rational', 'fraction', 'clone',
                                    'numerator', 'denominator', 'set_fraction', 'from_integer')
        if not needs_location and member not in ('destroy', 'try_set_fraction'):
            return None
        args = xs[at+4:-1]
        if member in ('destroy', 'try_set_fraction', 'set_fraction'):
            require(len(args) >= 2 and args[0] == '&' and name(args[1])
                    and (len(args) == 2 or args[2] == ','), 'expected address of a number binding')
            args = args[1:]
        require('(' not in args and ')' not in args, 'expected direct runtime arguments')
        inherited(xs[:at], self.words[start].start)
        inherited(args, self.words[start+at].start)
        if at:
            self.shadow.update(xs[:at-1:2])
        if needs_location and not any(args[i:i+2] == ['loc', '='] for i in range(len(args))):
            self.families.add('library-location')
            return f'(.located {words(xs[:-1])} {self.location(self.words[start+at].start)})'
        return f'(.atom {words(xs)})'

    def number_update(self, xs, start):
        if '=' not in xs or not name(xs[0]):
            return None
        eq = xs.index('=')
        initial = xs[eq-2:eq] == [':', 'Integer']
        if not initial and xs[0] not in self.numbers:
            return None
        names = xs[:eq-2 if initial else eq]
        if len(names) % 2 != 1 or any(x != ',' for x in names[1::2]):
            return None
        names = names[::2]
        loc = self.words[start].start
        why = f'source byte {loc}, expected distinct Integer slots and simple parallel values'
        require(all(name(x) and x != '_' for x in names) and len(set(names)) == len(names), why)
        if initial:
            require(not self.numbers.intersection(names) and 'Integer' not in self.shadow, why)
        else:
            require(self.numbers.issuperset(names), why)
        rhs = xs[eq+1:]
        edges = [-1] + [i for i, x in enumerate(rhs) if x == ','] + [len(rhs)]
        require(len(edges) == len(names)+1, why)
        entries = []
        for x, left, right in zip(names, edges[:-1], edges[1:], strict=True):
            part = rhs[left+1:right]
            if initial:
                require(len(part) == 1 and re.fullmatch('0|[1-9][0-9]*', part[0]), why)
                value = f'(.literal {quote(part[0])})'
            elif len(part) == 1 and part[0] in self.numbers:
                value = f'(.clone {quote(part[0])})'
            else:
                require(len(part) == 3 and part[1] in ('+', '-', '*') and part[0] != part[2]
                        and self.numbers.issuperset(part[::2]), why)
                lo = self.words[start+eq+2+left].start
                hi = self.words[start+eq+right].end
                value = f'(.binary {lo} {hi} {quote(part[0])} {quote(part[1])} {quote(part[2])})'
            entries.append(f'({quote(x)},{value})')
        if initial:
            self.numbers.update(names)
            self.shadow.update(names)
        self.families.add('integer-value')
        return f'(.numbers (.mk {loc} {boolean(initial)} {ls(entries)}))'

    def temporary_print(self, xs, start):
        if not (len(xs) == 9 and xs[:3] == ['print', '(', 'f'] and xs[4:7] == [',', 'end', '=']
                and xs[7].startswith('"') and xs[8] == ')' and 'print' not in self.shadow
                and self.selected.get('print', (None, None))[1] == 'thor:basic'):
            return None
        text = xs[3][1:-1]
        fields, used = [], set()
        end = 0
        why = f'source byte {self.words[start].start}, expected distinct scalar or Integer print captures'
        for field in re.finditer(r'\{([A-Za-z_]\w*)(:,)?\}', text):
            prefix = text[end:field.start()]
            x = field[1]
            require(not re.search(r'[{}"\\]', prefix) and x not in used and name(x), why)
            require(x in self.numbers or x in self.iterators, why)
            fields.append(f'(.mk {quote(prefix)} {quote(x)} {boolean(x in self.numbers)} {boolean(bool(field[2]))})')
            used.add(x)
            end = field.end()
        require(fields and not re.search(r'[{}"\\]', text[end:]), why)
        self.families.add('temporary')
        offsets = (self.words[start].start, self.words[start+8].end,
                   self.words[start+2].start, self.words[start+3].end)
        return (f'(.printSite (.mk {" ".join(map(str, offsets))} {self.selected["print"][0]} '
                f'{ls(fields)} {quote(text[end:])} {quote(xs[7])}))')

    def element(self, start, write=False):
        """Resolve captures from the original bindings, independently of helper text."""
        if self.odin is None:
            return 'unused'
        first, _, key, last = self.words[start:start+4]
        side, u = self.source_unit(self.path)
        reason = f'source byte {first.start}, expected a fixed integer array and a signed index'
        hits = [j for j, n in enumerate(u.ns) if n['kind'] == 'Index'
                and (n['start'], n['end']) == (first.start, last.end)]
        require(len(hits) == 1, reason)
        base, bound = (u.role(hits[0], k) for k in ('expr', 'index'))
        owner = side.calls.value(u.use(bound).resolve())[1]
        if u.kinds[owner] == 'Range':
            return None  # Element store already proved to have a native index.
        ty = side.calls.infer(u, base).body()
        if ty.kind != 'fixed':
            return None
        entry = ty.args[1].body()
        index = side.calls.infer(u, bound).body()
        require(entry.kind == index.kind == 'atom' and entry.args[0] == index.args[0] == 'int', reason)

        def mutable(j):
            source, node, _ = side.calls.value(u.use(j).resolve())
            require(source is u and u.kinds[node] in ('Field', 'Declaration'), reason)
            if u.kinds[node] == 'Declaration':
                return u.ns[node]['mutable']
            group = u.ns[node]['parent']
            return u.role(u.ns[group]['parent'], 'results') == group

        ref = mutable(base)
        require(ref or not write, reason)
        self.families.add('fixed-access')
        return (f'(.mk {first.start} {last.end} {quote(first.text)} {quote(key.text)} {ty.args[0]} '
                f'{boolean(ref)} {boolean(mutable(bound))} {boolean(self.has_builtin)} {self.location(key.start)})')

    def selected_value(self, xs, start):
        def access(expr):
            return (len(expr) == 4 and name(expr[0]) and expr[1] == '[' and
                    name(expr[2]) and expr[3] == ']' and expr[0] != expr[2])
        if (len(xs) == 9 and xs[:2] == ['assert', '('] and access(xs[2:6]) and xs[6] in REL
                and xs[7].isdecimal() and xs[8] == ')'):
            site = self.element(start+2)
            if site:
                return f'(.checkElement {site} (.cmp .{REL[xs[6]]} {int(xs[7])}))'
        if (len(xs) == 6 and access(xs[:4]) and xs[4] == '=' and (name(xs[5]) or xs[5].isdecimal())
                and xs[0] not in self.owners):
            site = self.element(start, True)
            if site:
                return f'(.putElement {site} {quote(xs[5])})'
        q = next((i for i, x in enumerate(xs) if x == '?' and i and xs[i-1] != '['), None)
        if q is None:
            return None
        reason = f'source byte {self.words[start].start}, expected a simple conditional binding'
        require(q >= 3 and name(xs[0]) and xs[1] in ('=',':=',':>') and ':' in xs[q:], reason)
        mid = xs.index(':',q)
        cond = xs[2:q]
        inherited(cond, self.words[start+2].start)
        def arm(expr, pos):
            if len(expr) == 6 and name(expr[0]) and expr[1] in REL and access(expr[2:]):
                site = self.element(start+pos+2)
                require(site, reason)
                return f'(.test {quote(expr[0])} .{REL[expr[1]]} {site})'
            require((len(expr) == 2 and expr[0] == '.' and name(expr[1])) or
                    (len(expr) == 1 and (name(expr[0]) or expr[0].isdecimal())), reason)
            return f'(.simple {words(expr)})'
        a, b = arm(xs[q+1:mid],q+1), arm(xs[mid+1:],mid+1)
        if xs[1] != '=':
            self.shadow.add(xs[0])
        if xs[1] == ':>':
            self.families.add('permissions')
        self.families.add('conditional')
        return f'(.selectValue {words(xs[:2])} {words(cond)} {a} {b})'

    def simple(self, xs, start, tail=False):
        if site := self.selected_value(xs, start):
            return site
        if site := self.indexed_write(xs, start):
            return site
        if site := self.number_update(xs, start) or self.temporary_print(xs, start):
            return site
        if site := self.graph_call(xs, start) or self.runtime_call(xs, start):
            return site
        if folded := self.qualified_fold(xs):
            return folded
        loc = self.words[start].start
        if not xs:
            self.fail('statement')
        if len(xs) >= 6 and xs[-3:-1] == [':=', '**'] and name(xs[-1]):
            names = xs[:-3]
            require(
                len(names) % 2 and all(name(k) for k in names[::2]) and all(k == ',' for k in names[1::2]),
                'expected unpacking targets',
            )
            self.shadow.update(names[::2])
            self.families.add('unpack')
            return f'(.unpack {words(names[::2])} {quote(xs[-1])})'
        if site := self.fields(xs, start):
            return site
        if site := self.power(xs, start):
            return site
        if site := self.caller(xs, start):
            return site
        if len(xs) >= 5 and xs[1] == ':=' and name(xs[0]):
            rhs = xs[2:]
            if rhs[0] in self.comparators and rhs[0] not in self.shadow and rhs[1] == '(' and rhs[-1] == ')':
                arg = rhs[2:-1]
                if len(arg) == 1 and name(arg[0]) or typed_elements(arg):
                    self.shadow.add(xs[0])
                    return f'(.defaultCall (.mk {self.comparators[rhs[0]]} {quote(xs[0])} {words(arg)}))'
                inline = re.fullmatch(
                    r'\w+ , (?:\w+ = )?proc \( (\w+) , (\w+) : \w+ \) -> bool \{ return \1( \. \w+)? (?:<|>|<=|>=) \2(?: \. \w+)? ; \}',
                    ' '.join(arg),
                )
                require(
                    inline or re.fullmatch(r'\w+ , (?:\w+ = )?\w+', ' '.join(arg)),
                    'comparator needs an explicit argument proof',
                )
                self.shadow.add(xs[0])
                return f'(.atom {words(xs)})'
            if typed_elements(rhs) or re.fullmatch(r'make \( \[ \] \w+ , len \( \w+ \) \)', ' '.join(rhs)):
                self.shadow.add(xs[0])
                return f'(.atom {words(xs)})'
        view = self.view_binding(xs, start)
        if view:
            return view
        if (len(xs) > 2 and name(xs[0]) and xs[1] in ('=', ':=', ':>')
                and not int_slice(xs[2:]) and literal_table(xs[2:], self.families)):
            self.check_initializer(self.words[start+2].start, self.words[start+len(xs)-1].end)
            self.families.add('aggregate-literal')
            if xs[1] != '=':
                self.shadow.add(xs[0])
            if xs[1] == ':>':
                self.families.add('permissions')
                return f'(.readBinding {words(xs[:1])} {words(xs[2:])} false)'
            return f'(.atom {words(xs)})'
        if ':' in xs and '>' in xs:
            # The token also occurs in comparisons such as flag: bool = x > 0.
            # Only a declaration separator identified by the frontend qualifies.
            k = xs.index('>')
            if any(
                n['kind'] == 'Declaration'
                and n['immutable']
                and n['start'] == loc
                and n['roles']['separator'][0] == self.words[start + k].start
                for n in self.nodes
            ):
                colon = xs.index(':')
                lhs, rhs = xs[:k], xs[k + 1 :]
                require(
                    colon % 2
                    and all(name(x) for x in lhs[:colon:2])
                    and lhs[1:colon:2] == [','] * (colon // 2)
                    and colon + 2 == k
                    and name(lhs[-1])
                    and rhs,
                    'expected typed immutable declaration',
                )
                check = self.shared(rhs, start + k + 1)
                require(check.startswith('(.atom '), 'typed immutable initializer needs a separate witness')
                self.families.add('permissions')
                self.shadow.update(lhs[:colon:2])
                return f'(.readBinding {words(lhs)} {words(rhs)} false)'
        if ':>' in xs and 'or_else' not in xs:
            if xs[1:3] == ['~', ':>']:
                need = 'scoped comprehension' if 'for' in xs[3:] else 'scoped immutable binding'
                raise Outside(f'source byte {self.words[start].start}, {need} needs a cleanup witness')
            self.families.add('permissions')
            cut = xs.index(':>')
            left, rhs = xs[:cut], xs[cut + 1 :]
            require(
                cut % 2 and all(name(x) for x in left[::2]) and left[1::2] == [','] * (cut // 2) and rhs,
                'immutable declaration needs a plain binding',
            )
            static = int_slice(rhs)
            if rhs[0] == '[' and rhs[-1] == ']' and cut == 1 and 'for' not in rhs:
                arr = self.array_or_view([left[0], ':=', *rhs], start)
                require(arr and arr.startswith('(.array '), 'immutable array initializer')
                self.shadow.add(left[0])
                return arr.replace('(.array ', '(.readArray ', 1)
            if not static:
                check = self.shared(rhs, start + cut + 1)
                require(check.startswith('(.atom '), 'immutable binding needs a separate call witness')
            self.shadow.update(left)
            return f'(.readBinding {words(left)} {words(rhs)} {boolean(static)})'
        repeated = self.text_line(xs, start)
        if repeated:
            return repeated
        if len(xs) == 4 and name(xs[0]) and xs[1:3] == [':=', 'f'] and xs[3].startswith('"'):
            return self.owned_format(xs, start)
        if (
            len(xs) == 14
            and xs[1] == ','
            and all(name(xs[i]) for i in (0, 2, 8))
            and xs[3:8] == [':=', 'os', '.', 'read_entire_file', '(']
            and xs[9:] == [',', 'context', '.', 'allocator', ')']
            and self.has_os
        ):
            self.families.add('library-location')
            return f'(.located {words(xs[:-1])} {self.location(self.words[start + 4].start)})'
        if 'or_else' in xs:
            return self.optional(xs, start)
        view = self.indexed_slice(xs, start) or self.subscript(xs, start) or self.array_or_view(xs, start)
        if view:
            return view
        if (
            len(xs) >= 8
            and xs[1] == ':='
            and xs[2] in self.packed
            and xs[3] == '('
            and xs[-3] == ','
            and xs[-1] == ')'
        ):
            jobs = xs[4:-3]
            require(
                name(xs[-2]) and (len(jobs) == 1 and name(jobs[0]) or typed_elements(jobs)),
                'packed callback requires a slice and a procedure',
            )
            return self.dependent_call(xs, start, jobs, True)
        if (
            len(xs) == 8
            and xs[1] == ':='
            and xs[2] in self.dependent
            and xs[3::2] == ['(', ',', ')']
            and all(name(xs[j]) for j in (0, 4, 6))
        ):
            return self.dependent_call(xs, start, xs[4:5], False)
        if (len(xs) >= 6 and xs[1:3] == [':', '['] and xs[-2] == ']' and name(xs[-1])
                and name(xs[0]) and xs[3:5] != ['dynamic', ';']):
            if array_prefix(xs, 2, self.families) == len(xs)-1:
                self.shadow.add(xs[0])
                return f'(.atom {words(xs)})'
        if (len(xs) == 8 and name(xs[0]) and xs[1:5] == [':', '[', 'dynamic', ';']
                and (name(xs[5]) or xs[5].isdecimal()) and xs[6] == ']' and name(xs[7])):
            self.shadow.add(xs[0])
            return f'(.atom {words(xs)})'
        if (len(xs) >= 7 and name(xs[0]) and xs[1:4] == ['::', 'struct', '{'] and xs[-1] == '}'
                and all(name(x) or x.isdecimal() or x in (',', ':', ';', '^', '[', ']') for x in xs[4:-1])):
            self.shadow.add(xs[0])
            self.families.add('local-constant')
            return f'(.localConst {quote(xs[0])} {words(xs[2:])})'
        if re.fullmatch(r'\w+ := make \( map \[ \w+ \] (?:\^ )?\w+ \)', ' '.join(xs)):
            self.shadow.add(xs[0])
            return f'(.atom {words(xs)})'
        if re.fullmatch(r'\w+(?: \. \w+)* \^ = (?:\w+|[0-9]+)', ' '.join(xs)):
            return f'(.atom {words(xs)})'
        # An explicitly typed record initializer evaluates the unchanged
        # arguments in place. Exclude calls and computed expressions here.
        if (
            len(xs) >= 5
            and xs[1] == ':='
            and name(xs[0])
            and name(xs[2])
            and xs[3] == '{'
            and xs[-1] == '}'
            and (all(name(x) or x.isdecimal() or x in ('{', '}', ',', ';', '=', '.') for x in xs[4:-1])
                 or record_fields(xs[4:-1]))
        ):
            self.shadow.add(xs[0])
            return f'(.atom {words(xs)})'
        if xs == ['return'] and self.named:
            return '.named'
        if xs[0] in ('continue', 'break') and (len(xs) == 1 or len(xs) == 2 and name(xs[1])):
            label = xs[1] if len(xs) > 1 else ''
            return f'(.jump {boolean(xs[0] == "break")} {quote(label)})'
        if len(xs) == 4 and xs[:2] == ['panic', '('] and xs[-1] == ')' and xs[2].startswith('"'):
            return f'(.panic {quote(xs[2])})'
        if xs[0] == 'return' or tail:
            implicit = xs[0] != 'return'
            value = xs if implicit else xs[1:]
            if (
                self.callback
                and len(value) == 4
                and value[:2] == [self.callback, '(']
                and value[-1] == ')'
                and name(value[2])
            ):
                self.families.add('callback')
                return f'(.callback {boolean(implicit)} {quote(self.callback)} {quote(value[2])})'
            if value and self.result == 'int' and '[' not in value:
                return f'(.ret {boolean(implicit)} {inherited(value, loc)})'
            require(not implicit, f'source byte {loc}, unsupported implicit result')
            if '[' in value:
                body = self.shared(value, start + 1)
                require(body.startswith('(.atom '), 'return needs a library call witness')
            else:
                inherited(plain_value(value), loc)
            return f'(.atom {words(xs)})'
        return self.shared(xs, start)

    def staged(self, xs, start, constant=False):
        loc = self.words[start].start
        if len(xs) < 5 or xs[1] != ('::' if constant else ':=') or not name(xs[0]):
            return None
        arg = xs[2:]
        if (
            len(arg) == 6
            and arg[:2] == ['#', 'run']
            and arg[2] in self.rows
            and arg[3] == '('
            and arg[4].isdigit()
            and arg[5] == ')'
        ):
            k = self.words[start + 2].start
            h = self.words[start + 7].end
            pattern = r'_run_value_([0-9a-f]{12})_' + str(k) + '_' + str(h) + r'\b'
            ids = {'000000000000'} if self.odin is None else set(re.findall(pattern, self.odin))
            match(len(ids) == 1, f'missing or inconsistent reconstruction helper at byte {k}')
            self.families.add('reconstruction')
            return (
                f'(.rebuild (.mk {self.rows[arg[2]]} {int(arg[4])} {quote(xs[0])} '
                f'{k} {h} {quote(next(iter(ids)))}))'
            )
        if (
            len(arg) == 8
            and arg[:2] == ['#', 'run']
            and arg[2] in self.forwards
            and arg[3::2] == ['(', ',', ')']
            and arg[4].isdecimal()
            and arg[6] in self.formulas
        ):
            a, f = self.forwards[arg[2]], self.formulas[arg[6]]
            self.families.update(('phase', 'callback'))
            return (
                f'(.phase {quote(xs[0])} {boolean(constant)} .{self.mode} (.forward {a} {f} {int(arg[4])}))'
            )
        if arg[0] not in self.formulas and arg[0] != '#':
            return None

        def expr(args, required=False):
            if len(args) == 1:
                if args[0].isdecimal():
                    return f'(.literal {int(args[0])})'
                if args[0] in self.choices:
                    return f'(.choice {self.choices[args[0]]})'
                return None
            run = args[:2] == ['#', 'run']
            blocked = args[:2] == ['#', 'runtime']
            if run or blocked:
                args = args[2:]
            if len(args) < 4 or args[0] not in self.formulas or args[1] != '(' or args[-1] != ')':
                return None
            child = expr(args[2:-1])
            if child is None:
                return None
            demand = '.explicitRun' if run else '.constant' if required else '.optional'
            return f'(.call {self.formulas[args[0]]} {demand} {boolean(blocked)} {child})'

        rhs = expr(arg, constant)
        if rhs:
            self.families.add('phase')
            expr_term = f'(ThorEval.Expr.demanded {boolean(constant)} true {rhs})'
            return f'(.phase {quote(xs[0])} {boolean(constant)} .{self.mode} {expr_term})'
        return None

    def alternatives(self, role):
        arms = []
        self.take('{')
        while True:
            self.take('case')
            tests = []
            while self.next != ':':
                if tests:
                    self.take(',')
                op = self.next
                if op in REL and op != '==':
                    self.take(op)
                    tests.append(f'(.cmp .{REL[op]} ({self.number()}))')
                elif role == 'statement':
                    at = self.pos
                    lo = self.number()
                    if self.next in (':', ','):
                        raise Outside(f'source byte {at}, the verifier needs a comparison or half-open '
                                      'range here, ordinary switch values are not yet modeled')
                    self.take('..<')
                    hi = self.number()
                    tests.append(f'(.halfOpen ({lo}) ({hi}))')
                else:
                    self.fail('numeric comparison')
            self.take(':')
            at = self.pos
            if role == 'statement':
                # Only straight-line calls. An exit or a fallthrough needs
                # an explicit continuation, not an opaque statement effect.
                j = self.i
                xs = self.until(';')
                plain = len(xs) >= 3 and name(xs[0]) and xs[1] == '('
                qualified = (len(xs) >= 5 and name(xs[0]) and xs[1] == '.' and name(xs[2]) and xs[3] == '(')
                require((plain or qualified) and xs[-1] == ')' and xs[0] not in ('panic', 'return', 'defer', 'assert'),
                        f'source byte {at}, expected a statement call')
                term = self.shared(xs, j)
                require(term.startswith('(.atom '), f'source byte {at}, arm needs a separate call witness')
                result = words(xs)
            else:
                if role == 'return':
                    self.take('f')
                literal = self.next
                require(re.fullmatch(r'"[^"{}\\]+"', literal or ''), f'source byte {at}, expected plain text')
                self.take(literal)
                result = (f'(.mk {at} {self.words[self.i - 1].end} {quote(literal[1:-1])})'
                          if role == 'return' else quote(literal))
            self.take(';')
            if not tests:
                break
            require(role != 'constant' or len(tests) == 1,
                    f'source byte {at}, expected one comparison per compile-time arm')
            arms.append(f'({ls(tests)},{result})')
        self.take('}')
        require(arms, f'source byte {at}, expected at least one non-default case')
        self.families.add('switch')
        return f'(.mk {ls(arms)} {result})'

    def statement_switch(self):
        self.take('switch')
        start, at = self.i, self.pos
        xs = self.until('{')
        operand = f'(.plain {words(xs)})'
        why = f'source byte {at}, comparison selector needs an integer'
        if self.odin is not None:
            if '[' in xs:
                value = self.path_operand(xs, start)
                require(value and not value[1], why)
                operand = value[0]
            else:
                require(len(xs) == 1 and name(xs[0]), why)
                side, u = self.source_unit(self.path)
                ident = self.node_at(u, start, 1, ('Ident',))
                require(integer(side.calls.infer(u, ident).body()), why)
        self.switch_count += 1
        arms = self.alternatives('statement')
        return f'(.statementSwitch {self.switch_count} {operand} {arms})'

    def choice(self, ident):
        loc = self.pos
        self.take('#', 'switch')
        x = self.number()
        if self.peek(2) in REL:
            arms = self.alternatives('constant')
            return f'(.mk {quote(ident)} [] (.constantSwitch {quote(ident)} {loc} ({x}) {arms}) [] none true false)'
        self.take('{', 'case')
        pattern = self.number()
        self.take(':')
        yes = self.number()
        self.take(';', 'case', ':')
        no = self.number()
        self.take(';', '}')
        require(
            all(v.isdecimal() for v in (x, pattern, yes, no)),
            f'source byte {loc}, expected unsigned literals',
        )
        self.families.add('choice')
        term = f'(.mk {quote(ident)} {loc} {x} {pattern} {yes} {no})'
        self.choices[ident] = term
        return f'(.mk {quote(ident)} [] (.choice {term}) [] none true false)'

    def formula(self, ident, heading):
        if len(heading) != 8 or heading[1:] != ['(', heading[2], ':', 'int', ')', '->', 'int']:
            return None
        x = heading[2]
        start = self.i
        self.take('{')
        if self.next in ('switch', 'if', 'for', 'defer'):
            self.i = start
            return None
        xs = self.until(';')
        self.i = start
        implicit = xs[:1] != ['return']
        if not implicit:
            xs = xs[1:]
        if implicit and not self.pure:
            return None
        barrier = xs[:3] == ['#', 'runtime', '('] and xs[-1] == ')'
        if barrier:
            xs = xs[3:-1]
        if len(xs) != 3 or xs[1] not in ('*', '+'):
            return None
        if xs[0].isdecimal() and xs[2] == x:
            calc = f'(.{"leftMul" if xs[1] == "*" else "leftAdd"} {int(xs[0])})'
        elif xs[0] != x:
            return None
        elif xs[2] == x and xs[1] == '*':
            calc = '.square'
        elif xs[2].isdecimal():
            calc = f'(.{"mul" if xs[1] == "*" else "add"} {int(xs[2])})'
        else:
            return None
        j = next(j for j in range(start, len(self.words)) if self.words[j].text == ';')
        if self.words[j + 1].text != '}':
            return None
        self.i = j + 2
        term = (
            f'(.mk {quote(ident)} {quote(x)} {calc} {boolean(self.pure)} '
            f'{boolean(barrier)} {boolean(implicit)})'
        )
        self.formulas[ident] = term
        return f'(.formula {term})', barrier

    def row(self, ident, heading):
        x = heading[2]
        self.take('{')
        y = self.name()
        self.take(':=', 'make', '(', '[', ']', 'int', ',')
        length = self.number()
        self.take(')', ';')
        offsets = []
        while self.next == y:
            self.take(y, '[', str(len(offsets)), ']', '=', x)
            if self.next == '+':
                self.take('+')
                k = self.number()
                require(k.isdecimal() and int(k) > 0, f'source byte {self.pos}, invalid row offset')
            else:
                k = '0'
            self.take(';')
            offsets.append(k)
        self.take('return', y, ';', '}')
        require(len(offsets) == int(length) > 0, f'source byte {self.pos}, incomplete row')
        self.rows[ident] = f'(.mk {quote(ident)} {quote(x)} {quote(y)} {ls(offsets)})'
        return f'(.mk {quote(ident)} [] (.row {self.rows[ident]}) [] none true false)'

    def repeated_range(self, arg, start):
        if not (len(arg) == 11 and arg[0] == '[' and arg[4:7] == ['for','_','in']
                and arg[8] == '..<' and arg[10] == ']' and arg[3] == arg[9] and name(arg[3])
                and arg[2] in ('+', '-', '*', '/', '%') and (name(arg[1]) or arg[1].isdecimal())
                and arg[1] != arg[3] and re.fullmatch(r'0|[1-9][0-9]{0,8}',arg[7])):
            return None
        a, b = self.words[start].start, self.words[start+10].end
        ref = False
        if self.odin is not None:
            side, u = self.source_unit(self.path)
            why = f'source byte {a}, expected a native integer bound and constant operand'
            def variable(at):
                matches = [i for i, n in enumerate(u.ns) if n['kind'] == 'Ident'
                           and n['start'] == self.words[start+at].start]
                require(len(matches) == 1, why)
                return matches[0]
            high = variable(9)
            key = u.use(high).resolve()
            require(u.use(variable(3)).resolve() == key, why)
            source, owner, _ = side.calls.value(key)
            ty = side.calls.infer(u, high).body()
            require(source is u and ty.kind == 'atom' and ty.args[0] == 'int', why)
            if u.kinds[owner] == 'Field':
                group = u.ns[owner]['parent']
                require(u.role(u.ns[group]['parent'], 'params') == group, why)
            else:
                require(u.kinds[owner] == 'Declaration' and u.ns[owner]['mutable'], why)
                ref = True
            if not arg[1].isdecimal():
                src, decl, value = side.calls.value(u.use(variable(1)).resolve())
                require(src is u and u.kinds[decl] == 'Declaration' and not u.ns[decl]['mutable']
                        and value is not None and u.kinds[value] == 'Literal', why)
                literal = u.t.spelling((u.ns[value]['start'], u.ns[value]['end']))
            else:
                literal = arg[1]
            require(re.fullmatch('[0-9][0-9_]*', literal) and fits(int(literal.replace('_','')), ty), why)
        self.families.add('range-builder')
        return (f'(.fill (.mk {a} {b} {arg[7]} {quote(arg[3])} {boolean(ref)} {boolean(self.has_builtin)} '
                f'{quote(arg[1])} {quote(arg[2])} {self.location(self.words[start+1].start)} {self.location(a)}))')

    def memory(self, xs, start):
        loc = self.words[start].start

        def op(t):
            self.families.add('ownership')
            return ('seq', f'(.memory ({t}))')

        if (
            len(xs) == 7
            and xs[:5] == ['return', 'slice', '.', 'clone', '(']
            and name(xs[5])
            and xs[-1] == ')'
            and self.has_slice
        ):
            self.families.add('slice-clone')
            return 'seq', f'(.returnClone {quote(xs[5])} {self.location(self.words[start + 1].start)})'
        if (
            len(xs) >= 7
            and xs[:3] == ['append', '(', '&']
            and name(xs[3])
            and xs[4] == ','
            and xs[-1] == ')'
            and name(xs[5])
        ):
            inherited(xs[5:-1], loc)
            return 'seq', f'(.grow {quote(xs[3])} {words(xs[5:-1])})'
        if len(xs) > 3 and xs[1] == '~' and xs[2] in (':=', ':>') and name(xs[0]):
            arg = xs[3:]
            action = self.repeated_range(arg, start + 3)
            if len(arg) == 3 and name(arg[0]) and arg[1:] == ['(', ')'] and arg[0] not in self.selected:
                action = f'(.call {quote(arg[0])})'
            # A known clone must keep the heap proof below. Never turn
            # an arbitrary one-argument call into a proven acquisition.
            if (len(arg) == 4 and arg[0] in self.text_functions and arg[0] not in self.shadow
                    and arg[1] == '(' and name(arg[2])
                    and arg[3] == ')' and arg[0] not in self.selected):
                action = f'(.invoke {quote(arg[0])} {quote(arg[2])})'
            if (
                len(arg) == 11
                and arg[0] == '['
                and arg[-1] == ']'
                and arg[4] == 'for'
                and arg[6] == 'in'
                and arg[8] == '..<'
                and arg[5] == arg[1]
                and name(arg[1])
                and arg[2] in ('+', '*', '-')
                and (arg[3] == arg[1] or arg[3].isdecimal())
                and arg[7].isdecimal()
                and arg[9].isdecimal()
            ):
                a, b = self.words[start + 3].start, self.words[start + len(xs) - 1].end
                self.families.add('range-builder')
                action = (
                    f'(.build (.mk {a} {b} {quote(arg[1])} {arg[7]} {arg[9]} '
                    f'{quote(arg[2])} {quote(arg[3])} '
                    f'{self.location(self.words[start + 4].start)} {self.location(a)}))'
                )
            if action:
                k = next(
                    (i for i, n in enumerate(self.nodes) if n['kind'] == 'Ident' and n['start'] == loc), None
                )
                require(k is not None, f'source byte {loc}, missing scoped declaration')
                self.owners.add(xs[0])
                self.families.update(('ownership', 'scoped'))
                return (f'acquired {k} {quote(xs[0])} {boolean(xs[2] == ":>")}', action)
        frozen = xs[1:3] == ['~', ':>']
        scoped = frozen or xs[1:3] == ['~', ':=']
        if scoped:
            xs = xs[:1] + [':='] + xs[3:]
        if len(xs) > 2 and xs[1] == ':=' and name(xs[0]):
            a = quote(xs[0])
            rhs = xs[2:]
            init = None
            if (
                len(rhs) == 8
                and rhs[:6] == ['make', '(', '[', ']', 'int', ',']
                and rhs[6].isdigit()
                and rhs[7] == ')'
            ):
                init = f'.fresh {a} {int(rhs[6])} false'
            elif rhs == ['make', '(', '[', 'dynamic', ']', 'int', ')']:
                init = f'.fresh {a} 0 true'
            elif len(rhs) == 4 and rhs[0] in self.clones and rhs[1] == '(' and name(rhs[2]) and rhs[3] == ')':
                init = f'.clone {quote(rhs[2])} {quote(rhs[0])} {a}'
            if init:
                self.owners.add(xs[0])
                if not scoped:
                    return op(init)
                self.families.update(('ownership', 'scoped'))
                k = next(
                    (i for i, n in enumerate(self.nodes) if n['kind'] == 'Ident' and n['start'] == loc),
                    None,
                )
                require(k is not None, f'source byte {loc}, missing scoped declaration')
                if frozen:
                    self.families.add('permissions')
                return (f'owner (.mk {k} {boolean(frozen)}) {a}', f'({init})')
            require(not scoped, f'source byte {loc}, expected owned allocation or clone')
            if rhs[0] in self.owners or rhs[0] in self.views:
                if rhs[1:] == ['[', ':', ']']:
                    self.views.add(xs[0])
                    return op(f'.borrow {quote(rhs[0])} {a}')
                if (len(rhs) == 6 and rhs[1::2] == ['[', ':', ']']
                        and all(re.fullmatch('0|[1-9][0-9]{0,8}', v) for v in rhs[2::2])):
                    self.views.add(xs[0])
                    self.families.add('subview')
                    return op(f'.windowed {quote(rhs[0])} {a} {rhs[2]} {rhs[4]}')
            if len(rhs) == 1 and rhs[0] in self.owners:
                x = rhs[0]
                require(
                    self.peek() == x
                    and self.peek(2) == '='
                    and self.peek(3) == 'nil'
                    and self.peek(4) == ';',
                    f'source byte {loc}, expected ownership handoff followed by clearing the source',
                )
                self.take(';', x, '=', 'nil')
                self.owners.add(xs[0])
                return op(f'.give {quote(x)} {a}')
        require(not scoped, f'source byte {loc}, unsupported scoped binding')
        if len(xs) == 4 and xs[:2] == ['delete', '('] and name(xs[2]) and xs[3] == ')':
            if xs[2] in self.numbers:
                return 'seq', f'(.numberDelete {quote(xs[2])})'
            return op(f'.drop {quote(xs[2])}')
        if (
            len(xs) == 7
            and xs[:3] == ['append', '(', '&']
            and (name(xs[3]) or xs[3].isdecimal())
            and xs[4] == ','
            and xs[5].isdigit()
            and xs[6] == ')'
        ):
            return op(f'.append {quote(xs[3])} {int(xs[5])}')
        if (
            len(xs) == 6
            and name(xs[0])
            and xs[1] == '['
            and xs[2].isdigit()
            and xs[3:5] == [']', '=']
            and xs[5].isdigit()
        ):
            return op(f'.write {quote(xs[0])} {int(xs[2])} {int(xs[5])}')
        if xs[:4] == ['fmt', '.', 'println', '('] and xs[-1] == ')':
            if len(xs) == 9 and name(xs[4]) and xs[5] == '[' and xs[6].isdigit() and xs[7] == ']':
                return op(f'.read {quote(xs[4])} {int(xs[6])}')
            if len(xs) == 7 and xs[4] == 'f':
                m = re.fullmatch(r'"([^"{}\\]*)\{(\w+)\}([^"{}\\]*)"', xs[5])
                require(m and name(m[2]), f'source byte {loc}, expected one plain scalar interpolation')
                self.families.add('temporary')
                h = self.words[start + 6].end
                a, b = self.words[start + 4].start, self.words[start + 5].end
                return op(f'.temporary {loc} {h} {a} {b} {quote(m[2])} {quote(m[1])} {quote(m[3])}')
        return None

    def typed_loop(self, start, label, header):
        require(
            len(header) == 7
            and name(header[0])
            and header[1] == ':'
            and header[3] == 'in'
            and header[5] == '..<'
            and re.fullmatch('[iu](8|16|32|64)', header[2])
            and all(re.fullmatch('0|[1-9][0-9]{0,18}', v) for v in header[4::2]),
            f'source byte {self.words[start].start}, expected a typed literal half-open range',
        )
        var, _, ty, _, lo, _, hi = header
        bits = int(ty[1:]) - int(ty[0] == 'i')
        require(max(int(lo), int(hi)) < 2**bits, 'typed range endpoint not representable')
        off = self.words[start].start
        annotation = self.words[start + (5 if label else 3)].start
        msg = ''
        if self.odin is not None:
            ids = re.findall(
                r'"__thor_[0-9a-f]{12}_expression_error_' + str(annotation) + r'_[0-9]+_end"', self.odin
            )
            match(len(ids) == 1, 'typed range diagnostic missing or ambiguous')
            msg = ids[0]
        self.families.add('typed-loop')
        body = self.block(locals_=[var])
        return f'(.typed (.mk {off} {quote(label)} {quote(var)} {quote(ty)} {bits} {lo} {hi} {quote(msg)}) {body})'

    def local_constant(self, xs, start):
        # Keep the declaration as syntax. In particular, do not substitute
        # by spelling across an inner block, or reinterpret a procedure
        # alias as a call. The paired reader resolves every initializer.
        ident, _, *rhs = xs
        loc = self.words[start].start
        atom = len(rhs) == 1 and (
            name(rhs[0]) or rhs[0].startswith('"') or re.fullmatch(r'[0-9]+(?:_[0-9]+)*', rhs[0])
        )
        selected = len(rhs) == 3 and name(rhs[0]) and rhs[1] == '.' and name(rhs[2])
        indexed = (len(rhs) == 4 and name(rhs[0]) and rhs[1] == '[' and rhs[3] == ']'
                   and (name(rhs[2]) or rhs[2].isdecimal()))
        signed = len(rhs) == 2 and rhs[0] == '-' and re.fullmatch(r'[0-9]+(?:_[0-9]+)*', rhs[1])
        require(name(ident) and ident != '_' and (atom or signed or selected or indexed or literal_table(rhs)),
                f'source byte {loc}, expected a literal, binding, field or table constant')
        self.families.add('local-constant')
        self.shadow.add(ident)
        self.owners.discard(ident)
        self.views.discard(ident)
        self.numbers.discard(ident)
        self.iterators.discard(ident)
        return f'(.localConst {quote(ident)} {words(rhs)})'

    def iteration(self, header, label, start):
        loc = self.words[start].start
        at = header.index('in')
        place = header[0] == '&'
        names = header[int(place):at]
        rhs = header[at + 1:]
        reason = f'source byte {loc}, expected a collection, literal slice or integer interval'
        require((len(names) == 1 or len(names) == 3 and names[1] == ',')
                and all(name(x) for x in names[::2]), reason)
        if rhs[:1] == ['['] and not place and not label and len(names) == 1:
            j = self.i
            self.i = start + 4
            values = [f'({self.number()})']
            while self.next == ',':
                self.take(',')
                values.append(f'({self.number()})')
            self.take(']')
            require(self.i == j, reason)
            self.families.add('iteration')
            return f'(.listLoop {quote(names[0])} {ls(values)} {self.block(locals_=names)})'
        def endpoint(expr):
            return ((len(expr) == 1 and (name(expr[0]) or expr[0].isdecimal()))
                    or (len(expr) == 4 and expr[:2] == ['len', '('] and name(expr[2]) and expr[3] == ')'))

        cut = next((i for i, x in enumerate(rhs) if x in ('..<', '..=')), -1)
        interval = cut > 0 and endpoint(rhs[:cut]) and endpoint(rhs[cut+1:])
        # Only inherited ranges, projections and non-negative literal
        # slices. Negative subscripts require a separate base/length plan.
        direct = bool(rhs) and name(rhs[0]) and (
            len(rhs) == 1 or (len(rhs) == 3 and rhs[1] == '.' and name(rhs[2]))
            or re.fullmatch(r'\[[0-9]*:[0-9]*\]', ''.join(rhs[1:])))
        # Iterator calls may have effects on *every* test, including the
        # final false result. They are distinct from evaluating a collection.
        fields = (len(rhs) == 7 and name(rhs[0]) and rhs[1:5] == ['.', 'fields_iterator', '(', '&']
                  and name(rhs[5]) and rhs[6] == ')' and len(names) == 1 and not place)
        require(direct or fields or interval and not place, reason)
        index = f'(some {quote(names[2])})' if len(names) == 3 else 'none'
        it = f'(.mk {boolean(place)} {quote(names[0])} {index} {words(rhs)})'
        self.families.add('iteration')
        return f'(.iterate {quote(label)} {it} {self.block(locals_=names[::2])})'

    def conditional(self):
        # Read chains iteratively. Only an unbraced continuation shares
        # the final closing delimiter with the next branch.
        parents = []
        while True:
            start = self.i
            self.take('if')
            g = self.guard(self.until('{', allow_do=True), start + 1)
            if self.next == 'do':
                self.take('do')
                at = self.i
                xs = self.until(';')
                assign = len(xs) == 3 and name(xs[0]) and xs[1] in ('=', '+=', '-=') and xs[2].isdecimal()
                require(assign or xs and xs[0] in ('break', 'continue', 'return', 'panic'),
                        f'source byte {self.words[at].start}, unsupported single-statement branch')
                action = self.simple(xs, at)
                result = f'(.doIf {g} {action})'
                break
            first = self.block()
            other = self.next == 'else'
            second = '.empty'
            if other:
                self.take('else')
                if self.next == 'if':
                    self.families.add('else-if')
                    parents.append((g, first))
                    continue
                second = self.block()
                if second.startswith(('(.branch ', '(.doIf ')):
                    # Keep an explicit nested scope distinct from an else-if.
                    second = f'(.seq {second} .empty)'
            result = f'(.branch {g} {first} {second} {boolean(other)})'
            break
        for guard, arm in reversed(parents):
            result = f'(.branch {guard} {arm} {result} true)'
        return result

    def block(self, top=False, locals_=()):
        self.take('{')
        outer, owners, views = self.shadow, self.owners, self.views
        numbers, iterators = self.numbers, self.iterators
        self.numbers = numbers.difference(locals_)
        self.iterators = iterators.difference(locals_) if top else iterators.union(locals_)
        self.views = views.difference(locals_)
        self.shadow = outer.union(locals_)
        self.owners = owners.difference(locals_)
        chunks = []
        while self.next != '}':
            start = self.i
            if self.next == '{':
                op = f'(.block {self.block()})'
            elif self.next == 'switch':
                op = self.statement_switch()
            elif self.next == 'if':
                op = self.conditional()
            elif self.next == 'for' or (self.peek() == ':' and self.peek(2) == 'for'):
                label = ''
                if self.next != 'for':
                    label = self.name()
                    self.take(':')
                self.take('for')
                at = self.i
                header = self.until('{', for_header=True)
                if ';' in header:
                    require(header.count(';') == 2, 'expected init, test and step')
                    left, right = header.index(';'), len(header) - 1 - header[::-1].index(';')
                    init, test, step = header[:left], header[left+1:right], header[right+1:]
                    require(len(init) == 3 and name(init[0]) and init[0] != '_'
                            and init[1] in (':=', '=') and init[2].isdecimal()
                            and test and len(step) == 3 and step[0] == init[0]
                            and step[1] in ('+=', '-=') and step[2].isdecimal(),
                            'expected a counted loop with a single counter')
                    self.families.add('counted-loop')
                    locals_ = init[:1] if init[1] == ':=' else []
                    if '[' in test:
                        g = self.guard(test, at+left+1)
                        op = (f'(.guardLoop {quote(label)} {words(header[:left+1])} {g} '
                              f'{words(header[right:])} {self.block(locals_=locals_)})')
                    else:
                        inherited(test, self.words[start].start)
                        op = f'(.loop {quote(label)} {words(header)} {self.block(locals_=locals_)})'
                    self.take(';')
                    chunks.append(('seq', op))
                    continue
                if header[1:2] == [':'] and 'in' in header:
                    op = self.typed_loop(start, label, header)
                    self.take(';')
                    chunks.append(('seq', op))
                    continue
                if 'in' in header:
                    op = self.iteration(header, label, start)
                elif '[' in header:
                    op = f'(.guardLoop {quote(label)} [] {self.guard(header, at)} [] {self.block()})'
                else:
                    inherited(header, self.words[start].start)
                    op = f'(.loop {quote(label)} {words(header)} {self.block()})'
            elif self.peek() == '::' and self.peek(2) != 'struct':
                op = self.local_constant(self.until(';'), start)
            else:
                registration = self.next == 'defer'
                if registration:
                    self.take('defer')
                    if self.next == '{':
                        self.families.add('deferred-block')
                        chunks.append(('scoped', f'(.block {self.block()})'))
                        self.take(';')
                        continue
                    start += 1
                xs = self.until(';')
                # A nested declaration hides an outer capture until the
                # block exits. Assignment to an existing slot does not.
                delim = next((k for k, x in enumerate(xs) if x in (':=', ':>', ':', '=')), None)
                if delim is not None and xs[delim] != '=' and delim % 2 and all(
                        x == ',' for x in xs[1:delim:2]):
                    self.numbers.difference_update(xs[:delim:2])
                    self.iterators.difference_update(xs[:delim:2])
                stage = self.staged(xs, start)
                mem = ('seq', stage) if stage else self.memory(xs, start)
                if mem:
                    require(
                        not registration or mem[0] == 'seq',
                        f'source byte {self.pos}, cannot register owner here',
                    )
                    chunks.append(('scoped', mem[1]) if registration else mem)
                    self.take(';')
                    continue
                op = self.simple(xs, start, top and self.pure and self.peek() == '}')
                if registration:
                    self.take(';')
                    chunks.append(('scoped', op))
                    continue
            self.take(';')
            chunks.append(('seq', op))
        self.take('}')
        self.numbers, self.iterators = numbers, iterators
        self.shadow, self.owners, self.views = outer, owners, views
        term = '.empty'
        for op, a in reversed(chunks):
            term = a if op == 'seq' and term == '.empty' else f'(.{op} {a} {term})'
        return term

    def result_frame(self, loc, outputs):
        why = f'source byte {loc}, expected named results of fixed value types'
        require(all(name(t) or t.isdecimal() or t in (',', ':', '[', ']') for t in outputs[1:-1]), why)
        if self.odin is None:
            return '.empty'  # Initial package discovery has no resolved types yet.
        side, u = self.source_unit(self.path)
        sites = [j for j,n in enumerate(u.ns) if n['kind'] == 'Procedure' and n['start'] == loc]
        require(len(sites) == 1, why)
        shape = side.value_results(u, sites[0])
        if shape is None and not self.pure:
            return ''  # Explicit generic pack, with no result slot reads.
        require(shape is not None, why)
        # A bare return always reads the original result, even under an
        # inner binder of the same name. Element.place currently addresses
        # its root by spelling. Do not identify those two places.
        result_names = {x for x, _ in shape.fields()}
        block = u.role(sites[0], 'body')
        require(block is not None, f'source byte {loc}, named results need a procedure body')
        body = u.ns[block]
        for k in u.binder:
            node = u.ns[k]
            if (node['name'] in result_names and body['start'] <= node['start'] < body['end']
                    and u.ancestor(k, {'Procedure'}) == sites[0]):
                raise Outside(f"source byte {node['start']}, shadowed result '{node['name']}' needs a separate local slot")
        if self.pure:
            # Scratch-free value leaves require inline inputs and outputs
            # and no call into an ordinary procedure. Restrict the fast
            # case to straight scalar operations, loops and projections.
            j = sites[0]
            s = u.role(j, 'type')
            args = side.types.field_types(u, u.role(s, 'params'))
            allowed = set(('Ident Literal Binary Unary Ternary Paren Block Return Declaration Assignment '
                           'If For Range Branch Label Empty Selector ImplicitSelector Index Compound '
                           'FieldValue ArrayType').split())
            self.value_leaf = all(side.fixed_value(t) for _,t in args) and all(
                n['kind'] in allowed for n in u.ns if body['start'] <= n['start'] and n['end'] <= body['end'])
        self.families.add('named-results')
        return shape.lean()

    def header_checks(self, loc, end, generic=None):
        if not self.pure:
            return '[]'
        matches = [(i, n) for i, n in enumerate(self.nodes) if n['kind'] == 'Procedure' and n['start'] == loc]
        require(len(matches) == 1, f'source byte {loc}, expected the pure procedure declaration')
        site, proc = matches[0]
        checks = []
        for k, f in enumerate(self.nodes):
            if f['kind'] != 'Field' or not (loc < f['start'] < end):
                continue
            fields = self.nodes[f['parent']]
            signature = self.nodes[fields['parent']]
            if signature['kind'] != 'ProcedureType' or signature['parent'] != site:
                continue
            key = f['roles']['type']
            ids = [
                i
                for i, x in enumerate(self.nodes)
                if [x['start'], x['end']] == key and x['kind'] not in ('Field', 'Fields')
            ]
            require(ids, f'source byte {loc}, no parameter type witness')
            result = fields['start'] == signature['roles']['results'][0]
            # The compiler checks every name in a grouped field at the
            # same type site. An anonymous result still has one check.
            names = [self.raw[a:b].decode() for a, b in f['lists'].get('names', [])]
            require(result or names, f'source byte {loc}, missing input name')
            typ = [t.text for t in self.words if key[0] <= t.start < key[1]] if result else []
            poly = generic is not None and (result or f['start'] == generic)
            for binding in names or ['']:
                arg = 'none' if result else '(some ' + quote(binding) + ')'
                checks.append(f'(.mk {site} {ids[0]} {arg} {words(typ)} {boolean(poly)} {boolean(self.has_builtin)})')
        require(checks, f'source byte {loc}, missing pure type checks')
        return ls(checks)

    def classifier(self, loc, param):
        self.take('{')
        left = self.pos
        self.take('switch', param, '{')
        arms = []
        while self.peek() != ':':
            self.take('case')
            op = self.next
            if op not in REL or op == '==':
                self.fail('comparison operator')
            self.take(op)
            bound = self.number()
            self.take(':')
            val = self.number()
            self.take(';')
            arms.append(f'(.mk .{REL[op]} ({bound}) ({val}))')
        self.take('case', ':')
        d = self.number()
        self.take(';', '}')
        right = self.words[self.i - 1].end
        self.take(';', '}')
        require(arms, f'source byte {left}, empty switch')
        self.families.add('switch')
        return f'(.classify (.mk {ls(arms)} ({d})) {quote(param)} (.mk {loc} {left} {right}))'

    def forward(self, ident, heading, at):
        # One checked specialization, with no captured or default arguments.
        if not self.pure:
            return None
        m = re.fullmatch(r'fn\((\w+):\$(\w+),(\w+):fn\(\2\)->\2\)->\2', ''.join(heading))
        if not m:
            return None
        x, ty, cb = m.groups()
        body = [w.text for w in self.words[at + 1 : at + 8]]
        implicit = body[:1] != ['return']
        if not implicit:
            body = body[1:]
        if body[:6] != [cb, '(', x, ')', ';', '}']:
            return None
        f = f'(.mk {quote(ident)} {quote(x)} {quote(ty)} {quote(cb)} {boolean(implicit)})'
        self.forwards[ident] = f
        return f

    def guards(self, site, ty):
        # The candidate cannot supply the proposal. Extract only the number
        # of repetitions of the identical integer instance condition.
        if self.odin is None:
            return 0
        lines = [line for line in self.odin.splitlines() if f'fn_safety_instance_{site}_end"' in line]
        require(len(lines) == 1, 'missing instance test')
        count = len(re.findall(r'\(\(\s*' + re.escape(ty) + r'\s*==\s*int\s*\)\)', lines[0]))
        require(count > 0, 'expected a checked integer specialization')
        return count - 1

    def generic_scalar(self, ident, heading):
        m = re.fullmatch(r'fn\((\w+):\$(\w+)\)->\2', ''.join(heading))
        if not m:
            return None
        x, ty = m.groups()
        off = self.words[self.i - len(heading)].start
        first = self.words[self.i - len(heading) + 2].start
        end = self.pos
        self.take('{')
        implicit = self.next != 'return'
        if not implicit:
            self.take('return')
        start = self.pos
        require(self.next == x and self.peek() in (';', '*'),
                f'source byte {start}, generic scalar needs identity or self-multiplication')
        self.take(x)
        squares = self.next == '*'
        if squares:
            self.take('*', x)
            term = f'(.mk {quote(ident)} {quote(x)} (.genericSquare {quote(ty)}) true false {boolean(implicit)})'
            self.formulas[ident] = term
        self.take(';', '}')
        site = next(i for i, n in enumerate(self.nodes) if n['kind'] == 'Procedure' and n['start'] == off)
        marker = ''
        if squares and self.odin is not None:
            found = re.findall(
                r'"__thor_[0-9a-f]{12}_expression_error_' + str(start) + r'_[0-9]+_end"', self.odin
            )
            require(len(found) == 1, 'missing scalar error location')
            marker = found[0]
        check = self.header_checks(off, end, first)
        self.families.update(('generic-scalar', 'promotion'))
        extra = self.guards(site, ty)
        body = f'(.genericScalar (.mk {boolean(squares)} {quote(ident)} {quote(x)} {quote(ty)} {boolean(implicit)} {quote(marker)} {off} {site} {extra}))'
        return f'(.mk {quote(ident)} {words(heading)} {body} {check} (some {off}) false false)'

    def check_initializer(self, loc, end):
        if self.odin is None:
            return
        require(self.source_unit, 'typed initializer needs a type witness')
        side, u = self.source_unit(self.path)
        if self.initializers is None:
            self.initializers = {}
            for i, n in enumerate(u.ns):
                if n['kind'] == 'Compound':
                    self.initializers.setdefault((n['start'], n['end']), []).append(i)
        nodes = self.initializers.get((loc, end), ())
        require(len(nodes) == 1, f'source byte {loc}, expected a single typed initializer')
        try:
            side.calls.infer(u, nodes[0])
        except StagedLength:
            # An inert typed literal needs no rewrite. Defer its layout to
            # the mandatory paired pass, after Lean has checked the fold.
            # No other inference failure can postpone this obligation.
            self.families.add('aggregate-literal')

    def native_declaration(self, ident, loc):
        """Read the entire declaration up to a top-level delimiter.

        No computed call, spread, or Thor-only expression may acquire the
        unchanged-declaration rule. ThorLink compares the complete heading,
        including nested delimiters and field names, on both sides.
        """
        xs = self.until(';')
        require(xs, f'source byte {loc}, missing declaration')
        if xs[0] in ('fn', 'proc') and xs[1:2] == ['(']:
            require(
                xs.count('fn') + xs.count('proc') == 1
                and all(name(x) or x in (':', ',', '(', ')', '->', '[', ']', '^') for x in xs),
                f"source byte {loc}, unsupported function type for '{ident}' after '::'",
            )
        elif xs[0] == 'bit_field' or xs[0] == 'struct' and '#' in xs:
            require(
                xs[-1] == '}'
                and all(
                    name(x)
                    or x.isdecimal()
                    or x in ('{', '}', ':', ',', ';', '[', ']', '^', '(', ')', '#', '|')
                    for x in xs
                ),
                'unsupported record layout',
            )
            if self.odin is not None:
                require(self.source_unit, 'record definition needs a type witness')
                side, u = self.source_unit(self.path)
                j = [
                    i
                    for i, n in enumerate(u.ns)
                    if n['kind'] in ('StructType', 'BitFieldType')
                    and n['start'] == loc
                    and n['end'] == self.words[self.i - 1].end
                ]
                require(len(j) == 1, 'expected a complete record definition')
                side.types.read(u, j[0])
        elif xs[0] in ('struct', 'enum', 'union', 'proc') and '{' in xs:
            require(
                xs[-1] == '}'
                and all(
                    name(x)
                    or x.isdecimal()
                    or x in ('{', '}', ':', ',', ';', '[', ']', '^', '(', ')', '$', '->', '.')
                    or (xs[0] == 'enum' and x in ('=', '-'))
                    for x in xs
                )
                and 'fn' not in xs,
                f"source byte {loc}, unsupported fields in '{ident}'",
            )
        elif len(xs) == 1 and (name(xs[0]) or re.fullmatch(r'[0-9]+|"(?:[^"\\]|\\[nrt"\\])*"', xs[0])):
            pass
        elif name(xs[0]) and xs[1:2] == ['('] and xs[-1] == ')':
            # Package discovery precedes binding. The proof-producing pass
            # requires a complete type application at exactly this span.
            if self.odin is not None:
                require(self.source_unit, 'type application needs declaration identities')
                side, u = self.source_unit(self.path)
                j = [
                    i
                    for i, n in enumerate(u.ns)
                    if n['kind'] == 'Call' and n['start'] == loc and n['end'] == self.words[self.i - 1].end
                ]
                require(
                    len(j) == 1 and side.types.constructor(u.use(u.role(j[0], 'callee')).resolve()),
                    f"source byte {loc}, unsupported declaration for '{ident}' after '::'",
                )
                side.types.read(u, j[0])
        elif literal_table(xs, self.families):
            # A single complete compound literal, with its explicit storage
            # type checked by the same source reader used for paired uses.
            self.check_initializer(loc, self.words[self.i-1].end)
        elif xs[:3] == ['#', 'sparse', '['] and all(
            name(x) or x.isdecimal() or x in ('[', ']', '^', '.') for x in xs[3:]
        ):
            pass
        elif xs[0] == 'bit_set' and all(
            name(x) or x.isdecimal() or x in ('[', ']', ';', '..=', '..<', '-', '.') for x in xs
        ):
            pass
        elif (
            xs[0] == '['
            and ';' in xs
            and all(name(x) or x.isdecimal() or x in ('[', ']', ';', '^', '.') for x in xs)
        ):
            pass
        elif xs[0] in ('^', '[', 'map', 'bit_set', 'distinct') and all(
            name(x) or x.isdecimal() or x in ('[', ']', '^', '.') for x in xs
        ):
            pass
        elif len(xs) == 2 and xs[0] == '-' and xs[1].isdecimal():
            pass
        elif xs[0] == '[' and array_prefix(xs, 0, self.families) == len(xs)-1 and name(xs[-1]):
            if self.odin is not None:
                side, u = self.source_unit(self.path)
                i = self.node_at(u, self.i-len(xs), len(xs), ('ArrayType',))
                side.types.read(u, i)
        elif len(xs) > 1 and all(name(x) or x.isdecimal() or x in ('+', '-', '*', '(', ')') for x in xs):
            # The heading is unchanged only for closed integer arithmetic.
            # Never allow a call to slip through as a constant.
            if self.odin is not None:
                side, u = self.source_unit(self.path)
                i = self.node_at(u, self.i-len(xs), len(xs), ('Unary', 'Binary', 'Paren'))
                require(side.types.length_expression(u, i).evaluate({}) is not None,
                        'expected a closed integer expression')
        else:
            raise Outside(f"source byte {loc}, unsupported declaration for '{ident}' after '::'")
        self.families.add('resolution')
        return f'(.mk {quote(ident)} {words(xs)} .empty [] none true false)'

    def procedure(self, ident):
        loc = self.pos
        self.text_parameters.clear()
        if self.next == '#' and self.peek() == 'config':
            at = self.i
            self.take('#', 'config', '(', ident, ',')
            self.number()
            self.take(')')
            return f'(.mk {quote(ident)} {words(w.text for w in self.words[at : self.i])} .empty [] none true false)'
        if self.next not in ('proc', 'fn', '#', 'struct', 'enum', '[', 'map', '^', 'distinct'):
            self.pure = False
            at = self.i
            xs = [ident, '::'] + self.until(';')
            if '**' in xs and (power := self.power(xs, at - 2)):
                return f'(.mk {quote(ident)} [] {power} [] none true false)'
            repeated = self.text_line(xs, at - 2)
            if repeated:
                self.text_constants.add(ident)
                return f'(.mk {quote(ident)} [] {repeated} [] none true false)'
            if (
                xs[2:]
                and '+' in xs
                and all(t.startswith('"') or t in self.text_constants or t in ('+', '(', ')') for t in xs[2:])
            ):
                self.text_constants.add(ident)
                return f'(.mk {quote(ident)} {words(xs[2:])} .empty [] none true false)'
            self.i = at
        if self.next == '#' and self.peek() == 'sparse':
            return self.native_declaration(ident, loc)
        if self.next == '#' and self.peek() == 'switch':
            return self.choice(ident)
        if self.next in self.formulas or self.next == '#':
            start = self.i - 2
            xs = [ident, '::'] + self.until(';')
            self.constants.add(ident)
            term = self.staged(xs, start, True)
            require(term, f'source byte {loc}, expected a closed constant')
            return f'(.mk {quote(ident)} [] {term} [] none true false)'
        self.pure = self.next == 'fn'
        self.callback = ''
        self.owners = set()
        self.views = set()
        if self.next not in ('proc', 'fn') or self.peek() == '{':
            return self.native_declaration(ident, loc)
        delimiter = next((w.text for w in self.words[self.i :] if w.text in (';', '{')), None)
        if delimiter == ';':
            return self.native_declaration(ident, loc)
        dep = self.dependent_signature()
        if dep:
            self.families.add('dependent')
        heading = self.until('{')
        if heading[1:2] != ['('] or len(heading) < 3:
            self.fail('a procedure signature')
        if ident in self.comparators:
            c = comparator(ident, heading)
            require(c == self.comparators[ident], 'comparator signature changed')
            self.families.add('default-comparator')
            self.result = ''
            self.named = ''
            body = self.block(top=True, locals_=heading[2:3] + heading[12:13])
            return f'(.mk {quote(ident)} {words(heading)} (.comparator {c} {body}) [] none false false)'
        self.text_parameters = {
            heading[j + 1]
            for j, t in enumerate(heading)
            if t == '$' and heading[j + 2 : j + 4] == [':', 'string']
        }
        self.result = heading[-1] if '->' in heading else ''
        self.named = ''
        if dep == 'spread':
            job, op = heading[2], heading[9]
            self.take('{')
            expected = ['return', 'compress_values', '(', op, '(', '**', job, '[', '0', ']', ')', ')']
            self.take(*expected, ';', '}')
            return f'(.mk {quote(ident)} {words(heading)} (.atom {words(expected)}) [] none false true)'
        # Only the arrow of this procedure introduces its return slots.
        # An arrow nested in a callback signature belongs to the callback.
        arrow = split(heading, '->')
        outputs = heading[arrow+1:] if arrow >= 0 else []
        if outputs[:1] == ['('] and outputs[-1:] == [')'] and ':' in outputs:
            self.named = self.result_frame(loc, outputs)
        if not self.pure and re.fullmatch(r'proc\(\w+:int\)->\[\]int', ''.join(heading)):
            return self.row(ident, heading)
        if (
            self.pure
            and self.pure_import
            and (clone := re.fullmatch(r'fn\((\w+):\[\]int\)->\[\]int', ''.join(heading)))
        ):
            self.clones.add(ident)
            self.families.add('promotion')
            checks = self.header_checks(loc, self.pos)
            self.take('{', 'return', 'pure', '.', 'clone', '(', clone[1], ')', ';', '}')
            return (
                f'(.mk {quote(ident)} {words(heading)} (.cloneResult {quote(clone[1])} {loc}) '
                f'{checks} (some {loc}) false false)'
            )
        if self.pure and (sig := re.fullmatch(r'fn\((\w+):int\)->string', ''.join(heading))):
            checks = self.header_checks(loc, self.pos)
            self.take('{', 'return', 'switch', sig[1])
            self.switch_count += 1
            arms = self.alternatives('return')
            self.take(';', '}')
            self.families.add('promotion')
            body = f'(.stringSwitch {loc} {self.switch_count} {quote(sig[1])} {arms})'
            return f'(.mk {quote(ident)} {words(heading)} {body} {checks} (some {loc}) false false)'
        scalar = self.generic_scalar(ident, heading)
        if scalar:
            return scalar
        forward = self.forward(ident, heading, self.i)
        if forward:
            first = self.words[self.i - len(heading) + 2].start
            checks = self.header_checks(loc, self.pos, first)
            site = next(i for i, n in enumerate(self.nodes) if n['kind'] == 'Procedure' and n['start'] == loc)
            self.i += 7 if self.peek() != 'return' else 8
            self.families.update(('callback', 'promotion'))
            return (
                f'(.mk {quote(ident)} {words(heading)} (.forward {forward} {loc} {site} {self.guards(site, heading[5])}) '
                f'{checks} (some {loc}) false false)'
            )
        if self.pure:
            sig = ''.join(heading)
            pure = re.fullmatch(r'fn\((\w+):int(?:,(\w+):fn\((?:\w+:)?int\)->int)?\)->int', sig)
            pure = pure or re.fullmatch(r'fn\((\w+):\[\]int\)->\((\w+):int\)', sig)
            if self.named and not pure:
                # Grouped names share one type site. No callback or defaults.
                params = ''.join(heading[2:arrow-1])
                group = r'\w+(?:,\w+)*:\w+'
                pure = re.fullmatch(rf'(?:{group}(?:,{group})*)?', params)
            # Value-only scalar arguments may share a type annotation.
            # Require the final group to have an explicit type, and keep
            # the callback grammar separate from ordinary integer names.
            integers = re.fullmatch(r'fn\((?:\w+(?::int)?,)*\w+:int\)->int', sig)
            require(pure or integers, f'source byte {loc}, unsupported pure signature')
            self.callback = '' if self.named or integers else pure[2]
        elif not dep:
            clean = []
            for j, t in enumerate(heading):
                if t in (':>', ':=') and heading[j + 1 : j + 3] in (
                    ['#', 'caller_expression'],
                    ['#', 'caller_location'],
                ):
                    require(j and name(heading[j - 1]), 'expected named metadata input')
                    clean.append(':=')
                    self.families.add('caller-metadata')
                elif (
                    t == '#'
                    and j
                    and heading[j - 1] in (':>', ':=')
                    and heading[j + 1 : j + 2] in (['caller_expression'], ['caller_location'])
                ):
                    continue
                elif t == '#' and heading[j + 1 : j + 2] in (['ro'], ['mut']):
                    require(
                        heading[j - 1] in ('(', ',') and j + 2 < len(heading) and name(heading[j + 2]),
                        'misplaced slice marker',
                    )
                    self.families.add('permissions')
                elif j and heading[j - 1] == '#' and t in ('ro', 'mut'):
                    continue
                else:
                    clean.append(t)
            if 'where' in clean:
                mark = clean.index('where')
                tail = clean[mark + 1 :]
                require(
                    len(tail) >= 5
                    and name(tail[0])
                    and tail[1] in ('in', 'not_in')
                    and tail[2] == '['
                    and tail[-1] == ']'
                    and len(tail) % 2 == 1
                    and all(name(x) for x in tail[3:-1:2])
                    and all(x == ',' for x in tail[4:-1:2])
                    and clean == heading
                    and any(clean[j : j + 2] == ['$', tail[0]] for j in range(mark)),
                    f'source byte {loc}, unsupported where condition',
                )
                clean = clean[:mark]
                self.families.add('type-filter')
            heading_text = ' '.join(clean)
            heading_text = re.sub(r'\$ (\w+) / \[ \] \$ (\w+)', r'$ \1 : $ \2', heading_text)
            heading_text = re.sub(r'(?<=: )\.\. (?=\w+)', '', heading_text)
            if self.named:
                heading_text = ' '.join(clean[:arrow+1])
            # Validate only the spelling of an explicit slice/fixed-array
            # parameter here. Specialization checks its full shape separately.
            pieces = heading_text.replace('[ ] int', 'int').split()
            shape = []
            j = 0
            while j < len(pieces):
                if pieces[j] == '[' and shape and shape[-1] in (':', '->'):
                    j = array_prefix(pieces, j, self.families, parameter='->' not in shape)
                    element = j + int(pieces[j:j+1] == ['$'])
                    require(element < len(pieces) and name(pieces[element]), 'missing array element type')
                shape.append(pieces[j])
                j += 1
            inherited([x for x in shape if x not in ('->', '$', '^')], loc)
            if '$' in heading or '=' in heading:
                self.families.add('resolution')
        checks = self.header_checks(loc, self.pos)
        scratch = f'(some {loc})' if self.pure and self.named and self.odin is not None and not self.value_leaf else 'none'
        arithmetic = self.formula(ident, heading)
        if arithmetic:
            body, blocked = arithmetic
            if blocked and self.pure:
                scratch = f'(some {loc})'
        elif self.pure and not self.named and self.peek() == 'switch':
            body = self.classifier(loc, heading[2])
            scratch = f'(some {loc})'
        else:
            # Preserve a parameter or named result that shadows an import.
            bindings = {x for x, y in zip(heading, heading[1:]) if y == ':' and name(x)}
            if self.named:
                for field in self.nodes:
                    if field['kind'] == 'Field' and loc < field['start'] < self.pos:
                        bindings.update(self.raw[a:b].decode() for a,b in field['lists'].get('names', []))
            body = self.block(top=True, locals_=bindings)
        if self.named:
            body = f'(.results {self.named} {body})'
        return f'(.mk {quote(ident)} {words(heading)} {body} {checks} {scratch} false {boolean(dep)})'

    def dependent_signature(self):
        if self.intrinsic:
            m = re.match(
                r'proc\((\w+):\$(\w+),(\w+):\$(\w+),\$(\w+):typeid=(\w+)\.result_type_of\(\3\(\2\{\}\)\)\)->\5\{',
                ''.join(w.text for w in self.words[self.i : self.i + 40] if w.text != ';'),
            )
            if m and m[6] == self.intrinsic:
                return 'scalar'
            match = re.match(
                r'proc\((\w+):\[\]\$(\w+),(\w+):\$(\w+),\$(\w+):typeid=(\w+)\.result_type_of\(\3\(\*\*\2\{\}\)\),?\)->\5\{',
                ''.join(w.text for w in self.words[self.i : self.i + 44] if w.text != ';'),
            )
            if match and match[6] == self.intrinsic:
                return 'spread'
        return False

    def index(self):
        # Package declarations are simultaneous. Collect the supported
        # dependencies before reading ANY caller, including sibling files.
        self.prelude()
        level = 0
        for i, w in enumerate(self.words):
            level += (w.text == '{') - (w.text == '}')
            if level or w.text != '::' or i == 0:
                continue
            self.i = i + 1
            ident = self.words[i - 1].text
            self.pure = self.next == 'fn'
            if self.next and self.next.startswith('"'):
                self.text_constants.add(ident)
            if self.next == '#' and self.peek() == 'switch':
                self.choice(ident)
            if self.next not in ('fn', 'proc'):
                continue
            if self.next == 'proc' and self.peek() == '(':
                save = self.i
                # A callback literal can itself contain braces and semicolons.
                prefix = [t.text for t in self.words[self.i : self.i + 17]]
                heading = self.until('{') if prefix[13:16] == [':=', 'proc', '('] else []
                self.i = save
                if heading and (c := comparator(ident, heading)):
                    self.comparators[ident] = c
                    continue
            if form := self.dependent_signature():
                (self.packed if form == 'spread' else self.dependent).add(ident)
                continue
            # The supported signatures below have no nested braces.
            heading = [t.text for t in self.words[self.i : self.i + 24]]
            if '{' not in heading or ';' in heading[: heading.index('{')]:
                continue
            heading = heading[: heading.index('{')]
            self.i += len(heading)
            self.forward(ident, heading, self.i)
            if self.generic_scalar(ident, heading):
                continue
            text = ''.join(heading)
            if re.fullmatch(r'proc\(\w+:int\)->\[\]int', text):
                self.row(ident, heading)
            elif self.pure_import and re.fullmatch(r'fn\(\w+:\[\]int\)->\[\]int', text):
                self.clones.add(ident)
            elif re.fullmatch(r'fn\(\w+:int\)->string', text):
                self.text_functions.add(ident)
            elif re.fullmatch(r'(?:fn|proc)\(\w+:int\)->int', text):
                self.formula(ident, heading)

    def prelude(self):
        self.user_using = self.next == '<using-stmt>'
        if self.user_using:
            self.take('<using-stmt>')
        self.no_alloc = self.next == '#'
        if self.no_alloc:
            require(
                [w.text for w in self.words[self.i:self.i+5]] == ['#', '+', 'vet', 'no_alloc', ';'],
                f'source byte {self.pos}, only the #+vet no_alloc file directive is modeled',
            )
            self.take('#', '+', 'vet', 'no_alloc', ';')
        self.take('package')
        self.pkg = self.next
        if not self.pkg or not name(self.pkg):
            self.fail('package name')
        self.take(self.pkg, ';')
        self.pure_import = False
        self.has_builtin = False
        self.has_basic = self.has_slice = self.has_os = False
        self.constants = set()
        self.selected = {}
        self.dependencies = []
        ordinal = 0
        while self.next == 'import':
            start = self.pos
            self.take('import')
            alias = ''
            if self.next == '*' or name(self.next or ''):
                alias = self.next
                self.take(alias)
            if not re.fullmatch(r'"(?:\.\./)*[A-Za-z_][A-Za-z0-9_:/]*"', self.next or ''):
                self.fail('a simple import path')
            path = self.next[1:-1]
            self.take(self.next)
            if ':' not in path:
                pieces = path.split('/')
                parent = [] if self.package_path == 'main' else self.package_path.split('/')
                while pieces and pieces[0] == '..':
                    require(parent, f'source byte {start}, import escapes project')
                    parent.pop()
                    pieces.pop(0)
                target = '/'.join(parent + pieces)
                # An implicit qualifier uses the final directory component,
                # even when the declaration uses a different ABI name.
                qualifier = alias or path.rsplit('/', 1)[-1]
                require(
                    pieces and all(name(x) for x in pieces) and target != 'main'
                    and name(qualifier) and (qualifier != '_' or self.next == '/'),
                    f'source byte {start}, expected relative package',
                )
                self.imports.append((qualifier, target))
            elif path not in LIBRARIES:
                raise Outside(f'source byte {start}, import outside the supported package model: {path}')
            if alias == '*':
                self.has_builtin = True
            if path == 'thor:big' and alias not in ('*', '_'):
                self.big_names.add(alias or 'big')
            if path == 'core:os':
                self.has_os = not alias
            if path == 'core:slice':
                self.has_slice = not alias
            if path == 'thor:basic':
                self.has_basic = True
                if alias != '_':
                    self.basic_names.add('basic' if alias in ('', '*') else alias)
            elif path == 'thor:pure':
                self.pure_import = not alias
            elif path == 'thor:intrinsics':
                self.intrinsic = alias or 'intrinsics'
            positions = []
            slash = 0
            if self.next == '/':
                require(alias != '*', f'source byte {start}, mixed wildcard and selection')
                slash = self.pos
                self.take('/')
                while True:
                    if not name(self.next or ''):
                        self.fail('selected name')
                    positions.append((self.next, self.pos))
                    self.take(self.next)
                    if self.next != ',':
                        break
                    self.take(',')
            self.take(';')
            if alias == '*' or positions:
                exports = EXPOSED.get(path, ())
                names = exports if alias == '*' else [x for x, _ in positions]
                require(
                    names and (all(x in exports for x in names) or (':' not in path and alias != '*')),
                    f'source byte {start}, unsupported library selection from {path}',
                )
                if ':' not in path:
                    self.families.add('local-selection')
                for x in names:
                    require(x not in self.selected, f'source byte {start}, ambiguous import {x}')
                    self.selected[x] = (ordinal, path)
                ordinal += 1
                self.families.add('selection')
            if path != 'core:fmt':
                self.families.add('package')
            selected = ls(f'({quote(n)},{i})' for n, i in positions)
            self.dependencies.append(f'(.mk {quote(path)} {quote(alias)} {slash} {selected})')
        self.shadow = set()

    def file(self):
        self.prelude()
        pkg = self.pkg
        procs = []
        self.declaration_tokens = {}
        self.names = []
        annotations = ['.userUsing'] if self.user_using else []
        while self.next:
            if self.next == '@':
                if self.peek(2) == 'unused':
                    self.take('@', '(', 'unused', ')')
                    newline = self.next == ';'
                    if newline:
                        self.take(';')
                    annotations.append(f'(.unused {quote(self.next or "")} {boolean(newline)})')
                else:
                    self.take('@', '(', 'no_alloc', ')', ';')
                    annotations.append(f'(.noAlloc {quote(self.next or "")})')
            ident = self.current = self.next
            if not name(ident):
                self.fail('procedure name')
            if ident == 'main':
                require(
                    [w.text for w in self.words[self.i + 2 : self.i + 6]] == ['proc', '(', ')', '{'],
                    f'source byte {self.pos}, expected main :: proc()',
                )
            self.names.append(ident)
            begin = self.i
            self.take(ident, '::')
            procs.append(self.procedure(ident))
            self.take(';')
            if self.odin is None:
                self.declaration_tokens[ident] = [w.text for w in self.words[begin:self.i]]
        for i, word in enumerate(self.words):
            if word.text in self.rows:
                require(
                    self.words[i + 1].text == '::'
                    or (i >= 2 and [w.text for w in self.words[i - 2 : i]] == ['#', 'run']),
                    f'source byte {word.start}, row constructors need explicit #run',
                )
        self.pkg = pkg
        checked = f'(some {self.basic_id})' if self.use_basic_default else 'none'
        return (
            f'(.mk {quote(self.package_path)} {quote(pkg)} {ls(self.dependencies)} {ls(procs)} {boolean(self.use_meta)} {boolean(self.spare_builtin)} '
            f'{quote(self.runtime_dir)} {checked} {boolean("scoped" in self.families)} '
            f'{boolean("temporary" in self.families)} .{self.mode} '
            f'{boolean("reconstruction" in self.families)} {quote(self.root)} {boolean(self.no_alloc)} {ls(annotations)} {boolean(self.spare_big)})'
        )


HEADER = """import ThorLink
import ThorSafety
open ThorLink ThorAccounting ThorSemantics
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
"""


@dataclass
class Plan:
    term: str
    source: list
    target: list
    families: set
    expanded: bool = False
    runtime_dir: str = ''
    repeat_sites: dict = field(default_factory=dict)

    @classmethod
    def read(cls, unit, root, runtime_dir, symbols, basic_id, less):
        r = Reader(unit.raw, unit.packet['sources'][0]['frontend']['nodes'], unit.mode, symbols)
        r.path = unit.path
        r.root = root
        r.runtime_dir = runtime_dir
        r.basic_id = basic_id
        r.odin = unit.odin
        expanded = sdk_probes(unit.odin)
        target = canon(unit.odin, True, less=less, expanded=expanded)
        r.use_meta = any(w.text == '"base:intrinsics"' for w in target)
        # A speculative lowering can leave an unused builtin import.
        # Only this private, otherwise unreferenced name is optional.
        # Any required occurrence still has to follow its production.
        native = [w.text for w in target]
        r.spare_builtin = native.count('__builtin') == 1 and any(
            native[i : i + 4] == ['import', '__builtin', '"base:builtin"', ';']
            for i, w in enumerate(native)
            if w == 'import'
        )
        r.spare_big = native.count('__big') == 1 and any(
            native[i:i+4] == ['import', '__big', '"__thor_runtime:big"', ';']
            for i, w in enumerate(native) if w == 'import'
        )
        term = r.file()
        return cls(term, r.words, target, r.families, expanded, runtime_dir, r.repeat_sites)

    def declarations(self, describe=False):
        s = 'def proposed : ThorLink.File := ' + self.term + '\n'
        if describe:
            return (
                s
                + '#eval describe "source" (proposed.render false)\n'
                + '#eval describe "target" (proposed.render true)\n'
            )
        s += (
            'def src := '
            + words(w.text for w in self.source)
            + '\n'
            + 'def dst := '
            + words(w.text for w in self.target)
            + '\n'
        )
        return s

    def code(self, describe=False, negative=False):
        s = self.declarations(describe)
        if describe:
            return s
        if negative:
            return s + 'example : ¬ Accepted src dst proposed := by decide +kernel\n'
        return s + 'example := certify src dst proposed (by decide +kernel)\n'

    def account(self, desc):
        return {k: ledger(desc, k, getattr(self, k)) for k in ('source', 'target')}
