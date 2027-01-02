"""Type and layout evidence for the translation checker.

Keep reflected identity separate from calling compatibility. Every view
retains the type of its storage. Concrete named generic types retain unused
parameters too. Layout of a nominal definition is computed from its body.
"""

from dataclasses import dataclass
import re

if __package__:
    from .translation_program import quote
    from .translation_sites import Outside, require
    from .translation_structure import span
else:
    from translation_program import quote
    from translation_sites import Outside, require
    from translation_structure import span


def pad(size, alignment):
    return (size + alignment - 1) // alignment * alignment


class StagedLength(Outside):
    """A #run extent needs the kernel-checked phase value before layout."""


def checked_length(value):
    require(type(value) is int and 0 <= value < 1 << 63, 'expected a natural array length fitting int')
    return value


@dataclass(frozen=True)
class LengthExpr:
    """Exact compile-time arithmetic. A lookup is never a new binder."""
    op: str
    left: object
    right: object = None

    def lean(self):
        if self.op == 'number':
            return f'(.number ({self.left}))'
        if self.op == 'lookup':
            return f'(.lookup {quote(self.left)})'
        rhs = '' if self.right is None else ' ' + self.right.lean()
        return f'(.{self.op} {self.left.lean()}{rhs})'

    def evaluate(self, mapping):
        if self.op == 'number':
            return self.left
        if self.op == 'lookup':
            bound = mapping.get(self.left)
            if bound is None:
                return None
            require(bound.kind == 'ordinal', 'expected a natural array length')
            return checked_length(bound.args[0])
        x = self.left.evaluate(mapping)
        if self.op in ('neg', 'pos'):
            return -x if self.op == 'neg' and x is not None else x
        require(self.op in ('add', 'sub', 'mul'), 'unknown length operation')
        y = self.right.evaluate(mapping)
        if x is None or y is None:
            return None
        return x + y if self.op == 'add' else x - y if self.op == 'sub' else x * y


@dataclass(frozen=True)
class Shape:
    kind: str
    args: tuple = ()

    def lean(self):
        def term(x):
            if isinstance(x, (Shape, LengthExpr)):
                return x.lean()
            if isinstance(x, int) and x < 0:
                return f'({x})'
            return quote(x) if isinstance(x, str) else str(x)

        return '(.' + self.kind + ''.join(' ' + term(x) for x in self.args) + ')'

    def subst(self, mapping):
        if self.kind == 'variable':
            return mapping.get(self.args[0], self)
        if self.kind == 'sized':
            key, elem = self.args
            bound = mapping.get(key)
            if bound is None:
                return shape('sized', key, elem.subst(mapping))
            require(bound.kind == 'ordinal', 'expected a natural array length')
            return shape('fixed', checked_length(bound.args[0]), elem.subst(mapping))
        if self.kind == 'computed':
            expression, elem = self.args
            n = expression.evaluate(mapping)
            if n is None:
                return shape('computed', expression, elem.subst(mapping))
            return shape('fixed', checked_length(n), elem.subst(mapping))
        if self.kind == 'alias':
            return self.args[1].subst(mapping)
        return Shape(self.kind, tuple(x.subst(mapping) if isinstance(x, Shape) else x for x in self.args))

    def extent(self):
        ty = self.body()
        if ty.kind == 'interval':
            return max(0, ty.args[1] + 1 - ty.args[0])
        require(ty.kind == 'enumeration', 'expected enum index domain')
        values = [x.args[0] for _, x in ty.args[1].fields()]
        return max(values) - min(values) + 1 if values else 0

    def layout(self, word):
        if self.kind == 'computed':
            resolved = self.subst({})
            require(resolved.kind == 'fixed', 'layout needs a closed type, found computed')
            return resolved.layout(word)
        if self.kind == 'indexed':
            domain, elem = self.args
            size, align = elem.layout(word)
            return size * domain.extent(), align
        if self.kind == 'inlineBuffer':
            count, elem = self.args
            size, align = elem.layout(word)
            return pad(pad(count * size, word) + word, max(align, word)), max(align, word)
        if self.kind == 'bits':
            domain, storage = self.args
            n = domain.extent()
            if storage.kind != 'empty':
                size, align = storage.layout(word)
                require(n <= size * 8, 'bit set storage too narrow')
                return size, align
            require(n <= 128, 'bit set wider than 128 bits')
            size = next(w for w in (1, 2, 4, 8, 16) if w * 8 >= n)
            return size, size
        if self.kind == 'represented':
            mode, a, info, members = self.args
            if mode == 'bit_field':
                _, base, widths = info.args
                size, align = base.layout(word)
                total = sum(w.args[0] for _, w in widths.fields())
                require(total <= size * 8, 'bit fields exceed their backing type')
                return size, align
            align, size = 1, 0
            for _, t in members.fields():
                w, b = t.layout(word)
                if mode == 'raw_union':
                    size = max(size, w)
                elif mode == 'packed':
                    size += w
                else:
                    size = pad(size, b) + w
                if mode != 'packed':
                    align = max(align, b)
            align = a or align
            return pad(size, align), align
        if self.kind == 'tagged':
            members = [t for _, t in self.args[0].fields()]
            if not members:
                return (0, 1)
            widths = [t.layout(word) for t in members]
            size = max(w for w, _ in widths)
            align = max(a for _, a in widths)
            if len(members) == 1:
                t = members[0].body()
                if (
                    t.kind == 'atom'
                    and t.args[0] in ('cstring', 'rawptr', 'cstring16')
                    or t.kind == 'header'
                    and (
                        t.args[0] in ('PointerType', 'MultiPointerType')
                        or t.args[0].startswith(('proc/', 'fn/'))
                    )
                ):
                    return size, align
            tag = min(max(align, 1 if len(members) < 256 else 2 if len(members) < 65536 else 4), 8)
            return pad(pad(size, tag) + tag, align), align
        if self.kind == 'enumeration':
            return self.args[0].layout(word)
        if self.kind == 'atom':
            return self.args[1:]
        if self.kind in ('alias', 'named', 'specialization', 'promoted'):
            return self.args[-1].layout(word)
        if self.kind == 'fixed':
            count, elem = self.args
            size, align = elem.layout(word)
            return checked_length(checked_length(count) * size), align
        if self.kind == 'header':
            return self.args[1] * word, word
        if self.kind == 'structureOf':
            size, align = 0, 1
            for _, ty in self.args[0].fields():
                w, a = ty.layout(word)
                size = pad(size, a) + w
                align = max(align, a)
            return pad(size, align), align
        raise Outside(f'layout needs a closed type, found {self.kind}')

    def fields(self):
        t = self
        while t.kind == 'field':
            name, ty, t = t.args
            yield name, ty
        require(t.kind == 'empty', 'malformed field list')

    def body(self):
        t = self
        while t.kind in ('named', 'alias', 'specialization', 'promoted'):
            t = t.args[-1]
        if t.kind == 'represented':
            return shape('structureOf', t.args[-1])
        return t


def shape(kind, *args):
    return Shape(kind, args)


def fields(pairs):
    tail = shape('empty')
    for name, ty in reversed(list(pairs)):
        tail = shape('field', name, ty, tail)
    return tail


def primitive(name, word):
    if name == 'byte':
        name = 'u8'
    if name in ('int', 'uint', 'uintptr', 'typeid', 'rawptr', 'cstring', 'cstring16'):
        return shape('atom', name, word, word)
    if name in ('string', 'any'):
        return shape('header', name, 2, shape('empty'))
    if name in ('bool', 'rune'):
        size = 1 if name == 'bool' else 4
        return shape('atom', name, size, size)
    m = re.fullmatch(r'(i|u|f|b|complex|quaternion)(\d+)(le|be)?', name)
    if m:
        base, bits, endian = m.groups()
        bits = int(bits)
        valid = {
            'i': (8, 16, 32, 64, 128),
            'u': (8, 16, 32, 64, 128),
            'b': (8, 16, 32, 64),
            'f': (16, 32, 64),
            'complex': (32, 64, 128),
            'quaternion': (64, 128, 256),
        }
        require(
            bits in valid[base] and (not endian or bits > 8 and base in ('i', 'u', 'f')),
            'unsupported scalar ' + name,
        )
        size = bits // 8
        return shape('atom', name, size, size // {'complex': 2, 'quaternion': 4}.get(base, 1))
    raise Outside(f'no scalar layout for {name}')


class Types:
    def __init__(self, workspace, arch):
        # The reviewed ABI is 64 bit. A missing target is never guessed.
        require(arch in ('amd64', 'arm64'), f'unreviewed layout {arch}')
        self.word = 8
        self.workspace = workspace
        # Only populated by the linked reader after the phase proof.
        self.constants = {}
        self.cache = {}
        self.busy = {}
        self.indirections = 0
        self.substitution = {}

    def element(self, u, i):
        j = u.role(i, 'elem')
        require(j is not None, 'missing element type')
        if u.kinds[i] == 'ArrayType' and u.role(i, 'len') is not None:
            return self.read(u, j)
        self.indirections += 1
        try:
            return self.read(u, j)
        finally:
            self.indirections -= 1

    def metadata(self, u, i):
        """Return the value type and the position-based capture, only in input defaults."""
        if i is None or u.kinds[i] not in ('Call', 'Directive'):
            return None
        c = u.role(i, 'callee') if u.kinds[i] == 'Call' else i
        if (
            c is None
            or u.kinds[c] != 'Directive'
            or u.ns[c]['name'] not in ('caller_expression', 'caller_location')
        ):
            return None
        f = u.ns[i]['parent']
        require(u.kinds[f] == 'Field' and u.role(f, 'default') == i, 'caller metadata outside a default')
        group = u.ns[f]['parent']
        sig = u.ns[group]['parent']
        require(
            u.kinds[sig] == 'ProcedureType'
            and u.role(sig, 'params') == group
            and len(u.ns[f]['lists']['names']) == 1,
            'caller parameter shape',
        )
        text = primitive('string', self.word)
        if u.ns[c]['name'] == 'caller_location':
            require(i == c, 'location does not take an argument')
            number = primitive('i32', self.word)
            record = fields([('file_path', text), ('line', number), ('column', number), ('procedure', text)])
            return shape(
                'named',
                'base:runtime::Source_Code_Location',
                'Source_Code_Location',
                shape('structureOf', record),
            ), 'location'
        if i == c:
            return text, 'whole'
        args = u.ns[i]['lists']['args']
        require(len(args) == 1, 'expected a single caller input')
        j = u.child(i, args[0])
        require(j is not None and u.kinds[j] == 'Ident', 'caller input must be an identifier')
        target = u.use(j).resolve()
        pos = 0
        for other in u.children[group]:
            if other == f:
                break
            if u.kinds[other] == 'Field':
                for ref in u.ns[other]['lists']['names']:
                    if u.binder.get(u.child(other, ref)) == target:
                        require(not u.ns[other]['automatic'], 'capture of an automatic argument')
                        return text, 'argument/' + str(pos)
                    pos += 1
        raise Outside('capture must refer to an earlier input')

    def literal(self, u, i):
        token = u.t.starts[u.ns[i]['start']]
        if token.kind in ('string', 'rune'):
            return primitive(token.kind, self.word)
        if token.kind == 'number' and re.fullmatch(r'[0-9]+(?:_[0-9]+)*', token.text):
            return primitive('int', self.word)
        raise Outside('unmodeled literal type')

    def field_types(self, u, index):
        if index is None:
            return []
        if u.kinds[index] != 'Fields':
            return [('', self.read(u, index))]
        result = []
        for f in u.children[index]:
            if u.kinds[f] == 'Comment':
                continue
            require(u.kinds[f] == 'Field', 'unrecognized member declaration')
            node = u.role(f, 'type')
            default = u.role(f, 'default')
            meta = self.metadata(u, default)
            if node is not None:
                kind = self.read(u, node)
            elif meta:
                kind = meta[0]
            elif default is not None and u.kinds[default] == 'Literal':
                kind = self.literal(u, default)
            else:
                require(default is not None and u.kinds[default] == 'Procedure', 'field needs type inference')
                kind = self.read(u, u.role(default, 'type'))
            require(not meta or kind == meta[0], 'explicit type differs from metadata')
            if u.ns[f].get('using_field'):
                kind = shape('promoted', kind)
            if not u.ns[f]['lists']['names']:
                result.append(('', kind))
            for pos in u.ns[f]['lists']['names']:
                j = u.child(f, pos)
                name = '' if j in u.t.synthetic else u.t.spelling(pos)
                if j is not None and u.kinds[j] == 'PolyType':
                    name = '$' + u.ns[j]['name']
                result.append((name, kind))
        return result

    def integer_constant(self, key, seen=frozenset()):
        require(key not in seen and key in self.workspace.definitions, 'unproved array length')
        d = self.workspace.definitions[key]
        unit = self.workspace.units[d.unit]
        n = unit.ns[d.owner]
        require(
            n['kind'] == 'Declaration' and not n['mutable'] and len(n['lists']['values']) == 1,
            'array length needs a constant',
        )
        j = unit.child(d.owner, n['lists']['values'][0])
        if unit.kinds[j] == 'Run':
            raise StagedLength('array length requires the checked #run result')
        # A named arithmetic expression is closed in its declaration's
        # scope. Resolve every dependency there, including aliases and cycles.
        expr = self.length_expression(unit, j, seen=seen | {key})
        value = expr.evaluate({})
        require(type(value) is int and -(1 << 63) <= value < (1 << 63), 'expected a constant integer')
        return value

    def receiver(self, t):
        t = t.subst({})
        if t.kind == 'header' and t.args[0] == 'PointerType':
            t = t.args[2]
        if t.kind == 'specialization' and t.args[1].kind == 'reference':
            t = self.named(t.args[1].args[0], tuple(v for _, v in t.args[0].fields()))
        elif t.kind == 'reference':
            t = self.named(t.args[0])
        return t

    def member(self, t, name, *, direct=False, seen=frozenset()):
        t = self.receiver(t)
        body = t.body()
        require(body.kind == 'structureOf', 'expected a record receiver')
        fields = list(body.args[0].fields())
        key = t.args[0] if t.kind == 'named' else t.lean()
        if key in seen:
            raise Outside('recursive promotion needs a finite lookup')
        found = [
            ([name], ty.args[0] if ty.kind == 'promoted' else ty) for field, ty in fields if field == name
        ]
        if found or direct:
            return found
        for field, ty in fields:
            if ty.kind == 'promoted':
                for path, kind in self.member(ty.args[0], name, seen=seen | {key}):
                    found.append(([field] + path, kind))
        return found

    def indirect(self, ty, route):
        """Does reaching this field cross a pointer, including a promoted one?"""
        for field in route:
            base = ty.body()
            if base.kind == 'header' and base.args[0] == 'PointerType':
                return True
            options = self.member(ty, field, direct=True)
            require(len(options) == 1, 'unknown direct member on write path')
            ty = options[0][1]
        return False

    def type_parameters(self, u, j):
        if u.kinds[j] not in ('StructType', 'UnionType'):
            return ()
        params = u.role(j, 'params')
        if params is None:
            return ()
        ids = []
        for f in u.children[params]:
            if u.kinds[f] == 'Comment':
                continue
            require(
                u.kinds[f] == 'Field'
                and u.kinds[u.role(f, 'type')] == 'TypeidType'
                and u.role(f, 'default') is None,
                'non-type or defaulted generic parameter',
            )
            for p in u.ns[f]['lists']['names']:
                var = u.child(f, p)
                require(u.kinds[var] == 'PolyType', 'generic parameter spelling')
                ids.append(self.read(u, var).args[0])
        require(ids and len(set(ids)) == len(ids), 'missing or repeated generic parameters')
        return tuple(ids)

    def scalar(self, key, seen=frozenset()):
        if key.startswith('builtin/'):
            try:
                t = primitive(key.split('/', 1)[1], self.word)
            except Outside:
                return None
            return t if t.kind == 'atom' else None
        require(key not in seen, 'recursive scalar alias')
        decl = self.workspace.definitions.get(key)
        if decl is None:
            return None
        u = self.workspace.units[decl.unit]
        n = u.ns[decl.owner]
        if n['kind'] != 'Declaration' or n['mutable'] or len(n['lists']['values']) <= decl.ordinal:
            return None
        i = u.child(decl.owner, n['lists']['values'][decl.ordinal])
        if i is None:
            return None
        if u.kinds[i] == 'DistinctType':
            i = u.role(i, 'type')
        if i is None or u.kinds[i] != 'Ident' or not self.scalar(u.use(i).resolve(), seen | {key}):
            return None
        return self.named(key)

    def constructor(self, key):
        d = self.workspace.definitions.get(key)
        if d is not None:
            u = self.workspace.units[d.unit]
            n = u.ns[d.owner]
            if n['kind'] == 'Declaration' and not n['mutable'] and len(n['lists']['values']) > d.ordinal:
                j = u.child(d.owner, n['lists']['values'][d.ordinal])
                if j is not None:
                    return self.type_parameters(u, j)
        return ()

    def named(self, key, args=()):
        if not args and key in ('thor:big::Integer', 'thor:big::Rational', 'thor:big::Error'):
            return shape('external', key)
        if key.startswith('builtin/'):
            return primitive(key.split('/', 1)[1], self.word)
        if not self.busy and (key, args) in self.cache:
            return self.cache[key, args]
        decl = self.workspace.definitions.get(key)
        require(decl is not None, f'no local type declaration for {key}')
        u = self.workspace.units[decl.unit]
        n = u.ns[decl.owner]
        if n['kind'] == 'PolyType':
            return self.substitution.get(key, shape('variable', key))
        values = n['lists'].get('values', [])
        require(
            n['kind'] == 'Declaration' and not n['mutable'] and len(values) > decl.ordinal,
            f'expected a type, found value {key}',
        )
        j = u.child(decl.owner, values[decl.ordinal])
        require(j is not None, 'missing definition')
        k = u.kinds[j]
        ids = self.type_parameters(u, j)
        args = tuple(t.subst(self.substitution) for t in args)
        require(len(ids) == len(args), 'missing or excess type arguments')
        params = fields(zip(ids, args)) if ids else None
        if (key, args) in self.busy:
            require(
                k in ('StructType', 'UnionType') and self.indirections > self.busy[key, args],
                f'unguarded recursive type {key}',
            )
            ref = shape('reference', key)
            return shape('specialization', params, ref) if ids else ref
        require(not any(other == key for other, _ in self.busy), 'expanding generic recursion')
        self.busy[key, args] = self.indirections
        outer = self.substitution
        self.substitution = {**outer, **dict(zip(ids, args))}
        try:
            if k == 'DistinctType':
                body = self.read(u, u.role(j, 'type'))
            else:
                body = self.read(u, j)
            if ids:
                body = shape('specialization', params, body.subst(self.substitution))
            if k in ('DistinctType', 'StructType', 'EnumType', 'UnionType', 'BitFieldType'):
                reflected = u.t.spelling(n['lists']['names'][decl.ordinal])
                t = shape('named', key, reflected, body)
            else:
                t = shape('alias', key, body)
            # A nested result may contain a back-reference to an outer
            # declaration. Memoize only complete roots, independent of order.
            if len(self.busy) == 1:
                self.cache[key, args] = t
            return t
        finally:
            del self.busy[key, args]
            self.substitution = outer

    def bound(self, u, i):
        require(i is not None, 'missing bound')
        if u.kinds[i] == 'Ident':
            key = u.use(i).resolve()
            if key not in self.constants:
                self.constants[key] = self.integer_constant(key)
            return self.constants[key]
        raw = ''.join(t.text for t in u.t.between(*span(u.ns[i])))
        require(re.fullmatch('-?(0|[1-9][0-9]{0,17})', raw), 'expected a constant integer bound')
        return int(raw)

    def domain(self, u, i, seen=frozenset()):
        key = u.use(i).resolve()
        if key not in self.workspace.definitions or key in seen:
            return None
        d = self.workspace.definitions[key]
        root = self.workspace.units[d.unit]
        entry = root.ns[d.owner]
        if entry['kind'] != 'Declaration' or entry['mutable'] or len(entry['lists']['values']) != 1:
            return None
        node = root.child(d.owner, entry['lists']['values'][0])
        if root.kinds[node] == 'Ident':
            return self.domain(root, node, seen | {key})
        if root.kinds[node] == 'EnumType':
            return self.named(key)
        return None

    def length_expression(self, u, i, minimum=0, seen=frozenset()):
        n, kind = u.ns[i], u.kinds[i]
        reason = f'source byte {n["start"]}, expected an integer array length expression'
        if kind == 'Literal':
            word = u.t.spelling(span(n))
            require(re.fullmatch(r'0|[1-9](?:_?[0-9]){0,18}', word), reason)
            return LengthExpr('number', int(word))
        if kind == 'Ident':
            key = u.use(i).resolve()
            decl = self.workspace.definitions.get(key)
            if decl and u is self.workspace.units[decl.unit] and u.kinds[decl.owner] == 'PolyType':
                parent = u.ns[decl.owner]['parent']
                require(u.kinds[parent] == 'ArrayType' and u.role(parent, 'len') == decl.owner,
                        'array length needs an extent binder')
                return LengthExpr('lookup', key)
            if key not in self.constants:
                self.constants[key] = self.integer_constant(key, seen)
            return LengthExpr('number', self.constants[key])
        if kind == 'Paren':
            return self.length_expression(u, u.role(i, 'expr'), seen=seen)
        if kind == 'Unary' and n['op'] in ('+', '-'):
            return LengthExpr('neg' if n['op'] == '-' else 'pos',
                              self.length_expression(u, u.role(i, 'expr'), 3, seen))
        ops = {'+': ('add', 1), '-': ('sub', 1), '*': ('mul', 2)}
        require(kind == 'Binary' and n['op'] in ops, reason)
        op, rank = ops[n['op']]
        require(rank >= minimum, reason)
        return LengthExpr(op, self.length_expression(u, u.role(i, 'left'), rank, seen),
                          self.length_expression(u, u.role(i, 'right'), rank + 1, seen))

    def read(self, u, i):
        require(i is not None, 'type needs inference')
        n = u.ns[i]
        k = u.kinds[i]
        if k == 'Ident':
            return self.named(u.use(i).resolve())
        if k == 'Selector':
            return self.named(u.reference(u.role(i, 'field')).resolve())
        if k == 'TypeidType':
            return primitive('typeid', self.word)
        if k == 'PolyType':
            parent = n['parent']
            if u.kinds[parent] == 'Field' and list(span(n)) in u.ns[parent]['lists']['names']:
                typ = u.role(parent, 'type')
                if typ is not None and u.kinds[typ] != 'TypeidType':
                    return self.read(u, typ)
            for j in u.children[i]:
                if u.kinds[j] == 'Ident' and u.ns[j]['name'] == n['name']:
                    return shape('variable', u.binder.get(j) or u.use(j).resolve())
            raise Outside('missing polymorphic binder')
        if k == 'Ellipsis':
            return shape('header', 'variadic', 2, self.read(u, u.role(i, 'expr')))
        if k == 'Paren':
            return self.read(u, u.role(i, 'expr'))
        if k in ('PointerType', 'MultiPointerType', 'DynamicArrayType', 'ArrayType'):
            sparse = k == 'ArrayType' and n['op'] == 'sparse' and 'tag' in n['roles']
            require(sparse or not n['op'] and 'tag' not in n['roles'], 'array representation directive')
            if k == 'DynamicArrayType' and 'capacity' in n['roles']:
                cap = self.bound(u, u.role(i, 'capacity'))
                require(cap >= 0, 'negative buffer capacity')
                # Unlike a growing dynamic array the payload lives inline.
                return shape('inlineBuffer', cap, self.read(u, u.role(i, 'elem')))
            element = self.element(u, i)
            if k == 'ArrayType':
                length = u.role(i, 'len')
                if length is None:
                    return shape('header', 'slice', 2, element)
                if u.kinds[length] == 'PolyType':
                    binder = self.read(u, length)
                    require(not sparse and binder.kind == 'variable' and u.role(length, 'specialization') is None,
                            'expected an unconstrained array length')
                    return shape('sized', binder.args[0], element)
                if u.kinds[length] == 'Ident':
                    key = u.use(length).resolve()
                    index = None if key in self.constants else self.domain(u, length)
                    if index:
                        require(
                            sparse or index.extent() == len(list(index.body().args[1].fields())),
                            'non-contiguous enum domain',
                        )
                        return shape('indexed', index, element)
                require(not sparse, 'sparse array requires an enum domain')
                expression = self.length_expression(u, length)
                count = expression.evaluate({})
                if count is None:
                    if expression.op != 'lookup':
                        field = u.ancestor(i, {'Field'})
                        if field >= 0:
                            group = u.ns[field]['parent']
                            owner = u.ns[group]['parent']
                            require(u.kinds[owner] != 'ProcedureType' or u.role(owner, 'params') != group,
                                    'computed generic input length needs a separate inference rule')
                    return shape('computed', expression, element)
                return shape('fixed', checked_length(count), element)
            require('capacity' not in n['roles'], 'fixed-capacity array')
            return shape('header', k, 5 if k == 'DynamicArrayType' else 1, element)
        if k == 'MapType':
            return shape(
                'header',
                'map',
                4,
                fields((role, self.read(u, u.role(i, role))) for role in ('key', 'value')),
            )
        if k == 'BitSetType':
            j = u.role(i, 'elem')
            require(j is not None, 'bit set key')
            if u.kinds[j] == 'Binary' and u.ns[j]['op'] in ('..', '..=', '..<'):
                lo = self.bound(u, u.role(j, 'left'))
                hi = self.bound(u, u.role(j, 'right')) - int(u.ns[j]['op'] == '..<')
                require(hi >= lo - 1, 'reversed bit set range')
                domain = shape('interval', lo, hi)
            else:
                domain = self.read(u, j)
            base = u.role(i, 'underlying')
            storage = self.read(u, base) if base is not None else shape('empty')
            t = shape('bits', domain, storage)
            t.layout(self.word)
            return t
        if k == 'UnionType':
            require(
                not n['op']
                and not n['lists']['where']
                and 'align' not in n['roles']
                and not any(t.text == '#' for t in u.t.between(*span(n))),
                'union constraint or representation directive',
            )
            return shape('tagged', fields(('', self.read(u, u.child(i, p))) for p in n['lists']['variants']))
        if k == 'EnumType':
            base = u.role(i, 'base')
            ty = self.read(u, base) if base is not None else primitive('int', self.word)
            members = []
            value = 0
            for pos in n['lists']['members']:
                j = u.child(i, pos)
                if j is not None and u.kinds[j] == 'FieldValue':
                    value = self.bound(u, u.role(j, 'value'))
                    j = u.role(j, 'field')
                require(j is not None and u.kinds[j] == 'Ident', 'enum member needs an identifier')
                members.append((u.ns[j]['name'], shape('ordinal', value)))
                value += 1
            return shape('enumeration', ty, fields(members))
        if k == 'BitFieldType':
            storage = self.read(u, u.role(i, 'base'))
            require(
                storage.body().kind == 'atom' and re.fullmatch('u(8|16|32|64|128)', storage.body().args[0]),
                'bit field storage',
            )
            members, widths = [], []
            for span_ in n['lists']['fields']:
                f = u.child(i, span_)
                require(
                    f is not None and u.kinds[f] == 'Field' and len(u.ns[f]['lists']['names']) == 1,
                    'bit field identity',
                )
                name = u.t.spelling(u.ns[f]['lists']['names'][0])
                width = self.bound(u, u.role(f, 'bit_size'))
                ty = self.read(u, u.role(f, 'type'))
                require(0 < width <= 8 * ty.layout(self.word)[0], 'invalid bit field width')
                members.append((name, ty))
                widths.append((name, shape('ordinal', width)))
            t = shape(
                'represented',
                'bit_field',
                0,
                shape('field', 'storage', storage, fields(widths)),
                fields(members),
            )
            t.layout(self.word)
            return t
        if k == 'StructType':
            tokens = [t.text for t in u.t.between(*span(n))]
            require('{' in tokens and not n['lists']['where'], 'unresolved record constraint')
            tags = tokens[: tokens.index('{')]
            members = fields(self.field_types(u, u.role(i, 'fields')))
            flag = n.get('struct_flags', '').strip()
            align = u.role(i, 'align')
            require(
                flag in ('', '#packed')
                and n['op'] in ('', 'raw_union')
                and tags.count('#') == bool(flag) + bool(n['op']) + (align is not None)
                and not (n['op'] and flag),
                'struct layout directive',
            )
            if not flag and not n['op'] and align is None:
                return shape('structureOf', members)
            a = 0
            if align is not None:
                if u.kinds[align] == 'Paren':
                    align = u.role(align, 'expr')
                a = self.bound(u, align)
                require(a in (1, 2, 4, 8, 16), 'unsupported record alignment')
            mode = 'packed' if flag else n['op'] or 'aligned'
            return shape('represented', mode, a, shape('empty'), members)
        if k == 'Call':
            callee = u.role(i, 'callee')
            require(callee is not None and u.kinds[callee] == 'Ident', 'type constructor')
            args = tuple(self.read(u, u.child(i, x)) for x in n['lists']['args'])
            return self.named(u.use(callee).resolve(), args)
        if k == 'ProcedureType':
            sections = fields(
                (role, fields(self.field_types(u, u.role(i, role)))) for role in ('params', 'results')
            )
            # Preserve names, conventions and fn permission until the
            # erasure theorem has checked the caller.
            tags = [u.t.starts[n['start']].text, n['calling_convention']]
            tags.extend(
                key for key in ('variadic', 'diverging', 'optional_ok', 'optional_allocator_error') if n[key]
            )
            count = 0
            for f in u.children.get(u.role(i, 'params'), ()):
                if u.kinds[f] != 'Field':
                    continue
                if u.ns[f]['automatic']:
                    capture = self.metadata(u, u.role(f, 'default'))
                    require(capture, 'unknown automatic default')
                    tags.append(f'auto/{count}/{capture[1]}')
                count += len(u.ns[f]['lists']['names'])
            return shape('header', '/'.join(tags), 1, sections)
        raise Outside(f'unmodeled type form {k}')

    def declared(self, u, i):
        """A typed local, parameter, result, or a declaration used as a type."""
        d = self.workspace.definitions[u.binder[i]]
        typ = u.role(d.owner, 'type')
        if typ is not None:
            return self.read(u, typ)
        return self.named(d.key)
