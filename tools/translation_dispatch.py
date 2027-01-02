"""Read call signatures and derive argument placement on each side.

Check unique exact matches and ranked integer calls. Unavailable candidates,
contextual coercions and unsupported specialization constraints must remain
obligations. Never discard a candidate because its signature was unreadable.
"""

import re
from dataclasses import dataclass, field, replace

if __package__:
    from .translation_identity import checked_length, fields, primitive, shape
    from .translation_names import array
    from .translation_program import quote
    from .translation_sites import Outside, require, match
    from .translation_structure import span
else:
    from translation_identity import checked_length, fields, primitive, shape
    from translation_names import array
    from translation_program import quote
    from translation_sites import Outside, require, match
    from translation_structure import span


def opt(x):
    return 'none' if x is None else '(some ' + quote(x) + ')'


@dataclass(frozen=True)
class Argument:
    label: str | None
    ty: object
    literal: int | None = None

    def lean(self):
        return f'⟨{opt(self.label)}, {self.ty.lean()}⟩'


@dataclass(frozen=True)
class Parameter:
    name: str
    ty: object
    fallback: str | None
    variadic: bool

    def lean(self):
        return f'⟨{quote(self.name)}, {self.ty.lean()}, {opt(self.fallback)}, {str(self.variadic).lower()}⟩'


def unify(pattern, actual, env):
    if pattern.kind == 'sized':
        require(actual.kind == 'fixed', 'symbolic length needs a fixed array argument')
        key, elem = pattern.args
        bound = shape('ordinal', checked_length(actual.args[0]))
        require(key not in env or env[key] == bound, 'inconsistent generic array length')
        env[key] = bound
        unify(elem, actual.args[1], env)
    elif pattern.kind == 'computed':
        # Infer the element here. Compare the extent only after every
        # actual has had the chance to supply its own [$N] binder.
        require(actual.kind == 'fixed', 'dependent length needs a fixed array argument')
        unify(pattern.args[1], actual.args[1], env)
    elif pattern.kind == 'variable':
        key = pattern.args[0]
        require(key not in env or env[key] == actual, 'inconsistent generic substitution')
        env[key] = actual
    elif pattern.kind == actual.kind and len(pattern.args) == len(actual.args):
        for x, y in zip(pattern.args, actual.args):
            if hasattr(x, 'kind') and hasattr(y, 'kind'):
                unify(x, y, env)


def unpack(t):
    t = t.body()
    require(t.kind == 'structureOf', 'spread input needs an instantiated record')
    return tuple(ty for _, ty in t.args[0].fields())


def packed(results):
    entries = list(results.fields())
    require(entries, 'type witness needs a result')
    if len(entries) == 1:
        return entries[0][1]
    named = [(label if label not in ('', '_') else f'v{i}', ty) for i, (label, ty) in enumerate(entries)]
    require(len({k for k, _ in named}) == len(entries), 'overlapping result labels')
    return shape('structureOf', fields(named))


def accepts(expected, actual):
    return actual == expected or positional(actual) == positional(expected)


def integer(t):
    return t.kind == 'atom' and t.args[0] in {
        'int',
        'uint',
        'uintptr',
        'rune',
        'u8',
        'u16',
        'u32',
        'u64',
        'u128',
        'i8',
        'i16',
        'i32',
        'i64',
        'i128',
    }


def fits(n, t):
    if not integer(t):
        return False
    bits = 8 * t.args[1]
    if t.args[0].startswith('u'):
        return 0 <= n < 1 << bits
    return -(1 << (bits - 1)) <= n < (1 << (bits - 1))


def positional(actual):
    if actual.kind != 'header' or not actual.args[0].startswith(('fn/', 'proc/')):
        return actual
    tag, size, sections = actual.args
    name, params, rest = sections.args
    positional = fields(('', t) for _, t in params.fields())
    return shape('header', tag, size, shape('field', name, positional, rest))


def closed(ty):
    return ty.kind not in ('variable', 'sized', 'computed') and all(closed(t) for t in ty.args if hasattr(t, 'kind'))


@dataclass(frozen=True)
class Signature:
    key: str
    params: tuple
    results: object
    constraints: tuple = ()
    queries: tuple = ()
    rigid: bool = False
    filters: tuple = ()
    bindings: tuple = field(default=(), compare=False)

    def lean(self):
        return f'⟨{quote(self.key)}, {array(p.lean() for p in self.params)}, {self.results.lean()}⟩'

    def instance(self, env):
        bindings = array(f'({quote(k)}, {v.lean()})' for k, v in sorted(env.items()))
        guards = array(f'({i}, {v.lean()})' for i, v in self.constraints)

        def query(xs):
            return array(f'({str(spread).lower()}, {ty.lean()})' for spread, ty in xs)

        queries = array(f'⟨{quote(k)}, {i}, {query(ws)}⟩' for k, i, ws in self.queries)
        return f'⟨{self.lean()}, {bindings}, {guards}, {queries}, {str(self.rigid).lower()}⟩'

    def specialize(self, args):
        slots = [[] for _ in self.params]
        env = {}
        require(not any(p.variadic for p in self.params[:-1]), 'non-final variadic parameter')
        for i, arg in enumerate(args):
            if arg.label is None:
                j = min(i, len(slots) - 1) if self.params and self.params[-1].variadic else i
            else:
                keys = [j for j, p in enumerate(self.params) if p.name == arg.label]
                if len(keys) != 1:
                    continue
                j = keys[0]
            if j >= len(slots):
                continue
            slots[j].append(i)
            if not self.rigid:
                unify(self.params[j].ty, arg.ty, env)
        for index, pattern in self.constraints:
            require(len(slots[index]) == 1, 'generic constraint needs one actual')
            actual = args[slots[index][0]].ty
            unify(pattern, actual, env)
            require(pattern.subst(env) == actual, 'specialization constraint needs coercion')
        for binder, index, witness in self.queries:
            require(len(slots[index]) == 1, 'type witness needs one callback')
            callback = args[slots[index][0]].ty
            require(
                callback.kind == 'header' and callback.args[0].startswith(('fn/', 'proc/')),
                'type witness needs a procedure',
            )
            sections = dict(callback.args[2].fields())
            inputs = tuple(ty for _, ty in sections['params'].fields())
            expected = tuple(
                part
                for spread, x in witness
                for part in (unpack(x.subst(env)) if spread else (x.subst(env),))
            )
            require(inputs == expected, 'callback argument type differs')
            result = packed(sections['results'])
            require(binder not in env or env[binder] == result, 'inconsistent dependent result')
            env[binder] = result
        specialized = Signature(
            self.key, tuple(replace(p, ty=p.ty.subst(env)) for p in self.params), self.results.subst(env),
            bindings=tuple(sorted(env.items()))
        )
        require(
            self.rigid or closed(specialized.results) and all(closed(p.ty) for p in specialized.params),
            f'unresolved generic instantiation of {self.key}',
        )
        valid = sum(len(slot) for slot in slots) == len(args)
        for binder, negative, allowed in self.filters:
            require(binder in env and closed(env[binder]), 'unbound type predicate')
            valid &= (env[binder] in allowed) != negative
        for slot, p in zip(slots, specialized.params):
            valid &= (
                p.variadic
                and all(args[i].label is None for i in slot)
                or not p.variadic
                and (
                    len(slot) == 1
                    and not (p.fallback or '').startswith(':> ')
                    or not slot
                    and p.fallback is not None
                )
            )
            valid &= all(
                accepts(p.ty, args[i].ty) if args[i].literal is None else fits(args[i].literal, p.ty)
                for i in slot
            )
        return (specialized, tuple(tuple(s) for s in slots) if valid else None), self.instance(env)


@dataclass(frozen=True)
class Dispatch:
    args: tuple
    candidates: tuple
    templates: tuple
    actuals: tuple
    costs: tuple = ()
    filters: tuple = ()

    def selected(self):
        choices = [(c, s) for c, s in self.candidates if s is not None]
        if self.costs and choices:
            ranked = [
                (k, (c, s)) for (c, s), k in zip(self.candidates, self.costs, strict=True) if s is not None
            ]
            cost = min(k for k, _ in ranked)
            choices = [c for k, c in ranked if k == cost]
            require(len(choices) == 1, 'no unique best overload')
        require(len(choices) == 1, 'no unique exact overload')
        return choices[0]

    def compare(self, other):
        left, right = self.selected(), other.selected()
        match(left == right, f'call resolution changed at {left[0].key} (target {right[0].key})')
        return self.judgment(other)

    def judgment(self, other):
        def values(call):
            return array('none' if a.literal is None else f'(some ({a.literal}))' for a in call.args)

        op = 'ranked ' + values(self) + ' ' + values(other) + ' ' if self.costs or other.costs else 'call '
        if self.filters or other.filters:
            require(not self.costs and not other.costs, 'ranked conditional dispatch')

            def clauses(gs):
                return array(
                    f'⟨{quote(k)}, {str(n).lower()}, {array(t.lean() for t in ts)}⟩' for k, n, ts in gs
                )

            filters = array(clauses(gs) for gs in self.filters)
            target = array(clauses(gs) for gs in other.filters)
            op = f'conditional {filters} {target} '
        return op + ' '.join(
            [
                array(a.lean() for a in self.args),
                array(a.lean() for a in other.args),
                array(self.actuals),
                array(other.actuals),
                array(self.templates),
                array(other.templates),
                array(c.lean() for c, _ in self.candidates),
                array(c.lean() for c, _ in other.candidates),
            ]
        )


class Calls:
    def __init__(self, types):
        self.types = types
        self.work = types.workspace
        self.busy = set()
        self.erased = ()

    def value(self, key):
        require(key in self.work.definitions, f'external or unknown declaration {key}')
        d = self.work.definitions[key]
        u = self.work.units[d.unit]
        values = u.ns[d.owner]['lists'].get('values', ())
        if not values:
            default = u.role(d.owner, 'default') if u.kinds[d.owner] == 'Field' else None
            return u, d.owner, default
        if len(values) != len(u.ns[d.owner]['lists']['names']):
            require(len(values) == 1, 'tuple initializer needs expansion')
            return u, d.owner, u.child(d.owner, values[0])
        return u, d.owner, u.child(d.owner, values[d.ordinal])

    def component(self, key, u, owner, value):
        lists = u.ns[owner]['lists']
        if len(lists.get('names', ())) <= 1 or len(lists.get('values', ())) != 1:
            return None
        ident = (u.path, value)
        require(ident not in self.busy, 'recursive result type')
        self.busy.add(ident)
        try:
            results = self.results(u, value)
            require(len(results) == len(lists['names']), 'result count differs from binding count')
            return results[self.work.definitions[key].ordinal]
        finally:
            self.busy.remove(ident)

    def results(self, u, i):
        """Return the ordered types, retaining discarded positions.

        Library results are interface premises for the reviewed overloads.
        An opaque error identity must never supply size or alignment.
        """
        if u.kinds[i] == 'Paren':
            return self.results(u, u.role(i, 'expr'))
        if u.kinds[i] == 'Unary' and u.ns[i]['op'] == '**':
            t = self.infer(u, u.role(i, 'expr')).body()
            if t.kind == 'fixed':
                require(
                    t.args[0] == len(u.ns[u.ns[i]['parent']]['lists'].get('names', [])),
                    'array expansion arity',
                )
                return (t.args[1],) * t.args[0]
            return unpack(t)
        if u.kinds[i] == 'OrPanic':
            values = self.results(u, u.role(i, 'expr'))
            require(len(values) > 1 and values[-1] == primitive('bool', self.types.word), 'or_panic status')
            return values[:-1]
        if u.kinds[i] == 'OrElse':
            left, right = u.role(i, 'x'), u.role(i, 'y')
            require(u.kinds[right] == 'FallbackList', 'needs an optional list')
            values = self.results(u, left)
            require(
                len(values) == len(u.ns[right]['lists']['args']) + 1
                and values[-1] == primitive('bool', self.types.word),
                'optional status type or arity',
            )
            return values[:-1]
        require(u.kinds[i] == 'Call', 'tuple needs a direct call')
        c = u.role(i, 'callee')
        require(u.kinds[c] in ('Ident', 'Selector'), 'computed callee')
        ref = u.role(c, 'field') if u.kinds[c] == 'Selector' else c
        key = u.reference(ref).resolve()
        args = [u.child(i, x) for x in u.ns[i]['lists']['args']]

        def scalar(name):
            return primitive(name, self.types.word)

        if key.startswith('thor:big::'):
            # The library contract fixes these result types independently
            # of machine width. Never infer the representation of a number.
            method = key.split('::')[1]
            integer = shape('external', 'thor:big::Integer')
            rational = shape('external', 'thor:big::Rational')
            if method in ('parse_integer', 'parse_rational') and len(args) == 1:
                require(self.infer(u, args[0]) == scalar('string'), 'number parser requires text')
                return [integer if method == 'parse_integer' else rational, scalar('bool')]
            if method == 'try_set_fraction' and len(args) == 3:
                return [shape('external', 'thor:big::Error')]
            if method == 'fraction' and len(args) == 2:
                return [rational]
            if method in ('from_integer', 'numerator', 'denominator') and len(args) == 1:
                return [integer]
            if method == 'clone' and len(args) == 1:
                number = self.infer(u, args[0])
                require(number in (integer, rational), 'unresolved number clone')
                return [number]
            if method == 'to_string' and len(args) == 1:
                return [scalar('string')]
            if (method, len(args)) in (('is_zero', 1), ('equal', 2)):
                return [scalar('bool')]
        if key == 'builtin/make' and len(args) == 2:
            ty = self.types.read(u, args[0])
            require(
                ty.body().kind == 'header'
                and ty.body().args[0] == 'slice'
                and self.infer(u, args[1]) == scalar('int'),
                'optional make requires a slice and count',
            )
            return [ty, shape('external', 'base:runtime::Allocator_Error')]
        if key in ('thor:basic::deepclone', 'thor:basic::deepfree') and len(args) == 1:
            root = self.infer(u, args[0])
            require(root.kind == 'header' and root.args[0] == 'PointerType', 'expected a graph pointer')
            status = shape('external', 'thor:basic::Deep_Error')
            return [root, status] if key.endswith('::deepclone') else [status]
        if key == 'thor:basic::sorted':
            require(len(args) == 1, 'sorted comparator must be checked')
            value = self.infer(u, args[0]).body()
            require(value.kind == 'header' and value.args[0] == 'slice', 'sorted requires a slice')
            return [shape('header', 'slice', 2, value.args[2])]
        if key in {'thor:basic::_' + name for name in ('int', 'uint', 'i32', 'i64', 'u64', 'bool', 'f64')}:
            require(len(args) == 1 and self.infer(u, args[0]) == scalar('string'), 'expected one string')
            return [scalar(key.split('::_')[1]), scalar('bool')]
        if key == 'core:time::now' and not args:
            return [shape('external', 'core:time::Time')]
        if key == 'core:time::since' and len(args) == 1:
            require(self.infer(u, args[0]) == shape('external', 'core:time::Time'), 'since expects Time')
            return [shape('external', 'core:time::Duration')]
        if key == 'core:time::duration_seconds' and len(args) == 1:
            require(self.infer(u, args[0]) == shape('external', 'core:time::Duration'),
                    'duration_seconds expects Duration')
            return [scalar('f64')]
        if key == 'core:sys/info::cpu_core_count' and not args:
            return [scalar('int'), scalar('int'), scalar('bool')]
        if key == 'core:os::read' and len(args) == 2:
            return [scalar('int'), shape('external', 'core:os::Error')]
        if key == 'core:os::read_entire_file' and len(args) == 2:
            require(self.infer(u, args[0]) == scalar('string'), 'file path overload')
            return [shape('header', 'slice', 2, scalar('byte')), shape('external', 'core:os::Error')]
        if key == 'thor:app::resource_path' and len(args) == 1:
            return [scalar('string')]
        if key in ('core:slice::clone', 'thor:pure::clone') and len(args) == 1:
            src = self.infer(u, args[0]).body()
            require(src.kind == 'header' and src.args[0] == 'slice', 'clone requires a slice')
            return [src]
        candidate, _ = self.dispatch(u, i).selected()
        return [t for _, t in candidate.results.fields()]

    def result_query(self, u, default, params):
        # A type witness identifies a signature. It must never run the callback.
        require(default is not None and u.kinds[default] == 'Call', 'missing dependent type default')
        n = u.ns[default]
        callee = u.role(default, 'callee')
        require(
            u.kinds[callee] == 'Selector'
            and u.reference(u.role(callee, 'field')).resolve() == 'thor:intrinsics::result_type_of'
            and len(n['lists']['args']) == 1,
            'unknown type query',
        )
        inner = u.child(default, n['lists']['args'][0])
        require(u.kinds[inner] == 'Call', 'expected a callback type witness')
        receiver = u.role(inner, 'callee')
        require(u.kinds[receiver] == 'Ident', 'unresolved callback receiver')
        key = u.use(receiver).resolve()
        candidates = [i for i, p in enumerate(params) if p.name == u.ns[receiver]['name']]
        require(len(candidates) == 1 and key in u.binder.values(), 'not a callback parameter')
        inputs = []
        for arg in u.ns[inner]['lists']['args']:
            component = u.child(inner, arg)
            spread = u.kinds[component] == 'Unary' and u.ns[component]['op'] == '**'
            if spread:
                component = u.role(component, 'expr')
            require(
                u.kinds[component] == 'Compound' and not u.ns[component]['lists']['elems'],
                'type witness needs an empty literal',
            )
            inputs.append((spread, self.types.read(u, u.role(component, 'type'))))
        return candidates[0], tuple(inputs)

    def signature(self, u, index, key):
        filters = []
        for span_ in u.ns[index]['lists']['where']:
            test = u.child(index, span_)
            require(
                test is not None and u.kinds[test] == 'Binary' and u.ns[test]['op'] in ('in', 'not_in'),
                'unreviewed procedure condition',
            )
            ident, values = u.role(test, 'left'), u.role(test, 'right')
            require(
                u.kinds[ident] == 'Ident'
                and u.kinds[values] == 'Compound'
                and u.role(values, 'type') is None,
                'type membership needs a list',
            )
            ty = self.types.read(u, ident)
            options = tuple(
                self.types.read(u, u.child(values, pos)).subst({}) for pos in u.ns[values]['lists']['elems']
            )
            require(
                ty.kind == 'variable' and options and all(closed(x) for x in options),
                'unresolved type membership',
            )
            filters.append((ty.args[0], u.ns[test]['op'] == 'not_in', options))
        sig = u.role(index, 'type')
        require(sig is not None, 'missing procedure type')
        params = []
        constraints = []
        queries = []
        nodes = u.role(sig, 'params')
        for f in u.children.get(nodes, ()):
            if u.kinds[f] == 'Comment':
                continue
            n = u.ns[f]
            require(n['kind'] == 'Field' and not n.get('by_ptr'), 'parameter mode')
            typ = u.role(f, 'type')
            default = u.role(f, 'default')
            fallback = None
            if default is not None:
                tokens = u.t.between(*span(u.ns[default]))
                fallback = ' '.join(t.text for t in tokens)
                if n['automatic']:
                    require(
                        self.types.metadata(u, default) and not n['variadic'], 'unknown automatic parameter'
                    )
                    fallback = ':> ' + fallback
            if typ is not None:
                if n['variadic']:
                    typ = u.role(typ, 'expr')
                ty = self.types.read(u, typ).subst({})
            else:
                ty = self.infer(u, default)
            for pos in n['lists']['names'] or [None]:
                name = u.t.spelling(pos) if pos and u.child(f, pos) not in u.t.synthetic else ''
                if name.startswith('$') and typ is not None and u.kinds[typ] != 'TypeidType':
                    require(
                        ty in (primitive('int', self.types.word), primitive('string', self.types.word)),
                        'unsupported constant parameter',
                    )
                    params.append(Parameter(''.join(name.split()), ty, fallback, n['variadic']))
                    continue
                if name.startswith('$'):
                    require(typ is not None and u.kinds[typ] == 'TypeidType', 'non-type formal parameter')
                    binder = self.types.read(u, u.child(f, pos))
                    queries.append((binder.args[0], *self.result_query(u, default, params)))
                    continue
                if typ is not None and u.kinds[typ] == 'PolyType':
                    constraint = u.role(typ, 'specialization')
                    if constraint is not None:
                        constraints.append((len(params), self.types.read(u, constraint)))
                params.append(Parameter(''.join(name.split()), ty, fallback, n['variadic']))
        results = fields(self.types.field_types(u, u.role(sig, 'results'))).subst({})
        return Signature(
            key, tuple(params), results, tuple(constraints), tuple(queries), filters=tuple(filters)
        )

    def candidates(self, key, seen=frozenset(), bindings=None):
        require(key not in seen, 'recursive procedure alias')
        u, owner, value = self.value(key)
        # A parameter with a procedure default is a runtime callback.
        # An explicit argument may replace that default at any invocation.
        if value is not None and u.kinds[owner] == 'Declaration' and not u.ns[owner]['mutable']:
            if u.kinds[value] == 'Procedure':
                return [self.signature(u, value, key)]
            if u.kinds[value] == 'ProcedureGroup':
                all_candidates = []
                for pos in u.ns[value]['lists']['args']:
                    item = u.child(value, pos)
                    require(u.kinds[item] == 'Ident', 'computed overload group')
                    all_candidates += self.candidates(u.use(item).resolve(), seen | {key})
                return all_candidates
            if u.kinds[value] == 'Ident':
                return self.candidates(u.use(value).resolve(), seen | {key})
        # A dynamic callback is identified by its binding and full signature,
        # never by guessing a particular runtime procedure.
        typ = u.role(owner, 'type')
        projected = self.component(key, u, owner, value)
        t = projected or (self.types.read(u, typ).subst({}) if typ is not None else self.infer(u, value))
        if bindings:
            t = t.subst(bindings)
        require(t.kind == 'header' and t.args[0].startswith(('fn/', 'proc/')), 'no callback type')
        parts = dict(t.args[2].fields())
        params = tuple(Parameter(k, ty, None, False) for k, ty in parts['params'].fields())
        # Variables in a parameter's signature are bound by its enclosing
        # procedure. A callback invocation cannot re-specialize them.
        return [Signature(key, params, parts['results'], rigid=True)]

    def infer(self, u, i):
        require(i is not None, 'missing value')
        item = u.path, i
        require(item not in self.busy, 'recursive value inference')
        self.busy.add(item)
        try:
            return self.expression(u, i).subst({})
        finally:
            self.busy.remove(item)

    def range_type(self, u, node, ordinal):
        explicit = u.role(node, 'value_type' if ordinal == 0 else 'index_type')
        if explicit is not None:
            return self.types.read(u, explicit)
        expr = u.role(node, 'expr')
        require(expr is not None, 'range iterator type')
        if u.kinds[expr] == 'Binary' and u.ns[expr]['op'] in ('..', '..<', '..='):
            left = self.infer(u, u.role(expr, 'left'))
            right = self.infer(u, u.role(expr, 'right'))
            require(left == right, 'mixed range endpoint types')
            return left if not ordinal else primitive('int', self.types.word)
        if u.kinds[expr] == 'Call':
            callee = u.role(expr, 'callee')
            if u.kinds[callee] == 'Selector' and u.reference(u.role(callee, 'field')).resolve() == 'core:strings::fields_iterator':
                args = u.ns[expr]['lists']['args']
                require(len(args) == 1 and not ordinal, 'expected one string iterator argument and value')
                arg = u.child(expr, args[0])
                string = primitive('string', self.types.word)
                require(self.infer(u, arg) == shape('header', 'PointerType', 1, string),
                        'field iterator needs a pointer to string')
                return string
        seq = self.infer(u, expr).body()
        if seq.kind == 'header' and seq.args[0] == 'map':
            # Map iteration binds key then value, never a synthetic int index.
            require(ordinal in (0, 1), 'unexpected map iteration output')
            fields = list(seq.args[2].fields())
            require([k for k, _ in fields] == ['key', 'value'], 'incomplete map layout')
            return fields[ordinal][1]
        if seq.kind == 'indexed':
            return seq.args[1] if not ordinal else seq.args[0]
        if seq.kind in ('fixed', 'inlineBuffer'):
            element = seq.args[1]
        elif seq.kind == 'header' and seq.args[0] in ('slice', 'DynamicArrayType'):
            element = seq.args[2]
        else:
            raise Outside('range needs collection element type')
        return element if not ordinal else primitive('int', self.types.word)

    def projected(self, key):
        root, path = self.work.projections[key]
        u, node, value = self.value(root)
        explicit = u.role(node, 'type')
        ty = self.types.read(u, explicit) if explicit is not None else self.infer(u, value)
        ty = self.types.receiver(ty)
        choices = self.types.member(ty, path[-1])
        require(len(choices) == 1 and tuple(choices[0][0]) == path, 'unproved promoted field path')
        return ty, path, choices[0][1]

    def enum_receiver(self, u, i):
        if u.kinds[i] != 'Ident':
            return None
        key = u.use(i).resolve()
        return self.types.domain(u, i) if key in self.work.definitions else None

    def expected_enum(self, u, i):
        p = u.ns[i]['parent']
        k = u.kinds[p]
        if k == 'Index' and u.role(p, 'index') == i:
            ty = self.infer(u, u.role(p, 'expr')).body()
            require(ty.kind == 'indexed', 'index has no enum domain')
            return ty.args[0]
        if k == 'FieldValue' and u.role(p, 'field') == i:
            literal = u.ns[p]['parent']
            require(u.kinds[literal] == 'Compound', 'expected indexed initializer')
            node = u.role(literal, 'type')
            require(node is not None, 'need explicit enum array type')
            ty = self.types.read(u, node).body()
            require(ty.kind == 'indexed', 'initializer has no enum domain')
            return ty.args[0]
        label = None
        if k == 'FieldValue':
            label = u.t.spelling(u.ns[p]['roles']['field'])
            i, p = p, u.ns[p]['parent']
        require(u.kinds[p] == 'Call', 'expected an enum argument')
        c = u.role(p, 'callee')
        require(u.kinds[c] in ('Ident', 'Selector'), 'indirect enum argument')
        ref = u.role(c, 'field') if u.kinds[c] == 'Selector' else c
        group = self.candidates(u.reference(ref).resolve())
        require(len(group) == 1, 'ambiguous contextual enum argument')
        params = group[0].params
        if label:
            choices = [x for x in params if x.name == label]
        else:
            pos = next((j for j, v in enumerate(u.ns[p]['lists']['args']) if u.child(p, v) == i), None)
            require(pos is not None, 'argument outside call')
            choices = params[pos : pos + 1]
        require(len(choices) == 1 and choices[0].ty.body().kind == 'enumeration', 'expected enum parameter')
        return choices[0].ty

    def collection_type(self, u, i):
        # Preserve a collection's nominal binder everywhere except the
        # operation inspecting its representation. Instance.valid checks
        # that the actual argument instantiates the supplied constraint.
        return self.constraint(self.infer(u, i))

    def constraint(self, t):
        t = t.body()
        if t.kind == 'header' and t.args[0] == 'variadic':
            return shape('header', 'slice', 2, t.args[2])
        if t.kind == 'variable':
            unit, owner, _ = self.value(t.args[0])
            if unit.kinds[owner] == 'PolyType':
                constraint = unit.role(owner, 'specialization')
                if constraint is not None:
                    return self.types.read(unit, constraint).body()
        return t

    def expression(self, u, i):
        meta = self.types.metadata(u, i)
        if meta:
            return meta[0]
        n = u.ns[i]
        k = u.kinds[i]
        if k == 'Ident':
            key = u.use(i).resolve()
            if key in self.work.projections:
                return self.projected(key)[2]
            if key in ('builtin/true', 'builtin/false'):
                return primitive('bool', self.types.word)
            unit, owner, v = self.value(key)
            if unit.kinds[owner] == 'PolyType':
                # A length parameter is a value in expressions. Keep the
                # original parameter identity in type and dispatch witnesses.
                parent = unit.ns[owner]['parent']
                if unit.kinds[parent] == 'ArrayType' and unit.role(parent, 'len') == owner:
                    return primitive('int', self.types.word)
                return self.types.read(unit, owner)
            if unit.kinds[owner] == 'Range':
                return self.range_type(unit, owner, self.work.definitions[key].ordinal)
            projected = self.component(key, unit, owner, v)
            if projected is not None:
                return projected
            typ = unit.role(owner, 'type')
            result = self.types.read(unit, typ) if typ is not None else self.infer(unit, v)
            if key in self.erased:
                require(
                    result.kind == 'header' and result.args[0].startswith('proc/'), 'expected a lowered fn'
                )
                result = shape('header', 'fn/' + result.args[0][5:], *result.args[1:])
            return result
        if k == 'Unary' and n['op'] == '&' and u.kinds[u.role(i, 'expr')] == 'Ident':
            return shape('header', 'PointerType', 1, self.infer(u, u.role(i, 'expr')))
        if k == 'Unary' and n['op'] in ('+', '-'):
            value = self.infer(u, u.role(i, 'expr'))
            require(value.kind == 'atom' and value.args[0] in ('int', 'f64'), 'unary numeric expression')
            return value
        if k == 'CompileSwitchExpr':
            # The frontend stores result expressions before the selector,
            # then the case patterns. A comparison contributes a bound,
            # never a result type. Identify the split by its exact span.
            positions = n['lists']['args']
            selector = n['roles']['selector']
            require(positions.count(selector) == 1, 'expected a unique switch selector')
            at = positions.index(selector)
            integer_type = primitive('int', self.types.word)
            for pos in positions[at:]:
                j = u.child(i, pos)
                if u.kinds[j] == 'CaseComparison':
                    j = u.role(j, 'expr')
                require(self.infer(u, j) == integer_type, 'need integer switch bounds')
            results = [self.infer(u, u.child(i, pos)) for pos in positions[:at]]
            require(results and results[0] in (integer_type, primitive('string', self.types.word))
                    and all(a == results[0] for a in results), 'need matching switch result types')
            return results[0]
        if k == 'Interpolation':
            return primitive('string', self.types.word)
        if k == 'Comprehension':
            exits = [j for j in u.t.descendant_indices(i) if u.kinds[j] == 'Return']
            require(
                len(exits) == 1
                and len(u.ns[exits[0]]['lists']['values']) == 1
                and u.t.starts[n['start']].text == '[',
                'needs a single slice builder result',
            )
            element = u.child(exits[0], u.ns[exits[0]]['lists']['values'][0])
            return shape('header', 'slice', 2, self.infer(u, element))
        if k == 'ImplicitSelector':
            return self.expected_enum(u, i)
        if k == 'Selector':
            enum = self.enum_receiver(u, u.role(i, 'expr'))
            if enum is not None:
                member = u.ns[u.role(i, 'field')]['name']
                require(member in dict(enum.body().args[1].fields()), 'unknown enum member')
                return enum
            ty = self.infer(u, u.role(i, 'expr'))
            field = u.ns[u.role(i, 'field')]['name']
            choices = self.types.member(ty, field)
            require(len(choices) == 1, 'expected a unique record field')
            return choices[0][1]
        if k == 'Literal':
            # The default type of a decimal binding. Do not invent a
            # contextual type for a literal at an overloaded call.
            parent = n['parent']
            if u.kinds[parent] == 'Unary' and u.ns[parent]['op'] in ('+', '-'):
                parent = u.ns[parent]['parent']
            if u.kinds[parent] == 'Declaration' and u.role(parent, 'type') is None and (
                    re.fullmatch(r'[0-9]+\.[0-9]+', u.t.spelling(span(n)))):
                return primitive('f64', self.types.word)
            return self.types.literal(u, i)
        if k == 'Compound' and u.role(i, 'type') is None:
            elems = n['lists']['elems']
            require(elems and u.t.starts[n['start']].text == '[', 'contextual layout')
            items = [self.infer(u, u.child(i, x)) for x in elems]
            require(all(x == items[0] for x in items), 'mixed array needs conversion')
            return shape('fixed', len(items), items[0])
        if k == 'Compound':
            ty = u.role(i, 'type')
            if u.kinds[ty] == 'ArrayType' and (length := u.role(ty, 'len')) is not None:
                if u.t.spelling(span(u.ns[length])) == '?':
                    # A keyed initializer can have gaps. Its written element
                    # count would not establish its index domain.
                    elems = [u.child(i, e) for e in n['lists']['elems']]
                    require(elems and all(e is not None and u.kinds[e] != 'FieldValue' for e in elems),
                            'inferred array needs positional elements')
                    return shape('fixed', len(elems), self.types.element(u, ty))
        if k in ('Compound', 'Cast', 'Procedure'):
            return self.types.read(u, u.role(i, 'type'))
        if k in ('Paren', 'Runtime', 'Run'):
            return self.infer(u, u.role(i, 'expr'))
        if k == 'Ternary':
            left, right = (self.infer(u, u.role(i, branch)) for branch in ('x', 'y'))
            require(left == right and left.kind == 'atom', 'conditional needs one scalar type')
            return left
        if k == 'WhenExpr':
            cond = u.role(i, 'cond')
            require(u.kinds[cond] == 'Ident', 'need a constant condition')
            case = u.use(cond).resolve()
            require(case in ('builtin/true', 'builtin/false'), 'need a known constant condition')
            return self.infer(u, u.role(i, 'x' if case == 'builtin/true' else 'y'))
        if k == 'Index':
            t = self.collection_type(u, u.role(i, 'expr'))
            idx = self.infer(u, u.role(i, 'index'))
            if t.kind == 'indexed':
                require(idx.subst({}) == t.args[0].subst({}), 'wrong enum index type')
                return t.args[1]
            idx = idx.body()
            if idx != primitive('int', self.types.word):
                site = u.location(u.role(i, 'index'))
                raise Outside(f'{site} the verifier requires a checked integer subscript of native type int here')
            if t.kind in ('fixed', 'inlineBuffer', 'sized', 'computed'):
                return t.args[1]
            require(t.kind == 'header' and t.args[0] in ('DynamicArrayType', 'slice'), 'index receiver type')
            return t.args[2]
        if k == 'Slice':
            t = self.collection_type(u, u.role(i, 'expr'))
            if t.kind in ('fixed', 'inlineBuffer', 'indexed', 'sized', 'computed'):
                return shape('header', 'slice', 2, t.args[1])
            require(t.kind == 'header' and t.args[0] in ('DynamicArrayType', 'slice'), 'slice receiver type')
            return shape('header', 'slice', 2, t.args[2])
        if k == 'Call':
            j = u.role(i, 'callee')
            if u.kinds[j] == 'Directive' and u.is_config(j):
                args = n['lists']['args']
                require(len(args) == 2, 'expected configuration default')
                return self.infer(u, u.child(i, args[1]))
            if u.kinds[j] == 'Ident':
                key = u.use(j).resolve()
                if self.types.constructor(key):
                    return self.types.read(u, i)
                if not key.startswith('builtin/') and (converted := self.conversion(u, i, key)):
                    return converted
                if key in ('builtin/abs', 'builtin/pop'):
                    args = n['lists']['args']
                    require(len(args) == 1, 'expected a single builtin argument')
                    arg = self.infer(u, u.child(i, args[0]))
                    ty = arg.body()
                    if key == 'builtin/abs':
                        require(integer(ty) or ty.kind == 'atom' and ty.args[0] in ('f32','f64'),
                                'absolute value needs a real scalar')
                        return arg
                    require(ty.kind == 'header' and ty.args[0] == 'PointerType', 'pop needs an array pointer')
                    seq = ty.args[2].body()
                    require(seq.kind == 'inlineBuffer', 'pop needs a fixed-capacity array')
                    return seq.args[1]
                if key in ('builtin/len', 'builtin/cap'):
                    (pos,) = n['lists']['args'] if len(n['lists']['args']) == 1 else (None,)
                    require(pos is not None, 'length argument count')
                    ty = self.collection_type(u, u.child(i, pos))
                    require(
                        ty.kind in ('fixed', 'indexed', 'inlineBuffer')
                        or (ty.kind == 'header' and ty.args[0] in ('DynamicArrayType', 'slice', 'string')),
                        'length requires a collection',
                    )
                    return primitive('int', self.types.word)
                if key == 'builtin/make' and n['lists']['args']:
                    return self.types.read(u, u.child(i, n['lists']['args'][0]))
                if key.startswith('builtin/'):
                    return primitive(key[8:], self.types.word)
            results = self.results(u, i)
            require(len(results) == 1, 'multiple call results')
            return results[0]
        if k == 'Binary':
            lhs = self.infer(u, u.role(i, 'left'))
            rhs = self.infer(u, u.role(i, 'right'))
            string = primitive('string', self.types.word)
            if lhs == rhs and lhs.body().kind == 'structureOf' and n['op'] in ('+', '-', '*'):
                return lhs
            if n['op'] == '**' and lhs != rhs:
                for role, ty in (('left', rhs), ('right', lhs)):
                    ref = u.role(i, role)
                    if u.kinds[ref] == 'Literal':
                        text = u.t.spelling(span(u.ns[ref]))
                        if text.isascii() and text.isdecimal() and len(text) <= 39 and fits(int(text), ty):
                            return ty
            if n['op'] == '*' and string in (lhs, rhs) and primitive('int', self.types.word) in (lhs, rhs):
                return string
            require(
                lhs == rhs
                and (
                    lhs.kind == 'atom' or lhs == string and n['op'] in ('+', '==', '!=', '<', '>', '<=', '>=')
                ),
                'binary operands need coercion',
            )
            if n['op'] in ('==', '!=', '<', '>', '<=', '>='):
                return primitive('bool', self.types.word)
            return lhs
        raise Outside(f'needs contextual expression type at byte {n["start"]}')

    def conversion(self, u, i, key):
        # An immutable declaration may name a scalar type. Never confuse
        # a procedure alias or a callback variable with a cast.
        ty = self.types.scalar(key)
        if ty is None:
            return None
        args = u.ns[i]['lists']['args']
        require(len(args) == 1 and 'ellipsis' not in u.ns[i]['roles'], 'scalar conversion arity')
        value = self.infer(u, u.child(i, args[0]))
        require(integer(value.body()) and integer(ty.body()), 'expected integral conversion')
        return ty

    def instances(self, key):
        """A type parameter used as a callback must have concrete witnesses
        at every direct use of the enclosing procedure. No escaping aliases.
        """
        unit, owner, _ = self.value(key)
        if unit.kinds[owner] != 'Field':
            return [{}]
        typ = unit.role(owner, 'type')
        if typ is None or unit.kinds[typ] != 'PolyType':
            return [{}]
        root = unit.ancestor(owner, {'Procedure'})
        require(root in unit.container, 'unbound generic call')
        proc = unit.container[root]
        signature = self.signature(unit, root, proc)
        uses = []
        for other in self.work.units.values():
            for node, ref in other.references.items():
                if ref.resolve() != proc:
                    continue
                parent = other.ns[node]['parent']
                require(
                    other.kinds[parent] == 'Call' and other.role(parent, 'callee') == node,
                    'generic procedure escaped direct calls',
                )
                specialized, _ = self.dispatch(other, parent).selected()
                require(specialized.key == proc, 'generic procedure resolved elsewhere')
                env = {}
                for formal, actual in zip(signature.params, specialized.params, strict=True):
                    unify(formal.ty, actual.ty, env)
                unify(signature.results, specialized.results, env)
                if env not in uses:
                    uses.append(env)
        require(uses, 'missing generic call witnesses')
        return uses

    def dispatch(self, u, i, bindings=None):
        n = u.ns[i]
        c = u.role(i, 'callee')
        require(c is not None and u.kinds[c] in ('Ident', 'Selector'), 'indirect callee')
        ref = u.role(c, 'field') if u.kinds[c] == 'Selector' else c
        key = u.reference(ref).resolve()
        group = self.candidates(key, bindings=bindings)
        args = []
        generic = set()
        require('ellipsis' not in n['roles'], 'spread needs an argument list witness')
        for pos in n['lists']['args']:
            j = u.child(i, pos)
            label = None
            if u.kinds[j] == 'Unary' and u.ns[j]['op'] == '**':
                receiver = self.infer(u, u.role(j, 'expr')).subst(bindings or {})
                args.extend(Argument(None, t) for t in unpack(receiver))
                continue
            if u.kinds[j] == 'FieldValue':
                label = u.t.spelling(u.ns[j]['roles']['field'])
                j = u.role(j, 'value')
            literal = None
            if u.kinds[j] == 'Literal' or u.kinds[j] == 'Unary' and u.ns[j]['op'] in ('+', '-'):
                raw = ''.join(t.text for t in u.t.between(*span(u.ns[j])))
                if re.fullmatch(r'[+-]?(0|[1-9][0-9]{0,38})', raw):
                    literal = int(raw)
                elif len(group) > 1:
                    raise Outside('overloaded literal needs contextual ranking')
            ty = self.infer(u, j).subst(bindings or {})
            if ty.kind == 'header' and ty.args[0].startswith(('fn/', 'proc/')) and not closed(ty):
                # A captured enclosing type on a runtime callback is rigid.
                # Only a genuine procedure declaration can be re-specialized.
                if u.kinds[j] == 'Ident':
                    source, owner, value = self.value(u.use(j).resolve())
                    if value is not None and source.kinds[value] == 'Procedure':
                        decl = self.signature(source, value, u.use(j).resolve())
                        require(
                            not decl.filters
                            and not decl.queries
                            and not decl.constraints
                            and not source.ns[owner]['mutable'],
                            'constrained callback',
                        )
                        generic.add(len(args))
            args.append(Argument(label, ty, literal))
        # Keep exact dispatch for the single-candidate and no-conversion
        # cases. A numeric overload must have a known scalar representation
        # at every supplied position, including all rejected candidates.
        ranking = any(a.literal is not None for a in args) and (
            len(group) > 1 or any(integer(p.ty) and p.ty.args[0] != 'int' for g in group for p in g.params)
        )
        filters = tuple(s.filters for s in group) if any(s.filters for s in group) else ()
        # With type predicates we can prove a unique exact winner without
        # ordering conversions. Require exact routing after applying guards.
        ranking |= (
            not filters and len(group) > 1 and any(any(not closed(p.ty) for p in g.params) for g in group)
        )
        if not ranking:
            args = [replace(a, literal=None) for a in args]
        actuals = self.specialize_actuals(group, args, generic)
        require(group, 'no candidates')
        candidates, templates = zip(*(sig.specialize(args) for sig in group))
        costs = []
        if ranking:
            require(
                not generic and all(integer(a.ty) for a in args),
                'numeric overload requires integer arguments',
            )
            for sig, (c, slots) in zip(group, candidates, strict=True):
                require(
                    not sig.queries
                    and len(c.params) == len(args)
                    and all(
                        not p.variadic and p.fallback is None and not p.name.startswith('$') and integer(p.ty)
                        for p in c.params
                    ),
                    'overload needs a reviewed scalar conversion',
                )
                # Odin subtracts squared distances for equal-arity calls.
                # The only tie-breakers admitted are the two type-generic penalties.
                cost = 0 if all(closed(p.ty) for p in sig.params) else (1 if sig.constraints else 2)
                if slots is not None:
                    for p, slot in zip(c.params, slots, strict=True):
                        a = args[slot[0]]
                        if a.literal is not None:
                            cost += 1 if p.ty == a.ty else 4
                costs.append(cost)
        require(not (ranking and filters), 'type filter on a coercion-ranked overload')
        return Dispatch(tuple(args), candidates, templates, actuals, tuple(costs), filters)

    @staticmethod
    def specialize_actuals(group, args, generic):
        originals = list(args)
        bindings = [{} for _ in args]
        if generic:
            require(
                len(group) == 1 and not group[0].rigid, 'generic callback needs an exact expected signature'
            )
            formal = group[0].params
            by_name = {p.name: i for i, p in enumerate(formal) if p.name}
            slots = []
            inferred = {}
            for i, a in enumerate(args):
                slot = by_name.get(a.label) if a.label else i
                require(
                    slot is not None and slot < len(formal) and not formal[slot].variadic,
                    'generic callback needs a fixed formal',
                )
                p = formal[slot]
                slots.append(slot)
                if i not in generic:
                    unify(p.ty, a.ty, inferred)
            for i in sorted(generic):
                expected = formal[slots[i]].ty.subst(inferred)
                # A dependent result query fixes the callback's inputs,
                # including the field order of each expanded record. It
                # cannot supply a missing binder from the result itself.
                if not closed(expected):
                    witnesses = [ws for _, j, ws in group[0].queries if j == slots[i]]
                    require(witnesses, 'unresolved callback context')
                    pattern = args[i].ty
                    params = dict(pattern.args[2].fields())['params']
                    for ws in witnesses:
                        actual = tuple(
                            t
                            for spread, x in ws
                            for t in (unpack(x.subst(inferred)) if spread else [x.subst(inferred)])
                        )
                        ps = list(params.fields())
                        require(
                            len(ps) == len(actual) and all(closed(t) for t in actual),
                            'unresolved callback input type',
                        )
                        for (_, t), v in zip(ps, actual, strict=True):
                            unify(t, v, bindings[i])
                            require(t.subst(bindings[i]) == v, 'incompatible generic callback input')
                    expected = pattern.subst(bindings[i])
                require(closed(expected), 'unresolved callback context')
                unify(args[i].ty, expected, bindings[i])
                ty = args[i].ty.subst(bindings[i])
                require(closed(ty) and accepts(expected, ty), 'incompatible generic callback')
                args[i] = replace(args[i], ty=ty)

        def witness(a, env):
            values = array(f'({quote(k)}, {v.lean()})' for k, v in sorted(env.items()))
            return f'⟨{a.ty.lean()}, {values}⟩'

        return tuple(witness(a, env) for a, env in zip(originals, bindings, strict=True))
