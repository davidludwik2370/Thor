"""Translate lexical paths to the permission graph checked by ThorAccess.

Graph edges point in the direction a restriction travels. A value copy
gets a fresh slot. Only its reference-bearing contents share permissions.
The graph intentionally merges all calls to a routine. A conflicting
overapproximation leaves a proof obligation rather than certifying a write.
"""

from collections import defaultdict

if __package__:
    from .translation_program import quote
    from .translation_names import array
    from .translation_sites import Outside, require
else:
    from translation_program import quote
    from translation_names import array
    from translation_sites import Outside, require


def carries(t):
    t = t.body()
    if t.kind == 'variable':
        # Without a concrete specialization an element may itself contain
        # references. Retain provenance through all such copies.
        return True
    if t.kind == 'structureOf':
        return any(carries(x) for _, x in t.args[0].fields())
    if t.kind == 'tagged':
        return any(carries(x) for _, x in t.args[0].fields())
    if t.kind in ('fixed', 'inlineBuffer', 'indexed'):
        return carries(t.args[1])
    if t.kind == 'header':
        return t.args[0] != 'string' and not t.args[0].startswith(('proc/', 'fn/'))
    require(
        t.kind in ('atom', 'enumeration', 'reference', 'external', 'bits'), 'unresolved payload permission'
    )
    return t.kind == 'reference'


def callee(u, i):
    c = u.role(i, 'callee')
    if u.kinds[c] == 'Selector':
        c = u.role(c, 'field')
    require(c in u.references, 'unknown callee effects')
    return u.references[c].resolve()


def items(u, i, k):
    result = [u.child(i, pos) for pos in u.ns[i]['lists'][k]]
    require(None not in result, 'missing operand for permission check')
    return result


def marker_positions(u):
    code = u.t.code
    pairs = {}
    for j in range(len(code) - 1):
        if code[j].text == '#' and code[j + 1].text in ('mut', 'ro'):
            require(j + 2 < len(code), 'missing permission subject')
            pairs[code[j + 2].start] = code[j + 1].text
    return pairs


class Permissions:
    def __init__(self, side):
        self.side = side
        self.roots = set()
        self.edges = set()
        self.demands = set()
        self.parameters = {}
        self.outputs = {}

    def pass_to(self, origins, target):
        self.edges.update((x, target) for x in origins)

    def seed(self, u):
        marked = marker_positions(u)
        for j, key in u.binder.items():
            decl = self.side.ws.definitions[key].owner
            n = u.ns[decl]
            if n['kind'] == 'Declaration' and n['immutable']:
                self.roots.update((key, key + '/slot'))
            if n['kind'] != 'Field':
                continue
            if n['automatic']:
                self.roots.update((key, key + '/slot'))
            mode = marked.pop(u.ns[j]['start'], None)
            if mode:
                f = n['parent']
                p = u.ns[f]['parent']
                ty = self.side.calls.constraint(self.side.binding_type(key))
                require(
                    u.kinds[p] == 'ProcedureType'
                    and u.role(p, 'params') == f
                    and u.kinds[u.ns[p]['parent']] == 'Procedure'
                    and ty.kind == 'header'
                    and ty.args[0] == 'slice',
                    'slice marker needs a direct slice parameter',
                )
                (self.roots if mode == 'ro' else self.demands).add(key)
        require(not marked, 'unbound permission marker')
        for i, k in enumerate(u.kinds):
            if k != 'Procedure' or i not in u.container:
                continue
            sig = u.role(i, 'type')
            params = u.role(sig, 'params')
            self.parameters[u.container[i]] = [
                u.binder.get(j)
                for field in u.children[params]
                if u.kinds[field] == 'Field'
                for j in items(u, field, 'names')
            ]
            results = u.role(sig, 'results')
            self.outputs[u.container[i]] = [t for _, t in self.side.types.field_types(u, results)]

    def origins(self, u, i, ordinal=0):
        k = u.kinds[i]
        if k == 'Unary' and u.ns[i]['op'] == '&':
            target = u.role(i, 'expr')
            require(u.kinds[target] == 'Ident' and not carries(self.side.calls.infer(u, target)),
                    'address needs a direct value without nested references')
            root = u.use(target).resolve()
            require(root not in u.work.projections, 'address needs a direct binding')
            return {root + '/slot'}
        if k == 'Ident':
            key = u.use(i).resolve()
            return set() if key == 'builtin/nil' else {u.work.projections.get(key, (key,))[0]}
        if k in ('Paren', 'OrPanic', 'Slice', 'Index', 'Selector', 'Runtime', 'Run'):
            return self.origins(u, u.role(i, 'expr'), ordinal)
        if k == 'FieldValue':
            return self.origins(u, u.role(i, 'value'), ordinal)
        if k == 'Compound':
            return set().union(*(self.origins(u, j) for j in items(u, i, 'elems')))
        if k == 'Literal':
            return set()
        if k == 'WhenExpr':
            c = u.role(i, 'cond')
            require(
                u.kinds[c] == 'Ident' and u.use(c).resolve() in ('builtin/true', 'builtin/false'),
                'unproved conditional selection',
            )
            return self.origins(u, u.role(i, 'x' if u.use(c).resolve() == 'builtin/true' else 'y'), ordinal)
        if k == 'Call':
            key = callee(u, i)
            if key == 'builtin/make':
                return set()
            if key in ('core:slice::clone', 'thor:pure::clone', 'thor:basic::sorted'):
                ty = self.side.calls.infer(u, i).body()
                require(
                    ty.kind == 'header' and ty.args[0] == 'slice' and not carries(ty.args[2]),
                    'shallow clone needs element paths',
                )
                return set()
            choice, _ = self.side.calls.dispatch(u, i).selected()
            require(
                choice.key in self.outputs and ordinal < len(self.outputs[choice.key]),
                'unknown borrowed result',
            )
            return {f'{choice.key}/result/{ordinal}'}
        if k == 'Comprehension':
            ty = self.side.calls.infer(u, i).body()
            require(
                ty.kind == 'header' and ty.args[0] == 'slice' and not carries(ty.args[2]),
                'reference-bearing comprehension',
            )
            return set()
        raise Outside(f'unsupported permission source {k} at byte {u.ns[i]["start"]}')

    def call(self, u, i):
        key = callee(u, i)
        args = items(u, i, 'args')
        if self.side.types.constructor(key):
            self.side.types.read(u, i)
            return
        if key == 'thor:basic::print':
            # No permission edge for scalar payloads or string values.
            # References and custom renderers still require a separate proof.
            for arg in args:
                if u.kinds[arg] == 'FieldValue':
                    label = u.ns[u.role(arg, 'field')]['name']
                    require(label in ('sep', 'end'), 'unknown print option')
                    arg = u.role(arg, 'value')
                    option = self.side.calls.infer(u, arg).body()
                    require(option.kind == 'header' and option.args[0] == 'string', 'expected text option')
                    continue
                ty = self.side.calls.infer(u, arg).body()
                require(ty.kind == 'atom' or (ty.kind == 'header' and ty.args[0] == 'string'),
                        'print needs a payload effect for non-scalar arguments')
            return
        if key in ('builtin/clear', 'builtin/pop', 'builtin/append', 'core:math/rand::shuffle') and args:
            # An inline buffer is a value. A pointer to it or a view of its
            # elements can still mutate the original, including a #ro input.
            dest = args[0]
            shuffle = key == 'core:math/rand::shuffle'
            if shuffle:
                require(len(args) == 1 and u.kinds[dest] == 'Slice', 'shuffle needs a borrowed array view')
                dest = u.role(dest, 'expr')
            address = u.kinds[dest] == 'Unary' and u.ns[dest]['op'] == '&'
            if address:
                dest = u.role(dest, 'expr')
            t = self.side.calls.infer(u, dest).body()
            pointer = t.kind == 'header' and t.args[0] == 'PointerType'
            if pointer:
                t = t.args[2].body()
            if t.kind == 'inlineBuffer' or (shuffle and t.kind == 'fixed'):
                require(not carries(t.args[1]) and (shuffle or pointer or address),
                        'inline mutation needs a writable scalar element path')
                require(len(args) == (2 if key == 'builtin/append' else 1),
                        'expected a single element update')
                if pointer:
                    self.demands.update(self.origins(u, dest))
                else:
                    self.store(u, dest)
                return
            require(key == 'builtin/append', 'unresolved collection mutation')
        if key in ('builtin/copy', 'builtin/append'):
            require(args, 'missing destination')
            dest = args[0]
            if u.kinds[dest] == 'Unary' and u.ns[dest]['op'] == '&':
                dest = u.role(dest, 'expr')
            ty = self.side.calls.infer(u, dest).body()
            require(
                ty.kind == 'header'
                and ty.args[0] in ('slice', 'DynamicArrayType')
                and not carries(ty.args[2]),
                'copy requires payload path',
            )
            self.demands.update(self.origins(u, dest))
            return
        if key in (
            'core:sys/info::cpu_core_count',
            'builtin/make',
            'builtin/delete',
            'builtin/len',
            'builtin/cap',
            'builtin/assert',
            'builtin/panic',
            'core:slice::clone',
            'thor:pure::clone',
            'thor:basic::sorted',
            'core:fmt::println',
            'core:fmt::print',
            'core:fmt::printf',
        ):
            return
        if key.startswith('builtin/'):
            require(
                all(not carries(self.side.calls.infer(u, j)) for j in args), 'unknown builtin slice effect'
            )
            return
        choice, slots = self.side.calls.dispatch(u, i).selected()
        require(choice.key in self.parameters, 'unknown permission target')
        params = self.parameters[choice.key]
        require(len(params) == len(slots), 'parameter effect arity')
        for param, formal, slot in zip(params, choice.params, slots, strict=True):
            if not carries(formal.ty):
                continue
            require(param and slot, 'missing explicit slice argument')
            for pos in slot:
                self.pass_to(self.origins(u, args[pos]), param)

    def store(self, u, i):
        root = i
        shared = False
        while u.kinds[root] in ('Index', 'Selector', 'Paren'):
            parent = u.role(root, 'expr')
            if u.kinds[root] == 'Index' and self.side.calls.infer(u, parent).body().kind not in (
                'fixed',
                'indexed',
                'inlineBuffer',
            ):
                shared = True
            if u.kinds[root] == 'Selector':
                ty = self.side.calls.infer(u, parent)
                field = u.ns[u.role(root, 'field')]['name']
                choices = self.side.types.member(ty, field)
                require(len(choices) == 1, 'expected a unique member on write path')
                shared |= self.side.types.indirect(ty, choices[0][0])
            root = parent
        require(u.kinds[root] == 'Ident', 'unsupported target of write')
        if u.ns[root]['name'] == '_':
            return
        key = u.use(root).resolve()
        if key in u.work.projections:
            key, route = u.work.projections[key]
            shared |= self.side.types.indirect(self.side.binding_type(key), route)
        self.demands.add(key if shared else key + '/slot')

    def extract(self, u):
        for i, n in enumerate(u.ns):
            if i in u.t.synthetic:
                continue
            k = u.kinds[i]
            if k == 'Call':
                if not u.is_config(u.role(i, 'callee')) and not self.side.types.metadata(u, i):
                    self.call(u, i)
            elif k == 'Unary' and n['op'] == '&':
                # A mutable address grants write access even when the
                # callee does not happen to use it in this program.
                parent = n['parent']
                if u.kinds[parent] == 'Range' and i in items(u, parent, 'names'):
                    # This is a binder. The Range rule checks its source.
                    continue
                self.store(u, u.role(i, 'expr'))
            elif k == 'Assignment':
                lhs, rhs = items(u, i, 'lhs'), items(u, i, 'rhs')
                for pos, j in enumerate(lhs):
                    self.store(u, j)
                    if u.ns[j]['name'] == '_' or not carries(self.side.calls.infer(u, j)):
                        continue
                    require(len(lhs) == len(rhs), 'expanded reference write')
                    origins = self.origins(u, rhs[pos])
                    if u.kinds[j] != 'Ident':
                        # Storing a reference in accessible mutable storage
                        # may expose it through another alias. Require write
                        # access to the stored value even if that alias is
                        # never used again in this procedure.
                        self.demands.update(origins)
                        continue
                    key = u.use(j).resolve()
                    dest = u.work.projections.get(key, (key,))[0]
                    self.pass_to(origins, dest)
                    if self.side.calls.infer(u, j).body().kind in ('header', 'variable'):
                        self.demands.add(dest)
            elif k == 'Declaration' and n['mutable']:
                for j in items(u, i, 'names'):
                    if j not in u.binder:
                        continue
                    key = u.binder[j]
                    _, _, value = self.side.calls.value(key)
                    if value is None:
                        continue
                    ty = self.side.binding_type(key)
                    if not carries(ty):
                        continue
                    pos = self.side.ws.definitions[key].ordinal if len(n['lists']['values']) == 1 else 0
                    self.pass_to(self.origins(u, value, pos), key)
                    if not n['immutable'] and ty.body().kind in ('header', 'variable'):
                        self.demands.add(key)
            elif k == 'Return':
                p = u.ancestor(i, {'Procedure', 'ComprehensionBody'})
                if p in u.container and u.container[p] in self.outputs:
                    owner = u.container[p]
                    results = self.outputs[owner]
                    for j, t in enumerate(results):
                        if not carries(t):
                            continue
                        vals = items(u, i, 'values')
                        require(len(results) == len(vals), 'implicit or expanded borrowed result')
                        self.pass_to(self.origins(u, vals[j]), f'{owner}/result/{j}')
            elif k == 'Range':
                for j in items(u, i, 'names'):
                    if j in u.binder and carries(self.side.binding_type(u.binder[j])):
                        self.pass_to(self.origins(u, u.role(i, 'expr')), u.binder[j])
                head = u.t.between(n['start'], u.ns[u.role(i, 'expr')]['start'])
                if [t.text for t in head[:2]] == ['for', '&']:
                    self.demands.update(self.origins(u, u.role(i, 'expr')))

    def evidence(self):
        units = list(self.side.ws.units.values())
        if not any(
            marker_positions(u)
            or any(
                n['kind'] == 'Declaration' and n['immutable'] or n['kind'] == 'Field' and n['automatic']
                for n in u.ns
            )
            for u in units
        ):
            return []
        for u in units:
            self.seed(u)
        for u in units:
            self.extract(u)
        children = defaultdict(set)
        for x, y in self.edges:
            children[x].add(y)
        marked = set(self.roots)
        todo = list(marked)
        while todo:
            for y in children[todo.pop()]:
                if y not in marked:
                    marked.add(y)
                    todo.append(y)
        invalid = marked & self.demands
        require(not invalid, 'write permission not established for ' + ', '.join(sorted(invalid)))
        keys = lambda s: array(map(quote, sorted(s)))
        edges = array(f'({quote(a)},{quote(b)})' for a, b in sorted(self.edges))
        return [f'ThorAccess.check ⟨{keys(self.roots)},{edges},{keys(self.demands)}⟩ {keys(marked)}']
