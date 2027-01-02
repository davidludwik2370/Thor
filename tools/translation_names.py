"""Resolve names on each side from that side's scopes.

The source map is not a resolver. Every declaration gets a canonical
package key, or a containing declaration and a lexical ordinal. A local
initializer still sees the previous environment. A selected import resolves
straight to the original declaration. A qualifier must itself resolve before
it can supply a namespace.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import PurePosixPath
import posixpath

if __package__:
    from .translation_lex import line_column
    from .translation_program import quote
    from .translation_structure import span
    from .translation_sites import Outside, require, match
else:
    from translation_lex import line_column
    from translation_program import quote
    from translation_structure import span
    from translation_sites import Outside, require, match

BUILTIN = frozenset(
    """
    true false nil context typeid int uint uintptr byte rune string cstring cstring16 bool
    rawptr any complex32 complex64 complex128 quaternion64 quaternion128 quaternion256
    len cap min max clamp abs size_of align_of offset_of type_of typeid_of type_info_of
    make new new_clone delete free append reserve resize clear copy remove unordered_remove
    compress_values ordered_remove pop panic assert transmute cast
""".split()
) | {
    p + str(n) + e
    for p in ('i', 'u', 'f', 'b')
    for n in (8, 16, 32, 64, 128)
    for e in ('', 'le', 'be')
    if (p != 'f' or n in (16, 32, 64)) and (p != 'b' or n < 128 and not e) and (not e or n > 8)
}
SCOPE = frozenset(
    """
    File Procedure ProcedureType StructType UnionType EnumType BitFieldType
    Block Case Range For If Switch TypeSwitch CompileSwitch ComprehensionBody
""".split()
)


def array(xs):
    return '[' + ','.join(xs) + ']'


def member(pkg, name):
    return f'{pkg}::{name}'


@dataclass(frozen=True)
class Binding:
    name: str
    key: str
    visible: int = 0

    def lean(self):
        return f'⟨{quote(self.name)},{quote(self.key)},{self.visible}⟩'


@dataclass(frozen=True)
class Use:
    name: str
    offset: int
    levels: tuple

    def resolve(self):
        for level in self.levels:
            valid = [b for b in level if b.name == self.name and b.visible <= self.offset]
            if len(valid) > 1:
                raise Outside(f'source byte {self.offset}, ambiguous declaration {self.name!r}')
            if valid:
                return valid[0].key
        raise Outside(f'source byte {self.offset}, unknown declaration {self.name!r}')

    def lean(self):
        frames = array(array(b.lean() for b in scope) for scope in self.levels)
        return f'⟨{quote(self.name)},{self.offset},{frames}⟩'


def paired(src, dst):
    """Compare complete reference lists for name-preserving lowering regions."""
    match(len(src) == len(dst), 'changed number of resolved references')
    for a, b in zip(src, dst):
        before, after = a.resolve(), b.resolve()
        match(before == after, f'target byte {b.offset}, {before} became {after}')
    return f'checks {array(u.lean() for u in src)} {array(u.lean() for u in dst)}'


def native_context(before, after, src, dst):
    """Require a stable declaration provider even for byte-identical Odin."""
    def origins(workspace, uses):
        table = {}
        for use in uses:
            name = use.resolve()
            binding = workspace.definitions.get(name)
            # Builtins, imported interfaces and fields have independent
            # identity and layout checks in the caller.
            table[name] = 'unit/' + binding.unit if binding else 'interface/' + name
        return table

    a, b = origins(before, src), origins(after, dst)
    match(a == b, 'native Odin declaration provider differs')
    def env(table):
        return array('(' + quote(k) + ',' + quote(v) + ')' for k, v in sorted(table.items()))
    return f'nativeContext {env(a)} {env(b)} {array(u.lean() for u in src)} {array(u.lean() for u in dst)}'


@dataclass(frozen=True)
class Definition:
    unit: str
    owner: int
    ordinal: int
    key: str


class Workspace:
    """Index simultaneous package declarations before visiting any bodies."""

    def __init__(self, trees, exports=None):
        self.definitions = {}
        self.members = defaultdict(lambda: defaultdict(list))
        self.exported = defaultdict(lambda: defaultdict(list))
        self.records = {}
        self.projections = {}
        self.namespaces = {}
        for package, names in (exports or {}).items():
            for name in names:
                self.exported[package][name].append(Binding(name, member(package, name)))
        self.units = {p: Unit(self, p, t) for p, t in sorted(trees.items())}
        for u in self.units.values():
            u.declarations()
        for u in self.units.values():
            u.imports()
        for u in self.units.values():
            u.promotions()


class Unit:
    def location(self, i, *, offset=None):
        """Use this tree's bytes and its stable project-relative filename."""
        line, col = line_column(self.t.data, self.ns[i]['start'] if offset is None else offset)
        return f'{self.path}({line}:{col})'

    def __init__(self, work, path, tree):
        self.work, self.path, self.t = work, path, tree
        self.pkg = str(PurePosixPath(path).parent)
        if not hasattr(tree, 'selected'):
            tree.ledger()
        self.ns = tree.nodes
        self.kinds = tree.kinds
        self.children = tree.indices
        self.scope = [0]
        self.parent = {0: None}
        self.frames = defaultdict(lambda: defaultdict(list))
        self.skip = set(tree.synthetic)
        self.ordinal = Counter()
        self.binder = {}
        self.container = {}
        self.pending = {}
        self.exports = {}
        self.references = {}
        self.private = {}
        self.wildcards = []
        for i, n in enumerate(self.ns[1:], 1):
            p = n['parent']
            frame = self.scope[p]
            if self.kinds[i] in SCOPE:
                # A procedure's own heading and body share its parameters.
                if self.kinds[i] != 'ProcedureType' or self.kinds[p] != 'Procedure':
                    self.parent[i] = frame
                    frame = i
            self.scope.append(frame)

    def chain(self, frame):
        while frame is not None:
            yield frame
            frame = self.parent[frame]

    def child(self, i, x):
        return next((j for j in self.children[i] if span(self.ns[j]) == tuple(x)), None)

    def is_config(self, i):
        return [t.text for t in self.t.between(*span(self.ns[i]))] == ['#', 'config']

    def role(self, i, name):
        at = self.ns[i]['roles'].get(name, [-1, -1])
        if name == 'type' and self.kinds[i] == 'Field':
            # An unnamed callback parameter can have two children at
            # the same span. The first is the synthetic '_' name.
            return next(
                (j for j in self.children[i] if j not in self.t.synthetic and span(self.ns[j]) == tuple(at)),
                None,
            )
        return self.child(i, at)

    def ancestor(self, i, kinds):
        while i >= 0 and self.kinds[i] not in kinds:
            i = self.ns[i]['parent']
        return i

    def bind(self, i, owner, ordinal, frame, visible=0, *, parameter=False):
        self.skip.add(i)
        name = self.ns[i]['name']
        if name == '_' or not name:
            return
        if frame == 0:
            key = member(self.pkg, name)
            attributes = [self.t.spelling(v) for v in self.ns[owner]['lists'].get('attributes', ())]
            flags = ' '.join(attributes).replace(' ', '')
            local = 'private="file"' in flags or self.t.private_file
            if local:
                key = self.path + '::' + name
            binding = Binding(name, key)
            if local:
                self.frames[0][name].append(binding)
            else:
                self.work.members[self.pkg][name].append(binding)
                if not self.t.private and not any('private' in x for x in attributes):
                    self.work.exported[self.pkg][name].append(binding)
        else:
            container = next((self.container[x] for x in self.chain(frame) if x in self.container), self.path)
            role = 'arg' if parameter else 'local'
            self.ordinal[container, role, name] += 1
            key = f'{container}/{role}/{name}@{self.ordinal[container, role, name]}'
            self.frames[frame][name].append(Binding(name, key, visible))
        self.binder[i] = key
        self.work.definitions[key] = Definition(self.path, owner, ordinal, key)
        values = self.ns[owner]['lists'].get('values', [])
        if ordinal < len(values):
            node = self.child(owner, values[ordinal])
            if node is not None and self.kinds[node] in SCOPE:
                self.container[node] = key
                if self.kinds[node] == 'StructType':
                    self.work.records[key] = (self, node)

    def declarations(self):
        for i, n in enumerate(self.ns):
            k = self.kinds[i]
            frame = self.scope[i]
            parent = n['parent']
            if k == 'Call':
                c = self.role(i, 'callee')
                if c is not None and self.kinds[c] == 'Directive' and self.is_config(c):
                    args = n['lists']['args']
                    require(
                        len(args) == 2 and self.kinds[self.child(i, args[0])] == 'Ident', 'configuration key'
                    )
                    # This names a configuration input, not a lexical self-reference.
                    self.skip.add(self.child(i, args[0]))
            elif k == 'Declaration':
                for ordinal, x in enumerate(n['lists']['names']):
                    j = self.child(i, x)
                    if j is not None:
                        # A static nested procedure can call itself. An ordinary
                        # initializer still reads the surrounding scope.
                        visible = n['end'] if frame else 0
                        vals = n['lists']['values']
                        if frame and not n['mutable'] and ordinal < len(vals):
                            value = self.child(i, vals[ordinal])
                            if value is not None and self.kinds[value] == 'Procedure':
                                visible = self.ns[value]['start']
                        self.bind(j, i, ordinal, frame, visible)
            elif k == 'Field':
                for ordinal, x in enumerate(n['lists']['names']):
                    j = self.child(i, x)
                    if j is None:
                        continue
                    if self.kinds[j] == 'PolyType':
                        # The nested Ident is the declaration spelling.
                        continue
                    self.bind(j, i, ordinal, frame, n['end'], parameter=True)
            elif k == 'PolyType':
                for j in self.children[i]:
                    if self.kinds[j] == 'Ident' and self.ns[j]['name'] == n['name']:
                        if self.frames[frame].get(n['name']):
                            continue
                        self.bind(j, i, 0, frame, parameter=True)
            elif k in ('Range', 'TypeSwitch'):
                for ordinal, x in enumerate(n['lists']['names']):
                    j = next(
                        (
                            j
                            for j in self.t.descendant_indices(i)
                            if x[0] <= self.ns[j]['start']
                            and self.ns[j]['end'] <= x[1]
                            and self.kinds[j] == 'Ident'
                        ),
                        None,
                    )
                    if j is not None:
                        self.bind(j, i, ordinal, frame)
            elif k == 'EnumType':
                for ordinal, x in enumerate(n['lists']['members']):
                    j = self.child(i, x)
                    if j is not None and self.kinds[j] == 'FieldValue':
                        j = self.role(j, 'field')
                    if j is not None and self.kinds[j] == 'Ident':
                        self.bind(j, i, ordinal, frame)
            elif k == 'Ident':
                pk = self.kinds[parent]
                p = self.ns[parent]
                if (
                    n['name'] == '_'
                    or pk in ('Branch', 'Attribute')
                    or p['roles'].get('label') == list(span(n))
                    or pk == 'FieldValue'
                    and p['roles']['field'] == list(span(n))
                    and self.kinds[p['parent']] in ('Call', 'Attribute')
                ):
                    self.skip.add(i)

    def package(self, path):
        if ':' in path:
            return path
        return posixpath.normpath(posixpath.join(self.pkg, path))

    def imports(self):
        for i, n in enumerate(self.ns):
            if self.kinds[i] != 'Import':
                continue
            path = self.t.spelling(n['roles']['path'])[1:-1]
            pkg = self.package(path)
            name = n['name'] or path.rsplit('/', 1)[-1].split(':')[-1]
            if name != '_':
                key = 'namespace/' + pkg
                self.frames[0][name].append(Binding(name, key))
                self.work.namespaces[key] = pkg
            exposed = self.work.exported.get(pkg, {})
            wildcard = any(t.text == '*' for t in self.t.between(n['start'], n['end']))
            if wildcard:
                self.wildcards.append(pkg)
            for selected in exposed if wildcard else self.t.selected.get(i, ()):
                if selected not in exposed:
                    self.pending[i] = f'missing export {pkg}::{selected}'
                self.frames[0][selected].extend(exposed.get(selected, ()))

    def use(self, i, name=None):
        n = self.ns[i]
        name = name or n['name']
        visible = []
        frame = self.scope[i]
        for f in self.chain(frame):
            # The binding in a for-in is unavailable in the collection.
            if self.kinds[f] in ('Range', 'TypeSwitch'):
                if not self.inside(i, self.role(f, 'body')):
                    continue
            if self.frames[f].get(name):
                visible.append(tuple(self.frames[f][name]))
        if self.work.members[self.pkg].get(name):
            visible.append(tuple(self.work.members[self.pkg][name]))
        if name == 'Integer':
            visible.append((Binding(name, 'thor:big::Integer'),))
        if name in BUILTIN:
            visible.append((Binding(name, 'builtin/' + name),))
        return Use(name, n['start'], tuple(visible))

    def inside(self, i, ancestor):
        while i >= 0:
            if i == ancestor:
                return True
            i = self.ns[i]['parent']
        return False

    def record_paths(self, node, seen):
        """Inventory names, then rederive each used route from the typed record."""
        require(node is not None, 'missing using receiver type')
        kind = self.kinds[node]
        if kind == 'PointerType':
            return self.record_paths(self.role(node, 'elem'), seen)
        if kind == 'Paren':
            return self.record_paths(self.role(node, 'expr'), seen)
        if kind == 'Compound':
            return self.record_paths(self.role(node, 'type'), seen)
        if kind == 'Call':
            return self.record_paths(self.role(node, 'callee'), seen)
        if kind in ('Ident', 'Selector'):
            ref = self.role(node, 'field') if kind == 'Selector' else node
            key = self.reference(ref).resolve()
            require(key not in seen and key in self.work.definitions, 'unknown or cyclic using type')
            d = self.work.definitions[key]
            u = self.work.units[d.unit]
            owner = u.ns[d.owner]
            require(
                owner['kind'] == 'Declaration'
                and not owner['mutable']
                and d.ordinal < len(owner['lists']['values']),
                'using needs a declared record',
            )
            rec = u.child(d.owner, owner['lists']['values'][d.ordinal])
            return u.record_paths(rec, seen | {key})
        require(kind == 'StructType', 'using requires a record')
        direct = defaultdict(list)
        nested = defaultdict(list)
        for field in self.children[self.role(node, 'fields')]:
            if self.kinds[field] == 'Comment':
                continue
            f = self.ns[field]
            require(f['kind'] == 'Field', 'unknown using field')
            for pos in f['lists']['names']:
                label = self.t.spelling(pos)
                if label == '_':
                    continue
                direct[label].append((label,))
                if f['using_field']:
                    for child, paths in self.record_paths(self.role(field, 'type'), seen).items():
                        nested[child].extend((label,) + path for path in paths)
        return {**nested, **direct}

    def fields(self, key):
        if key in self.work.namespaces:
            return self.work.exported.get(self.work.namespaces[key], {})
        decl = self.work.definitions.get(key)
        if not decl:
            return {}
        unit = self.work.units[decl.unit]
        ty = unit.role(decl.owner, 'type')
        if ty is None:
            values = unit.ns[decl.owner]['lists'].get('values', [])
            if decl.ordinal >= len(values):
                return {}
            ty = unit.child(decl.owner, values[decl.ordinal])
        result = defaultdict(list)
        for label, paths in unit.record_paths(ty, set()).items():
            for path in paths:
                ident = key + '.' + '.'.join(path)
                self.work.projections[ident] = (key, path)
                result[label].append(Binding(label, ident))
        return result

    def promotions(self):
        for i, n in enumerate(self.ns):
            k = self.kinds[i]
            if k == 'Using':
                roots = [self.child(i, v) for v in n['lists']['values']]
            elif k in ('Declaration', 'Field') and n['using_field']:
                roots = [self.child(i, x) for x in n['lists']['names']]
            else:
                continue
            for j in roots:
                try:
                    if j is None or self.kinds[j] != 'Ident':
                        raise Outside('computed using receiver')
                    key = self.binder.get(j) or self.use(j).resolve()
                    fields = self.fields(key)
                    require(fields, f'no checked fields for {key}')
                    for name, choices in fields.items():
                        self.frames[self.scope[i]][name].extend(
                            Binding(name, b.key, n['end']) for b in choices
                        )
                except Outside as e:
                    self.pending[i] = str(e)

    def reference(self, i):
        n = self.ns[i]
        p = n['parent']
        if self.kinds[p] == 'ImplicitSelector':
            raise Outside('contextual selector needs an expected type')
        if self.kinds[p] == 'Selector' and self.role(p, 'field') == i:
            j = self.role(p, 'expr')
            name = n['name']
            if (
                j is not None
                and self.kinds[j] == 'Implicit'
                and self.t.spelling(span(self.ns[j])) == 'context'
            ):
                return Use(name, n['start'], ((Binding(name, 'builtin/context.' + name),),))
            require(j is not None and self.kinds[j] == 'Ident', 'selector needs receiver type')
            key = self.use(j).resolve()
            choices = self.fields(key).get(name, ())
            if not choices and key in self.work.namespaces:
                pkg = self.work.namespaces[key]
                # Library interfaces are explicit external assumptions.
                if ':' in pkg:
                    choices = [Binding(name, member(pkg, name))]
            return Use(name, n['start'], (tuple(choices),))
        return self.use(i)

    def resolve(self, contextual=None):
        for i, n in enumerate(self.ns):
            if self.kinds[i] != 'Ident' or i in self.skip:
                continue
            try:
                p = n['parent']
                is_label = (
                    self.kinds[p] == 'FieldValue'
                    and self.role(p, 'field') == i
                    and self.kinds[self.ns[p]['parent']] == 'Compound'
                )
                selected = self.kinds[p] == 'Selector' and self.role(p, 'field') == i
                if selected:
                    base = self.role(p, 'expr')
                    if base is not None and (
                        self.kinds[base] == 'Implicit'
                        or self.kinds[base] == 'Ident'
                        and self.use(base).resolve() in self.work.namespaces
                    ):
                        selected = False
                if contextual and (self.kinds[p] == 'ImplicitSelector' or is_label or selected):
                    u = contextual(self, i)
                else:
                    u = self.reference(i)
                u.resolve()
                self.references[i] = u
                self.pending.pop(i, None)
            except Outside as exc:
                self.pending[i] = str(exc)
        return self

    def uses(self, contextual=None):
        """All lexical references, with package.member counted as one lookup."""
        self.resolve(contextual)
        if self.pending:
            raise Outside(next(iter(self.pending.values())))
        result = []
        for i, u in self.references.items():
            p = self.ns[i]['parent']
            if (
                self.kinds[p] == 'Selector'
                and self.role(p, 'expr') == i
                and u.resolve() in self.work.namespaces
            ):
                continue
            result.append(u)
        return result

    def evidence(self):
        self.resolve()
        return dict(
            declarations=[[i, key] for i, key in self.binder.items()],
            references=[[i, u.resolve()] for i, u in self.references.items()],
            pending=[[i, reason] for i, reason in self.pending.items()],
        )
