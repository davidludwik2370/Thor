"""Closed, acyclic checked-fn graphs for VetCompose.lean.

Header aliases are immutable. Each specialization is keyed by source span,
concrete types and the closed target sets supplied at that instantiation.
Only generated constructors and validated labels enter the proof.
"""
from copy import copy
from dataclasses import dataclass, field
import re

if __package__:
    from .check_vet_source import Source, number, require
else:
    from check_vet_source import Source, number, require


ELEMENTS = {'int': '.word', 'u8': '.byte'}


def separated(text):
    """Split positional arguments without splitting an inner signature."""
    result = []
    if text:
        depth = start = 0
        for i, c in enumerate(text):
            if c == '(':
                depth += 1
            elif c == ')':
                depth -= 1
                require(depth >= 0, 'unbalanced argument list')
            elif c == ',' and depth == 0:
                result.append(text[start:i])
                start = i+1
        result.append(text[start:])
        require(depth == 0 and all(result), 'invalid argument list')
    return result


def signature(text):
    m = re.fullmatch(r'fn\((.*)\)->(\w+|\[\]\w+)', text)
    require(m, 'expected a pure fn with one scalar or slice result')
    return separated(m[1]), m[2]


def formals(text):
    groups, result = signature(text)
    params, pending = [], []
    for item in groups:
        name, sep, typ = item.partition(':')
        pending.append(name)
        if sep:
            params.extend((n, typ) for n in pending)
            pending = []
    require(not pending, 'expected named parameters')
    return params, result


def concrete(typ, bindings):
    if typ == 'string':
        return typ
    elem = typ.removeprefix('[]').removeprefix('$')
    elem = bindings.get(elem, elem)
    require(elem in ELEMENTS, 'expected a concrete int or u8 element type')
    return ('[]' if owns(typ) == 'true' else '') + elem


def lean_list(items):
    return '[' + ', '.join(items) + ']'


def owns(typ):
    return 'true' if typ.startswith('[]') or typ == 'string' else 'false'


def shape(params, result):
    def elem(typ):
        return '.text' if typ == 'string' else ELEMENTS[typ.removeprefix('[]')]
    args = lean_list(f'({owns(t)}, {elem(t)})' for t in params)
    return f'⟨{args}, {elem(result)}, {owns(result)}⟩'


@dataclass(frozen=True)
class Value:
    typ: str
    place: str = ''
    targets: tuple = ()
    via: str = 'none'


@dataclass
class Entry:
    identity: dict
    key: str
    signature: str
    params: tuple
    result: str
    term: str
    target: str


@dataclass
class Graph:
    entries: dict = field(default_factory=dict)
    active: set = field(default_factory=set)
    work: int = 0


@dataclass
class Path:
    names: dict
    next_id: int = 0
    steps: tuple = ()
    result: str = ''
    saved: str = ''
    rows: dict = field(default_factory=dict)

    def copy(self):
        return Path(dict(self.names), self.next_id, self.steps, self.result, self.saved, dict(self.rows))

    def slot(self, name):
        value = self.names.get(name)
        require(value and value.place, 'expected a slice binding')
        return value.place

    def fresh(self, typ):
        slot = f'(.owned {self.next_id})'
        self.next_id += 1
        return Value(typ, slot)

    def effect(self, place, write=False):
        self.steps += (f'.use {place} {"true" if write else "false"}',)

    def actions(self):
        body = '.done'
        for step in reversed(self.steps):
            body = f'({step} {body})'
        return body

    def term(self):
        require(self.result, 'missing return on a path')
        return f'(.path {self.actions()} {self.result})'


class Function(Source):
    allow_caller_strings = True

    def infer(self, label):
        require(label in self.decls and '"' not in self.raw, 'expected an unquoted closed file')
        header = self.decls[label][2]
        require(header.startswith(label+'::fn(') and '$' not in header,
                'inference needs a monomorphic root')
        params, _ = formals(header[len(label)+2:])
        slots = {i: name for i,(name,t) in enumerate(params)
                 if self.aliases.get(t,t).startswith('fn(')}
        require(slots, 'no callback parameters')
        sets = {name: [] for name in slots.values()}
        uses = {}
        for hit in re.finditer(r'\b'+label+r'\b', self.raw):
            rest = self.raw[hit.end():].lstrip()
            if rest.startswith('::'):
                continue
            m = re.match(r'\(([^()]*)\)', rest)
            require(m, 'expected only direct calls with simple arguments')
            args = [x.strip() for x in m[1].split(',')]
            require(len(args) == len(params) and all(re.fullmatch(r'\w+', a) for a in args),
                    'expected positional arguments')
            for i, name in slots.items():
                target = args[i]
                require(target in self.decls, 'unknown or computed callback target')
                uses[target] = uses.get(target, 0) + 1
                if target not in sets[name]:
                    sets[name].append(target)
        for target, count in uses.items():
            require(len(re.findall(r'\b'+target+r'\b', self.raw)) == count+1,
                    'callback name may be shadowed or used outside direct calls')
        return sets

    def normalize(self, label, *, types=None, callbacks=None, infer_callbacks=False):
        self.name(label)
        self.aliases = {}
        self.decls = self.declarations(allow_fn_types=True)
        require(self.aliases.keys().isdisjoint(self.decls), 'duplicate declaration')
        if infer_callbacks:
            require(not callbacks, 'inferred targets cannot be restricted manually')
            callbacks = self.infer(label)
        self.graph = Graph()
        root = self.specialize(label, types=types or {}, callbacks=callbacks or {})
        self.identity = root.identity
        self.entries = tuple(reversed(self.graph.entries.values()))
        return root.term

    def specialize(self, label, actuals=None, *, types=None, callbacks=None):
        require(label in self.decls and label != 'main', 'missing function or opaque target')
        require(label not in self.graph.active, 'recursive call graph requires an induction proof')
        p, body, header = self.decls[label]
        require(header.startswith(label+'::fn('), 'expected a pure fn declaration')
        require('"' not in self.text(p), 'string literal in certified function')
        header = header[len(label)+2:]
        named = None
        if slot := re.search(r'->\((\w+):((?:\[\])?\w+)\)$', header):
            named = self.name(slot[1])
            header = header[:slot.start()] + '->' + slot[2]
        params, result = formals(header)
        require(actuals is None or len(actuals) == len(params), 'wrong argument count')
        bindings = dict(types or {})
        supplied = dict(callbacks or {})
        names = set()
        generic = set()
        for i, (name, typ) in enumerate(params):
            self.name(name)
            require(name not in names and name not in self.decls and name not in self.aliases,
                    'shadowed parameter')
            names.add(name)
            if m := re.fullmatch(r'(\[\])?\$(\w+)', typ):
                var = self.name(m[2])
                generic.add(var)
                if actuals is not None:
                    elem = actuals[i].typ.removeprefix('[]')
                    require(elem in ELEMENTS and bindings.setdefault(var, elem) == elem,
                            'inconsistent generic argument')
        require(generic == set(bindings) and all(t in ELEMENTS for t in bindings.values()),
                'supply each scalar type parameter exactly once with --type T=int or --type T=u8')
        require(not generic.intersection(names | self.decls.keys() | self.aliases.keys()),
                'shadowed type parameter')
        result = concrete(result, bindings)
        require(result != 'string', 'string results need a separate ownership contract')
        sig, sets, initial = [], [], Path({})
        self.graph.active.add(label)
        for i, (name, typ) in enumerate(params):
            arg = actuals[i] if actuals is not None else None
            typ = self.aliases.get(typ, typ)
            if typ.startswith('fn('):
                ps, ret = signature(typ)
                require(all(re.fullmatch(r'(?:\w+:)?(?:\[\])?\w+', t) for t in ps),
                        'expected a first-order callback signature')
                expected = tuple(concrete(t.partition(':')[2] if ':' in t else t, bindings)
                                 for t in ps)
                ret = concrete(ret, bindings)
                require(ret != 'string', 'unsupported callback result')
                targets = arg.targets if arg else supplied.pop(name, ())
                require(targets and len(set(targets)) == len(targets),
                        'expected a closed callback set, use --callback '+name+'=target')
                nodes = self.targets(targets, expected)
                require(all(t.result == ret and t.params == expected for t in nodes),
                        'callback signature mismatch')
                initial.names[name] = Value('callback', targets=tuple(targets), via=f'(some {len(sets)})')
                sets.append(lean_list(t.target for t in nodes))
            else:
                typ = concrete(typ, bindings)
                require(not arg or self.matches(arg, typ), 'argument type mismatch')
                slot = sum(owns(t) == 'true' for t in sig)
                initial.names[name] = Value(typ, f'(.input {slot})' if owns(typ) == 'true' else '')
                sig.append(typ)
        require(not supplied, 'unknown callback parameter')
        ident = dict(name=label, start=self.nodes[p]['start'], end=self.nodes[p]['end'])
        if bindings:
            ident['types'] = bindings
        subst = lean_list(f'("{var}", {ELEMENTS[t]})' for var, t in sorted(bindings.items()))
        ty = shape(sig, result)
        target = f'({ident["start"]}, {subst}, {ty})'
        key = f'⟨{ident["start"]}, {subst}, {lean_list(sets)}, {ty}⟩'
        if key not in self.graph.entries:
            # A child has its own local types, aliases and generation counter.
            local = copy(self)
            local.bindings, local.result_type = bindings, result
            require(named not in names | self.decls.keys() | self.aliases.keys() | generic,
                    'shadowed named return')
            local.named = named
            local.root_block = body
            local.label = label
            paths = local.paths(body, initial)
            terms = [path.term() for path in paths]
            term = terms.pop()
            for other in reversed(terms):
                term = f'(.branch {other} {term})'
            self.graph.entries[key] = Entry(ident, key, ty, tuple(sig),
                                           result, term, target)
        self.graph.active.remove(label)
        return self.graph.entries[key]

    def targets(self, names, expected):
        # The caller checks every alternative, including unused callbacks.
        args = [Value(t) for t in expected]
        return [self.specialize(name, args) for name in names]

    @staticmethod
    def matches(value, typ):
        return value.typ == typ or (value.typ == 'literal' and typ in ELEMENTS)

    def paths(self, block, path):
        require(self.kind(block) == 'Block' and self.text(block).startswith('{')
                and self.text(block).endswith('}'), 'expected braces')
        # Keep registration and block boundaries intact for Lean. Each child
        # can fork into several paths, all sharing the same outer prefix.
        names, outer = dict(path.names), path.steps
        path.steps = ()
        results = [path]
        cursor = self.nodes[block]['start'] + 1
        for node in self.children[block]:
            self.cover(cursor, self.nodes[node]['start'])
            cursor = self.nodes[node]['end']
            current, results = results, []
            require(any(not p.result for p in current), 'unreachable statements')
            for state in current:
                self.graph.work += 1
                require(self.graph.work <= 1024, 'fn proof expansion limit')
                if state.result:
                    results.append(state)
                else:
                    if (block == self.root_block and node == self.children[block][0]
                            and self.countdown(node, state)):
                        results.append(state)
                    else:
                        results.extend(self.step(node, state))
                require(len(results) <= 32, 'fn proof branch limit')
        self.cover(cursor, self.nodes[block]['end']-1)
        for state in results:
            state.steps = outer + (f'.block {state.actions()}',)
            require(all(state.names[k] == v for k,v in names.items()),
                    'growth of an enclosing binding needs a loop or branch join')
            state.names = dict(names)
        return results

    def call(self, name, args, path):
        local = path.names.get(name)
        if local:
            require(local.targets, 'opaque callback target')
            targets = [self.specialize(label, args) for label in local.targets]
        else:
            targets = [self.specialize(name, args)]
        first = targets[0]
        require(all(t.signature == first.signature for t in targets), 'incompatible targets')
        keys = lean_list(t.key for t in targets)
        places = lean_list(a.place for a in args if a.place)
        via = local.via if local else 'none'
        forwards = lean_list(a.via for a in args if a.targets)
        path.steps += (f'.call ⟨{via}, {keys}, {first.signature}, {places}, {forwards}⟩',)
        if first.result.startswith('[]'):
            return path.fresh(first.result)
        return Value(first.result)

    def value(self, expr, path):
        if expr in path.names:
            return path.names[expr]
        if expr in self.decls:
            return Value('callback', targets=(expr,))
        if re.fullmatch(r'[0-9]+', expr):
            number(expr)
            return Value('literal')
        if m := re.fullmatch(r'len\((\w+)\)', expr):
            path.slot(m[1])  # Header only.
            return Value('int')
        if m := re.fullmatch(r'make\(\[dynamic\]int,(\d+),(\d+)\)', expr):
            require(0 < number(m[2]) and number(m[1]) <= number(m[2]), 'expected positive capacity')
            path.steps += ('.alloc',)
            return path.fresh('dynamic')
        if m := re.fullmatch(r'make\(\[\]\[\]int,(\d+)\)', expr):
            require(number(m[1]) > 0, 'expected positive row count')
            path.steps += ('.alloc',)
            return path.fresh('rows')
        if m := re.fullmatch(r'(\w+)\[(\d+)\]\[(\d+)\]', expr):
            value = self.value(f'{m[1]}[{m[2]}]', path)
            require(value.typ == '[]int', 'expected a stored row')
            number(m[3])
            path.effect(value.place)
            return Value('int')
        if m := re.fullmatch(r'(\w+)\[(\d+)\]', expr):
            number(m[2])
            path.effect(path.slot(m[1]))
            ty = path.names[m[1]].typ
            if ty == 'rows':
                row = path.rows.get((path.slot(m[1]), number(m[2])))
                require(row, 'expected an initialized row')
                return row
            return Value({'string':'u8','dynamic':'int'}.get(ty, ty[2:]))
        if m := re.fullmatch(r'make\(\[\](\w+),(\d+)\)', expr):
            require(number(m[2]) > 0, 'expected positive length')
            path.steps += ('.alloc',)
            return path.fresh(concrete('[]'+m[1], self.bindings))
        if m := re.fullmatch(r'(\w+)\[(\d*):(\d*)\]', expr):
            number(m[2] or '0')
            number(m[3] or '0')
            base = path.slot(m[1])
            path.effect(base)
            ty = path.names[m[1]].typ
            require(ty != 'rows', 'nested projection needs row offsets')
            return Value('[]int' if ty == 'dynamic' else ty, f'(.part {base})')
        if m := re.fullmatch(r'(\w+)\((.*)\)', expr):
            args = []
            for text in separated(m[2]):
                old = path.next_id
                args.append(self.value(text, path))
                require(old == path.next_id, 'bind an allocated argument before passing it')
            return self.call(m[1], args, path)
        # These scalar computations introduce no memory effects. An index,
        # short circuit or call inside either operand needs its own rule.
        if m := re.fullmatch(r'(\w+)[+*-](\w+)', expr):
            left = self.scalar(m[1], path)
            right = self.scalar(m[2], path)
            typ = right.typ if left.typ == 'literal' else left.typ
            require(self.matches(right, typ), 'inconsistent scalar types')
            return Value(typ)
        require(False, 'expected scalar, slice or supported fn call')

    def scalar(self, expr, path):
        value = self.value(expr, path)
        require(value.typ in (*ELEMENTS, 'literal'), 'expected scalar')
        return value

    def countdown(self, node, state):
        if self.kind(node) != 'If' or len(state.names) != 2:
            return False
        (xs, a), (n, count) = state.names.items()
        if not a.typ.startswith('[]') or count.typ != 'int':
            return False
        pattern = (rf'if\s+{n}\s*>\s*0\s*\{{\s*return\s+{self.label}\s*'
                   rf'\(\s*{xs}\s*,\s*{n}\s*-\s*1\s*\)\s*;?\s*\}}')
        if not re.fullmatch(pattern, self.text(node)):
            return False
        state.steps += (f'.block (.use {a.place} false .done)',)
        return True

    def traversal(self, i, path):
        loop = re.fullmatch(r'for\s+(\w+)\s+in\s+0\s*\.\.<\s*len\s*\(\s*(\w+)\s*\)\s*'
                            r'\{\s*(.*?)\s*;?\s*\}', self.text(i), re.S)
        require(loop, 'expected a counted traversal')
        index = self.name(loop[1])
        require(index not in path.names and index != self.named, 'shadowed index')
        path.slot(loop[2])
        op = re.fullmatch(rf'(_|(\w+)\[{index}\])=(\w+)\[{index}\]', ''.join(loop[3].split()))
        require(op, 'expected one scalar read or copy per iteration')
        src = path.slot(op[3])
        require(path.names[op[3]].typ.startswith('[]'), 'expected scalar slice')
        tail = '.done'
        if op[2]:
            dst = path.slot(op[2])
            require(path.names[op[2]].typ == path.names[op[3]].typ, 'inconsistent copy')
            tail = f'(.use {dst} true .done)'
        path.steps += (f'.block (.use {src} false {tail})',)

    def step(self, i, path):
        text = ''.join(self.text(i).split())
        kind = self.kind(i)
        if kind == 'If':
            cond = self.one(i, 'cond')
            body = self.one(i, 'body')
            nodes = self.children[i]
            require(len(nodes) in (2, 3) and nodes[:2] == [cond, body] and
                    self.raw[self.nodes[i]['start']:self.nodes[cond]['start']].strip() == 'if',
                    'unsupported if header')
            m = re.fullmatch(r'(.+?)(==|!=|[<>]=?)(\d+)', ''.join(self.text(cond).split()))
            require(m, 'expected a scalar comparison')
            self.scalar(m[1], path)
            number(m[3])
            yes = self.paths(body, path.copy())
            no = self.paths(self.one(i, 'else'), path) if len(nodes) == 3 else [path]
            return yes + no
        if kind == 'Block':
            return self.paths(i, path)
        if kind == 'Range':
            self.traversal(i, path)
        elif kind == 'Return' and text == 'return':
            require(self.named and path.saved, 'expected an initialized named result')
            path.result = path.saved
        elif kind == 'Return':
            require(len(self.children[i]) == 1, 'expected one explicit or implicit result')
            expr = ''.join(self.text(self.children[i][0]).split())
            require(text in (expr, 'return'+expr), 'unsupported return')
            value = self.value(expr, path)
            require(self.matches(value, self.result_type), 'unexpected result type')
            path.result = f'(.give {value.place})' if value.place else '.scalar'
        elif kind == 'Declaration':
            m = re.fullmatch(r'(\w+)(~?:[=>])(.+)', text)
            require(m and len(self.children[i]) == 2, 'expected one binding')
            name = self.name(m[1])
            require(name != self.named and name not in path.names and name not in self.decls and name not in self.aliases
                    and name not in self.bindings and name == self.text(self.children[i][0]), 'shadowing')
            path.names[name] = self.value(m[3], path)
            if m[2].startswith('~'):
                path.steps += (f'.later {path.slot(name)}',)
        elif kind == 'Assignment' and self.nodes[i]['op'] == '=':
            if self.named and text.startswith(self.named + '='):
                require(not path.saved, 'multiple assignments to named result')
                value = self.value(text[len(self.named)+1:], path)
                require(self.matches(value, self.result_type), 'unexpected named result type')
                path.saved = f'(.give {value.place})' if value.place else '.scalar'
                return [path]
            m = re.fullmatch(r'(_|(\w+)\[(\d+)\])=(.+)', text)
            require(m, 'unsupported assignment')
            if m[2] and m[2] in path.names and path.names[m[2]].typ == 'rows':
                key = (path.slot(m[2]), number(m[3]))
                value = self.value(m[4], path)
                require(value.typ == '[]int', 'expected a scalar row')
                path.rows[key] = value
                path.effect(key[0], True)
                return [path]
            value = self.scalar(m[4], path)
            if m[1] != '_':
                path.slot(m[2])
                ty = path.names[m[2]].typ
                require(ty != 'string' and self.matches(value, 'int' if ty == 'dynamic' else ty[2:]),
                        'incompatible scalar store')
                number(m[3])
                path.effect(path.slot(m[2]), True)
        elif kind == 'ExpressionStatement' and (m := re.fullmatch(r'append\(&(\w+),(.+)\)', text)):
            slot = path.slot(m[1])
            require(path.names[m[1]].typ == 'dynamic' and self.matches(self.scalar(m[2], path), 'int'),
                    'expected scalar append')
            # Revoke every earlier view even if this append fits.
            path.effect(slot, True)
            path.steps += (f'.free {slot}', '.alloc')
            path.names[m[1]] = path.fresh('dynamic')
        elif kind == 'ExpressionStatement' and (m := re.fullmatch(r'delete\((\w+\[\d+\])\)', text)):
            row = self.value(m[1], path)
            require(row.typ == '[]int', 'expected a stored row')
            path.steps += (f'.free {row.place}',)
        elif kind == 'Defer' and (m := re.fullmatch(r'deferdelete\((\w+)\)', text)):
            path.steps += (f'.later {path.slot(m[1])}',)
        elif kind == 'ExpressionStatement' and (m := re.fullmatch(r'delete\((\w+)\)', text)):
            path.steps += (f'.free {path.slot(m[1])}',)
        else:
            require(False, 'unsupported fn operation: '+kind)
        return [path]
