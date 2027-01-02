"""Read the closed input language without a Thor AST or any analyzer answers.

Only the programs reconstructed by evidence_cases are admitted by the audit.
Every statement has an independently located byte range. Unknown operations,
shadowing, recursion and extra exits fail closed.
"""
import copy
from dataclasses import dataclass, field
import re

from .checks import digest, require


@dataclass(frozen=True)
class Function:
    name: str
    start: int
    end: int
    block: int
    params: dict
    result: str
    lines: tuple

    def bindings(self, declarations):
        scope = {**declarations, **{name: pos for name, (_, pos) in self.params.items()}}
        uses = []
        for off, text in self.lines:
            if decl := re.fullmatch(r'(.+?) ~?:[=>] (.+)', text):
                lhs, rhs = decl.groups()
                for m in re.finditer(r'\w+', lhs):
                    require(m[0] not in scope, 'ambiguous declaration')
                    scope[m[0]] = off + m.start()
                off += decl.start(2)
                text = rhs
            for m in re.finditer(r'\w+', text):
                if m[0] in scope:
                    uses.append([off+m.start(), scope[m[0]]])
        return dict(start=self.start, uses=uses)


def parse(source):
    require(source.isascii() and source.startswith('package main\n\n'), 'expected generated ASCII file')
    decls, functions = {}, {}
    cursor = len('package main\n\n')
    for part in source[cursor:].split('\n\n'):
        head, body = part.rstrip('\n').split('\n', 1)
        match = re.fullmatch(r'(\w+) :: (fn|proc)\((.*?)\)(?: -> (\[\]int|int|u8|T|\(\[\]int, \[\]int\)))? \{', head)
        require(match and body.endswith('}'), f'unsupported signature {head}')
        name, kind, args, result = match.groups()
        require(name not in decls and (name == 'main') == (kind == 'proc') and
                (name == 'main') == (result is None), 'unexpected entry point or declaration')
        decls[name] = cursor
        params = {}
        pos = cursor + match.start(3)
        for item in args.split(', ') if args else ():
            param, typ = item.split(': ')
            require(param not in params and typ in ('bool','[]int','[]u8','[]$T','fn([]T)->int'),
                    'unsupported parameter')
            params[param] = (typ, pos)
            pos += len(item)+2
        lines = tuple((cursor+len(head)+1+m.start(), m[0]) for m in
                      re.finditer(r'[^ \n][^\n]*', body[:-1]))
        functions[name] = Function(name, cursor+match.start(2), cursor+len(head)+1+len(body),
                                   cursor+len(head)-1, params, result, lines)
        cursor += len(part)+2
    require('main' in functions, 'missing entry')
    return functions, decls


def substitution(typ):
    return {'T': typ} if typ else {}


def typed(fn, actual):
    return actual if any(t == '[]$T' for t, _ in fn.params.values()) else None


def specializations(functions):
    """Infer from slice declarations and actual arguments, never from proof input."""
    instances = {name: set() if typed(fn, 'int') else {None} for name, fn in functions.items()}
    for fn in functions.values():
        env = {name: t[2:] for name, (t, _) in fn.params.items() if t.startswith('[]')}
        for _, line in fn.lines:
            if m := re.fullmatch(r'(\w+) := make\(\[\](int|u8), \d+\)', line):
                env[m[1]] = m[2]
            elif m := re.fullmatch(r'(\w+) := (\w+)(?:\[\d+:\])?', line):
                if m[2] in env:
                    env[m[1]] = env[m[2]]
            elif m := re.fullmatch(r'(\w+) := (\w+)\(.*\)', line):
                if m[2] in functions and functions[m[2]].result == '[]int':
                    env[m[1]] = 'int'
            for target, arg in re.findall(r'\b(\w+)\((\w+)(?=[,)])', line):
                if target in functions and typed(functions[target], 'int'):
                    require(env.get(arg) in ('int','u8'), 'unresolved generic argument')
                    instances[target].add(env[arg])
    require(all(instances.values()), 'uninstantiated declaration')
    return instances


@dataclass
class Frame:
    names: dict = field(default_factory=dict)
    life: dict = field(default_factory=dict)
    types: dict = field(default_factory=dict)
    deferred: list = field(default_factory=list)
    readonly: set = field(default_factory=set)


class Functions:
    """Compute required events and postconditions before opening an observation."""
    def __init__(self, source):
        self.source = source
        self.digest = digest(source.encode())
        self.functions, declarations = parse(source)
        self.instances = specializations(self.functions)
        self.main = self.functions['main']
        self.bindings = []
        self.checked = []
        self.summaries = {}
        self.events = []
        self.faults = []
        self.names = {}
        for name, fn in self.functions.items():
            if name == 'main':
                continue
            self.bindings.append(fn.bindings(declarations))
            for typ in sorted(self.instances[name]):
                ident = dict(start=fn.start, end=fn.end, name=name)
                if typ:
                    ident['types'] = substitution(typ)
                self.checked.append(ident)
                self.function(fn, typ)

    def event(self, *args):
        self.events.append(list(args))

    def function(self, fn, typ):
        self.event('enter', fn.start, substitution(typ), True)
        self.event('stmt', fn.block, 'Block')
        before = len(self.faults)
        self.exits = []
        self.reads = set()
        frame = Frame()
        for i, (name, (ty, _)) in enumerate(fn.params.items()):
            if ty.startswith('[]'):
                owner = ('input', i)
                frame.names[name] = (owner,)
                frame.life[owner] = 1
                frame.types[owner] = typ if ty == '[]$T' else ty[2:]
            elif ty.startswith('fn'):
                frame.names[name] = (('callback', i),)
        self.walk(frame, fn.lines)
        require(self.exits, 'missing normal exit')
        for exit in self.exits:
            self.event('exit', *exit)
        arity = 2 if fn.result.startswith('(') else 1
        require(all(len(v) == arity for _, v, _ in self.exits), 'result arity')
        merged = [sorted({o for _, outputs, _ in self.exits for o in outputs[i]}) for i in range(arity)]
        require(all(bool(v) == ('[]' in fn.result) for v in merged), 'result shape')
        # A missing named cleanup is a separate build error. An internal
        # liveness summary alone must never grant a public safety decision.
        effects = [not any(k != 'missing' for k, _ in self.faults[before:]), sorted(self.reads), merged]
        self.event('publish', fn.start, effects)
        self.summaries[fn.start, typ] = effects

    def fresh(self, state, name, at, slot, typ, decl):
        o = (at, slot)
        require(o not in state.life, 'reused owner')
        self.event('fresh', o)
        self.names[o] = decl
        state.names[name] = (o,)
        state.types[o] = typ
        state.life[o] = 1

    def access(self, state, site, owner, cleanup=False):
        live = state.life[owner]
        self.event('cleanup' if cleanup else 'read', site, owner, live)
        if live != 1:
            self.faults.append(('twice' if cleanup else 'expired', site))
        if cleanup:
            require(owner[0] != 'input', 'borrowed cleanup')
            state.life[owner] = 2
        elif owner[0] == 'input':
            self.reads.add(owner)

    def expression(self, state, at, expr):
        if expr in state.names:
            return state.names[expr]
        if expr in self.functions:
            return (expr,)
        if m := re.fullmatch(r'(\w+)\[\d+\]', expr):
            for owner in state.names[m[1]]:
                self.access(state, at, owner)
            return ()
        call = re.fullmatch(r'(\w+)\((\w+(?:, \w+)*)\)', expr)
        require(call, 'unsupported fn expression '+expr)
        args = [state.names[name] for name in call[2].split(', ')]
        targets = state.names.get(call[1], (call[1],))
        for target in targets:
            if isinstance(target, tuple) and target[0] == 'callback':
                (actual,) = args
                for o in actual:
                    self.access(state, at, o)
                self.event('indirect', at, [('input', target[1])])
            else:
                fn = self.functions[target]
                require(len(fn.params) == len(args), 'reader arity')
                typ = None
                for (param, _), origins in zip(fn.params.values(), args):
                    kinds = {state.types[o] for o in origins}
                    require(len(kinds) == 1, 'mixed slice argument')
                    elem = next(iter(kinds))
                    if param == '[]$T':
                        typ = elem
                    else:
                        require(param == '[]'+elem, 'reader element type')
                effect = self.call(at, fn, typ, args)
                require(effect[1] and effect[2] == [[]], 'expected reader summary')
                for tag, index in effect[1]:
                    require(tag == 'input', 'read outside parameter list')
                    for owner in args[index]:
                        self.access(state, at, owner)
        return ()

    def call(self, at, fn, typ, args):
        effect = self.summaries[fn.start, typ]
        require(effect[0], 'invalid summary reuse')
        self.event('call', at, fn.start, substitution(typ), args)
        self.event('reuse', fn.start, substitution(typ), True, effect)
        self.event('consume', at, effect)
        return effect

    def release(self, state, at, name):
        self.event('stmt', at, 'ExpressionStatement')
        owner, = state.names[name]
        self.access(state, at, owner, True)

    def finish(self, state, at, results):
        for site, name, scoped in reversed(state.deferred):
            if scoped:
                owner, = state.names[name]
                self.access(state, site, owner, True)
            else:
                self.release(state, site, name)
        moved = [owner for result in results for owner in result]
        require(len(moved) == len(set(moved)), 'duplicate transfer')
        for owner in moved:
            require(owner[0] != 'input', 'borrowed result')
            if state.life[owner] != 1:
                self.faults.append(('returned', at))
        for o, life in state.life.items():
            if o[0] != 'input' and life == 1 and o not in moved:
                self.faults.append(('missing', self.names[o]))
        self.exits.append((at, results, sorted(state.life.items())))

    def walk(self, state, lines):
        while lines:
            (at, text), *lines = lines
            if text == 'if flag {':
                self.event('stmt', at, 'If')
                self.event('stmt', at + len(text)-1, 'Block')
                stop = next(i for i, (_, s) in enumerate(lines) if s == '}')
                arm, lines = lines[:stop], lines[stop+1:]
                require(arm, 'empty arm')
                if arm[-1][1].startswith('return '):
                    self.walk(copy.deepcopy(state), arm)
                else:
                    (site, assignment), = arm
                    name, expr = assignment.split(' = ')
                    self.event('stmt', site, 'Assignment')
                    old = state.names[name]
                    new = self.expression(state, site+len(name)+3, expr)
                    # The true and false paths reach a common use. Include all
                    # alternatives even if the two summaries have equal effects.
                    def order(v):
                        return self.functions[v].start if isinstance(v, str) else v[0]
                    state.names[name] = tuple(sorted(set(old + new), key=order))
            elif m := re.fullmatch(r'(defer )?delete\((\w+)\)', text):
                if m[1]:
                    self.event('stmt', at, 'Defer')
                    state.deferred.append((at+6, m[2], False))
                else:
                    self.release(state, at, m[2])
            elif m := re.fullmatch(r'(\w+) ~:[=>] (make\(\[\](int|u8), [1-9]\))', text):
                self.event('stmt', at, 'Declaration')
                self.fresh(state, m[1], at+m.start(2), 0, m[3], at)
                if ' ~:> ' in text:
                    state.readonly.add(m[1])
                state.deferred.append((at, m[1], True))
            elif not lines and re.fullmatch(r'\w+(?:\[\d+\]|\(\w+\))', text) and not text.startswith('delete('):
                self.event('stmt', at, 'Return')
                self.finish(state, at, [self.expression(state, at, text)])
                return
            elif text.startswith('return '):
                require(not lines, 'extra statements after return')
                self.event('stmt', at, 'Return')
                exprs = [text[7:]] if '(' in text else text[7:].split(', ')
                values = [self.expression(state, at+text.index(expr, 7), expr) for expr in exprs]
                self.finish(state, at, values)
                return
            elif text.startswith('_ = '):
                self.event('stmt', at, 'Assignment')
                self.expression(state, at+4, text[4:])
            elif ' := ' in text or ' :> ' in text:
                self.event('stmt', at, 'Declaration')
                immutable = ' :> ' in text
                lhs, expr = text.split(' :> ' if immutable else ' := ')
                if immutable:
                    state.readonly.add(lhs)
                else:
                    require(expr not in state.readonly, 'writable alias of read-only slice')
                pos = at+len(lhs)+4
                if m := re.fullmatch(r'make\(\[\](int|u8), [1-9]\)', expr):
                    self.fresh(state, lhs, pos, 0, m[1], at)
                elif m := re.fullmatch(r'(\w+)\(\)', expr):
                    effect = self.call(pos, self.functions[m[1]], None, [])
                    names = lhs.split(', ')
                    require(len(names) == len(effect[2]) and all(effect[2]), 'transfer arity')
                    for i, name in enumerate(names):
                        self.fresh(state, name, pos, i, 'int', at+lhs.index(name))
                else:
                    state.names[lhs] = self.expression(state, pos, expr)
            else:
                raise ValueError('unsupported function statement '+text)
        raise ValueError('fallthrough')
