"""Independent closed-program replay for the evidence campaign.

Enumerate the execution tree from source before looking at the compiler's
path choices. On structural fallback, also check the complete tree without
using the truncated path as evidence.
"""
from dataclasses import dataclass
import re

from .checks import require
from .evidence_functions import substitution, typed


@dataclass(frozen=True)
class Slice:
    owner: int
    start: int
    size: int
    typ: str


class Stop(Exception):
    """A path ends or needs another binary allocation decision."""


class Path:
    def __init__(self, model, choices, independent=False):
        self.model = model
        self.independent = independent
        self.choices = iter(choices)
        self.events = [['path', choices]]
        self.slots = []
        self.dead = set()
        self.witness = None
        self.releases = {}
        self.tables = []
        self.main = model.main
        self.env = {}

    def event(self, *args):
        self.events.append(list(args))

    def allocate(self, site, typ, length):
        success = next(self.choices, None)
        if success is None:
            raise Stop('fork', site)
        owner = len(self.slots)
        size = length if success else 0
        self.slots.append((site, size))
        self.event('alloc', site, owner, size)
        return Slice(owner, 0, size, typ)

    def release(self, site, view):
        i = view.owner
        if self.slots[i][1] == 0:
            return
        require(view.start == 0 and view.size == self.slots[i][1] and i not in self.dead,
                'cleanup needs a live whole allocation')
        self.event('free', site, i, True, False)
        self.dead.add(i)
        self.releases[i] = site

    def read(self, site, view, index, call=None):
        stale = view.owner in self.dead
        self.event('index', site, view.owner, view.start, view.size, index, stale)
        if index >= view.size:
            raise Stop('trap', site)
        require(0 <= index and view.start + index < self.slots[view.owner][1], 'invalid extent')
        if stale:
            require(False not in self.events[0][1], 'unproved failure witness')
            self.witness = (self.slots[view.owner][0], self.releases[view.owner], site, call)
            raise Stop('violation')

    def target(self, at, text):
        if m := re.fullmatch(r'(\w+)\[([01])\]', text):
            table = self.env[m[1]]
            index = int(m[2])
            target = self.tables[table][index]
            self.event('slot', at, table, index, target.start)
            return target
        return self.env[text] if text in self.env else self.model.functions[text]

    def reader(self, at, target, view, callback=None):
        typ = typed(target, view.typ)
        effects = self.model.summaries[target.start, typ]
        require(effects == [True, [('input', 0)], [[]]], 'inapplicable input summary')
        self.event('use', at, target.start, substitution(typ))
        (pos, text), = target.lines
        if text == 'return f(x)':
            require(callback is not None, 'missing callback')
            self.reader(at, callback, view)
            return
        index = re.fullmatch(r'return x\[(\d+)\]', text)
        require(index and callback is None, 'unmodeled projection')
        if view.typ != 'int' and not self.independent:
            # The production exact projection currently covers int results.
            self.event('invoke', at, target.start)
            raise Stop('gap')
        self.read(pos+7, view, int(index[1]), at)

    def factory(self, at, fn, args):
        mark = len(self.slots)
        self.event('invoke', at, fn.start)
        if not self.independent and (args or any(s.startswith('defer ') for _, s in fn.lines)):
            raise Stop('gap')
        self.event('factory', at, fn.start, {}, mark)
        names = list(fn.params)
        require(len(args) == len(names), 'factory arity')
        saved = self.env
        self.env = dict(zip(names, args))
        values = self.block(fn.lines)
        self.env = saved
        summary = self.model.summaries[fn.start, None]
        require(summary[0] and values and len(values) == len(summary[2]), 'unproved output shape')
        remaining = set(range(mark, len(self.slots))) - self.dead
        for i, view in enumerate(values):
            require(view.owner in remaining and not view.start and view.size == self.slots[view.owner][1]
                    and summary[2][i], 'expected distinct fresh whole result')
            remaining.remove(view.owner)
            self.event('transfer', at, view.owner)
        require(not any(self.slots[i][1] for i in remaining), 'factory cleanup missing')
        return values

    def statement(self, site, text):
        if m := re.fullmatch(r'delete\((\w+)\)', text):
            self.release(site, self.env[m[1]])
        elif m := re.fullmatch(r'_ = (\w+)\[(\d+)\]', text):
            self.read(site+4, self.env[m[1]], int(m[2]))
        elif m := re.fullmatch(r'_ = (\w+(?:\[[01]\])?)\((\w+)(?:, (\w+(?:\[[01]\])?))?\)', text):
            target = self.target(site+4, m[1])
            callback = self.target(site+m.start(3), m[3]) if m[3] else None
            self.reader(site+4, target, self.env[m[2]], callback)
        elif m := re.fullmatch(r'(\w+)\[([01])\] = (\w+)', text):
            old, i = self.env[m[1]], int(m[2])
            target = self.model.functions[m[3]]
            self.event('store', site, old, i, target.start)
            snapshot = self.tables[old].copy()
            snapshot[i] = target
            self.env[m[1]] = len(self.tables)
            self.tables.append(snapshot)
        elif ' := ' in text:
            lhs, expr = text.split(' := ')
            at = site+len(lhs)+4
            if m := re.fullmatch(r'make\(\[\](int|u8), ([1-9])\)', expr):
                self.env[lhs] = self.allocate(at, m[1], int(m[2]))
            elif m := re.fullmatch(r'\[2\]fn\(\[\]int\)->int\{(\w+), (\w+)\}', expr):
                self.env[lhs] = len(self.tables)
                self.tables.append([self.model.functions[s] for s in m.groups()])
            elif m := re.fullmatch(r'(\w+)\[(\d+):\]', expr):
                view = self.env[m[1]]
                lo = int(m[2])
                self.event('slice', at, lo, view.size, view.size, view.owner not in self.dead)
                if lo > view.size:
                    raise Stop('trap', at)
                require(view.owner not in self.dead, 'stale slice')
                self.env[lhs] = Slice(view.owner, view.start+lo, view.size-lo, view.typ)
            elif m := re.fullmatch(r'(\w+)\((true|false)?\)', expr):
                args = [] if not m[2] else [m[2] == 'true']
                values = self.factory(at, self.model.functions[m[1]], args)
                self.env.update(zip(lhs.split(', '), values, strict=True))
            else:
                self.env[lhs] = self.target(at, expr)
        else:
            raise ValueError('unsupported project statement '+text)

    def block(self, lines):
        deferred = []
        result = None
        while lines:
            (site, text), *lines = lines
            if text.startswith('if '):
                if text == 'if flag {':
                    take = self.env['flag']
                else:
                    cond = re.fullmatch(r'if len\((\w+)\) > (\d+) \{', text)
                    require(cond, 'unsupported guard')
                    take = self.env[cond[1]].size > int(cond[2])
                self.event('if', site, take)
                end = next(i for i, (_, s) in enumerate(lines) if s == '}')
                arms = lines[:end]
                split = next((i for i, (_, s) in enumerate(arms) if s == '} else {'), len(arms))
                lines = lines[end+1:]
                result = self.block(arms[:split] if take else arms[split+1:])
                if result is not None:
                    break
            elif text.startswith('defer '):
                deferred.append((site, text[6:]))
            elif text.startswith('return '):
                result = [self.env[n] for n in text[7:].split(', ')]
                break
            else:
                self.statement(site, text)
        for site, expr in reversed(deferred):
            if expr.startswith('{ ') and expr.endswith(' }'):
                self.event('defer', site)
                self.statement(site+8, expr[2:-2])
            else:
                self.statement(site, expr)
        return result

    def execute(self):
        self.event('invoke', self.main.start, self.main.start)
        try:
            self.block(self.main.lines)
        except Stop as stop:
            end = stop.args
        else:
            require(all(not length or i in self.dead for i, (_, length) in enumerate(self.slots)),
                    'outstanding owner at normal exit')
            end = ('normal',)
        require(next(self.choices, None) is None, 'extra path choice')
        self.event('end', *end)
        return end[0]


def structural(model):
    """All statements must check again from main, including each generic call."""
    fn = model.main
    events = [['structural', fn.start], ['struct-stmt', fn.block]]
    types = {}
    for at, text in fn.lines:
        events.append(['struct-stmt', at])
        if m := re.fullmatch(r'(\w+) := make\(\[\](int|u8), \d+\)', text):
            types[m[1]] = m[2]
        elif m := re.fullmatch(r'(\w+) (?:=|:=) (\w+)\((\w*)\)', text):
            target = model.functions[m[2]]
            arg = types.get(m[3])
            typ = typed(target, arg)
            owner = target.result == '[]int'
            require(model.summaries[target.start, typ][0] and (m[1] != '_') == owner,
                    'unproved structural result')
            events.append(['struct-call', at+m.start(2), target.start, substitution(typ), owner])
            if owner:
                types[m[1]] = 'int'
        else:
            require(re.fullmatch(r'defer delete\(\w+\)|_ = \w+\[\d+\]', text),
                    'unsupported invariant statement')
        events.append(['struct-checked', at, True])
    events.extend([['struct-checked', fn.block, True], ['struct-end', True, True]])
    return events


def tree(model, independent=False):
    pending, events = [()], []
    while pending:
        choices = pending.pop()
        path = Path(model, choices, independent)
        end = path.execute()
        events.extend(path.events)
        if end == 'fork':
            pending.extend([choices+(False,), choices+(True,)])
        elif end in ('gap', 'violation'):
            return events, path.witness
    return events, None


def project(model):
    observed, witness = tree(model)
    if observed[-1][1] == 'gap':
        full, fault = tree(model, independent=True)
        require(not fault and full[-1][1] in ('normal','trap'), 'incomplete fallback')
        observed.extend(structural(model))
        return observed, 'structural', None
    return observed, 'unsafe' if witness else 'paths', witness
