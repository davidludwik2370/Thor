"""Independent predictions for a producer, a forwarding function and its caller."""
from dataclasses import dataclass
from itertools import product

# Each tuple lists the producer's buffer results in the relay's return order.
# Every result signature also has a scalar hole after the first buffer.
ORDERS = {'direct': (0,1), 'swap': (1,0), 'alias': (0,1),
          'named': (1,0), 'first': (0,), 'last': (1,)}
FAULTS = ('live', 'left', 'right', 'expired', 'omitted')


@dataclass(frozen=True)
class Trial:
    route: str
    inner: bool
    outer: bool
    reader: int
    scalar: str
    fault: str

    @property
    def name(self):
        return f'{self.route}-{int(self.inner)}{int(self.outer)}{self.reader}-{self.scalar}-{self.fault}'

    @property
    def order(self):
        return ORDERS[self.route]

    @property
    def required(self):
        return self.reader ^ self.inner ^ self.outer

    @property
    def verdict(self):
        if self.fault in ('expired','omitted'):
            return self.fault
        return 'input' if self.fault == ('left','right')[self.required] else 'ok'

    @property
    def answer(self):
        values = ((19,37)[self.required],8)
        return values[self.order[0]]*100 + 50 + (values[self.order[1]] if len(self.order)==2 else 0)

    def source(self, prefix='', entry=True):
        nested = prefix+'produce'+('(y=first, x=second)' if self.inner else '(first, second)')
        invoke = prefix+'relay'+('(second=l, first=r)' if self.outer else '(l, r)')
        bind = 'u, n, v := '+nested+'\n    '
        routes = {
            'direct': 'return '+nested,
            'swap': bind+'return v, n, u',
            'alias': bind+'copy := u\n    return copy, n, v',
            'named': bind+'one, tag, two = v, n, u\n    return',
            'first': bind+'defer delete(v)\n    return u, n',
            'last': bind+'delete(u)\n    return v, n',
        }
        shape = ('(one: []T, tag: int, two: []T)' if self.route == 'named' else
                 '([]T, int, []T)' if len(self.order) == 2 else '([]T, int)')
        more = len(self.order) == 2
        close = {'expired':'delete(m)', 'omitted':''}.get(self.fault,'defer delete(m)')
        text = f"""package main
{prefix}produce :: fn(x: []$T, y: []T) -> ([]T, int, []T) {{
    a := make([]T, 1)
    b := make([]T, 1)
    a[0] = {'xy'[self.reader]}[0]
    b[0] = T(8)
    return a, 5, b
}}
{prefix}relay :: fn(first: []$T, second: []T) -> {shape} {{
    {routes[self.route]}
}}
{prefix}probe :: fn() -> int {{
    l := make([]{self.scalar},1)
    r := make([]{self.scalar},1)
    l[0] = 19
    r[0] = 37
    {'' if self.fault == 'left' else 'defer '}delete(l)
    {'' if self.fault == 'right' else 'defer '}delete(r)
    m, tag{', k' if more else ''} := {invoke}
    {close}
    {'defer delete(k)' if more else ''}
    return int(m[0])*100 + tag*10{' + int(k[0])' if more else ''}
}}
"""
        if entry:
            text += f'main :: proc() {{ _ = {prefix}probe() }}\n'
        return text


def trials():
    for args in product(ORDERS,(False,True),(False,True),(0,1),('int','i32'),FAULTS):
        yield Trial(*args)


def expected_rows():
    # The model starts with two pre-existing generations. The two caller
    # allocations are 2 and 3. The callee's buffers are 4 and 5.
    for i,t in enumerate(trials()):
        yield f'compose {i} {2+t.required} {[4+j for j in t.order]} {int(t.verdict == "ok")}'


def project(t):
    """Exercise the same edge at an ordinary procedure boundary."""
    src = t.source(entry=False).replace('probe :: fn() -> int', 'main :: proc()')
    return src.replace('return int(', 'z := int(').removesuffix('}\n')+'    _ = z\n}\n'
