"""Source-level selection oracle. No resolver, compiler output or proof tables."""
from dataclasses import dataclass
from itertools import product

# Outcomes for flag false and true, in declaration order (0 left, 1 right).
ROUTES = {
    'branch': (0,1), 'reverse': (1,0), 'last': (1,1), 'saved': (0,0),
    'field': (0,1), 'field-copy': (0,0), 'table': (1,1), 'table-copy': (1,1),
    'snapshot': (0,1), 'conditional': (1,0),
}
# Which type variables occur on the left and right declarations.
FORMS = (((),('T',)), (('T',),()), (('T',),('T','U')))
TYPES = ('int','i32')


@dataclass(frozen=True)
class Trial:
    route: str
    form: int
    scalar: str
    named: bool
    retired: int  # 0 neither, 1 first, 2 second

    @property
    def name(self):
        return f'{self.route}-{self.form}-{self.scalar}-{int(self.named)}-{self.retired}'

    @property
    def alternatives(self):
        return sorted(set(ROUTES[self.route]))

    @property
    def rejected(self):
        return self.retired - 1 in self.alternatives

    @property
    def call(self):
        target = {'field':'box.f', 'table':'tab[1]', 'saved':'saved',
                  'snapshot':'saved', 'field-copy':'saved', 'table-copy':'saved'}.get(self.route,'f')
        return target + ('(second=b, first=a)' if self.named else '(a,b)')

    def declarations(self):
        def reader(i):
            names = FORMS[self.form][i]
            x = '$T' if names else self.scalar
            y = ('$U' if len(names) > 1 else 'T') if names else self.scalar
            return f'{("left","right")[i]} :: fn(x: []{x}, y: []{y}) -> int {{ return int({("x","y")[i]}[0]) }}'
        return f"""C :: fn(first: []{self.scalar}, second: []{self.scalar}) -> int
Box :: struct {{ f: C }}
{reader(0)}
{reader(1)}
"""

    def function(self, name='pick'):
        select = {
            'branch':'f: C = left\nif flag { f = right }',
            'reverse':'f: C = right\nif flag { f = left }',
            'last':'f: C = left\nf = right',
            'saved':'f: C = left\nsaved := f\nf = right',
            'field':'box := Box{left}\nif flag { box.f = right }',
            'field-copy':'box := Box{left}\nsaved := box.f\nbox.f = right',
            'table':'tab := [2]C{left,left}\ntab[1] = right',
            'table-copy':'tab := [2]C{left,right}\nsaved := tab[1]\ntab[1] = left',
            'snapshot':'f: C = left\nif flag { f = right }\nsaved := f\nf = left',
            'conditional':'f: C = left if flag else right',
        }[self.route]
        return f"""{name} :: fn(flag: bool) -> int {{
a := make([]{self.scalar},1)
b := make([]{self.scalar},1)
a[0] = 19
b[0] = 53
{'' if self.retired == 1 else 'defer '}delete(a)
{'' if self.retired == 2 else 'defer '}delete(b)
{select}
return {self.call}
}}
"""

    def program(self):
        return ('package main\n'+self.declarations()+self.function()+
                'main :: proc() { _ = pick(false); _ = pick(true) }\n')


def trials():
    for params in product(ROUTES,range(3),TYPES,(False,True),range(3)):
        yield Trial(*params)


def expected_rows():
    for i,t in enumerate(trials()):
        words = []
        for j in t.alternatives:
            args = FORMS[t.form][j]
            words.append(str(j)+''.join(':'+t.scalar for _ in args))
        yield f'dispatch {i} {",".join(words)} {str(not t.rejected).lower()}'
