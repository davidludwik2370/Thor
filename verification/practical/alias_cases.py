"""Source-level alias expectations independent of compiler traces and Lean execution."""
from dataclasses import dataclass
from itertools import product


OPS = ('reserve', 'resize', 'append')
READS = ('saved', 'parent', 'current', 'sibling', 'other', 'refresh')


@dataclass(frozen=True)
class Nested:
    outer: bool
    op: str
    room: bool
    slot: int
    read: str
    replace: bool
    early: bool = False

    @property
    def name(self):
        return '-'.join(('outer' if self.outer else 'inner', self.op, str(self.cap),
                         str(self.slot), self.read, str(int(self.replace)), str(int(self.early))))

    @property
    def cap(self):
        return 4 if self.room else 2

    @property
    def root(self):
        return 'rows' if self.outer else 'x'

    @property
    def expression(self):
        i = self.slot
        return {'saved':'saved', 'parent':f'prior[{i}]', 'current':f'rows[{i}]',
                'sibling':f'rows[{1-i}]', 'other':f'prior[{1-i}]',
                'refresh':f'fresh[{i}]'}[self.read] + '[1]'

    @property
    def leaf(self):
        if self.read == 'saved':
            return 'x'
        return 'y' if self.replace or self.read in ('sibling', 'other') else 'x'

    @property
    def stale(self):
        # Saved rows are independent of parent relocation. A saved
        # container view, in contrast, reaches the same mutable slot
        # until the parent moves.
        parent = self.read in ('parent', 'other')
        copied = self.read == 'saved'
        return not self.room and (parent if self.outer else copied)

    @property
    def rejected(self):
        return self.stale or (self.early and self.leaf == 'x')

    def source(self, name='sample'):
        i = self.slot
        x = '[]int, 2' if self.outer else f'[dynamic]int, 2, {self.cap}'
        rows = f'[dynamic][]int, 2, {self.cap}' if self.outer else '[][]int, 2'
        val = 'y' if self.outer else '47'
        change = f'{self.op}(&{self.root}, {val if self.op == "append" else 3})'
        update = 'y' if self.replace else 'x[:]'
        code = [f'{name} :: fn() -> int {{', f'rows := make({rows})', f'x := make({x})',
                'y := make([]int, 2)', 'x[1] = 11', 'y[1] = 23',
                f'rows[{i}] = x[:]', f'rows[{1-i}] = y',
                'prior := rows[:]', f'saved := rows[{i}]', change]
        if self.replace or not self.outer:
            code.append(f'rows[{i}] = {update}')
        code.append('fresh := rows[:]')
        if self.early:
            code.append('delete(x)')
        code += ['answer := '+self.expression, 'delete(rows)', 'delete(y)']
        if not self.early:
            code.append('delete(x)')
        return '\n'.join(code+['return answer','}', ''])

    def program(self):
        return 'package main\n'+self.source()+'main :: proc() { _ = sample() }\n'


def nested():
    for fields in product((False, True), OPS, (False, True), range(2), READS, (False, True)):
        yield Nested(*fields)


def trials():
    for trial in nested():
        yield trial
        yield Nested(trial.outer, trial.op, trial.room, trial.slot, trial.read, trial.replace, True)


@dataclass(frozen=True)
class Scalar:
    op: str
    room: bool
    read: str

    @property
    def name(self):
        return f'buffer-{self.op}-{self.cap}-{self.read}'

    @property
    def cap(self):
        return 4 if self.room else 2

    @property
    def rejected(self):
        return not self.room and self.read == 'old'

    def program(self):
        refresh = 'now := a[1:]\n' if self.read == 'now' else ''
        read = 'a[1]' if self.read == 'a' else self.read+'[0]'
        value = 47 if self.op == 'append' else 3
        return ('package main\nmain :: proc() {\n'
                f'a := make([dynamic]int, 2, {self.cap})\nold := a[1:]\n'
                f'{self.op}(&a, {value})\n{refresh}_ = {read}\ndelete(a)\n}}\n')


def scalars():
    for fields in product(OPS, (False, True), ('old', 'a', 'now')):
        yield Scalar(*fields)


def expected_rows():
    # Closed-form owner predictions. 0 means no live route. The
    # independent leaves x and y are 2 and 3, moved storage is 4.
    for i, t in enumerate(trials()):
        original = 3 if t.leaf == 'y' else 0 if t.early else 2
        moved = original
        if t.stale:
            moved = 0
        elif not t.room and not t.outer and original == 2:
            moved = 4
        yield f'alias {i} {[original, original, moved]} {int(not t.rejected)}'
    for i, t in enumerate(scalars()):
        length = 2 if t.op == 'reserve' else 3
        capacity = 4 if t.room else 8 if t.op == 'append' else 3
        stay = [0, length, capacity, 1]
        failed = stay if t.room else [0, 2, 2, 1]
        moved = stay if t.room else [1, length, capacity, 0 if t.rejected else 2]
        yield f'buffer {i} {[failed, stay, moved]}'
