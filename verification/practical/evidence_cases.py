"""Closed, single-file inputs. Only static checks run on these programs."""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Case:
    name: str
    source: str
    # Separate admission tests. Rejected inputs cannot earn safety credit.
    fault: str = ''


def routine(name, signature, *body):
    head = 'proc' if name == 'main' else 'fn'
    return name + ' :: ' + head + signature + ' {\n' + ''.join('    '+x+'\n' for x in body) + '}\n'


def program(defs, *main):
    return 'package main\n\n' + '\n'.join((*defs, routine('main', '()', *main)))


READ = routine('read', '(x: []$T) -> T', 'return x[0]')
READERS = (routine('left', '(x: []int) -> int', 'return x[0]'),
           routine('right', '(x: []int) -> int', 'return x[1]'))
INVOKE = routine('invoke', '(x: []$T, f: fn([]T)->int) -> int', 'return f(x)')
BUFFERS = ('a := make([]int, 2)', 'b := make([]int, 3)')
BITS = (False, True)


def cases():
    for swap, delay, flag in product(BITS, repeat=3):
        # A return in the conditional and a fall-through return require
        # separate exit states even if the actual caller always passes true.
        keep, drop = ('aa', 'bb') if swap else ('bb', 'aa')

        def arm(winner, other):
            release = 'delete('+other+')'
            read = '_ = read('+other+')'
            return (('defer '+release, read) if delay else (read, release)) + ('return '+winner,)

        choice = routine('choose', '(flag: bool) -> []int', *BUFFERS, 'aa := a', 'bb := b',
                         'if flag {', *('    '+s for s in arm(keep, drop)), '}', *arm(drop, keep))
        yield Case(f'arms-{int(swap)}{int(delay)}{int(flag)}',
                   program([READ, choice], f'x := choose({str(flag).lower()})',
                           'defer delete(x)', '_ = read(x)'))

    for swap, delay, index in product(BITS, BITS, range(2)):
        outputs = 'b, a' if swap else 'a, b'
        pair = routine('pair', '() -> ([]int, []int)', *BUFFERS, 'return '+outputs)
        names = ('one', 'two')
        alias = 'alias := '+names[index]
        release = ('defer ' if delay else '') + 'delete('+names[1-index]+')'
        take = routine('take', '() -> []int', 'one, two := pair()', alias, release, 'return alias')
        key = f'{int(swap)}{int(delay)}{index}'
        yield Case('forward-'+key, program([pair, take], 'x := take()', 'defer delete(x)', '_ = x[0]'))
        yield Case('pair-'+key, program([pair], 'one, two := pair()', alias, release,
                                        'defer delete('+names[index]+')', '_ = alias[1]'))

    # Reuse one checked proof at two sites in the same caller. All four
    # returned owners stay live until both transfers have been observed.
    for swap, second, in_fn in product(BITS, repeat=3):
        pair = routine('pair', '() -> ([]int, []int)', *BUFFERS,
                       'return b, a' if swap else 'return a, b')
        keep = 'four' if second else 'three'
        drop = 'three' if second else 'four'
        setup = ('one, two := pair()', 'three, four := pair()', 'alias := '+keep,
                 'defer delete(one)', 'defer delete('+drop+')', 'defer delete(two)')
        if in_fn:
            get = routine('get', '() -> []int', *setup, 'return alias')
            source = program([pair, get], 'x := get()', 'defer delete(x)', '_ = x[1]')
        else:
            source = program([pair], *setup, 'defer delete(alias)', '_ = one[1]', '_ = alias[1]')
        yield Case(f'repeat-{int(swap)}{int(second)}{int(in_fn)}', source)

    for left, right in product(('int','u8'), repeat=2):
        dual = routine('dual', f'(a: []{left}, b: []{right}) -> {left}',
                       '_ = read(a)', '_ = read(b)', 'return read(a)')
        yield Case(f'types-{left}-{right}', program([READ, dual],
                   f'a := make([]{left}, 3)', f'b := make([]{right}, 2)',
                   'defer delete(a)', 'defer delete(b)', '_ = read(b)', '_ = read(a)'))

    for swap, through in product(BITS, repeat=2):
        f, g = ('right', 'left') if swap else ('left', 'right')
        first, second = ('b', 'a') if swap else ('a', 'b')
        # A union of possible callees, or a union of owner identities.
        defs = READERS if through else ()
        initial, alternate = (f, g) if through else (first, second)
        pick = routine('pick', '(flag: bool) -> int', *BUFFERS, 'target := '+initial,
                       'if flag {', '    target = '+alternate, '}',
                       'defer delete(a)', 'defer delete(b)',
                       'return '+('target(a)' if through else 'target[1]'))
        yield Case(f'join-{int(swap)}{int(through)}', program([*defs, pick]))

    # Identical callback types, different effects. In each negative control
    # exactly one of the two reachable functions reads the expired argument.
    binary = (routine('left', '(x: []int, y: []int) -> int', 'return x[0]'),
              routine('right', '(x: []int, y: []int) -> int', 'return y[1]'))
    for swap, reverse, dead in product(BITS, BITS, ('none', 'a', 'b')):
        initial, replacement = ('right','left') if swap else ('left','right')
        args = 'other, saved' if reverse else 'saved, other'
        cleanup = [('' if owner == dead else 'defer ')+f'delete({owner})' for owner in 'ab']
        choose = routine('choose', '(flag: bool) -> int', *BUFFERS, 'saved := a', 'other := b',
                         *cleanup, 'target := '+initial, 'if flag {',
                         '    target = '+replacement, '}', f'return target({args})')
        yield Case(f'effects-{int(swap)}{int(reverse)}-{dead}', program([*binary, choose]),
                   '' if dead == 'none' else 'expired')

    for first, second, swap in product(('~:=', '~:>'), ('~:=', '~:>'), BITS):
        read = routine('head', '(x: []int) -> int', 'x[0]')
        selected, other = ('a', 'b') if swap else ('b', 'a')
        scoped = routine('scoped', '() -> int', f'a {first} make([]int, 2)',
                         f'b {second} make([]int, 2)', 'alias :> '+selected,
                         f'_ = head({other})', 'head(alias)')
        key = ''.join(str(int(v)) for v in (first == '~:>', second == '~:>', swap))
        yield Case('scoped-'+key, program([read, scoped]))

    # One shared path and cache, identical offsets and signatures. The first
    # callback ignores the stale argument. The second determines acceptance.
    for i, (arg, subscript) in enumerate((('x',0), ('y',0), ('y',1), ('x',1))):
        edit = routine('alternate', '(x: []int, y: []int) -> int', f'return {arg}[{subscript}]')
        use = routine('dispatch', '(flag: bool) -> int', *BUFFERS, 'defer delete(a)', 'delete(b)',
                      'target := left', 'if flag {', '    target = alternate', '}', 'return target(a, b)')
        yield Case(f'edit-{i}', program([binary[0], edit, use]), 'expired' if arg == 'y' else '')

    for slot, saved, through, later in product(range(2), BITS, BITS, BITS):
        table = f'table[{slot}]'
        receiver = 'saved' if saved else table
        args = ('invoke(view, '+receiver+')' if through else receiver+'(view)')
        call = '_ = '+args
        edit = table+' = '+('left' if slot else 'right')
        defs = (*READERS, INVOKE) if through else READERS
        yield Case(f'table-{slot}{int(saved)}{int(through)}{int(later)}',
                   program(defs, 'a := make([]int, 3)', 'defer delete(a)',
                           'table := [2]fn([]int)->int{left, right}', 'saved := '+table, 'view := a[1:]',
                           *(['defer { '+call+' }', edit] if later else [edit, call])))

    for n, k, swap in product((1, 3), (0, 1), BITS):
        first, second = ('a', 'b') if swap else ('b', 'a')
        yield Case(f'paths-{n}{k}{int(swap)}', program([], f'a := make([]int, {n})', BUFFERS[1],
                   'defer delete('+first+')', 'defer delete('+second+')',
                   'if len(a) > 1 {', '    _ = a[1]', '} else {', f'    _ = b[{k}]', '}'))

    for index, fault in product(range(2), ('missing', 'twice', 'returned', 'expired')):
        keep, drop = ('a', 'b') if index else ('b', 'a')
        actions = {'missing': (), 'twice': (f'delete({drop})', f'delete({drop})'),
                   'returned': (f'defer delete({keep})', f'delete({drop})'),
                   'expired': (f'delete({drop})', f'_ = {drop}[0]')}[fault]
        bad = routine('bad', '(flag: bool) -> []int', *BUFFERS,
                      'if flag {', f'    delete({keep})', f'    return {drop}', '}',
                      *actions, 'return '+keep)
        yield Case(f'reject-{index}-{fault}', program([bad]), fault)

    for deferred, slot in product(BITS, range(2)):
        call = f'_ = table[{slot}](alias)'
        steps = ('defer { '+call+' }', 'delete(a)') if deferred else ('delete(a)', call)
        yield Case(f'witness-{int(deferred)}{slot}', program(READERS, BUFFERS[0], 'alias := a',
                   'table := [2]fn([]int)->int{left, right}', *steps), 'unsafe')
