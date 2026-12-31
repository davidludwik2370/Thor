"""Typed compositions that cross the checked fn, contract and #run boundaries.

A seed determines the entire tree before any compiler invocation. The first
block covers the Cartesian product. Later blocks keep the same factors while
varying expressions, allocation contents, scope depth and transfer direction.
"""
from dataclasses import dataclass, replace
from itertools import product

from . import programs as p
from .programs import Expr, Stmt, num, require, var

VERSION = 2
AXES = {
    'results': ('named', 'pair', 'direct', 'distinct', 'repeated'),
    'branch': ('if', 'switch'),
    'exit': ('bare', 'explicit'),
    'callback': ('first', 'last'),
    'guard': ('positive', 'negative'),
    'test': ('direct', 'inverted'),
}
MATRIX = tuple(product(*AXES.values()))
ROUTES = tuple(product(p.ROUTES, repeat=2))


@dataclass(frozen=True)
class Arm:
    """One returning producer scope. Release runs after capturing the result."""
    owner: str
    deferred: tuple
    mark: Expr


@dataclass(frozen=True)
class Transfer:
    """A branch in the caller, indexed by the truth of its condition."""
    read: str
    release: str
    sign: int


@dataclass(frozen=True)
class Case:
    seed: int
    factors: tuple
    bases: tuple
    producer: tuple
    caller: tuple
    observer: tuple
    transfer: str = 'row'
    peer_cleanup: str = 'release'

    @property
    def direct(self):
        return self.config['results'] not in ('named', 'pair')

    @property
    def peer(self):
        return self.config['results'] in ('distinct', 'repeated')

    @property
    def config(self):
        return dict(zip(AXES, self.factors, strict=True))


def generate(seed):
    g = p.Choices(seed)
    factors = MATRIX[seed % len(MATRIX)]
    cfg = dict(zip(AXES, factors))
    # The two ends straddle the comparison in the switch, so both arms run.
    bases = (g.pick((8, 9)), g.pick(range(14, 28)))
    left, right = g.pick((('a', 'b'), ('b', 'a')))

    def arm(keep, drop):
        # A live borrow of the other row is needed until the return operand
        # has been captured. Reordering cleanup changes the meaning.
        x = var('sample')
        other = g.read(drop)
        mark = Expr('switch', (x, Expr('call', (var('flag'), x, other)),
                                Expr('call', (var('flag'), other, g.number()))))
        return Arm(keep, (drop,), mark)

    positive = Transfer('slot', 'slot', 1)
    direct = cfg['results'] not in ('named', 'pair')
    use_alias = direct and cfg['branch'] == 'switch'
    negative = Transfer('view' if direct else 'row', 'alias' if use_alias else 'row', -1)
    caller = (negative, positive) if cfg['test'] == 'direct' else (positive, negative)

    def finish():
        expr = g.expression(g.pick(range(1, p.DEPTH + 1)), ('score', 'local'), ('row', 'view'))
        return Stmt('return', expr=expr)

    early = (g.later(), finish())
    nested = (g.later(), Stmt('if', expr=var('flag'), body=early),
              Stmt('observe', expr=g.observed(var('local'))))
    for _ in range(g.pick(range(3))):
        nested = (g.later(), Stmt('block', body=nested))
    observer = (Stmt('fresh', 'row', var('score')), Stmt('defer', 'row'),
                g.alias('view', 'row'), Stmt('immutable', 'local', g.read('view')),
                g.later(), Stmt('block', body=nested), finish())
    return Case(seed, factors, bases, (arm(left, right), arm(right, left)), caller, observer,
                'row' if use_alias or not direct else 'alias')


@dataclass(frozen=True)
class Observation:
    flag: bool
    accept: bool
    callback: str
    owner: str
    folded: int
    score: int
    value: int
    trace: tuple
    cleanup: tuple

    def line(self):
        return f'{self.folded} ' + p.line(self.value, (self.score, *self.trace))


def observe(case, flag, accept):
    """Evaluate ownership and effects without parsing or invoking Thor.

    The two independent Booleans exhaust the producer and transfer paths.
    Allocation identity survives named return, forwarding and installation.
    """
    require(case.factors in MATRIX and type(flag) is bool and type(accept) is bool, 'domain')
    cfg = case.config
    producer = p.Execution(flag, True)
    for name, base in zip(('a', 'b'), case.bases, strict=True):
        require(type(base) is int and 0 < base < 32, 'base')
        producer.names[name] = p.View(name, (base, base+1, base+2))
        producer.live.add(name)
    last = (cfg['callback'] == 'last') != flag
    producer.names['sample'] = producer.lookup('a').values[-1 if last else 0]
    arm = case.producer[int(flag)]
    require(producer.check(arm.mark) == p.INT, 'wrong-type')
    mark = producer.eval(arm.mark)
    saved = producer.lookup(arm.owner)
    require(isinstance(saved, p.View) and saved.whole, 'borrowed-result')
    for name in reversed(arm.deferred):
        producer.release(name)
    require(saved.owner in producer.live, 'released-result')
    producer.live.remove(saved.owner)
    require(not producer.live, 'missing-cleanup')

    # Each result occurrence is promoted separately, even when the producer
    # returned the same owner twice. Only shallow caller bindings share an id.
    first, _, last_value = saved.values
    row = p.View(saved.owner, (first, mark, last_value))
    live = {'row': row}
    if case.direct:
        live.update(alias=row, view=replace(row, whole=False))
    if case.peer:
        require(case.peer_cleanup != 'discard', 'discard-peer')
        other = saved.values if cfg['results'] == 'repeated' else (31, 32, 33)
        live['peer'] = p.View('peer', (other[0]+1, *other[1:]))
    digest = sum(n*w for n, w in zip(row.values, (10000, 100, 1), strict=True))
    if case.peer:
        digest += live['peer'].values[0]*1000000

    # Moving removes every name for this allocation. A declined transfer
    # leaves both the owner and all its views accessible.
    taken = live[case.transfer]
    require(taken.whole, 'view-transfer')
    if accept:
        live = {k: v for k, v in live.items() if v.owner != taken.owner}
        live['slot'] = taken
    condition = accept if cfg['test'] == 'direct' else not accept
    use = case.caller[int(condition)]
    require(use.read in live and live[use.read].owner == row.owner,
            {'alias':'moved-alias', 'view':'moved-view'}.get(use.read, 'moved-read'))
    require(live.get(use.release) == row,
            'alias-release' if use.release == 'alias' else 'wrong-release')
    released = [live[use.release].owner]
    if case.peer:
        require(case.peer_cleanup == 'release', 'lost-peer')
        released.append(live['peer'].owner)
    require(use.sign in (-1, 1), 'sign')
    score = use.sign*digest
    observer = p.Execution(flag, False)
    observer.names['score'] = score
    val = observer.run(case.observer)
    require(len(observer.trace) < p.TRACE_LIMIT, 'trace overflow')
    cleanup = (*producer.cleanup, *released, *observer.cleanup)
    return Observation(flag, accept, 'last' if last else 'first', saved.owner,
                       digest, score, val, tuple(observer.trace), cleanup)


def observations(case):
    return tuple(observe(case, *route) for route in ROUTES)


# Deliberately excluded proposals are data, not compiler-dependent retries.
PRODUCER = ('missing-cleanup', 'released-result', 'wrong-type', 'out-of-scope')
BASE = ('missing-cleanup', 'released-result', 'moved-read', 'wrong-release',
        'wrong-type', 'out-of-scope')
ALIASES = ('moved-alias', 'moved-view', 'alias-release', 'view-transfer')
PEERS = ('discard-peer', 'lost-peer')
CONTROLS = BASE + ALIASES + PEERS
MODEL_ONLY = ('effect in fn', 'empty view')
EXCLUSIONS = CONTROLS + MODEL_ONLY


def controls(case):
    return BASE + (ALIASES if case.direct else ()) + (PEERS if case.peer else ())


def invalid(case, reason):
    """Make one local change. The model must reject it even without Thor."""
    if reason not in controls(case) + MODEL_ONLY:
        raise ValueError(f'{reason} does not apply to {case.config["results"]}')
    arm, other = case.producer
    if reason == 'view-transfer':
        return replace(case, transfer='view')
    if reason in PEERS:
        return replace(case, peer_cleanup='discard' if reason == 'discard-peer' else 'omit')
    if reason in ('moved-read', 'moved-alias', 'moved-view', 'wrong-release', 'alias-release'):
        target = {'moved-alias':'alias', 'alias-release':'alias', 'moved-view':'view'}.get(reason, 'row')
        field = 'release' if reason.endswith('release') else 'read'
        uses = tuple(replace(u, **{field: target}) if u.read == 'slot' else u for u in case.caller)
        return replace(case, caller=uses)
    if reason == 'missing-cleanup':
        # Keep the operand used, even when its deferred release is absent.
        arm = replace(arm, deferred=())
    elif reason == 'released-result':
        arm = replace(arm, deferred=(*arm.deferred, arm.owner))
    elif reason == 'wrong-type':
        arm = replace(arm, mark=var('flag'))
    elif reason == 'out-of-scope':
        arm = replace(arm, mark=var('score'))
    elif reason == 'effect in fn':
        arm = replace(arm, mark=Expr('watch', (arm.mark,), 1))
    elif reason == 'empty view':
        view = var(arm.deferred[0])
        for _ in range(3):
            view = Expr('tail', (view,))
        arm = replace(arm, mark=Expr('read', (view,), 0))
    else:
        raise ValueError(reason)
    return replace(case, producer=(arm, other))


def contract(negative):
    name, guard, fail, success = (('reject', '!failed', 'true', 'false') if negative else
                                  ('install', 'ok', 'false', 'true'))
    return f"""
@(contract={{.take(data) if {guard}, .owns(dst, data) if {guard}}})
{name} :: proc(dst: ^[]int, data: []int, accept: bool) -> ({guard.lstrip('!')}: bool) {{
    if !accept {{ return {fail} }}
    dst^ = data
    return {success}
}}"""


def declarations(case, producer_only, *, direct_calls=False):
    cfg, k = case.config, case.seed
    pair = cfg['results'] != 'named'
    reverse = case.peer and cfg['callback'] == 'last'
    unnamed = case.direct and cfg['exit'] == 'explicit'
    initial = cfg['callback']
    changed = 'last' if initial == 'first' else 'first'
    results = 'saved: []int, mark: int' if pair else 'saved: []int'
    if case.peer:
        results = ('peer, saved' if reverse else 'saved, peer') + ': []int, mark: int'
    if unnamed:
        results = ('[]int, ' if case.peer else '') + '[]int, int'
    yield f'give_{k} :: fn(flag: bool) -> ({results}) {{'
    for name, base in zip(('a', 'b'), case.bases, strict=True):
        yield f'    {name} := fresh({base})'
    if direct_calls:
        use_last = 'flag' if initial == 'first' else '!flag'
        yield f'    sample := through(a, {use_last})'
    else:
        yield f'    reader: Reader = {initial}'
        yield f'    if flag {{ reader = {changed} }}'
        yield '    sample := through(a, reader)'

    def arm_lines(arm):
        owner, mark = arm.owner, p.render_expr(arm.mark, direct=direct_calls)
        for name in arm.deferred:
            yield f'        defer delete({name})'
        if not pair:
            yield f'        {owner}[1] = {mark}'
        peer = owner if cfg['results'] == 'repeated' else 'fresh(31)'
        if cfg['exit'] == 'explicit':
            outputs = [owner]
            if case.peer:
                outputs.insert(0 if reverse else 1, peer)
            if pair:
                outputs.append(mark)
            yield '        return ' + ', '.join(outputs)
        else:
            yield f'        saved = {owner}'
            if case.peer:
                yield f'        peer = {peer}'
            if pair:
                yield f'        mark = {mark}'
            yield '        return'

    branch = cfg['branch'] == 'switch'
    yield '    switch flag {\n    case true:' if branch else '    if flag {'
    yield from arm_lines(case.producer[1])
    yield '    case:' if branch else '    } else {'
    yield from arm_lines(case.producer[0])
    yield '    }'
    yield '}'
    if producer_only:
        return
    factory = f'give_{k}'
    if cfg['results'] == 'pair':
        factory = f'forward_{k}'
        yield f'{factory} :: fn(flag: bool) -> []int {{'
        yield f'    row, stamp := give_{k}(flag)'
        yield '    row[1] = stamp'
        yield '    return row'
        yield '}'
    def unpack(fold):
        if not case.direct:
            binding = 'owner ~:=' if fold else 'row :='
            yield f'    {binding} {factory}(flag)'
            return
        names = ['row', 'stamp']
        if case.peer:
            discard = not fold and case.peer_cleanup == 'discard'
            names.insert(0 if reverse else 1, '_' if discard else 'peer')
        yield f'    {", ".join(names)} := {factory}(flag)'
        if fold:
            yield '    defer delete(row)'
        if case.peer and (fold or case.peer_cleanup != 'discard'):
            if fold or case.peer_cleanup == 'release':
                yield '    defer delete(peer)'
            yield '    peer[0] = peer[0] + 1'
        yield '    row[1] = stamp'

    def digest(name, include_peer):
        extra = ' + peer[0]*1000000' if include_peer else ''
        return f'{name}[0]*10000 + {name}[1]*100 + {name}[-1]{extra}'

    yield f'fold_{k} :: fn(flag: bool) -> int {{'
    yield from unpack(True)
    yield '    return ' + digest('row' if case.direct else 'owner', case.peer)
    yield '}'
    yield f'move_{k} :: proc(flag, accept: bool) -> int {{'
    yield from unpack(False)
    if case.direct:
        yield '    alias := row'
        yield '    view := alias[:]'
    yield '    slot: []int'
    negative = cfg['guard'] == 'negative'
    callee = 'reject' if negative else 'install'
    yield f'    result := {callee}(&slot, {case.transfer}, accept)'
    negated = negative != (cfg['test'] == 'inverted')
    yield '    if ' + ('!' if negated else '') + 'result {'
    for i, use in enumerate(reversed(case.caller)):
        if i:
            yield '    } else {'
        yield f'        defer delete({use.release})'
        name = use.read
        sign = '-' if use.sign == -1 else ''
        value = digest(name, case.peer and case.peer_cleanup != 'discard')
        yield f'        return {sign}({value})'
    yield '    }'
    yield '}'
    yield f'run_{k} :: proc(log: ^Log, flag, accept: bool) -> int {{'
    yield f'    score := move_{k}(flag, accept)'
    yield '    note(log, score)'
    yield from p.emit_block(case, case.observer, direct=direct_calls)
    yield '}'
    for accept in ('false', 'true'):
        yield f'run_{k}_{accept} :: proc(log: ^Log, flag: bool) -> int {{'
        yield f'    return run_{k}(log, flag, {accept})'
        yield '}'


def source(cases, *, control=None, header=p.HEADER, direct_calls=False, compare_runtime=False):
    """One batched #run. Rejections are checked individually, with no entry calls."""
    cases = tuple(cases)
    require(cases and len({c.seed for c in cases}) == len(cases), 'ambiguous batch')
    require(control is None or len(cases) == 1 and control in controls(cases[0]), 'isolate controls')
    # Isolate bad definitions from downstream attempts to use a missing proof.
    producer_only = control in PRODUCER
    lines = [header]
    for guard in ('positive', 'negative'):
        if not producer_only and any(c.config['guard'] == guard for c in cases):
            lines.append(contract(guard == 'negative'))
    main, folds = ['main :: proc() {'], []
    for case in cases:
        lines.extend(declarations(case, producer_only, direct_calls=direct_calls))
        if control:
            continue
        for flag in ('false', 'true'):
            index = len(folds)
            folds.append(f'    values[{index}] = fold_{case.seed}({flag})')
            if compare_runtime:
                main.append(f'    runtime_{index} := #runtime fold_{case.seed}({flag})')
            for accept in ('false', 'true'):
                if compare_runtime:
                    main.append(f'    fmt.print(runtime_{index}, " ", sep="")')
                main.append(f'    verify(run_{case.seed}_{accept}, {flag}, folded[{index}])')
    if folds:
        lines += [f'fold_all :: fn() -> [{len(folds)}]int {{', f'    values: [{len(folds)}]int',
                  *folds, '    return values', '}', 'folded :: #run fold_all()']
    return '\n'.join((*lines, *main, '}', ''))
