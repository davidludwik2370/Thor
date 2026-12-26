"""Set-of-concrete-paths oracle for the Lean ownership projection."""
from itertools import product
from . import bounded
from .checks import require


def bits(values):
    return ''.join('1' if t else '0' for t in values)


def states():
    for life in product('ALD', repeat=2):
        yield life, None, False
        for owner, status in enumerate(life):
            if status != 'A':
                for view in (False, True):
                    yield life, owner, view


def arm(keep, tail, other):
    return ('LD' if keep == 'a' else 'DL', int((keep == 'b') != other), tail)


def readable(paths):
    return all(owner is None or life[owner] == 'L' for life, owner, _ in paths)


def facts(paths):
    # Compute from all alternatives together. Do not construct a merged header.
    views = any(v for _, _, v in paths)
    yield views
    for o in (0, 1):
        possibilities = {life[o] for life, _, _ in paths}
        selected = [life[o] for life, chosen, _ in paths if chosen == o]
        missed = any(life[o] == 'L' and chosen != o for life, chosen, _ in paths)
        safe = all(x == 'L' for x in selected)
        yield from (s in possibilities for s in 'ALD')
        yield bool(selected)
        yield bool(selected) and missed
        yield safe
        yield bool(selected) and not (views or missed or 'D' in possibilities)
        yield bool(selected) and safe and 'D' in possibilities
        yield not selected  # read following a definite release of o


def expected():
    for paths in product(states(), repeat=2):
        yield 'pair ' + bits(facts(paths))
    for paths in product([arm(*args) for args in bounded.READ_ARMS], repeat=3):
        yield 'triple ' + bits(facts(paths)) + bits([readable(paths)])
    for a, b in product(bounded.READ_ARMS, repeat=2):
        pair = [readable([arm(*x)]) for x in (a, b)]
        yield 'read ' + bits([*pair, all(pair)])
    for a, b in product(bounded.RETURN_ARMS, repeat=2):
        # Each normal exit must transfer the selected live owner and release
        # the other allocation, whether cleanup was immediate or deferred.
        live = [set('ab') - {drop[-1:]} for _, drop in (a, b)]
        survived = [x in remaining for (x, _), remaining in zip((a, b), live)]
        unpaid = [bool(remaining - {x}) for (x, _), remaining in zip((a, b), live)]
        yield 'return ' + bits(survived + unpaid)
    for a, b, retired, c in product(range(8), range(8), range(2), range(8)):
        # Each concrete world chooses one owner. A later release affects
        # the first two alternatives only. The third has its own lifetime.
        def live(mask):
            return bool(mask & (4 if mask % 2 else 2))
        before = live(a) and live(b)
        after = before and retired not in (a % 2, b % 2)
        yield 'release ' + bits([before, after, after and live(c)])


def compare(lines):
    rows = list(expected())
    require(len(lines) == len(rows) == 2789, 'missing ownership comparisons')
    for index, (actual, want) in enumerate(zip(lines, rows)):
        require(actual == want, f'ownership row {index} expected {want}, found {actual}')
    # Compare the Lean decisions to the actual Step 6 source generators too.
    decisions = {}
    for name in ('read', 'return'):
        decisions[name] = [row.split()[1] for row in lines if row.startswith(name + ' ')]
    matched = 0
    for name, probes in bounded.products():
        read = name.startswith('read-')
        verdicts = decisions['read' if read else 'return']
        require(len(verdicts) == len(probes), 'different finite domain')
        for i, (v, p) in enumerate(zip(verdicts, probes)):
            if read:
                ok = v[:2] == '11' if '-early-' in name else v[2] == '1'
            else:
                ok = v == '1100'
            require(ok == (not p.errors), f'{name} probe {i} disagrees with Lean')
            matched += 1
    require(matched == 1224, 'incomplete branch/cleanup projection')
    return dict(rows=len(rows), source_cases=matched)

