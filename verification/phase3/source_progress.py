"""Track the minimal language specification independently of compiler verification."""
from collections import Counter
from datetime import datetime
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SHARED = {'+forms', '+scope', '+types', '+state', '+composition', '+program'}
# Planning bands in active minutes. Each open decision counts once.
BANDS = {'S': (15, 30), 'M': (30, 60), 'L': (60, 120)}


def rows(text):
    for line in text.splitlines():
        if line.startswith('| ') and not line.startswith('| ---'):
            yield [s.strip() for s in line.strip('|').split('|')]


def reference(key, evidence):
    """Require an actual definition, never award credit for the existence of a test."""
    module, _, name = evidence.partition('.')
    if not re.fullmatch(r'[A-Za-z0-9]+', module) or not name:
        raise ValueError(f'Invalid evidence for {key}: {evidence}')
    path = HERE / f'P3{module}.lean'
    decl = (r'^(?:(?:noncomputable|partial) )?(?:def|structure|abbrev|inductive) '
            + re.escape(name) + r'(?=[\s(]|$)')
    if not path.is_file() or not re.search(decl, path.read_text(), re.MULTILINE):
        raise ValueError(f'Missing definition for {key}: {evidence}')


def inventory(text):
    families = (HERE / 'semantic-review.md').read_text().split('## Language\n')[1].split('## Command policy')[0]
    required = {r[0] for r in list(rows(families))[1:]}
    seen = set()
    earned = 0
    for key, local, composition, scope in list(rows(text))[1:]:
        if key in seen or not scope:
            raise ValueError(f'Invalid work row for {key}')
        seen.add(key)
        for cell in (local, composition):
            if cell not in BANDS:
                reference(key, cell)
                earned += 1
    diff = (required | SHARED) ^ seen
    if diff:
        raise ValueError(f'Check families {sorted(diff)}')
    return earned, 2 * len(seen)


def pending(work):
    return [(key, kind, cell) for key, local, composition, _ in list(rows(work))[1:]
            for kind, cell in [('local', local), ('composition', composition)] if cell in BANDS]


def plan_minutes(gaps):
    return tuple(sum(BANDS[cell][i] for _, _, cell in gaps) for i in (0, 1))


def estimates(history):
    """Keep earned progress separate from changes to the estimated scope."""
    last = None
    timeline = []
    corrections = 0
    for stamp, seconds, credit, size, adjustment, _ in list(rows(history))[1:]:
        now = datetime.strptime(stamp, '%Y-%m-%d %H:%M')
        t, earned, total, delta = map(int, [seconds, credit, size, adjustment])
        if (t < 0 or (last and (now < last or t <= timeline[-1][0]))
                or not 0 <= earned <= total or total <= 0):
            raise ValueError(f'Invalid checkpoint at {stamp}')
        last = now
        corrections += delta
        done = earned - corrections
        timeline.append((t, done))
        # The first score is inherited work. Its elapsed setup time
        # and all scores from the archived goal contribute zero speed.
        remaining = None
        if len(timeline) >= 4:
            start, base = timeline[-4]
            first, initial = timeline[0]
            recent = (done-base)/(t-start)
            average = (done-initial)/(t-first)
            if min(average, recent) > 0:
                remaining = (total-earned)/((average+recent)/2)
        yield stamp, t, earned, total, remaining


def pace_check(snapshots, history):
    """Compare completed intervals with what the prior ETA predicted.

    An estimate made after an interval cannot be used to predict that
    interval. Exclude any scope adjustment from measured forward progress.
    """
    intervals = []
    changes = list(rows(history))[2:]
    for prior, current, change in list(zip(snapshots, snapshots[1:], changes))[-3:]:
        _, start, before, total, eta = prior
        if not eta:
            continue
        _, end, after, _, _ = current
        predicted = (end-start) * (total-before) / eta
        intervals.append((predicted, after-before-int(change[4])))
    return len(intervals), sum(x for x, _ in intervals), sum(y for _, y in intervals)


def recent_eta(snapshots, history):
    """Use the same three intervals as the estimator, excluding the initial credit."""
    if len(snapshots) < 4:
        return None
    _, start, before, _, _ = snapshots[-4]
    _, end, earned, total, _ = snapshots[-1]
    gain = earned - before - sum(int(r[4]) for r in list(rows(history))[-3:])
    return (end-start)*(total-earned)/gain if gain > 0 else None


def report(text):
    work, history = text.split('## History')
    counts = inventory(work)
    snapshots = list(estimates(history))
    if not snapshots or snapshots[-1][2:4] != counts:
        raise ValueError(f'Log a checkpoint for earned/total {counts}.')
    stamp, t, earned, total, seconds = snapshots[-1]
    gaps = pending(work)
    areas = total // 2
    local = sum(kind == 'local' for _, kind, _ in gaps)
    print(f'{stamp} UTC   Minimal specification {earned}/{total} ({100*earned/total:.1f}%)'
          f'   {t/3600:.2f} active hours on this goal')
    print(f'Local rules cited {areas-local}/{areas}. '
          f'Composition cited {areas-len(gaps)+local}/{areas}.')
    if not gaps:
        print('All decisions recorded. Confirm no unspecified Thor inputs remain.')
        return
    sizes = Counter(cell for _, _, cell in gaps)
    lo, hi = plan_minutes(gaps)
    print(f'{len(gaps)} open decisions ({sizes["S"]} small, {sizes["M"]} medium, '
          f'{sizes["L"]} large). Planning estimate {lo/60:.2f}–{hi/60:.2f} active hours.')
    if len(snapshots) < 4:
        print(f'Low confidence. Only {len(snapshots)-1} of 3 intervals measured on this scope.')
    elif seconds is None:
        print('No positive recent or overall pace. Reassess the open estimates.')
    else:
        print(f'Pace projection {seconds/3600:.1f} active hours. '
              f'Last three intervals alone {recent_eta(snapshots, history)/3600:.1f}.')
    n, predicted, actual = pace_check(snapshots, history)
    if n:
        print(f'Prior pace forecasts over {n} recent intervals predicted {predicted:.1f} '
              f'decisions. Actual progress after adjustments was {actual}.')


if __name__ == '__main__':
    report((HERE / 'source-progress.md').read_text())
