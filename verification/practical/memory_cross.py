"""One operation stream, three independent observations of memory safety."""
from dataclasses import asdict
from itertools import chain
import json
from pathlib import Path

from . import memory_mixed as mixed
from tools.translation_gate import digest, fingerprint, require

# Additional sequences are disjoint from the original four rounds.
EXTRA = (1024, 940277)


def scenarios():
    yield from mixed.scenarios()
    yield from mixed.scenarios(*EXTRA)


def packet(s):
    ops = ('assign', 'save', 'rotate', 'shadow', 'deferred', 'renew', 'loop', 'offset', 'copy')
    words = [('local', 'field', 'row').index(s.shape),
             ('index', 'fn', 'generic', 'forward').index(s.reader),
             ('a', 'b').index(s.release), ('now', 'before', 'after').index(s.order)]
    for op in s.actions:
        require(0 <= op.offset < 3, 'unrepresentable displacement')
        words.append(18 * ops.index(op.kind) + 6 * ('yes', 'no', 'all').index(op.guard)
                     + 3 * ('a', 'b').index(op.owner) + op.offset)
    return ' '.join(map(str, words))


def packets(cases):
    return ''.join(packet(s) + '\n' for s in cases)


def expected(cases):
    for i, s in enumerate(cases):
        paths = [mixed.execute(s, flag) for flag in (True, False)]
        require(not any(path.outstanding for path in paths), 'unexpected retained owner')
        yield f'mixed {i} ' + ' '.join(o.fault or str(o.value) for o in paths)


def identity(cases):
    return fingerprint([[asdict(s), packet(s), [digest(p.source.encode()) for p in s.entries()]]
                        for s in cases])


def check_production(plan, rows, *, judge=None):
    from . import memory_campaign as campaign
    if judge is None:
        judge = campaign.issue
    results = {}
    for p, row in zip(chain(plan, (p for p in plan if p.checked)), rows, strict=True):
        command = 'vet' if not p.checked or p.name in results else 'transpile'
        # Require exact decisions on this corpus. A refusal must point at
        # the modeled read, and an adverse verdict must include its trace.
        expected = ('refused' if p.checked else 'unsafe') if p.fault else (
            'accepted' if command == 'transpile' else 'safe')
        require((row['name'], row['command']) == (p.name, command), 'reordered or missing result')
        require(row['expected'] == ('invalid' if p.fault else 'valid'), p.name + ': bad label')
        require(not row.get('mismatch') and not judge(p, row), p.name + ': disagreement')
        require(row['result'] == expected, p.name + ': ' + row['result'])
        require(bool(row['trace']) == (expected == 'unsafe') and
                bool(row['errors']) == (expected == 'refused') and not row['reason'],
                p.name + ': diagnostic inconsistent with verdict')
        results[p.name] = command
    require(len(results) == len(plan) and set(results.values()) == {'vet'}, 'missing vet result')


def check_records(log: Path, plan, *, judge=None):
    from .memory_compare import signature
    plan = list(plan)
    first = log.with_suffix('.log').read_text().splitlines()[0].split()
    require(len(first) == 5 and first[:4] == ['programs', str(len(plan)),
            fingerprint(list(map(signature, plan))), 'compiler'], 'campaign source mismatch')
    with log.open() as f:
        check_production(plan, map(json.loads, f), judge=judge)
    return first[-1]


def container_cases():
    """The products emit two concrete callers followed by a checked body, if applicable."""
    from . import memory_products as products
    for group in (products.growth, products.maps, products.keys, products.arenas,
                  products.nested, products.loops, products.compositions,
                  products.returns, products.specialties, products.budgets):
        entries = iter(group())
        for yes in entries:
            no = next(entries)
            prefix = yes.name.removesuffix('-true')
            require(no.name == prefix + '-false', 'unpaired container cases')
            sources = (yes, no)
            if yes.family not in ('maps', 'keys', 'arena'):
                fn = next(entries)
                sources += (fn,)
                require(fn.name == prefix + '-fn' and fn.paths == yes.paths + no.paths,
                        'function cases do not match the concrete calls')
            # Resolved storage effects only. Preserve the different Thor
            # source spellings and operations through their full source IDs.
            family, *parts = prefix.replace('maps--2-', 'maps-negative-').split('-')
            if family == 'growth':
                op, capacity, shape, offset, reader, mode = parts
                require(op in ('resize', 'shrink', 'append', 'reserve'), 'unknown growth')
                words = [0, capacity, offset, ('keep', 'refresh', 'save', 'header').index(mode)]
            elif family == 'maps':
                key, op, when, reader, offset, drop = parts
                words = [1, ('replace', 'remove', 'clear', 'other').index(op),
                         ('before', 'after', 'alias').index(when), offset, ('a', 'b').index(drop)]
            elif family == 'keys':
                op, edit, when, length = parts
                words = [2, ('copy', 'clone', 'union', 'difference').index(op),
                         ('erase', 'clear', 'other').index(edit), ('late', 'early', 'defer').index(when)]
            elif family == 'arena':
                shape, reader, offset, reset, select = parts
                require(reset in ('reset', 'destroy', 'defer'), 'unknown arena operation')
                words = [3, offset, ('old', 'other', 'replace', 'saved').index(select)]
            elif family == 'nested':
                form, offset, reader, op, select, drop = parts
                words = [4, int(form in ('slice', 'shared')), offset,
                         ('replace', 'rotate', 'subview').index(op),
                         ('old', 'new', 'saved', 'other').index(select), ('a', 'b').index(drop)]
            elif family == 'loops':
                count, op, shape, reader, drop, saved = parts
                words = [5, count, ('skip', 'break', 'defer', 'swap').index(op), ('a', 'b').index(drop),
                         ('False', 'True').index(saved)]
            elif family == 'compose':
                factory, through, reader, shape, offset, order, drop = parts
                words = [6, offset, ('fixed', 'conditional').index(order), ('a', 'b').index(drop)]
            elif family == 'exits':
                shape, reader, drop, flip, control, *timing = parts
                words = [7, ('a', 'b').index(drop), ('False', 'True').index(flip),
                         ('early', 'switch', 'block', 'continue').index(control),
                         ('read-first', 'delete-first', 'eager', 'saved').index('-'.join(timing))]
            elif family == 'specialize':
                typ, order, cb, release, select, offset, holder = parts
                words = [8, ('first', 'last').index(order), ('a', 'b', 'late').index(release),
                         ('left', 'right').index(select), offset]
            elif family == 'budget':
                count, reader, shape, drop, cond = parts
                words = [9, count, ('a', 'b').index(drop), ('False', 'True').index(cond)]
            else:
                raise ValueError(family)
            yield ' '.join(map(str, words)), yes.paths + no.paths, [digest(p.source.encode()) for p in sources]


def container_rows():
    for i, (_, paths, _) in enumerate(container_cases()):
        require(not any(p.outstanding for p in paths), 'container retained owner')
        yield f'containers {i} ' + ' '.join(p.fault or str(p.value) for p in paths)


def answers():
    yield from expected(scenarios())
    yield from container_rows()


def inputs():
    return fingerprint([identity(scenarios()), [(p, src) for p, _, src in container_cases()]])


def write_inputs(root):
    (root / 'MsCases.txt').write_text(packets(scenarios()), encoding='ascii')
    (root / 'MsContainers.txt').write_text(''.join(p + '\n' for p, _, _ in container_cases()),
                                           encoding='ascii')


def verify(directory, proof):
    """Compare archived static observations to the same sources audited in Lean."""
    require(proof['campaign'] == inputs(), 'different Thor inputs')
    require(proof['answers'] == fingerprint(list(answers())), 'different model answers')
    require(proof['grid']['mixed'] == mixed.DEFAULT_COUNT + EXTRA[0], 'missing Lean observations')
    require(proof['grid']['containers'] == sum(1 for _ in container_cases()), 'missing product observations')
    from . import memory_products as products
    hashes = {check_records(directory / f'{name}.jsonl', plan) for name, plan in [
        ('one', products.round_one()), ('two', products.round_two()), ('three', products.round_three()),
        ('four', mixed.cases()), ('held', mixed.cases(*EXTRA))]}
    require(len(hashes) == 1, 'compiler changed between campaigns')
    return hashes.pop()


if __name__ == '__main__':
    import argparse
    from . import safety_proof
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    print('All shared sequences matched for compiler', verify(parser.parse_args().directory,
                                                         safety_proof.recorded()))
