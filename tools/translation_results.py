"""Replay individual named result boundaries in actual application output.

A boundary-checked row covers the fixed return layout and copy operation, conditional
on equal incoming slot values. It says nothing about reachability, preceding
writes, callback scheduling, the rest of the body or the project verdict.
A layout-only row covers just the result names, types and member layouts.
"""

import argparse
from collections import Counter
import json
from pathlib import Path

if __package__:
    from . import translation_artifacts as artifacts, translation_pair as pair, verify_translation as verify
    from .translation_sites import Outside, match, require
else:
    import translation_artifacts as artifacts, translation_pair as pair, verify_translation as verify
    from translation_sites import Outside, match, require


def named(tree, i):
    n = tree.nodes[i]
    if n['kind'] != 'Procedure' or i in tree.synthetic:
        return False
    # The frontend may synthesize an identifier for an unnamed component.
    # Its span points at the type and must never be read as a result name.
    for sig in tree.indices[i]:
        if tree.kinds[sig] != 'ProcedureType':
            continue
        result = tree.nodes[sig]['roles'].get('results')
        for j in tree.indices[sig]:
            if tree.kinds[j] != 'Fields' or [tree.nodes[j]['start'], tree.nodes[j]['end']] != result:
                continue
            for f in tree.indices[j]:
                if tree.kinds[f] != 'Field':
                    continue
                for at in tree.nodes[f]['lists']['names']:
                    if any(child not in tree.synthetic and [tree.nodes[child]['start'], tree.nodes[child]['end']] == at
                           for child in tree.indices[f]):
                        return True
    return False


def procedures(u):
    """Index by the actual identifier, including nested declarations."""
    for i, n in enumerate(u.ns):
        if n['kind'] != 'Procedure' or i in u.t.synthetic:
            continue
        parent = u.ns[n['parent']]
        if parent['kind'] == 'Declaration' and len(parent['lists']['names']) == 1:
            a, b = parent['lists']['names'][0]
            yield i, a, b


def exits(u, proc):
    # Ignore nested procedures and synthetic comprehension returns.
    return [(n['start'], len(n['lists']['values'])) for i, n in enumerate(u.ns)
            if n['kind'] == 'Return' and i not in u.t.synthetic and u.ancestor(i, {'Procedure'}) == proc]


def copied(spans, start, stop):
    # A source map is only a proposal. The file audit checked the bytes
    # and continuity. The new tree must independently agree on each site.
    positions = [lo + start - a for lo, _, _, a, b, _, exact in spans if exact and a <= start and stop <= b]
    require(len(positions) == 1, f'source byte {start}, need one copied site for this boundary')
    return positions[0]


def shape_of(side, u, proc):
    results = u.role(u.role(proc, 'type'), 'results')
    require(results is not None and u.kinds[results] == 'Fields', 'missing named results')
    fields = side.types.field_types(u, results)
    require(fields and all(x not in ('', '_') for x, _ in fields)
            and len({x for x, _ in fields}) == len(fields), 'need distinct named results')
    checks = []
    for _, ty in fields:
        # An unresolved type with no representation on either side is
        # not a successful comparison of two layouts.
        width, align = ty.layout(side.types.word)
        checks.append(f'ThorIdentity.layout {side.types.word} {ty.lean()} = some ⟨{width},{align}⟩')
    return pair.fields(fields), checks


def boundary(before, after, key, proc, start, stop, spans, targets):
    u, v = before.ws.units[key], after.ws.units[key]
    left, a = shape_of(before, u, proc)
    offset = copied(spans, start, stop)
    match(offset in targets, 'copied name does not introduce a target procedure')
    target, end = targets[offset]
    match(u.t.spelling((start, stop)) == v.t.spelling((offset, end)), 'procedure name changed')
    right, b = shape_of(after, v, target)
    match(left.subst({}) == right.subst({}), 'named result order or type changed')
    src = exits(u, proc)
    bare = sum(arity == 0 for _, arity in src)
    copy = None
    if bare and before.fixed_value(left) and after.fixed_value(right):
        copy = 'fixed'
    elif bare and before.fixed_value(left, allow_inline=True) and after.fixed_value(right, allow_inline=True):
        copy = 'inline-prefix'
    if copy:
        dst = exits(v, target)
        expected = [(copied(spans, at, at + len('return')), arity) for at, arity in src]
        match(expected == dst, 'return site, order or explicit value count changed')
    return left, right, len(src), bare, copy, a + b


def propose(compiler, snapshots, arch):
    units = {key: (p, raw.decode(), front, data.decode()) for key, (p, raw, front, data, _) in snapshots.items()}
    trees = [pair.Tree(path, raw, front).check() for path, raw, front, _, _ in snapshots.values()]
    if not any(named(tree, i) for tree in trees for i in range(len(tree.nodes))):
        return [], []
    before, after = (pair.Side(ws, arch) for ws in pair.read_pair(compiler, units))
    rows, goals = [], []
    for key, u in before.ws.units.items():
        targets = {start: (i, end) for i, start, end in procedures(after.ws.units[key])}
        for proc, start, end in procedures(u):
            if not named(u.t, proc):
                continue
            row = dict(file=key, procedure=u.t.spelling((start, end)), byte=start)
            rows.append(row)
            try:
                a, b, total, bare, copy, checks = boundary(before, after, key, proc, start, end, snapshots[key][4], targets)
            except Outside as exc:
                row.update(status='unsupported', detail=str(exc))
                continue
            row.update(status='pending', returns=total, bare=bare, results=[name for name, _ in a.fields()])
            goals.append((a.lean(), b.lean(), copy, checks))
    return rows, goals


def replay(rows, goals, engine):
    pending = [row for row in rows if row['status'] == 'pending']
    match(len(pending) == len(goals), 'missing named result obligation')
    if not pending:
        return
    lean, script = engine
    code = ['import ThorFlow', 'open ThorFlow', 'set_option maxRecDepth 8192',
            'def nilEnv : ThorIdentity.Env := fun _ => none']
    for i, (a, b, copy, checks) in enumerate(goals):
        code.append(f"""
private def a{i} : ThorIdentity.TypeTerm := {a}
private def b{i} : ThorIdentity.TypeTerm := {b}
example : ThorIdentity.equal nilEnv nilEnv a{i} b{i} = true := by decide +kernel
""")
        code.extend(f'example : {goal} := by decide +kernel' for goal in dict.fromkeys(checks))
        if copy is None:
            continue
        if copy == 'inline-prefix':
            code.append(f"""
private def src{i} := ThorIdentity.canonical nilEnv a{i}
private def dst{i} := ThorIdentity.canonical nilEnv b{i}
example : InlineResult.supported src{i} && InlineResult.supported dst{i} := by decide +kernel
example (slot : String → Nat) :
    InlineResult.exit slot dst{i} true = InlineResult.exit slot src{i} false := by
  have same : dst{i} = src{i} := by decide +kernel
  rw [same, InlineResult.copy]
""")
            continue
        match(copy == 'fixed', 'unknown result copy rule')
        code.append(f"""
example : valueType a{i} && valueType b{i} := by decide +kernel
example (slot : String → Nat) :
    nativeExit slot (resultSlots "" b{i}) true = nativeExit slot (resultSlots "" a{i}) false := by
  have same : resultSlots "" b{i} = resultSlots "" a{i} := by decide +kernel
  rw [same, named_exit]
""")
    script.write_text('\n'.join(code), encoding='utf-8')
    lean(str(script))
    for row, (_, _, copy, _) in zip(pending, goals, strict=True):
        row['status'] = 'boundary-checked' if copy else 'layout-only'
        if copy:
            row['copy'] = copy


def check(compiler, path, engine, mode='normal'):
    snapshots = {}
    guard = artifacts.ArtifactInputs()
    evidence = artifacts.collect(compiler, path, mode, snapshots=snapshots, guard=guard)
    try:
        rows, goals = propose(compiler, snapshots, evidence['target']['arch'])
    except Outside as exc:
        return dict(project=path.name, status='unsupported', detail=str(exc))
    replay(rows, goals, engine)
    guard.check()
    inputs = {k: dict(source=artifacts.sha(raw), target=artifacts.sha(data))
              for k, (_, raw, _, data, _) in snapshots.items()}
    return dict(project=path.name, status='inventory', inputs=inputs, sites=rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--compiler', type=Path, required=True)
    cli.add_argument('--comptime', choices=artifacts.MODES, default='normal')
    cli.add_argument('projects', type=Path, nargs='+')
    args = cli.parse_args()
    counts = Counter()
    with verify.kernel(verify.PROJECT_MODELS) as engine:
        for path in args.projects:
            row = check(args.compiler, path.resolve(), engine, args.comptime)
            counts.update([row['status']] + [s['status'] for s in row.get('sites', ())])
            print(json.dumps(row, sort_keys=True), flush=True)
    return 2 if counts['unsupported'] or counts['layout-only'] else 0


if __name__ == '__main__':
    raise SystemExit(main())
