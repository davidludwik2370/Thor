"""Rebuild the Stage 2 storage proofs or validate the pinned evidence offline."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import tempfile

from . import ownership as own, selected
from .ownership import phase
from tools.translation_gate import digest, fingerprint, load, require, save

HERE = Path(__file__).resolve().parent / 'storage'
RECORD = HERE.parent / 'storage.json'
DOC = phase.HERE / 'storage-proof.md'
INVENTORY = phase.HERE / 'memory-inventory.md'
PIN = '57c731a301b4a9b33bd50d3ef55bb911bced03d1ef266df7ccc7126589764cbc'
MODULES = tuple('Storage' + name for name in """
    Identity Branches Effects Resize Layout Writes Checkpoint History Sequence Rights
    Graph Clone Tickets Arena Builder Sets Loans Demands Views Typed Operations
    ResizeChecks GraphChecks LoanChecks TypeChecks ContainerChecks Grid
""".split())
PREFIX = 'Practical.Storage.'


def read_sources():
    require({p.stem for p in HERE.glob('*.lean')} == set(MODULES), 'storage module list changed')
    return {name: phase.base.read(HERE/(name+'.lean')).decode() for name in MODULES}


def assignments(text, stage):
    assigned = {}
    for line in text.splitlines():
        if not line.startswith('| ['):
            continue
        rule, _, _, extent, interaction, _ = line.strip('|').strip().split(' | ')
        for scope, code in [('extent', extent), ('interaction', interaction)]:
            if code.endswith(stage):
                item = rule.split(']')[0][1:] + '/' + scope
                require(item not in assigned, 'duplicate ' + item)
                assigned[item] = code
    return assigned


def inventory(text):
    assigned = assignments(text, '2')
    rep, = re.findall(r'^\*\*index-sequence/representation · (\w+)\.', text, re.M)
    assigned['index-sequence/representation'] = rep
    require(len(assigned) == 35 and rep == 'D2', 'changed Stage 2 inventory')
    return assigned


def routes(text, assigned, names, controls, *, prefix=PREFIX):
    found = {}
    for line in text.splitlines():
        if not line.startswith('| `'):
            continue
        item, code, proof, control, scope = line.strip('|').strip().split(' | ')
        item = item.strip('`')
        require(item not in found and assigned.get(item) == code and scope, 'bad handoff ' + item)
        refs = proof.replace('`', '').split()
        witness = control.strip('`')
        require(refs and all(prefix + ref in names and ref not in controls for ref in refs),
                'missing proof for ' + item)
        require(witness in controls, 'missing control for ' + item)
        found[item] = dict(classification=code, proofs=refs, control=witness, scope=scope)
    require(found.keys() == assigned.keys(), 'missing proof handoffs')
    return found


def declarations(sources, prefix, grid):
    phase.library.dependencies(sources)
    names, controls, guards = {}, set(), []
    for mod, code in sources.items():
        space, = re.findall(r'^namespace (\S+)', code, re.M)
        require((space+'.').startswith(prefix) and 'set_option autoImplicit false' in code and
                not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe)\b', code),
                'unexpected proof boundary in ' + mod)
        ts = re.findall(r'^theorem (\S+)', code, re.M)
        gs = re.findall(r'^-- (\w+)\n#guard\b', code, re.M)
        require((ts or gs or mod == grid) and code.count('#guard') == len(gs) and
                (not gs or mod.endswith('Checks')), 'missing check labels or declarations in ' + mod)
        for t in ts:
            full = space + '.' + t
            require(full not in names, 'duplicate theorem ' + full)
            names[full] = mod
            if mod.endswith('Checks'):
                controls.add(full.removeprefix(prefix))
        guards.extend((space + '.' + g).removeprefix(prefix) for g in gs)
    require(len(set(guards)) == len(guards) and controls.isdisjoint(guards), 'duplicate control')
    return names, controls, guards


def manifest(sources):
    require(tuple(sources) == MODULES, 'storage module order changed')
    names, controls, guards = declarations(sources, PREFIX, 'StorageGrid')
    mapping = routes(DOC.read_text(), inventory(INVENTORY.read_text()), names, controls.union(guards))
    expr = phase.base.read(own.HERE/'ExprRepeat.lean')
    return dict(modules={m:digest(s.encode()) for m,s in sources.items()},
                foundation=selected.foundation(dict(sources, ExprRepeat=expr.decode())),
                ownership=digest(own.RECORD.read_bytes()), repetition=digest(expr),
                claims=names, guards=guards, handoffs=mapping)


def expected():
    # The eight source states use reuse, refusal, growth, a moved row
    # and retirement of its independently owned allocation.
    live = [True, True, False, True, True, False, True, False]
    for arms in product(live, repeat=3):
        for _ in range(2):
            yield 'branch ' + str(all(arms)).lower()
    for used, i, n, align, _ in product((0, 8, 16, 32, 40), range(6), range(6),
                                        (0, 1, 4, 8, 16), range(2)):
        ok = used <= 32 and (i+n)*8 <= used and align in (1, 4, 8)
        yield 'range ' + str(ok).lower()
    for a, b, skip in product(range(4), range(4), range(2)):
        cells = [0]*4
        cells[a] = 91
        if not skip:
            cells[b] = 92
        for v in cells:
            yield f'write 0 {v}'


def compare(rows):
    reference = list(expected())
    require(len(rows) == len(reference), 'missing or extra storage grid output')
    for i, (a, b) in enumerate(zip(rows, reference)):
        require(a == b, f'storage observation {i} expected {b}, found {a}')
    return dict(Counter(row.split()[0] for row in rows))


def statements(names, text, *, prefix=PREFIX):
    # A line of the proposition itself may start with the namespace.
    # Only a declaration head followed by the type separator starts a record.
    rows = re.split(r'(?m)^(?=@?' + re.escape(prefix) + r'[\w.]+ :)', text.strip())
    require(rows.pop(0) == '' and len(rows) == len(names), 'missing Lean statement')
    result = {}
    for name, row in zip(names, rows):
        label, _, claim = row.removeprefix('@').partition(' :')
        require(label == name and claim.strip(), 'unexpected Lean statement ' + name)
        result[name] = ' '.join(claim.split())
    return result


def inspect(root, search, sources, *, jobs=2):
    info = manifest(sources)
    expr = phase.base.read(own.HERE/'ExprRepeat.lean')
    phase.lean(root, search, 'ExprRepeat', expr.decode())
    return replay(root, search, sources, info, jobs, 'Storage', PREFIX, compare,
                  lambda: manifest(read_sources()))


def replay(root, search, sources, info, jobs, stage, prefix, comparator, current):
    modules = dict(sources)
    grid = modules.pop(stage + 'Grid')
    phase.compile_group(root, search, modules, max(1, min(jobs, 2)))
    names = list(info['claims'])
    imports = ''.join('import ' + n + '\n' for n in modules)

    def report(body):
        (root/(stage + 'Audit.lean')).write_text(imports + body)
        return phase.base.run(['lean','-DwarningAsError=true',(stage + 'Audit.lean')], root, search)

    dependencies = own.dependencies(names, report(''.join('#print axioms '+n+'\n' for n in names)))
    types = statements(names, report('set_option pp.fullNames true\n' +
                                    ''.join('#check @'+n+'\n' for n in names)), prefix=prefix)
    (root/(stage + 'Grid.lean')).write_text(grid)
    rows = phase.base.run(['lean','-DwarningAsError=true',(stage + 'Grid.lean')], root, search)
    require(info == current(), stage + ' inputs changed during kernel replay')
    return dict(info, dependencies=dependencies, statements=types, grid=comparator(rows.splitlines()))


def audit(data, pin):
    names = data['claims'].keys()
    require(names == data['statements'].keys() == data['dependencies'].keys() and
            all(set(a) <= own.ALLOWED for a in data['dependencies'].values()),
            'changed storage dependencies')
    require({k:v for k,v in data.items() if k not in ('dependencies','statements','grid')} ==
            manifest(read_sources()), 'changed storage sources or handoffs')
    require(data['grid'] == compare(list(expected())), 'changed grid')
    require(fingerprint(data) == pin, 'unreviewed storage results')
    return data


def recorded():
    selected.recorded()
    return audit(load(RECORD), PIN)


def check_current(root, search, *, jobs=2):
    """The release gate has already rebuilt Phase 3 and the ownership imports."""
    require(inspect(root, search, read_sources(), jobs=jobs) == recorded(), 'storage proof replay changed')
    print('Storage proofs', PIN, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('check','recorded','candidate'))
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if args.mode == 'recorded':
        result = recorded()
    else:
        phase.verify_files()
        sources = read_sources()
        manifest(sources)
        extra = {n for s in sources.values() for n in re.findall(r'^import (P3\w+)', s, re.M)}
        cache = phase.base.prepare()
        with tempfile.TemporaryDirectory(prefix='.storage-', dir=cache.parent) as tmp:
            root = Path(tmp)
            search = own.prepare(root, cache, extra | {'P3GeneralSpecOperators'})
            require(own.check(root, search) == own.recorded(), 'ownership mismatch')
            result = inspect(root, search, sources)
        if args.mode == 'check':
            require(result == recorded(), 'storage proof replay changed')
        else:
            require(args.out and not args.out.exists(), 'specify a new --out file')
            save(args.out, result)
    print(len(result['claims']), 'declarations', result['grid'], fingerprint(result))


if __name__ == '__main__':
    main()
