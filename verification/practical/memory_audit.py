"""Reconcile the Stage 1 planning tables. A classification earns no proof credit."""
import argparse
from collections import Counter
from pathlib import Path
import re

from tools import check_vet_proof, check_vet_source, translation_gate as gate
from tools import translation_assumptions, translation_post
from tools.translation_correspondence import LEDGER, SIGNATURES, check_fields
from verification.phase3 import check, completion_audit

HERE = Path(__file__).resolve().parent
DOCS = HERE.parent / 'phase3'


def require(ok, why):
    if not ok:
        raise ValueError(why)


def review_rules(report, text, audit):
    rules = report['rules']
    scopes = {(k, n) for k, rule in rules.items() for n, item in rule['obligations'].items()
              if not item['model']}
    routes = Counter((key, field) for route in report['correspondence']['routes']
                     for key in route['rules'] for field in route if field != 'rules')
    require(routes == Counter(scopes), 'scope/dependency route mismatch')
    entries = {}
    for row in text.splitlines():
        if not row.startswith('| ['):
            continue
        name, count, link, extent, interaction, reason = row.strip('|').strip().split(' | ')
        key = name.split(']')[0][1:]
        require(key in rules and key not in entries and reason.strip(), f'bad or duplicate row {key}')
        require(name == f'[{key}](../../docs/language-rules.md#{key})', f'wrong rule link {key}')
        established = [g for g in rules[key]['obligations'].values() if g['model']]
        require(int(count) == len(established) and all(g['claims'] for g in established),
                f'scoped obligations changed for {key}')
        links = set()
        for item in established:
            for proof in item['claims']:
                src = report['theorems'][proof]
                links.add(f"[{proof}](../../{src['file']}#L{src['line']})")
        require(link in (links or {'—'}), f'wrong example for {key}')
        entries[key] = extent, interaction
    require(entries.keys() == rules.keys(), 'missing rule rows')
    assigned = {(k, n): code for k, pair in entries.items()
                for n, code in zip(('extent', 'interaction'), pair)}
    representation, = re.findall(r'^\*\*index-sequence/representation · (\w+)\.', text, re.M)
    assigned['index-sequence', 'representation'] = representation
    require(assigned.keys() == scopes, 'open obligations changed')
    require(all(re.fullmatch(r'X|[DLP][2-7]', c) for c in assigned.values()), 'invalid stage')
    by_kind = Counter(c[0] for c in assigned.values())
    by_stage = Counter(c[-1] for c in assigned.values())
    require(by_kind == dict(L=18, P=101, D=10, X=60), 'review classification totals')
    require([by_stage[str(i)] for i in range(2, 8)] == [35, 39, 34, 11, 5, 5],
            'review stage totals')
    # Totals alone miss swaps between a definition gap and a missing premise.
    gaps = Counter((code, f'{key}/{field}') for (key, field), code in assigned.items()
                   if code.startswith('D'))
    groups = re.findall(r'^\| (D[2-7]) \| ([^|]+) \| .+ \|$', audit, re.M)
    listed = Counter((stage, item) for stage, items in groups
                     for item in re.findall(r'`([\w-]+/\w+)`', items))
    require(len(groups) == 5 and listed == gaps, 'definition gap handoffs changed')
    print(f'{len(rules)} rules, {len(scopes)} open items. {dict(by_kind)}')


def review_production(index, ledger, text):
    slots = [r['slot'] for r in ledger['rows']]
    check.check_production_slots(index, slots)
    require(gate.load(DOCS / 'b10/review.json') == completion_audit.binding_review(),
            'production handoff changed')
    # A list of identical slot names can still hide changed hypotheses,
    # a different witness or a new trusted input. Follow the nested review.
    controls = gate.load(completion_audit.REVIEW)['controls']
    path = completion_audit.AUDIT / 'obligations.json'
    require(gate.digest(path.read_bytes()) == controls[path.name] and ledger == gate.load(path),
            'production duties or trust boundary changed')
    _, rest = text.split('<!-- production rows -->')
    table, _ = rest.split('<!-- end production rows -->')
    listed = [slot for line in table.splitlines() if line.startswith('| `')
              for slot in re.findall(r'`([\w.]+)`', line.split('|')[1])]
    require(Counter(listed) == Counter(slots), 'missing or duplicate production duty')
    print('One observer and 28 open production proofs. External binding still unset.')


def review_fields(structures, fields):
    # The signature hash covers the Lean type. A stale assignment of that
    # type's premises to implementation duties can leave the hash unchanged.
    # Reconstruct links independently. Don't repair a stale export in place.
    fresh = {name: dict(binders=[dict(name=b['name'], proposition=b['proposition'])
                                for b in row['binders']])
             for name, row in structures.items()}
    check_fields(fresh, fields)
    for name, row in structures.items():
        for actual, expected in zip(row['binders'], fresh[name]['binders'], strict=True):
            require(actual.get('requirements') == expected.get('requirements'),
                    f"{name}.{actual['name']}: changed premise duties")


def review_premises(report, export):
    records = {key: export[key] for key in ('theorem', 'structure')}
    data = gate.load(LEDGER)
    require(check_vet_proof.premise_index(records, data) == gate.load(SIGNATURES)
            == export.get('signatures'),
            'reviewed Lean signatures changed')
    review_fields(records['structure'], data['fields'])
    names = records['theorem']
    require(names.keys() == report['theorems'].keys(), 'different theorem inventory')
    assumptions = translation_assumptions.audit(records, data, report)
    assumptions['post'] = translation_post.kernel(names, report['rules'], frontend=True)
    require(export.get('assumptions') == assumptions, 'changed assumption or composition report')
    priority = ('fn-', 'storage-', 'contract-', 'scope-owner', 'eval-', 'vet-')
    for group, prefixes in [('all', ('',)), ('priority', priority)]:
        rules = [rule for k, rule in report['rules'].items() if k.startswith(prefixes)]
        items = [o for r in rules for o in r['obligations'].values() if o['model']]
        proofs = {n for o in items for n in o['claims'] + o['composition']}
        conditional = sum(any(b['proposition'] for b in names[n]['binders']) for n in proofs)
        actual = (len(rules), len(items), len(proofs), conditional,
                  sum(bool(o['replay']) for o in items), sum(bool(o['composition']) for o in items))
        expected = (94, 437, 1608, 1028, 294, 206) if group == 'all' else (30, 125, 314, 198, 75, 48)
        require(actual == expected, f'review {group} premise counts: {actual}')
        print(f'{group}: {len(rules)} rules, {len(items)} scoped, {len(proofs)} distinct linked '
              f'theorems, {conditional} with a proposition binder')


def check_examples():
    source = (HERE / 'memory_checks.lean.in').read_text()
    require(source.count('example :') == 15, 'review boundary example count')
    imports = re.compile(r'^import (\w+)', re.M)
    order = []

    def add(name):
        if name not in order and name != 'Std':
            module = gate.ROOT / 'proofs' / (name + '.lean')
            for dependency in imports.findall(module.read_text()):
                add(dependency)
            order.append(name)

    for name in imports.findall(source):
        add(name)
    with check_vet_source.kernel(order) as (run, script):
        script.write_text(source)
        run(str(script))
    print(f"Lean checked {source.count('example :')} boundary examples.")


def review(report, export=None):
    audit = (DOCS / 'memory-audit.md').read_text()
    review_rules(report, (DOCS / 'memory-inventory.md').read_text(), audit)
    review_production(check.production_inventory(),
                      gate.load(DOCS / 'audit/obligations.json'), audit)
    if export is not None:
        review_premises(report, export)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--premises', type=Path, help='fresh check_vet_proof.py --premises export')
    parser.add_argument('--lean', action='store_true', help='elaborate the boundary examples')
    args = parser.parse_args()
    review(gate.inventory(), gate.load(args.premises) if args.premises else None)
    if args.lean:
        check_examples()


if __name__ == '__main__':
    main()
