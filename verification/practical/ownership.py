"""Check the practical ownership lemmas against the existing source definitions."""
from pathlib import Path
import json
import os
import re
import shutil
import tempfile

from verification.phase3 import check as phase

HERE = Path(__file__).resolve().parent / 'proofs'
RECORD = HERE.parent / 'ownership.json'


def prepare(root, cache, extra=()):
    """Use the Phase 3 generator, omitting unrelated downstream modules."""
    src, tail, review, tasks, _ = phase.foundation()
    search = os.pathsep.join(map(str, (root, cache)))
    phase.library.extra(root, search)
    phase.compile_clean(root, search, src, phase.revision(phase.ROOT, review))
    needed = {}
    queue = ['P3GeneralLifetimeCases', 'P3GeneralSpecCustody', *extra]
    while queue:
        name = queue.pop()
        if name in needed or name not in phase.TAIL:
            continue
        if name == 'P3Goals':
            code = phase.proof_tasks.module(tail, tasks)
        elif name == 'P3Bridges':
            code = phase.bridges.module(tail, tasks)
        else:
            code = phase.base.read(phase.HERE / (name + '.lean')).decode()
        needed[name] = code
        queue.extend(re.findall(r'^import +(\w+)', code, re.M))
    if any(re.search(r'^import +P3Index\b', code, re.M) for code in needed.values()):
        phase.lean(root, search, 'P3Index', phase.library.index_module(review, phase.base.coverage()))
    phase.compile_group(root, search, {n: needed[n] for n in phase.TAIL if n in needed}, 4)
    return search


# A missing theorem must fail the audit, even if all remaining ones compile.
MODULES = {
    'OwnJoin': 'permits_live issued widen_covers transfer whole_live cannot_replay',
    'OwnBranches': 'return_key add_keeps grouped all_paths Slots.use group_read',
    'OwnIteration': ('newest_first after_cleanup targets merged aligned_out unwind_simulates '
                     'scan_all checked_walk'),
    'OwnEffects': ('exact_path borrow ticket_bound ordered_widen released cleanup_step '
                   'cleaned final_owner'),
    'OwnWitness': 'permissions distinctions dropped_third loop_edges cleanup_order invalid_evidence',
    'OwnSource': ('physical_read selected_read whole_end forwarding callback_read old_ticket '
                  'read_live revoked_read'),
    'OwnVerdict': 'walk_read checked_legal safe_report failed_report',
    'OwnExamples': ('passed fresh link geometry exactA releaseOk permission stale_distinct '
                    'safe failure no_fake physical_controls'),
    'OwnCustody': 'removed outstanding returned caller_cases displaced_case',
    'OwnComposition': ('route_iff callback_after_loop reset_tracks local_step two_steps '
                       'displaced_callback alias_failure no_blind_approval observed_failure'),
    'OwnGrid': '',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def declarations(name, code):
    spaces = re.findall(r'^namespace (\S+)', code, re.M)
    found = re.findall(r'^theorem (\S+)', code, re.M)
    phase.need(len(spaces) == 1 and spaces[0].startswith('Practical.Own')
               and found == MODULES[name].split(), 'changed theorem inventory in '+name)
    return [spaces[0]+'.'+n for n in found]


def dependencies(names, text):
    results = {}
    # Lean wraps long axiom lists. Check each complete response in order.
    normalized = ' '.join(text.split())
    for name in names:
        response = re.match(r"'" + re.escape(name) +
                            r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])(?= |$)",
                            normalized)
        phase.need(response and name not in results, 'missing or duplicate audit for '+name)
        used = set(response[1].split(', ')) if response[1] else set()
        phase.need(used <= ALLOWED, 'unexpected dependencies for '+name+': '+str(used-ALLOWED))
        results[name] = sorted(used)
        normalized = normalized[response.end():].strip()
    phase.need(not normalized, 'unexpected audit output')
    return results


# The independent executable grid imports only these five modules.
GRID = ('OwnJoin','OwnBranches','OwnIteration','OwnEffects','OwnWitness')


def build_grid(root):
    for name in GRID:
        phase.lean(root, str(root), name, phase.base.read(HERE/(name+'.lean')).decode())


def check(root, search, *, grid=None):
    from .ownership_grid import compare
    phase.need({p.stem for p in HERE.glob('Own*.lean')} == MODULES.keys(), 'changed ownership modules')
    names, sources = [], {}
    for name in MODULES:
        code = phase.base.read(HERE/(name+'.lean'))
        sources[name] = phase.base.digest(code)
        names.extend(declarations(name, code.decode()))
        if grid and name in GRID:
            phase.need(phase.base.read(grid/(name+'.lean')) == code, 'changed grid source')
            shutil.copyfile(grid/(name+'.olean'), root/(name+'.olean'))
        else:
            phase.lean(root, search, name, code.decode())
    audit = 'import OwnComposition\n' + ''.join('#print axioms '+n+'\n' for n in names)
    (root/'Audit.lean').write_text(audit)
    output = phase.base.run(['lean','-DwarningAsError=true','Audit.lean'], root, search)
    used = dependencies(names, output)
    rows = phase.base.run(['lean','-DwarningAsError=true','--run','OwnGrid.lean'], root, search)
    counts = compare(rows.splitlines())
    return dict(theorems=used, sources=sources, grid=counts)


def recorded():
    """Check the saved inventory only. Kernel validation still needs check()."""
    report = json.loads(phase.base.read(RECORD))
    codes = {m: phase.base.read(HERE/(m+'.lean')) for m in MODULES}
    names = [n for m,code in codes.items() for n in declarations(m,code.decode())]
    phase.need(report['sources'] == {m: phase.base.digest(b) for m,b in codes.items()},
               'ownership sources changed')
    phase.need(set(names) == report['theorems'].keys() and len(names) == len(set(names))
               and all(set(used) <= ALLOWED for used in report['theorems'].values()),
               'ownership inventory changed')
    return report


def main():
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write', action='store_true', help='refresh the local Lean inventory after review')
    args = cli.parse_args()
    phase.verify_files()
    cache = phase.base.prepare()
    with tempfile.TemporaryDirectory(prefix='.ownership-', dir=cache.parent) as d:
        root = Path(d)
        search = prepare(root, cache)
        report = check(root, search)
    if args.write:
        RECORD.write_bytes(phase.base.canonical(report))
    phase.need(recorded() == report, 'ownership dependencies or comparison results changed')
    print(len(report['theorems']), 'checked declarations, grid', report['grid'])


if __name__ == '__main__':
    main()
