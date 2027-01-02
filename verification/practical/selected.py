"""Selected Step 9 claims. Rebuild from source or check a pinned local inventory."""
import argparse
from pathlib import Path
import re
import tempfile

from . import ownership as own
from .ownership import phase, HERE, RECORD as OWN_RECORD
from . import cases9
from .checks import require, fingerprint, load, digest, save

RECORD = HERE.parent / 'selected.json'
# Exact module ordering is also the compilation order. Witness modules use
# *Checks. One namespace per source, with public theorems listed at column zero.
PARTS = {
    2: ('SeqCapture SeqPlaces SeqChecks SeqSource', 'commands.valid link.emitted'),
    3: ('FlowExit FlowStack FlowPack FlowChecks FlowHeader', 'commands.valid commands.run'),
    4: ('StageOrder StageHost StageImage StageChecks', 'coverage.classified coverage.agreement commands.valid'),
    5: ('GenBinding GenCall GenPack GenChecks', 'coverage.grounded commands.valid'),
    6: ('PickOrder PickReject PickQuery PickChecks', 'coverage.faults coverage.agreement commands.invalid'),
    7: ('MemoKey MemoRead MemoChecks', 'link.services commands.valid commands.invalid'),
    8: ('ExprIndex ExprRepeat ExprSource ExprChecks', 'link.emitted commands.locals commands.valid'),
    9: ('ExitTrace ExitHandoff ExitApply ExitChecks', 'link.returned commands.build commands.run commands.edits live.consistent'),
    10: ('JointCall JointEdit Joint JointChecks', 'coverage.agreement coverage.classified commands.valid commands.vet commands.edits link.services'),
}
PLANS = {2: cases9.order, 3: cases9.cleanup, 4: cases9.staging, 5: cases9.callbacks,
         6: cases9.selection, 7: cases9.cache, 8: cases9.transformations, 9: cases9.delivery}
PIN = '4b97d6409125907bc91d29cd8e46be01c11949903b2cabd9d0f4a2804d0525ae'


def read_sources():
    modules = [m for names,_ in PARTS.values() for m in names.split()]
    require(len(modules) == len(set(modules)) and
            {p.stem for p in HERE.glob('*.lean')} == set(modules) | own.MODULES.keys(),
            'missing, duplicate or unexpected proof module')
    return {m:phase.base.read(HERE/(m+'.lean')).decode() for m in modules}


def claims(sources):
    items = {}
    controls = {
        'OwnCustody': {'caller_cases', 'displaced_case'},
        'OwnComposition': {'reset_tracks', 'local_step', 'two_steps', 'observed_failure'},
    }
    for module in own.MODULES:
        code = phase.base.read(HERE/(module+'.lean')).decode()
        for name in own.declarations(module,code):
            example = (module in ('OwnExamples', 'OwnWitness') or
                       name.rsplit('.',1)[1] in controls.get(module, ()))
            items[name] = dict(part=1,module=module,kind='instance' if example else 'general',
                               links=['coverage.agreement','commands.valid','commands.invalid','commands.vet'])
    for part, (names,links) in PARTS.items():
        for name in names.split():
            code = sources[name]
            spaces = re.findall(r'^namespace (\S+)',code,re.M)
            found = re.findall(r'^theorem (\S+)',code,re.M)
            require(len(spaces)==1 and spaces[0].startswith('Practical.') and found
                    and not re.search(r'^\s*(?:axiom|sorry|admit|opaque|unsafe|lemma|private theorem)\b',code,re.M),
                    'unreviewed proof form '+name)
            for lemma in found:
                full = spaces[0]+'.'+lemma
                require(full not in items, 'duplicate theorem '+full)
                items[full] = dict(part=part,module=name,links=links.split(),
                                   kind='instance' if name.endswith('Checks') else 'general')
    obligations = load(phase.HERE/'production-inventory.json')['open_proofs']
    require(len(set(obligations)) == len(obligations) == 28 and
            all(row['links'] and set(row['links']) <= set(obligations) for row in items.values()),
            'unknown or missing production obligation')
    return items


def statements(names, text):
    lines = re.split(r'(?m)^(?=@?Practical\.)',text.strip())
    require(lines.pop(0)=='' and len(lines)==len(names),'missing theorem statement')
    result = {}
    for n, row in zip(names,lines):
        label,sep,ty = row.removeprefix('@').partition(' :')
        require(label.strip()==n and sep and ty.strip(), 'wrong theorem statement '+n)
        result[n] = ' '.join(ty.split())
    return result


def extra_modules(sources):
    # Include downstream users of the two corrected return rules.
    return {'P3FinalStatement','P3GeneralSpecCases'} | {
        n for code in sources.values() for n in re.findall(r'^import (P3\w+)',code,re.M)}


def foundation(sources):
    queue = [*phase.MODULES, *extra_modules(sources)]
    reviewed = {}
    while queue:
        name = queue.pop()
        if name in reviewed or name not in phase.MODULES + phase.TAIL:
            continue
        if name in ('P3Bridges', 'P3Goals'):
            continue  # generated from the separately pinned Phase 2 boundary
        data = phase.base.read(phase.HERE/(name+'.lean'))
        reviewed[name] = digest(data)
        queue.extend(re.findall(r'^import +(\w+)',data.decode(),re.M))
    return dict(phase_two=phase.PIN, modules=len(reviewed), sources=fingerprint(reviewed))


def manifest(sources):
    return dict(sources={m:digest(t.encode()) for m,t in sources.items()},
                foundation=foundation(sources),
                ownership=digest(OWN_RECORD.read_bytes()),
                plans={str(p):cases9.ch.identify(tuple(gen())) for p,gen in PLANS.items()},
                claims=claims(sources))


def inspect(root, search, sources):
    info = manifest(sources)
    for m, code in sources.items():
        phase.lean(root,search,m,code)
    names = list(info['claims'])
    imports = 'import OwnComposition\n'+''.join('import '+n+'\n' for n in sources)
    def report(body):
        (root/'Inspect.lean').write_text(imports+body)
        return phase.base.run(['lean','-DwarningAsError=true','Inspect.lean'],root,search)
    axioms = report(''.join('#print axioms '+n+'\n' for n in names))
    types = report('set_option pp.fullNames true\n'+''.join('#check @'+n+'\n' for n in names))
    return dict(info,dependencies=own.dependencies(names,axioms),statements=statements(names,types))


def audit(data, pin):
    sources = read_sources()
    current = manifest(sources)
    require(data.get('foundation') == current['foundation'],
            'Selected proof inputs changed. Review the Phase 2 lock and imported Lean modules.')
    require({k:v for k,v in data.items() if k not in ('dependencies','statements')} == current,
            'changed module, production link or example plan')
    require(set(data['claims']) == data['dependencies'].keys() == data['statements'].keys() and
            all(set(ds)<=own.ALLOWED for ds in data['dependencies'].values()), 'changed proof dependencies')
    require(fingerprint(data) == pin, 'unreviewed proof record')
    return data


def recorded():
    # Repeat the source part of the Phase 2 preflight even on machines
    # without Lean. A pinned lock alone cannot detect an edited import.
    require(digest(phase.base.read(phase.base.LOCK)) == phase.PIN, 'changed prerequisite review')
    phase.base.compare(load(phase.base.LOCK)['inputs'],phase.base.inputs(),'reviewed files')
    own.recorded()
    return audit(load(RECORD),PIN)


def check_current(root, search, *, grid=None):
    """Check the same inventory against the current, already built Phase 3."""
    sources = read_sources()
    inputs = manifest(sources)
    # Compare the actual built inputs, not just the files in the checkout.
    require(all(digest(phase.base.read(root/(n+'.lean'))) ==
                digest(phase.base.read(phase.HERE/(n+'.lean')))
                for n in phase.MODULES + phase.TAIL if n not in ('P3Bridges','P3Goals')),
            'Phase 3 source changed during the build')
    require(own.check(root, search, grid=grid) == own.recorded(), 'ownership mismatch')
    data = inspect(root, search, sources)
    require(inputs == manifest(read_sources()), 'sources changed during the kernel check')
    require(data == recorded(), 'Lean output changed')
    print(len(data['claims']), 'declarations', fingerprint(data), flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=['recorded','check','candidate'])
    cli.add_argument('--out',type=Path)
    args = cli.parse_args()
    if args.mode=='recorded':
        data = recorded()
    else:
        phase.verify_files()
        cache = phase.base.prepare()
        sources = read_sources()
        inputs = manifest(sources)
        extra = extra_modules(sources)
        with tempfile.TemporaryDirectory(prefix='.selected-',dir=cache.parent) as tmp:
            root = Path(tmp)
            search = own.prepare(root,cache,extra)
            require(own.check(root,search)==own.recorded(), 'ownership mismatch')
            data = inspect(root,search,sources)
        require(inputs == manifest(read_sources()), 'sources changed during the kernel check')
        audit(data,fingerprint(data))
        if args.mode=='candidate':
            require(args.out and not args.out.exists(), 'supply a fresh path')
            save(args.out,data)
        else:
            require(data==recorded(), 'Lean output changed')
    print(len(data['claims']), 'declarations', fingerprint(data))


if __name__=='__main__':
    main()
