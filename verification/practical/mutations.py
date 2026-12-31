"""Step 7. One source replacement per isolated compiler, with clean controls."""
import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess

from . import bounded, checks as ch, differential, isolated, rewrites


@dataclass(frozen=True)
class Change:
    name: str
    file: str
    old: str
    new: str
    equivalent: bool = False


# Freeze both groups before the first measurement. The second group is run
# only against the expanded panel, never used to select additional inputs.
DEVELOPMENT = (
    Change('first-index', 'index_plan.rs', 'return ({stem}base)[', 'return ({stem}base)[0*'),
    Change('omit-release', 'local_plan.rs',
           '; defer {{ {lib}.cleanup(&{owner}, {alloc}^) }}', '; _ = {alloc}'),
    Change('drop-loop-path', 'fnsafety_flow.rs',
           'continuing.into_iter().filter(|e| !e.state.stopped)',
           'continuing.into_iter().filter(|e| !e.state.stopped).take(1)'),
    Change('wrong-owner-code', 'fnsafety_flow.rs',
           'diagnostic["code"] = json!("thor/fn-owner-cleanup");',
           'diagnostic["code"] = json!("thor/fn-safety");'),
    Change('halve-repetition', 'repetition.rs',
           '({previous_chunk}+{previous_chunk}) when', '({previous_chunk}) when'),
    # A Rust comment outside a literal changes no emitted tokens or locations.
    Change('comment', 'index_read.rs', 'let header = this.render(base, None, false)?;',
           'let header = /* base */ this.render(base, None, false)?;', True),
)
RESERVED = (
    Change('omit-tail-return', 'lower.rs',
           'inserts.push((node.span.start,self.g("return ",id)));',
           'inserts.push((node.span.start,self.g("",id)));'),
    Change('widen-too-soon', 'fnsafety_flow.rs',
           'different_surviving_owners(&first.state, &exit.state)',
           '(false && different_surviving_owners(&first.state, &exit.state))'),
    Change('extra-copy', 'repetition.rs', 'let mut previous_result = zero.clone();',
           'let mut previous_result = base.clone();'),
)
LABELS = ('detected','surviving','unbuildable','equivalent','inconclusive')

# A timeout, an unrelated refusal or a failure on just one cache history
# should prompt investigation, never count as evidence of detection.
WITNESSES = {
    'first-index': ('rewrite-identity', "row 0:", "got ['-14 7|2,3,4,1,5,7,8,9,']"),
    'omit-release': ('rewrite-identity', 'panic: unbalanced allocation'),
    'drop-loop-path': ('loop', 'expected a single source error, exit 0'),
    'wrong-owner-code': ('missing-cleanup-0', 'wrong source diagnostic', '"code":"thor/fn-safety"'),
    'halve-repetition': ('copies', 'row 0:', "got ['abab Z 0']"),
    'omit-tail-return': ('rewrite-identity', 'valid program rejected', 'Missing return statement'),
    'widen-too-soon': ('both', 'valid program rejected', 'branch-dependent owner selection'),
    'extra-copy': ('copies', 'row 0:', "got ['abababab ZZZZZ 2']"),
}


def panel():
    # The first four probes come from the Step 4, 5 and 6 campaigns.
    yield ch.Job(rewrites.comparison((11,),()),'run','checked','normal')
    yield ch.Job(differential.negative(0,'missing-cleanup'),'build','no-assert','normal')
    read = bounded.read_fixture('both',(('a',True,False),('b',False,False)),
                                'joined','generic','defer')
    yield ch.Job(bounded.assemble('both','joined',[read]),'run','unchecked','normal')
    yield ch.Job(differential.negative(0,'out-of-scope'),'build','release','normal')
    source = """package main
probe :: fn(flag: bool, index: int) -> int {
    x := make([]int,1)
    rows: [2][]int
    for k in 0..<1 {
        if flag { delete(x) } else { rows[index] = x }
    }
    return 0
}
main :: proc() {}
"""
    invalid = ch.Case('loop','branch',source,error=ch.Error(3,"named allocation 'x'",'thor/fn-owner-cleanup'))
    yield ch.Job(invalid,'build','checked','normal')
    yield ch.Job(tuple(differential.controls())[-1],'vet','checked','normal')


def additions():
    text = '''package main
import "core:fmt"
main :: proc() {
    fmt.println("ab"*3, 4*"Z", len("ab"*0))
}
'''
    case = ch.Case('copies','repeat',text,('ababab ZZZZ 0',))
    yield from ch.jobs(case,['run'],('checked','no-assert','unchecked'))


# Historical measurements at 1049c1e. Only the exact published artifacts
# use this inventory. Temporary and freshly collected runs always check
# the working sources, even if a filename or a report field matches.
# The old widening condition used a conjunction. The live mutation disables
# just the predicate so it also works inside the new disjunction.
PUBLISHED_WIDEN = Change('widen-too-soon', 'fnsafety_flow.rs',
                         '&& different_surviving_owners(&first.state, &exit.state)',
                         '&& false && different_surviving_owners(&first.state, &exit.state)')
PUBLISHED = {
    'fnsafety_flow.rs': '900645c6cedb1a3e5ec8153cf14f6d1f9269479369b980ba6109b51f1c93ba22',
    'index_plan.rs': '10eb513a6056fbacba8384f4cc6856bcbbfe720021bccd920042675f12894414',
    'index_read.rs': 'e9187fcd52d490e900097d94fecc17036133085f747f641d52bfbca085801dbb',
    'local_plan.rs': 'f93b38796b9cd523cc59dea2fce0f0c05330966ef96656de73029ddfa9d375b3',
    'lower.rs': '3cb0af0f449e37b90ef5a176100962b6070a6f3be043cc1ae13b9c99ba234cf0',
    'repetition.rs': '3921462e76e7a907bff3152fc1271581f2a2800b98f38df6adfc0614a3dda673',
}


def manifest(path=None):
    archived = False
    if path is not None:
        path = Path(path)
        if path.name in ('mutations.json', 'reduction.json') and path.resolve() == Path(__file__).with_name(path.name):
            receipt = ch.load(path.with_name('release.json'))
            ch.require(ch.digest(path.read_bytes()) == receipt['files'][path.stem], 'changed archived report')
            archived = True
    changes = DEVELOPMENT + RESERVED
    if archived:
        return ch.fingerprint([[vars(PUBLISHED_WIDEN if c.name == PUBLISHED_WIDEN.name else c),
                                PUBLISHED[c.file]] for c in changes])
    return ch.fingerprint([[vars(c), ch.digest((ch.ROOT/'rust/src'/c.file).read_bytes())]
                           for c in changes])


def classify(change, jobs, rows):
    """Only a completed comparison is evidence. Stop at the first mismatch."""
    ch.require(jobs and 0<len(rows)<=len(jobs),'missing observation')
    mismatches = []
    for number,(label,pair) in enumerate(rows):
        job = jobs[number]
        ch.require(label==job.label and set(pair)==set(ch.HISTORIES),'wrong probe')
        for value in pair.values():
            if isinstance(value,dict):
                ch.require(bool(value.get('failure')),'missing reason')
                target, *parts = WITNESSES.get(change.name, (None,))
                observed = (job.case.name == target and not value.get('inconclusive')
                            and all(part in value['failure'] for part in parts))
                mismatches.append('detected' if observed else 'inconclusive')
            else:
                ch.require(value==job.status,'unexplained outcome')
        if mismatches:
            ch.require(number==len(rows)-1,'extra rows after stop')
            return ('detected' if not change.equivalent and mismatches==['detected']*len(ch.HISTORIES)
                    and pair['cold'] == pair['warm']
                    else 'inconclusive')
    ch.require(len(rows)==len(jobs),'incomplete panel')
    return 'equivalent' if change.equivalent else 'surviving'


def run_one(root, change, jobs):
    rows = []
    try:
        with isolated.replacing(root,change.file,change.old,change.new):
            binary = isolated.compile_variant(root)
            for job in jobs:
                pair = ch.observe(job,binary)
                rows.append([job.label,pair])
                if any(isinstance(v,dict) for v in pair.values()):
                    break
    except subprocess.CalledProcessError as err:
        # Cargo JSON would also include dependency and tool errors. Count
        # only a rustc diagnostic in the modified file as unbuildable.
        reason = str(err.stderr)
        location = r'(?m)^error(?:\[E[0-9]+\])?:[^\n]*\n[ \t]*--> src/' + re.escape(change.file) + r':\d+:\d+'
        result = ('unbuildable' if re.search(location, reason.replace('\\', '/'))
                  else 'inconclusive')
        return dict(result=result,compile_error=ch.digest(reason.encode()))
    except (OSError,subprocess.TimeoutExpired) as e:
        return dict(result='inconclusive',infrastructure=type(e).__name__)
    return dict(result=classify(change,jobs,rows),rows=rows)


def totals(outcomes):
    counts = Counter(row['result'] for row in outcomes.values())
    ch.require(set(counts)<=set(LABELS),'unknown classification')
    return {key:counts[key] for key in LABELS}


def measure(path, expanded):
    path.parent.mkdir(parents=True,exist_ok=True)
    ch.require(not path.exists(),'use a new path')
    jobs = tuple(panel())
    more = tuple(additions()) if expanded else ()
    with isolated.workspace() as root:
        binary = isolated.compile_variant(root)
        result = dict(host=ch.modes.host(),manifest=manifest(),panel=ch.identify(jobs+more),
                      control=ch.digest(binary.read_bytes()),baseline=[],groups={})
        for j in jobs+more:
            pair = ch.observe(j,binary)
            ch.require(pair==dict.fromkeys(ch.HISTORIES,j.status),f'bad baseline {j.label} {pair}')
            result['baseline'].append([j.label,pair])
        print('clean controls passed',len(jobs+more),flush=True)
        def group(name, changes, probes):
            results = {}
            for change in changes:
                record = run_one(root,change,probes)
                results[change.name] = record
                print(name,change.name,record['result'],flush=True)
            result['groups'][name]=dict(totals=totals(results),outcomes=results)
            return results
        first = group('initial',DEVELOPMENT,jobs)
        if expanded:
            repeat = [c for c in DEVELOPMENT if first[c.name]['result']=='surviving']
            group('retest',repeat,jobs+more)
            group('reserved',RESERVED,jobs+more)
    ch.save(path,result)
    if expanded:
        verify(path)


def verify(path):
    report = ch.load(path)
    jobs,more = tuple(panel()),tuple(additions())
    ch.require(report['host'] in ch.CONFIG['targets'] and report['manifest']==manifest(path)
               and report['panel']==ch.identify(jobs+more),'changed campaign')
    ch.require(report['baseline']==[[j.label,dict.fromkeys(ch.HISTORIES,j.status)] for j in jobs+more],
               'missing clean controls')
    groups = report['groups']
    ch.require(set(groups)=={'initial','retest','reserved'},'missing campaign')
    repeat = [c for c in DEVELOPMENT if groups['initial']['outcomes'][c.name]['result']=='surviving']
    for name,changes,probes in [('initial',DEVELOPMENT,jobs), ('retest',repeat,jobs+more),
                                ('reserved',RESERVED,jobs+more)]:
        results = groups[name]['outcomes']
        ch.require(set(results)=={c.name for c in changes} and totals(results)==groups[name]['totals'],
                   'incomplete group')
        for c in changes:
            record = results[c.name]
            allowed = ['equivalent'] if c.equivalent else (['detected','surviving'] if name=='initial'
                                                          else ['detected'])
            ch.require(record['result'] in allowed and
                       classify(c,probes,record['rows'])==record['result'],'open change '+c.name)
        print(name,totals(results))


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('action',choices=['initial','run','verify'])
    cli.add_argument('path',type=Path)
    args=cli.parse_args()
    if args.action=='verify':
        verify(args.path)
    else:
        measure(args.path,args.action=='run')
