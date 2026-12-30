"""Small local checks, extended release campaigns and reconciliation of saved runs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from . import (bounded, campaign, checks as ch, differential, mutations, packing, reduce, rewrites)

HERE = Path(__file__).resolve().parent
SUITES = dict(differential=differential,rewrites=rewrites,bounded=bounded)


def supplementary():
    for job in (*mutations.panel(),*mutations.additions()):
        yield job


def reconcile(root,fast=False,*,raw=True,current=True):
    """Rebuild the plans. Never combine missing or mixed-binary run evidence."""
    host = ch.modes.host() if current else None
    compiler = ch.digest(ch.rust_binary().read_bytes()) if current else None
    files = {}

    def read(key,variant=False):
        nonlocal host,compiler
        path = root/(key+'.json')
        data = ch.load(path)
        if host is None:
            host = data['host']
        ch.require(data['host']==host,'mixed host '+key)
        # Each isolated mutation deliberately has a different executable.
        if not variant:
            if compiler is None:
                compiler=data['compiler']
            ch.require(data['compiler']==compiler,'mixed compiler '+key)
        files[key]=ch.digest(path.read_bytes())
        return data

    grouped = None
    for key,module in SUITES.items():
        report = read(key)
        original = tuple(module.plan(fast))
        packed = not fast and report.get('plan') != ch.identify(original)
        ch.require(grouped in (None,packed), 'mixed comparison schedules')
        grouped = packed
        plan = packing.plan(key) if packed else original
        ch.verify(plan,root/(key+'.json'),root/(key+'.jsonl') if raw else None)
    if fast:
        read('controls')
        ch.verify(supplementary(),root/'controls.json',root/'controls.jsonl')
    else:
        packet = read('generation')
        ch.require(not campaign.summarize(packet)['failures'],'seed campaign failed')
        if raw:
            rows=[json.loads(row) for row in (root/'generation.jsonl').read_text().splitlines()]
            ch.require(len(rows)==len(packet['cells']) and dict(rows)==packet['cells'],'mixed seed evidence')
        read('mutations',True)
        mutations.verify(root/'mutations.json')
        read('reduction')
        reduce.verify(root/'reduction.json')
    return dict(kind='fast' if fast else 'release',compiler=compiler,host=host,files=files)


def complete(path,fast):
    # Also permits collecting separately launched campaigns once they finish.
    report=reconcile(path,fast)
    case=HERE/'reduction.json' if fast else path/'reduction.json'
    reduce.verify(case,execute=True)
    report['replayed']=ch.digest(case.read_bytes())
    ch.require(not (path/'summary.json').exists(),'would replace existing evidence')
    ch.save(path/'summary.json',report)
    print('fresh replay passed',report['kind'],report['host'],flush=True)


def recorded(path):
    result=reconcile(path,raw=False,current=False)
    result['replayed']=result['files']['reduction']
    manifest=path/('release.json' if (path/'release.json').is_file() else 'summary.json')
    ch.require(ch.load(manifest)==result,'reports differ from the reconciled release')
    return result


def run(path,fast,jobs,*,packed=True):
    ch.require(1<=jobs<=6,'choose 1–6 workers')
    path.mkdir(parents=True,exist_ok=False)
    def controls():
        mutations.measure(path/'mutations.json',True)
        reduce.frame(path/'reduction.json')

    # The mutation compilers and reducers use disposable copies. Keep
    # their order and reserve one lane, instead of leaving every other
    # compiler idle while these serial controls run at the end.
    with ThreadPoolExecutor(1) as pool:
        extra = pool.submit(controls) if not fast and jobs >= 4 else None
        workers = jobs - int(extra is not None)
        if not fast:
            packet=campaign.run(path/'generation.jsonl',workers)
            ch.require(not campaign.summarize(packet)['failures'],'seed campaign failed')
        for key,module in SUITES.items():
            plan = packing.plan(key) if packed and not fast else module.plan(fast)
            ch.run(plan,path/(key+'.json'),jobs if extra and extra.done() else workers)
        if fast:
            ch.run(supplementary(),path/'controls.json',jobs)
        elif extra:
            extra.result()
        else:
            controls()
    complete(path,fast)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=('fast','release','collect','recorded'))
    parser.add_argument('path',type=Path,nargs='?')
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--original-groups',action='store_true',
                        help='run the original smaller release fixtures for comparison')
    args=parser.parse_args()
    if args.action=='recorded':
        print(json.dumps(recorded(args.path or HERE),indent=2))
    elif args.path is None:
        parser.error('provide an evidence path')
    elif args.action=='collect':
        complete(args.path,False)
    else:
        run(args.path,args.action=='fast',args.jobs,packed=not args.original_groups)
