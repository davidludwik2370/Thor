"""Reconcile the selected Step 9 comparisons with the independent release runner."""
import argparse
from pathlib import Path

from . import cases9, checks as ch, live9, reserved9, selected, validate

HERE = Path(__file__).resolve().parent
RECORD = HERE/'selected-runs.json'
LIVE = dict(asset=live9.asset, cache=live9.cache, delivery=live9.delivery)
HOLDOUT = '19dda1c2a09ba504e48e09ffd7632ed57e94e8a19c70f0a69391b291518f24fb'
PIN = '65d47c24e26521104a162842bb5cc139bc20c75bf7dc9369e3feee1221cbe990'


def direct():
    """Expected observations in order, independent of measurement and file names."""
    profiles = ('checked','no-assert','unchecked')
    asset = [[mode,x,cmd,cases9.staged(x).lines[0]] for mode in cases9.MODES
             for x in (5,8,8,5) for cmd in ('build','run','transpile')]
    memo = [[name,'checked',6,1] for name in
            ('cold','warm','pending-old','pending-only','truncated')]
    memo.extend([[name,'checked',value,size] for name,value,size in
                 [('source',7,2),('misplaced',6,2),('dependency',11,3),('dependency-warm',11,3)]])
    memo.extend([[name,mode,11,n] for n,mode in enumerate(profiles[1:],4)
                 for name in ('options','options-warm')])
    memo.extend([['rejected',mode,cmd,4,36] for cmd in ('check','build')
                 for mode in (ch.PROFILES[:3] if cmd=='check' else ch.PROFILES)])
    memo.append(['restored','checked',6,5])
    delivery = [[mode,23,'3 two words --apply\n',1] for mode in profiles]
    edited = ch.digest(cases9.EDIT.replace('\nSpare::','\n@(unused) Spare::').encode())
    for d in (False,True):
        delivery.extend([[d,i,flag,'7\n' if flag else '3\n',edited]
                         for i,flag in enumerate((d,d,not d,not d,d))])
    return dict(asset=asset, cache=memo, delivery=delivery)


def expected(plans):
    result = {}
    for part,gen in selected.PLANS.items():
        jobs = tuple(gen())
        rows = {j.label:dict.fromkeys(ch.HISTORIES,j.status) for j in jobs}
        sig = ch.identify(jobs)
        ch.require(sig==plans[str(part)], 'unreviewed comparison plan')
        result[str(part)] = dict(pairs=len(rows), plan=sig, records=ch.fingerprint(rows))
    return result


def review(data, proofs, release):
    ch.require(release['kind']=='release' and release['replayed']==release['files']['reduction'],
               'missing extended replay')
    ch.require(data['host']==release['host'] and data['compiler']==release['compiler']
               and data['release']==ch.fingerprint(release), 'mixed release')
    ch.require(data['proofs']==ch.fingerprint(proofs) and
               data['comparisons']==expected(proofs['plans']), 'mixed proofs or observations')
    ch.require(ch.fingerprint(data['direct'])==ch.fingerprint(direct()), 'incomplete live observations')
    ch.require(data['reserved']['plan']==reserved9.plan()==HOLDOUT and
               data['reserved']['host']==data['host'], 'unreviewed variant plan')
    reserved9.check(data['reserved']['rows'])
    return data


def recorded():
    result = review(ch.load(RECORD),selected.recorded(),validate.recorded(HERE))
    ch.require(ch.fingerprint(result)==PIN, 'unreviewed comparison record')
    return result


def collect(root):
    """Require raw observations when promoting a local report."""
    proofs = selected.recorded()
    release = validate.recorded(root/'release')
    fresh = validate.reconcile(root/'release')
    ch.require(dict(fresh,replayed=fresh['files']['reduction'])==release,'unmatched release reports')
    pairs,observations = {},{}

    def read(name):
        item = ch.load(root/(name+'.json'))
        ch.require(item['host']==release['host'] and item['compiler']==release['compiler'],
                   'mixed executable or host '+name)
        return item

    for step,gen in selected.PLANS.items():
        key = 'part'+str(step)
        data = read(key)
        ch.verify(gen(),root/(key+'.json'),root/(key+'.jsonl'))
        pairs[str(step)] = dict(pairs=data['pairs'],plan=data['plan'],records=data['record_digest'])
    for name in LIVE:
        observations[name] = read(name)['rows']
    data = dict(host=release['host'],compiler=release['compiler'],release=ch.fingerprint(release),
                proofs=ch.fingerprint(proofs),comparisons=pairs,direct=observations,
                reserved=ch.load(root/'reserved.json'))
    review(data,proofs,release)
    out = root/'selected-runs.json'
    ch.require(not out.exists(),'choose a fresh report')
    ch.save(out,data)
    return data


def run(root,jobs):
    selected.recorded()
    ch.require(reserved9.plan()==HOLDOUT,'changed variant plan')
    root.mkdir(parents=True,exist_ok=False)
    host = ch.modes.host()
    cc = ch.rust_binary()
    binary = ch.digest(cc.read_bytes())
    for part,plan in selected.PLANS.items():
        ch.run(plan(),root/f'part{part}.json',jobs)
    for name,observe in LIVE.items():
        rows = observe()
        ch.save(root/(name+'.json'),dict(host=host,compiler=binary,rows=rows))
    ch.require(ch.digest(cc.read_bytes())==binary, 'compiler changed')
    observations = reserved9.reserved()
    ch.save(root/'reserved.json',dict(host=host,plan=HOLDOUT,rows=observations))
    validate.run(root/'release',False,jobs)
    return collect(root)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=('recorded','run','collect'))
    cli.add_argument('path',type=Path,nargs='?')
    cli.add_argument('--jobs',type=int,choices=range(1,7),default=3)
    args = cli.parse_args()
    if args.mode=='recorded':
        result = recorded()
    elif args.path is None:
        cli.error('supply the evidence directory')
    else:
        result = collect(args.path) if args.mode=='collect' else run(args.path,args.jobs)
    print(sum(r['pairs'] for r in result['comparisons'].values()),'extra pairs,',
          sum(map(len,result['direct'].values())),'live observations,',
          len(result['reserved']['rows']),'held-out variants',ch.fingerprint(result))


if __name__=='__main__':
    main()
