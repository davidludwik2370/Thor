"""Reduce a recorded value mismatch within one batch, preserving case identity and flags."""
from argparse import ArgumentParser
from dataclasses import replace
from pathlib import Path
import json

from . import bounded, campaign, checks as ch, differential, packing, reduce, rewrites

SUITES = dict(differential=differential,rewrites=rewrites,bounded=bounded)


def schedule(suite, fast, label):
    packed = not fast and label.startswith('pack-')
    jobs = tuple(packing.plan(suite) if packed else SUITES[suite].plan(fast))
    by_label = {job.label:job for job in jobs}
    ch.require(label in by_label,'unknown job')
    job = by_label[label]
    case = job.case
    ch.require(case.lines and len(case.lines)>1,'requires multiple value observations')
    width = 2
    if packed:
        ids,width,render = next((ids,width,render)
            for name,ids,width,render in packing.fixtures(suite) if name==case.name)
    elif suite=='bounded':
        family=case.family
        width=1  # one line contains both routes
        probes = [p for group,ps in bounded.products() if group==family for p in ps if not p.errors]
        if fast:
            probes=probes[:1]+probes[-1:]
        start=int(case.name.rsplit('-',1)[1])
        ids=tuple(range(start,min(start+bounded.BATCH,len(probes))))
        def render(subset):
            return bounded.assemble(case.name,family,[probes[i] for i in subset])
    elif suite=='rewrites':
        ids=(11,) if fast else rewrites.SEEDS
        rules=() if case.family=='identity' else tuple(case.family.split('+'))
        def render(subset):
            return rewrites.comparison(subset,rules)
    else:
        groups=[(0,1,11)] if fast else [seeds for seeds,fault in campaign.plan() if not fault]
        ids=next(tuple(s) for s in groups if case.name.rsplit('-',1)[1]==str(s[0]))
        def render(subset):
            return differential.cases(subset)[0 if job.command=='odin' else 1]

    def subset_job(subset):
        ch.require(subset and tuple(i for i in ids if i in subset)==subset,'bad subset')
        return replace(job,case=render(subset))
    ch.require(subset_job(ids)==job and len(case.lines)==width*len(ids),'batch reconstruction')
    return jobs,ids,width,subset_job


def signature(rows,ids,width,job):
    diff=reduce.diff_signature(rows)
    if not diff:
        return None
    row,expected,got=diff
    n=int(row)
    if n>=len(job.case.lines) or expected!=repr(job.case.lines[n:n+1]) or got=='[]':
        return None
    return [ids[n//width],n%width,expected,got]


def shrink(suite,fast,label,report,path):
    ch.require(not path.exists(),'use a fresh path')
    jobs,ids,width,make=schedule(suite,fast,label)
    saved=ch.load(report)
    pairs=[json.loads(line) for line in report.with_suffix('.jsonl').read_text().splitlines()]
    raw=dict(pairs)
    summary=ch.summarize(jobs,raw)
    binary=ch.digest(ch.rust_binary().read_bytes())
    ch.require(saved['host']==ch.modes.host() and saved['compiler']==binary and
               saved['plan']==ch.identify(jobs) and len(pairs)==len(raw)
               and saved['record_digest']==ch.fingerprint(raw) and
               all(saved[k]==v for k,v in summary.items()),'wrong failure report')
    witness=signature(raw[label],ids,width,make(ids))
    ch.require(witness,'expected a stable output mismatch')
    def preserves(group):
        if witness[0] not in group:
            return False
        job=make(group)
        return signature(ch.observe(job),group,width,job)==witness
    kept,steps=reduce.minimize(ids,reduce.subsets,preserves)
    job=make(kept)
    ch.require(ch.digest(ch.rust_binary().read_bytes())==binary,'compiler changed')
    ch.save(path,dict(suite=suite,fast=fast,label=label,original=ids,kept=kept,steps=steps,
                      witness=witness,version=1,compiler=binary,host=saved['host'],
                      flags=job.flags,plan=ch.identify([job])))


def recheck(path,expect_fixed):
    record=ch.load(path)
    _,ids,width,make=schedule(record['suite'],record['fast'],record['label'])
    kept=tuple(record['kept'])
    job=make(kept)
    witness=record['witness']
    ch.require(record['version']==1 and record['host']==ch.modes.host() and record['original']==list(ids)
               and record['plan']==ch.identify([job]) and record['flags']==job.flags
               and witness[0] in kept and witness[1] in range(width),'different job')
    row=kept.index(witness[0])*width+witness[1]
    ch.require(witness[2]==repr(job.case.lines[row:row+1]),'different prediction')
    rows=ch.observe(job)
    if expect_fixed:
        ch.require(rows==dict.fromkeys(ch.HISTORIES,job.status),'regression persists')
    else:
        ch.require(signature(rows,kept,width,job)==witness,'different mismatch')


if __name__=='__main__':
    cli=ArgumentParser()
    cmd=cli.add_subparsers(dest='action',required=True)
    p=cmd.add_parser('shrink')
    p.add_argument('suite',choices=SUITES)
    p.add_argument('label')
    p.add_argument('report',type=Path)
    p.add_argument('receipt',type=Path)
    p.add_argument('--fast',action='store_true')
    for action in ('reproduce','fixed'):
        cmd.add_parser(action).add_argument('receipt',type=Path)
    a=cli.parse_args()
    if a.action=='shrink':
        shrink(a.suite,a.fast,a.label,a.report,a.receipt)
    else:
        recheck(a.receipt,a.action=='fixed')
