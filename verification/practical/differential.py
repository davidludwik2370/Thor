"""Compare the generated corpus, the independent Odin rendition and known vet cases."""
import argparse
from pathlib import Path
from . import campaign, programs as g, odin_reference, checks as ch
from .modes import VET

ALIAS = """package main
main :: proc() {
    a := make([]int, 3)
    b := a[1:]
    delete(a)
    _ = b[0]
}
"""


def cases(seeds):
    trees = [g.generate(i) for i in seeds]
    output = tuple(row for p in trees for row in g.outcomes(p))
    key = str(seeds[0])
    source = g.source(trees)
    return (ch.Case('odin-'+key, 'generated', odin_reference.source(trees), output),
            ch.Case('thor-'+key, 'generated', source, output),
            ch.Case('vet-'+key, 'generated', source, verdict='undetermined'))


def negative(seed, fault):
    p = campaign.invalid(seed,fault)
    text = g.source([p])
    code,message = campaign.DIAGNOSTICS[fault]
    return ch.Case(f'{fault}-{seed}',fault,text,
                   error=ch.Error(campaign.expected_line(p,text), message, code))


def controls():
    yield ch.Case('owner','vet-owner',VET,verdict='safe')
    yield ch.Case('live','vet-view',ALIAS.replace('    delete(a)\n    _ = b[0]',
                                                '    _ = b[0]\n    delete(a)'),verdict='safe')
    yield ch.Case('stale','vet-released',ALIAS,verdict='unsafe',lifetime=6)


def plan(fast=False):
    profiles = ('checked',) if fast else ch.PROFILES
    policies = ('normal',) if fast else tuple(ch.CONFIG['modes'])
    groups = [(0,1,11)] if fast else [seeds for seeds,f in campaign.plan() if not f]
    for seeds in groups:
        reference, thor, vet = cases(seeds)
        yield from ch.jobs(reference,['odin'],profiles)
        yield from ch.jobs(thor,['build','run','transpile'],profiles,policies)
        yield from ch.jobs(vet,['vet'],profiles,policies)
    for control in controls():
        yield from ch.jobs(control,['vet'],profiles,policies)
    for seed in ((0,) if fast else campaign.NEGATIVE):
        for fault in g.FAULTS:
            yield from ch.jobs(negative(seed,fault),['build','vet'],profiles,policies)


def main(make_plan=plan):
    parser = argparse.ArgumentParser()
    parser.add_argument('action',choices=['run','verify'])
    parser.add_argument('path',type=Path)
    parser.add_argument('--raw',type=Path)
    parser.add_argument('--fast',action='store_true')
    parser.add_argument('--jobs',type=int,default=3)
    args=parser.parse_args()
    if args.action=='run':
        ch.run(make_plan(args.fast),args.path,args.jobs)
    else:
        ch.verify(make_plan(args.fast),args.path,args.raw)


if __name__=='__main__':
    main()
