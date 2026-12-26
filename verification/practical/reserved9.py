"""Step 9 held-out controls. Every variant must run and produce its predicted difference."""
from pathlib import Path
from dataclasses import asdict
import os
import subprocess
import tempfile

from . import cases9, checks as ch, isolated
from .mutations import Change

RESERVED = (
    Change('next-bound','index_plan.rs','base),{stem}bound_0,{location}',
           'base),{stem}bound_0+1,{location}'),
    Change('omit-low-bit','repetition.rs','<<{bit}))!=0 else {previous_result}',
           '<<{bit}))!=0 && {bit}>0 else {previous_result}'),
    Change('reverse-child','project.rs','.args(&self.options.args)',
           '.args(self.options.args.iter().rev())'),
    Change('shell-code','project.rs','return Ok(code);','return Ok(code + 1);'),
)


def expected():
    text = next(cases9.transformations()).case
    base = (0, '\n'.join(text.lines)+'\n')
    child = (23,'3 two words --apply\n')
    return {
        'next-bound':(text.source,[],base,(0,base[1].replace('1212 12 3','1212 11 17'))),
        'omit-low-bit':(text.source,[],base,(0,base[1].replace('ababababab','abababab')
                                             .replace('π*'*7,'π*'*6))),
        'reverse-child':(cases9.DELIVERY,['two words','--apply'],child,(23,'3 --apply two words\n')),
        'shell-code':(cases9.DELIVERY,['two words','--apply'],child,(24,child[1])),
    }


def plan():
    return ch.fingerprint(dict(changes=[asdict(c) for c in RESERVED], predictions=expected()))


def check(rows):
    ch.require(list(expected()) == [c.name for c in RESERVED], 'variant order changed')
    predicted = {}
    for name,(_,_,clean,changed) in expected().items():
        ch.require(clean!=changed, 'no observation change')
        predicted[name] = {label:[list(observation)]*2
                           for label,observation in (('clean',clean),('altered',changed))}
    ch.require(rows==predicted, 'missing baseline, incorrect difference or incomplete campaign')


def collect(cc,source,args):
    with tempfile.TemporaryDirectory(prefix='thor-holdout-') as temp:
        d = Path(temp).resolve()
        entry = d/'main.thor'
        entry.write_text(source)
        argv = [cc,'run',entry,'--cache-dir',d/'cache','--output-dir',d/'out']
        if args:
            argv += ['--',*args]
        rows = []
        for _ in ch.HISTORIES:
            r = subprocess.run(argv,capture_output=True,text=True,cwd=temp,timeout=180,
                               env=dict(os.environ,THOR_ROOT=str(ch.ROOT)))
            ch.require(not r.stderr and entry.read_text()==source, 'inconclusive control '+r.stderr[:360])
            rows.append([r.returncode,r.stdout])
        return rows


def reserved():
    sig = plan()
    data = expected()
    rows = {}
    with isolated.workspace() as root:
        good = isolated.compile_variant(root)
        for name,(source,args,_,_) in data.items():
            rows[name] = {'clean':collect(good,source,args)}
        for c in RESERVED:
            source,args,_,_ = data[c.name]
            with isolated.replacing(root,c.file,c.old,c.new):
                cc = isolated.compile_variant(root)
                rows[c.name]['altered'] = collect(cc,source,args)
                print(c.name,rows[c.name],flush=True)
    check(rows)
    ch.require(sig==plan(), 'campaign changed while running')
    return rows

