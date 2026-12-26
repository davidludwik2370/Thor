"""Same-path observations that cannot be checked as isolated source fixtures."""
from pathlib import Path
import os
import shutil
import tempfile
from . import cases9, checks as ch


def asset():
    """The root source and the cache directory stay fixed across all edits."""
    cc = ch.rust_binary().resolve()
    odin = shutil.which('odin')
    ch.require(odin, 'Odin is required')
    source = cases9.STAGED.replace('seed ::', 'DATA :: #load("seed.bin")\nseed ::')
    source = source.replace('SHARED ::', 'from_input :: proc() -> int { return seed(int(DATA[0])) }\nSHARED ::')
    source = source.replace('seed(5)', 'from_input()')
    observations = []
    with tempfile.TemporaryDirectory(prefix='thor-required-') as tmp:
        root = Path(tmp).resolve()
        path = root/'main.thor'
        path.write_text(source)
        dep = root/'seed.bin'
        dep.write_bytes(bytes([5]))
        stamp = dep.stat()
        for mode in cases9.MODES:
            for x in (5,8,8,5):
                dep.write_bytes(bytes([x]))
                os.utime(dep, ns=(stamp.st_atime_ns,stamp.st_mtime_ns))
                expected = cases9.staged(x)
                case = ch.Case('file-change', '9.4', source, expected.lines)
                for job in cases9.execute(case,(mode,),('checked',)):
                    ch.once(job,cc,odin,root,path)
                    ch.require(path.read_text()==source and dep.read_bytes()==bytes([x]),'edited input')
                    observations.append([mode,x,job.command,expected.lines[0]])
    return observations

def cache():
    """Exercise real evaluation records and abandoned writes inside a disposable cache."""
    from tests.cache_paths import entries
    order = []
    odin = shutil.which('odin')
    cc = ch.rust_binary().resolve()
    with tempfile.TemporaryDirectory(prefix='thor-memo-') as tmp:
        root = Path(tmp).resolve()
        path,dep,cache = root/'entry.thor',root/'x.bin',root/'cache'
        path.write_text(cases9.MEMO)
        dep.write_bytes(bytes([4]))
        stamp = dep.stat()

        def snapshot():
            return {p:p.read_bytes() for p in entries(cache,'eval-v1')}

        def observe(label, expect, profile='checked', fresh=False):
            before = snapshot()
            case = ch.Case(label, '9.7',path.read_text(),('value '+str(expect),))
            job = next(ch.jobs(case,('run',),(profile,),('normal',)))
            ch.once(job,cc,odin,root,path)
            after = snapshot()
            ch.require(path.read_text()==case.source and after, 'missing evaluation output')
            if fresh:
                added = after.keys()-before.keys()
                ch.require(len(added)==1,'expected one new evaluation in '+label)
            order.append([label,profile,expect,len(after)])
            return after

        first = observe('cold',6,fresh=True)
        packet,raw = next(iter(first.items()))
        measured = observe('warm',6)
        ch.require(measured==first,'warm bytes changed')
        pending = packet.parent/'.pending'
        pending.write_bytes(raw[:12])
        measured = observe('pending-old',6)
        ch.require(measured==first,'observed partial write')
        packet.unlink()
        # Even the finished bytes are invisible without installation.
        pending.write_bytes(raw)
        measured = observe('pending-only',6,fresh=True)
        ch.require(measured==first and not pending.exists(),
                   'interrupted publication did not recover')
        packet.write_bytes(raw[:17])
        measured = observe('truncated',6)
        ch.require(measured==first,'failed to repair incomplete entry')
        path.write_text(cases9.MEMO.replace('+2','+3'))
        changed = observe('source',7,fresh=True)
        new = next(iter(changed.keys()-first.keys()))
        packet.write_bytes(changed[new])
        path.write_text(cases9.MEMO)
        measured = observe('misplaced',6)
        ch.require(measured==changed,'failed to repair a displaced value')
        dep.write_bytes(bytes([9]))
        os.utime(dep,ns=(stamp.st_atime_ns,stamp.st_mtime_ns))
        value = observe('dependency',11,fresh=True)
        measured = observe('dependency-warm',11)
        ch.require(measured==value,'changed dependency did not stabilize')
        for mode in ('no-assert','unchecked'):
            cold = observe('options',11,mode,True)
            measured = observe('options-warm',11,mode)
            ch.require(measured==cold,'unstable options')
        path.write_text(cases9.MEMO.replace('DATA :: #load("x.bin")','DATA : [1]u8'))
        bad = ch.Case('stale','9.7',path.read_text(),error=ch.Error(4,"runtime storage 'DATA'",None,36))
        for job in cases9.refuse(bad):
            before = snapshot()
            ch.once(job,cc,odin,root,path)
            ch.require(snapshot()==before,'published a failed result')
            order.append(['rejected',job.profile,job.command,4,36])
        path.write_text(cases9.MEMO)
        dep.write_bytes(bytes([4]))
        observe('restored',6)
    return order


def delivery():
    """Observe launch, status and physical files, with no shared output or local edits."""
    import subprocess
    cc = ch.rust_binary().resolve()
    rows = []
    with tempfile.TemporaryDirectory(prefix='thor-exit-') as tmp:
        root = Path(tmp).resolve()
        main,other = root/'main.thor',root/'part.thor'
        def invoke(args,code=0,out=None):
            result = subprocess.run(args,cwd=root,text=True,capture_output=True,timeout=180,
                                    env=dict(os.environ,THOR_ROOT=str(ch.ROOT)))
            ch.require(result.returncode==code and (out is None or result.stdout==out),
                       f'unexpected {result.returncode} {result.stdout!r} {result.stderr[:240]}')
            return result

        def snapshots():
            return {p.name:p.read_bytes() for p in root.glob('*.thor')}

        main.write_text(cases9.DELIVERY)
        build = root/('new program'+ch.EXE_SUFFIX)
        miss = root/'parent'
        miss.write_text('keep')
        args = ['two words','--apply']
        for profile in ('checked','no-assert','unchecked'):
            flags = ch.CONFIG['profiles'][profile]
            build.unlink(missing_ok=True)
            invoke([cc,'build','.',*flags,'-out:'+str(build)])
            ch.require(build.is_file() and build.stat().st_size>0,'no image')
            before = ch.digest(build.read_bytes())
            expected = '3 two words --apply\n'
            invoke([build,*args],23,expected)
            invoke([cc,'run','.',*flags,'--',*args],23,expected)
            result = invoke([cc,'build','.',*flags,'-out:'+str(miss/'child')],1)
            ch.require(result.stderr and miss.read_text()=='keep' and not (miss/'child').exists()
                       and ch.digest(build.read_bytes())==before,'old or missing image')
            rows.append([profile,23,expected,1])
        main.write_text(cases9.EDIT)
        other.write_text(cases9.COMPANION)
        changed = cases9.EDIT.replace('\nSpare::','\n@(unused) Spare::')
        prior = snapshots()
        intended = {**prior,'main.thor':changed.encode()}
        for direction in (False,True):
            main.write_text(cases9.EDIT)
            ch.require(snapshots()==prior,'initial file set changed')
            for i,setting in enumerate((direction,direction,not direction,not direction,direction)):
                flags = ['-define:EXTRA=true'] if setting else []
                expected = '7\n' if setting else '3\n'
                invoke([cc,'run','.',*flags],0,expected)
                invoke([cc,'vet','.',*flags,'--apply'])
                ch.require(snapshots()==intended,'unexpected edit: '+repr(snapshots()))
                invoke([cc,'run','.',*flags],0,expected)
                rows.append([direction,i,setting,expected,ch.digest(main.read_bytes())])
    return rows

