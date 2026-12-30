"""Run fixed validation plans locally. Cases carry independent expected observations."""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile

from tests.native_paths import EXE_SUFFIX, rust_binary
from tools.translation_gate import ROOT, digest, fingerprint, require, save, load
from verification import native_pair
from . import modes
from .campaign import CONFIG

HISTORIES = modes.HISTORIES
PROFILES = tuple(CONFIG['profiles'])


@dataclass(frozen=True)
class Error:
    line: int
    message: str
    code: str = None
    column: int = None


@dataclass(frozen=True)
class Locations:
    """Exact (line, code, message fragment) obligations across a compile-only batch."""
    expected: tuple
    count: int


@dataclass(frozen=True)
class Case:
    name: str
    family: str
    source: str
    lines: tuple = ()
    error: Error | Locations = None
    verdict: str = ''
    lifetime: int = 0

    def __post_init__(self):
        require(bool(self.name and self.family and self.source), 'incomplete case')
        require(sum(map(bool, (self.lines, self.error, self.verdict))) == 1, 'ambiguous case')
        require(isinstance(self.lines, tuple), 'use immutable observations')
        require(self.verdict in ('','safe','unsafe','undetermined'), 'unknown verdict')

    def signature(self):
        return [self.name, self.family, digest(self.source.encode()), fingerprint(self.lines),
                vars(self.error) if self.error else None, self.verdict, self.lifetime]


@dataclass(frozen=True)
class Job:
    case: Case
    command: str
    profile: str
    policy: str

    def __post_init__(self):
        allowed = ('build','vet','check') if self.case.error else (
            ('vet',) if self.case.verdict else ('run','build','transpile','odin'))
        require(self.command in allowed, 'incompatible command for case')
        require(self.profile in PROFILES and self.policy in
                (('native',) if self.command == 'odin' else CONFIG['modes']), 'unknown configuration')

    @property
    def label(self):
        return '/'.join([self.case.name,self.command,self.profile,self.policy])

    @property
    def flags(self):
        return modes.options(CONFIG,self.command,self.profile)

    @property
    def unsupported(self):
        return self.command == 'vet' and self.profile == 'release'

    @property
    def units(self):
        if isinstance(self.case.error,Locations):
            return self.case.error.count
        return len(self.case.lines) or 1

    @property
    def status(self):
        if self.unsupported:
            return 'unsupported'
        if self.case.error:
            return 'rejected'
        if self.case.verdict:
            if self.profile == 'unchecked':
                return 'undetermined'
            return self.case.verdict
        return 'matched'


def jobs(case, commands, profiles=PROFILES, policies=('normal',)):
    for command in commands:
        for profile in profiles:
            for policy in (('native',) if command=='odin' else policies):
                yield Job(case,command,profile,policy)


def diagnostic(result, job, path):
    if job.command == 'transpile' and not result.stderr:
        require(result.returncode==0, 'transpilation failed')
        return
    if job.unsupported:
        require(result.returncode==2 and '-o is not supported by thor vet' in result.stderr,
                'missing vet option rejection')
        return
    packet = json.loads(result.stderr)
    errors = [e for e in packet['errors'] if e['type']=='error']
    if isinstance(job.case.error,Locations):
        missing = set(job.case.error.expected)
        require(result.returncode==1 and missing,'expected located source errors')
        for e in errors:
            pos = e['pos']
            require(Path(pos['file']).resolve()==path, 'wrong diagnostic file')
            match = next((k for k in missing if k[0]==pos['line'] and k[1]==e.get('code') and
                          k[2] in e['msgs'][0]),None)
            require(match is not None, f"unexpected diagnostic at {pos['line']}: {e['msgs'][0]}")
            missing.remove(match)
        require(not missing, f'missing diagnostics {sorted(missing)[:5]}')
    elif job.case.error:
        expected = job.case.error
        require(result.returncode==1 and len(errors)==1,'expected a single source error')
        e = errors[0]
        pos = e['pos']
        require(Path(pos['file']).resolve()==path and pos['line']==expected.line and
                (expected.column is None or pos['column']==expected.column) and
                expected.code==e.get('code') and expected.message in e['msgs'][0],
                'wrong source diagnostic')
    elif job.command == 'vet':
        info = packet['memory_safety']
        require(not errors and info['verdict']==job.status and
                result.returncode==(3 if job.status=='unsafe' else 0),'wrong vet verdict or status')
        if job.status=='undetermined':
            require(any(r['message'].strip() for r in info['undetermined']), 'unexplained verdict')
        if job.case.lifetime:
            site = job.case.lifetime
            require(any(e.get('code')=='thor/lifetime' and e.get('certainty')=='definite'
                        and Path(e['pos']['file']).resolve()==path and e['pos']['line']==site
                        for e in packet['errors']), 'missing lifetime location')
            if job.status=='unsafe':
                trace = [r['pos']['line'] for r in info['trace'] if Path(r['pos']['file']).resolve()==path]
                require(trace[-1:]==[site] and site-1 in trace, 'missing release and use in trace')
        else:
            require(not any(e.get('certainty')=='definite' for e in packet['errors']),
                    'unexpected definite finding')
    else:
        require(result.returncode==0 and not errors, 'valid program rejected')


def check_output(stdout, expected):
    actual = stdout.splitlines()
    if actual != list(expected):
        i = next((i for i,(a,b) in enumerate(zip(actual,expected)) if a!=b), min(len(actual),len(expected)))
        raise ValueError(f'row {i}: expected {expected[i:i+1]!r}, got {actual[i:i+1]!r}')
    require(stdout.endswith('\n'), 'missing final newline')


def once(job, cc, odin, directory, path, overlay=None):
    binary = directory/('observed'+EXE_SUFFIX)
    binary.unlink(missing_ok=True)
    env = dict(os.environ, THOR_ROOT=str(ROOT))
    env.pop('THOR_PROFILE',None)
    def call(argv, extra=None):
        return subprocess.run(argv,capture_output=True,text=True,env=dict(env,**extra) if extra else env,
                              cwd=directory,timeout=180)

    target = path
    if job.command != 'odin':
        args = [cc,job.command,path,'--cache-dir',directory/'cache','--output-dir',directory/'out',
                '--comptime='+job.policy,'-json-errors',*job.flags]
        if job.command == 'build':
            args.append('-out:'+str(binary))
        if job.command == 'vet':
            args.extend(['--vet=lifetime,leak','--unverified'])
        result = call(args,overlay)
        try:
            diagnostic(result,job,path)
        except (KeyError,TypeError,ValueError,IndexError) as e:
            raise ValueError(f'{e}, exit {result.returncode}: {result.stderr[:650]}') from e
        if job.case.error or job.case.verdict:
            require(not binary.exists() and not result.stdout, 'unexpected output for check')
            return
        if job.command == 'run':
            check_output(result.stdout,job.case.lines)
            return
        if job.command == 'transpile':
            target = Path(result.stdout.strip()).resolve()
            require(target.is_relative_to(directory/'out') and target.suffix=='.odin' and target.is_file(),
                    'missing standalone file')
    if job.command in ('odin','transpile'):
        before = target.read_bytes()
        extras = [] if job.command=='odin' else ['-collection:'+name+'='+str(ROOT/'runtime')
                                                 for name in ('__thor_runtime','thor')]
        # Packaged dependencies (including thor:intrinsics) are addressed
        # relative to the emission root. Supply the same collection used by
        # build, with no rewriting or retry of the emitted source.
        if job.command=='transpile' and b'"__thor_project:' in before:
            extras.append('-collection:__thor_project='+str(directory/'out'))
        result = call([odin,'build',target,'-file','-out:'+str(binary),*extras,*job.flags])
        require(target.read_bytes()==before,'native compilation modified source')
        require(result.returncode==0,'Odin rejected output: '+result.stderr[:650])
    require(binary.is_file(), 'no executable')
    run = call([binary])
    require(run.returncode==0 and not run.stderr, f'runtime exit {run.returncode}: {run.stderr[:650]}')
    check_output(run.stdout,job.case.lines)


def observe(job, compiler=None):
    """A refusal never falls through into execution. A warm check follows a cold check even on failure."""
    cc = (compiler or rust_binary()).resolve()
    odin = shutil.which('odin')
    require(odin, 'Odin is required')
    rows = {}
    share = (job.command in ('build','run') and job.status=='matched'
             and '-debug' not in job.flags and cc==rust_binary().resolve())
    with tempfile.TemporaryDirectory(prefix='thor-compare-') as d, \
            native_pair.environments(Path(d),job.command if share else None) as pair:
        work = Path(d).resolve()
        path = work/('main.odin' if job.command=='odin' else 'main.thor')
        source = job.case.source.encode()
        path.write_bytes(source)
        for history, overlay in zip(HISTORIES,pair,strict=True):
            try:
                require(path.read_bytes()==source,'input changed')
                once(job,cc,odin,work,path,overlay)
                require(path.read_bytes()==source,'changed source')
                rows[history] = job.status
            except (OSError, subprocess.SubprocessError) as e:
                rows[history] = {'failure':type(e).__name__, 'inconclusive':True}
            except ValueError as e:
                rows[history] = {'failure':str(e).replace(str(work),'<temp>').replace(str(ROOT),'<root>')[:900]}
    return rows


def identify(plan):
    ids = {}
    cases = {}
    for job in plan:
        require(job.label not in ids, 'duplicate label '+job.label)
        if job.case.name in cases:
            require(cases[job.case.name]==job.case, 'ambiguous case')
        else:
            cases[job.case.name] = job.case
        ids[job.label] = [job.flags,job.status,job.units]
    return fingerprint([[(k,v.signature()) for k,v in sorted(cases.items())],ids])


def summarize(plan, records):
    groups = defaultdict(Counter)
    failed = []
    plan = tuple(plan)
    require(set(records)=={j.label for j in plan},'missing or unexpected job in raw results')
    for job in plan:
        results = records[job.label]
        require(set(results)==set(HISTORIES), 'missing history')
        for history,value in results.items():
            cell = '/'.join([job.case.family,job.command,job.profile,job.policy,history])
            if isinstance(value,dict) and value.get('failure'):
                failed.append([job.label,history,value['failure']])
                groups[cell]['failed'] += job.units
            else:
                require(value==job.status,'inconsistent result for '+job.label)
                groups[cell][value] += job.units
    return dict(pairs=len(plan), cells=dict(groups), failures=failed)


def show(summary):
    by_command = defaultdict(Counter)
    for key,counts in summary['cells'].items():
        by_command[key.split('/')[-4]].update(counts)
    print(json.dumps(dict(pairs=summary['pairs'],by_command=by_command,failures=len(summary['failures']))))


def run(plan, dest, workers, compiler=None):
    cc = (compiler or rust_binary()).resolve()
    plan = tuple(plan)
    require(plan and 1<=workers<=8,'expected nonempty plan and 1–8 workers')
    signature = identify(plan)
    binary = digest(cc.read_bytes())
    dest.parent.mkdir(parents=True,exist_ok=True)
    raw = dest.with_suffix('.jsonl')
    require(dest.suffix=='.json' and not dest.exists() and not raw.exists(), 'choose a fresh .json path')
    records = {}
    with raw.open('x') as out, ThreadPoolExecutor(max_workers=workers) as executor:
        for i,(job,pair) in enumerate(zip(plan,executor.map(lambda j:observe(j,cc),plan)),1):
            records[job.label] = pair
            print(json.dumps([job.label,pair]), file=out,flush=True)
            if any(isinstance(v,dict) for v in pair.values()):
                print(job.label,str(pair)[:380],flush=True)
            if i%50==0:
                print(i,'/',len(plan),'pairs',flush=True)
    require(digest(cc.read_bytes())==binary,'compiler changed during measurement')
    summary = summarize(plan,records)
    report = dict(plan=signature,compiler=binary,host=modes.host(),record_digest=fingerprint(records),**summary)
    save(dest,report)
    show(report)
    require(not summary['failures'],'see failed cases in '+str(dest))


def verify(plan, dest, raw=None):
    plan = tuple(plan)
    report = load(dest)
    require(report['host'] in CONFIG['targets'] and report['plan']==identify(plan), 'stale or unknown plan')
    if raw:
        pairs = [json.loads(line) for line in raw.read_text().splitlines()]
        records = dict(pairs)
        require(len(records)==len(pairs) and fingerprint(records)==report['record_digest'],'raw record mismatch')
    else:
        records = {job.label:dict.fromkeys(HISTORIES,job.status) for job in plan}
        require(fingerprint(records)==report['record_digest'],'unexpected record digest')
    require(len(report['compiler'])==64 and set(report['compiler'])<=set('0123456789abcdef'),
            'invalid compiler identity')
    summary = summarize(plan,records)
    require(all(v==report[k] for k,v in summary.items()) and not summary['failures'], 'incomplete campaign')
    show(summary)

