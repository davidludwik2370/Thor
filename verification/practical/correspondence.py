"""Compare saved inputs, lowering, diagnostics and executions on the current host."""
import argparse
from collections import Counter
from dataclasses import replace
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from tests.cache_paths import entries
from tests.native_paths import EXE_SUFFIX, rust_binary, thor_launcher
from tools.translation_certificate import Certificate, Target, unique
from tools.translation_gate import ROOT, digest, fingerprint, load, require
from . import correspondence_cases as cases, correspondence_sites as sites
from . import checks, storage_proof, verdict_proof

RECORD = Path(__file__).with_name('correspondence.json')
PIN = 'fe22d45f9f2a79f3cfcc569a3b7694c21967c6e06e7ecf154323a7e9e9d6f779'
FOCUS = {'inline-field-address', 'named-zip', 'row-spread', 'captured-call', 'captured-run',
         'query-parameter', 'query-outer-spread'}
EXTRA = ('choose', 'choose-right', 'expired-a', 'replaced', 'unreleased', 'order', 'guard', 'nested')
PHASES = ('cold', 'warm', 'pending', 'abandoned', 'truncated', 'changed', 'changed-warm',
          'misplaced', 'restored', 'fresh')
UNOBSERVED = ['internal Rust proof search and joins', 'machine allocation identities and physical free count',
              'all unexecuted paths', 'interruption timing and filesystem atomicity',
              'external Rust, Odin and operating system semantics']


def host():
    target = Target.host(ROOT)
    return {'darwin': 'macos'}.get(target.system, target.system)+'-'+{
        'arm64': 'aarch64', 'amd64': 'x86_64'}.get(target.arch, target.arch)


def policy(p):
    return next((s.split('=', 1)[1] for s in p.flags if s.startswith('--comptime=')), 'normal')


def native(p):
    return [f for f in p.flags if not f.startswith('--')]


def plans():
    base = cases.programs()
    rest = {p.name for p in cases.disagreements.catalog()} - FOCUS
    for name,p in base.items():
        actions = (('vet',) if p.witness else ('build','vet') if name in rest
                   else ('transpile','build','run','vet'))
        yield name,p,actions
    for profile in ('no-assert', 'unchecked'):
        for name in EXTRA:
            p = base[name]
            yield name+'/'+profile, replace(p, flags=p.flags+tuple(checks.CONFIG['profiles'][profile])), (
                'build', 'run')


def certificate_sites(p, steps, source, target):
    """Check the recorded control sites against the selected snippets, independently of node IDs."""
    rules = []
    for index, step in enumerate(steps):
        a, b = step['source']
        i, j = step['target']
        require(0 <= a < b <= len(source) and 0 <= i < j <= len(target),
                'out-of-range certificate')
        # The focused templates have one occurrence per source control, listed
        # in preorder. Their headers contain no block or inline struct types.
        if index:
            require(steps[index-1]['source'][0] < a, 'reordered source controls')
        end = index+1
        while end < len(steps) and steps[end]['source'][0] < b:
            require(steps[end]['source'][1] <= b, 'overlapping source controls')
            end += 1
        require(step['next'] == end, 'wrong control subtree end')
        lhs = source[a:b].decode()
        rhs = sites.simplify(target[i:j])
        rule = step['rule']
        rules.append(rule)
        if rule in ('proc', 'fn'):
            block = source.index(b'{',a,b)
            inputs = [[a,a+len(source[a:block].rstrip())], [block,b]]
        elif rule == 'tail':
            inputs = [[a,b]]
        else:
            keyword = b'defer' if rule == 'defer' else b'return'
            inputs = [[b-len(source[a+len(keyword):b].lstrip()),b]]
        require(step['inputs'] == inputs, 'wrong control operands')
        if rule in ('proc', 'fn'):
            require(lhs.startswith(rule+'(') and rhs.startswith('proc('), 'wrong procedure site')
        elif rule == 'defer':
            require(lhs.startswith('defer ') and lhs == rhs, 'wrong cleanup site')
        elif rule == 'tail':
            require(lhs in ('v[0]', 'read(v)', 'cb(v[:])') and rhs == 'return '+{
                'read(v)': '@pure.checked_callback(read)(v)',
                'cb(v[:])': '@pure.checked_callback(cb)(v[:])'}.get(lhs,lhs), 'wrong implicit return')
        elif lhs == 'return {rows}':
            require(rule == 'explicit' and re.fullmatch(
                r'\{(@pure_\d+_result_0)=\{rows\};return transmute\(type_of\(\1\)\)\1\}', rhs),
                'wrong promoted result')
        else:
            require(rule == 'explicit' and lhs.startswith('return ') and rhs.startswith('return '),
                    'wrong return site')
            if lhs == 'return read(view)':
                require(rhs == 'return @pure.checked_callback(read)(view)', 'wrong callback site')
            if lhs in ('return add(4)', 'return #run add(4)'):
                require('add(4)' in rhs and (p.flags or 'N == int(' in rhs), 'wrong specialization site')
    # The controlled sources have no strings or comments containing these tokens.
    for kind,pattern in [('defer', rb'\bdefer\b'), ('explicit', rb'\breturn\b')]:
        expected = [m.start() for m in re.finditer(pattern,source)]
        require([s['source'][0] for s in steps if s['rule'] == kind] == expected,
                'missing or swapped '+kind+' sites')
    signature = {
        'choose': 'fn tail fn defer defer defer explicit proc',
        'nested': 'fn explicit proc defer defer',
        'order': 'fn tail fn tail proc defer defer defer',
        'order-control': 'fn tail fn tail proc defer defer',
        'replaced': 'fn tail fn tail fn explicit proc',
        'access': 'fn tail proc',
        'guard': 'proc explicit proc',
        'shifted': 'proc explicit proc',
        'inline-field-address': 'proc explicit proc',
        'named-zip': 'proc',
        'row-spread': 'proc',
        'query-parameter': 'proc explicit proc explicit proc explicit proc',
        'captured-call': 'proc fn explicit explicit proc',
        'captured-run': 'proc fn explicit explicit proc',
    }
    key = p.name if p.name in signature else p.parent
    require(rules == signature[key].split(), 'incomplete control inventory for '+p.name)


def deliver(p, project, directory, certified, build=None):
    """Reopen files from a fresh destination. Every command must deliver its own maps."""
    manifest = load(directory/'thor-manifest.json')
    require(Path(manifest['entry']).resolve() == project and manifest['engine'] == 'rust',
            'wrong compilation entry')
    flags = manifest['odin_flags']
    expected = native(p) + (['-out:'+str(build)] if build else [])
    require([f for f in flags if not f.startswith('-collection:')] == expected,
            'wrong delivered configuration')
    roots = [f.split('=',1) for f in flags if f.startswith('-collection:')]
    bindings = {k.split(':',1)[1]: Path(v).resolve() for k,v in roots}
    tracking = '--track-allocations=basic' in p.flags
    require(len(bindings)==len(roots) and set(bindings)==(
        {'__thor_project','thor','__thor_runtime'} | ({'__thor_memory'} if tracking else set()))
        and bindings['__thor_project']==directory and bindings['thor']==bindings['__thor_runtime']
        and bindings['thor'].is_dir() and bindings['thor'].is_relative_to(ROOT/'lib'),
        'wrong collection selection')
    if tracking:
        require(manifest['memory_debug']['tracking']=='basic' and bindings['__thor_memory']==bindings['thor'],
                'tracker not enabled')
    files = {f.relative_to(directory).as_posix():f for f in directory.rglob('*') if f.is_file()}
    generated = {k for k in files if k.endswith(('.odin','.odin.map.json'))}
    listed = generated | ({'thor-certificate.json'} if certified else set())
    require(('thor-certificate.json' in files) == certified and
            len(manifest['generated']) == len(listed) and set(manifest['generated']) == listed,
            'incomplete delivery manifest')
    paths = {k:f for k,f in files.items() if k.endswith('.odin')}
    require(generated == set(paths) | {k+'.map.json' for k in paths}, 'missing or orphan map')
    cert = Certificate(directory,project,policy(p)) if certified else None
    if cert:
        cert.inventory(paths)
    sources = {project/k:v for k,v in p.sources().items()}
    found = set()
    outputs = {}
    main = None
    for name,dst in sorted(paths.items()):
        meta = load(files[name+'.map.json'])
        origin, = meta['sources']
        src = Path(origin).resolve()
        require(src not in found and (src in sources or src.is_relative_to(ROOT/'runtime')),
                'unexpected or duplicate origin')
        found.add(src)
        source = src.read_bytes()
        target = dst.read_bytes()
        if src in sources:
            require(source == sources[src] and dst.name == src.stem+'.odin', 'wrong delivered file')
        sites.mapped(meta,src,dst,source,target)
        if cert:
            item = cert.bind(dst,source,target)
        if src == project/'main.thor':
            main = dst
            sites.effects(p,meta,target)
            if cert:
                certificate_sites(p,item['steps'],source,target)
        # Output root varies between commands. Bind it above, omit only that
        # field from the comparison of locations across paths.
        outputs[name] = [digest(source),digest(target),fingerprint({k:v for k,v in meta.items()
                                                                   if k != 'generated'})]
    require(sources.keys() <= found and main is not None, 'missing active source')
    for package in ('pure','sequence','comprehension'):
        if ('__thor_runtime:'+package+'"').encode() in main.read_bytes():
            dependency = bindings['thor']/package
            def package_sources(root):
                return {f.name:digest(f.read_bytes()) for f in root.glob('*.odin')
                        if not f.name.endswith('_test.odin')}
            selected = package_sources(dependency)
            require(selected and selected == package_sources(ROOT/'runtime'/package),
                    'generated runtime dependency mismatch: '+package)
            outputs['runtime/'+package] = fingerprint(selected)
    return main, fingerprint(outputs), cert.digest if cert else None


def review_report(p, cmd, project, status, packet):
    errors = packet['errors']
    primary = [e for e in errors if e['type']=='error']
    require(len(primary) == packet['error_count'], 'wrong error count')
    path = project/'main.thor'
    if p.fault:
        require(status == 1 and 'memory_safety' not in packet, 'expected compiler rejection')
        return dict(result='rejected', sites=sites.refusal(p,path,primary))
    require(not primary and status == (3 if p.witness else 0), 'unexpected outcome '+str(primary)[:360])
    if cmd != 'vet':
        return dict(result='accepted')
    info = packet['memory_safety']
    require(Path(info['entry']).resolve() == project and info['target'] == host()
            and info['flags'] == native(p), 'wrong vet entry, target or flags')
    require(info['leaks']['definite']==0 and info['cleanup_budget_stops']==0,
            'unexpected cleanup finding')
    advisory = []
    for item in errors:
        if item.get('certainty')=='unverified':
            a,b = sites.position(path,p.source.encode(),item['pos'])
            advisory.append([item['code'],a,b,item['reason']])
    possible = [row for row in advisory if row[0]=='thor/leak-unknown']
    require(len(possible)==info['leaks']['unverified'], 'inconsistent possible leak count')
    if possible:
        require(p.name.startswith('nested') and len(possible)==1 and
                tuple(possible[0][1:3])==sites.extent(p.source.encode(),'{rows}'),
                'unexpected possible leak')
    verdict = info['verdict']
    reasons = info['undetermined']
    require(len(reasons) == info['undetermined_count'], 'incomplete reasons')
    if p.witness:
        require(verdict == 'unsafe' and not reasons, 'missing unsafe witness')
        return dict(result=verdict, sites=sites.trace(path,p.source.encode(),info['trace'],errors))
    require(not info['trace'] and not any(e.get('certainty')=='definite' for e in errors),
            'unexpected trace or definite lifetime finding')
    require(verdict in ('safe', 'undetermined') and bool(reasons) == (verdict=='undetermined'),
            'inconsistent verdict')
    if verdict == 'safe':
        return dict(result=verdict, advisory=advisory)
    details = []
    source = p.source.encode()
    for reason in reasons:
        require(reason['message'].strip(), 'unexplained abstention')
        a,b = sites.position(path,source,reason['pos'])
        require(source[a:b].decode() == reason['operation'], 'wrong unresolved operation')
        details.append([a,b,reason['message']])
    return dict(result=verdict, advisory=advisory, reasons=details)


def invoke(args, cwd):
    env = dict(os.environ, THOR_ROOT=str(ROOT))
    env.pop('THOR_PROFILE', None)
    return subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=180)


def output(result, expected):
    require(result.returncode == 0 and result.stdout == expected and not result.stderr,
            f'execution mismatch {result.returncode} {result.stdout[:100]!r} {result.stderr[:180]!r}')


def check_input(project,p):
    files = {f.name:f.read_bytes() for f in project.iterdir() if f.suffix in ('.thor','.odin')}
    require(files == p.sources(), 'request sources changed')


def observe(p, cmd, project, out, *, measure=False, fresh=False):
    # Carry the binding across the comparison. Equal outputs do not
    # establish that two observations belong to the same request.
    row = inspect_command(p, cmd, project, out, measure, fresh)
    return dict(row, request=p.identity(host()), command=cmd)


def inspect_command(p, cmd, project, out, measure, fresh):
    check_input(project,p)
    out.mkdir()
    directory = out/'generated'
    binary = out/('app'+EXE_SUFFIX)
    certified = cmd=='transpile' and not native(p)
    args = [thor_launcher(),cmd,project,'--output-dir',directory,'--source-maps',
            '--diagnostic-format=json','--cache-dir',project.parent/'cache',*p.flags]
    if cmd == 'vet':
        args.append('--unverified')
    if cmd == 'build':
        args.append('-out:'+str(binary))
    if certified:
        args.append('--certificate')
    if measure:
        args.append('--cache-report')
    if fresh:
        args.append('--no-cache')
    r = invoke(args,project)
    check_input(project,p)
    packet = (dict(errors=[],error_count=0) if cmd=='transpile' and not r.stderr else
              json.loads(r.stderr,object_pairs_hook=unique))
    observation = review_report(p,cmd,project,r.returncode,packet)
    if p.fault:
        require(not r.stdout and not binary.exists() and not (directory/'thor-certificate.json').exists(),
                'published or executed a rejected program')
        return observation
    build = binary if cmd == 'build' else None
    target, delivery, cert = deliver(p,project,directory,certified,build)
    observation['delivery'] = delivery
    if cert:
        observation['certificate'] = cert
    if cmd == 'transpile':
        lines = r.stdout.splitlines()
        if measure:
            observation['cache'] = json.loads(lines.pop(0))['thor_cache']
        require(len(lines)==1 and Path(lines[0]).resolve()==target.parent, 'wrong output location')
        # No adjustments to generated sources. Only supply the dependency
        # collections, selected define and destination to native Odin.
        collections = ['-collection:'+name+'='+str(ROOT/'runtime') for name in ('thor','__thor_runtime')]
        collections.append('-collection:__thor_project='+str(directory))
        built = invoke(['odin','build',target.parent,'-out:'+str(binary),*collections,*native(p)],project)
        output(built,'')
    elif cmd == 'run':
        require(r.stdout == p.output, 'wrong run output '+repr(r.stdout[:160]))
    else:
        require(not r.stdout, 'unexpected output')
    if cmd in ('transpile','build'):
        output(invoke([binary],project),p.output)
    check_input(project,p)
    require(deliver(p,project,directory,certified,build)[1:] == (delivery,cert), 'changed after execution')
    return observation


def join(p, commands, observations, target):
    require(list(observations) == list(commands), 'incomplete observation')
    for cmd,row in observations.items():
        require(row['command'] == cmd and row['request'] == p.identity(target), 'wrong observation')
    if p.fault:
        require(all(v['sites']==observations[commands[0]]['sites'] and v['result']=='rejected'
                    for v in observations.values()),
                'commands disagree on rejection')
    else:
        require(len({v['delivery'] for v in observations.values()})==1, 'commands disagree on delivery')
    return dict(request=p.identity(target), expectation=p.expectation(), commands=list(commands),
                observations=observations)


def prepare(directory,p):
    project = directory/'project'
    project.mkdir(exist_ok=True)
    for file,raw in p.sources().items():
        (project/file).write_bytes(raw)
    return project


def compare(p,commands):
    with tempfile.TemporaryDirectory(prefix='thor-correspondence-') as temp:
        root = Path(temp).resolve()
        project = prepare(root,p)
        seen = {cmd:observe(p,cmd,project,root/cmd) for cmd in commands}
        return join(p,commands,seen,host())


def tracked_cases():
    p = cases.nested()
    missing = replace(p, name='nested-omitted',
                      source=cases.replaced(p.source,'    defer pure.destroy(b)\n',''))
    branches = [arm for arm in cases.arms() if not arm.fault]
    for profile in ('checked','no-assert','unchecked'):
        flags = ('--track-allocations=basic', *checks.CONFIG['profiles'][profile])
        for sample in (p,missing,*branches):
            yield profile+'/'+sample.name, replace(sample,flags=sample.flags+flags)


def track(p):
    """Validate an unresolved cleanup independently. Check the omission control too."""
    with tempfile.TemporaryDirectory(prefix='thor-live-rows-') as tmp:
        root = Path(tmp).resolve()
        project = prepare(root,p)
        emitted = root/'generated'
        r = invoke([thor_launcher(),'run',project,'--cache-dir',root/'cache','--output-dir',emitted,
                    '--diagnostic-format=json','--source-maps',*p.flags],project)
        check_input(project,p)
        require(r.returncode==0 and r.stdout==p.output,'tracked execution failed')
        header,*lines = r.stderr.splitlines()
        require(json.loads(header,object_pairs_hook=unique) == dict(errors=[],error_count=0),
                'unexpected diagnostics on tracked run')
        _,delivery,_ = deliver(p,project,emitted,False)
        outstanding = []
        if p.name=='nested-omitted':
            require(len(lines)==4 and re.fullmatch(
                r'Thor allocation tracker: 3 allocation\(s\), \d+ byte\(s\) still allocated',lines[0]),
                'missing tracker control')
            outstanding = sorted(line.split()[-1] for line in lines[1:])
        else:
            require(not lines,'outstanding allocations after both cleanups')
        return dict(request=p.identity(host()),delivery=delivery, outstanding=outstanding)


def validate_tracking(rows,target):
    expected = dict(tracked_cases())
    require(expected.keys()==rows.keys(),'missing allocation tracking profiles')
    for key,p in expected.items():
        row = rows[key]
        wanted = ['allocate_dynamic_storage','allocate_slice','allocate_slice'] if (
            p.name=='nested-omitted') else []
        require(row['request']==p.identity(target) and row['outstanding']==wanted and
                re.fullmatch('[0-9a-f]{64}',row['delivery']), 'wrong allocation comparison')


def history():
    """Same path, same timestamp and same source size. Vary just the installed bytes."""
    p = cases.nested()
    other = cases.nested(8)
    results = {}
    with tempfile.TemporaryDirectory(prefix='thor-reconstruction-') as temp:
        root = Path(temp).resolve()
        project = prepare(root,p)
        path = project/'main.thor'
        stat = path.stat()

        def snapshot():
            return {f:f.read_bytes() for f in entries(root/'cache','eval-v1')}

        def sample(name, program=p):
            result = observe(program,'transpile',project,root/name,measure=True,fresh=name=='fresh')
            results[name] = result
            return snapshot()

        initial = sample('cold')
        packet, = initial
        old = initial[packet]
        require(sample('warm') == initial, 'warm cache changed')
        pending = packet.parent/'.pending'
        pending.write_bytes(old[:12])
        require(sample('pending') == initial, 'partial write became visible')
        packet.unlink()
        pending.write_bytes(old)
        require(sample('abandoned') == initial and not pending.exists(), 'lost interrupted publication')
        packet.write_bytes(old[:17])
        require(sample('truncated') == initial, 'truncated record not repaired')

        def edit(program):
            path.write_bytes(program.source.encode())
            os.utime(path,ns=(stat.st_atime_ns,stat.st_mtime_ns))
            require(path.stat().st_size == stat.st_size, 'changed source size')

        edit(other)
        changed = sample('changed',other)
        new, = changed.keys() - initial.keys()
        require(changed[packet] == old and changed[new] != old, 'did not distinguish changed input')
        require(sample('changed-warm',other) == changed, 'changed input did not stabilize')
        edit(p)
        packet.write_bytes(changed[new])
        require(sample('misplaced') == changed, 'reused wrong value under original key')
        require(sample('restored') == changed and sample('fresh') == changed, 'unexpected cache edit')
    validate_history(results,host())
    return results


def validate_history(results,target):
    require(list(results) == list(PHASES), 'missing cache history')
    groups = {}
    for phase, row in results.items():
        changed = phase.startswith('changed')
        program = cases.nested(8 if changed else 3)
        require(row['command']=='transpile' and row['request'] == program.identity(target)
                and row['result']=='accepted',
                'wrong history input')
        evidence = row['delivery'], row['certificate']
        require(all(re.fullmatch('[0-9a-f]{64}',v) for v in evidence), 'missing cache evidence')
        require(groups.setdefault(changed,evidence) == evidence, 'delivery changed on replay')
        c = row['cache']
        expected = ((0,0,0,2) if phase=='fresh' else
                    (2,0,0,0) if phase in ('warm','pending','changed-warm','restored') else
                    (1,2,1,0) if phase in ('abandoned','truncated','misplaced') else
                    (1,1,1,0))
        require(c['corrupt'] == (2 if phase in ('truncated','misplaced') else 0),
                'unexpected corrupt-read count')
        require(tuple(c[k] for k in ('hits','misses','writes','bypasses')) == expected,
                'unexpected cache decisions for '+phase+': '+str(c))
    require(all(a!=b for a,b in zip(groups[True],groups[False])), 'stale cache evidence')


# Names point at the mathematical results that motivate the observations.
# None of these lemmas asserts that the Rust frontend supplied its premises.
HANDOFFS = {
    'names-location': ('Seq.captured', 'guard shifted row-spread row-spread-control'),
    'phase-run': ('Stage.Image.separate', 'nested nested-change'),
    'phase-cache': ('Memo.exact_reply Memo.atomic', 'nested nested-change'),
    'tool-errors': ('CheckedFn.Whole.checked Verdicts.Guarantee.feasible Verdicts.Report.sound',
                    'access stale choose expired-a expired-b expired-ab unreleased query-outer-spread'),
    'emit-certificate': ('Own.Composition.callback_after_loop Storage.read Cleanup.Review.safe '
                         'Calls.Table.safe Generic.dispatch Exits.reverse_once Joint.compose '
                         'Verdicts.Guarantee.clear',
                         'choose choose-right order order-control replaced inline-field-address '
                         'named-zip query-parameter captured-call captured-run'),
}


def boundary():
    verdict_proof.recorded()  # includes all five earlier source and proof reviews
    claimed = storage_proof.assignments(storage_proof.INVENTORY.read_text(), '7')
    require(claimed == {key+'/interaction':'P7' for key in HANDOFFS}, 'unaccounted handoff')
    records = [load(RECORD.with_name(name+'.json')) for name in
               ['selected','storage','cleanup','calls','functions','verdicts']]
    names = {key for r in records for key in r['claims']}
    available = cases.programs()
    for key,(theorems,samples) in HANDOFFS.items():
        require(all('Practical.'+item in names for item in theorems.split())
                and available.keys() >= set(samples.split()), 'incomplete link for '+key)
    return dict(proofs=verdict_proof.PIN, links=fingerprint(HANDOFFS),
                baseline=digest(RECORD.with_name('disagreements-after.json').read_bytes()),
                unobserved=UNOBSERVED)


def toolchain():
    odin = shutil.which('odin')
    require(odin and rust_binary().is_file(), 'build the local release compiler and install Odin')
    def version(program):
        return subprocess.run([program,'version'],capture_output=True,text=True,
                              check=True,timeout=30).stdout.strip()
    return dict(target=host(), compiler=digest(rust_binary().read_bytes()),
                thor=version(thor_launcher()), odin=version('odin'),
                odin_binary=digest(Path(odin).read_bytes()))


def check_result(p, row, target):
    result = row['result']
    if p.fault:
        require(result == 'rejected' and row['sites'], 'required refusal missing')
    elif p.witness:
        require(result == 'unsafe' and len(row['sites']) == 8, 'missing witness')
    elif row['command']=='vet':
        require(result in ('safe','undetermined'), 'invalid verdict')
        require(bool(row.get('reasons')) == (result == 'undetermined'), 'inconsistent reasons')
        for a,b,message in row.get('reasons', ()):
            require(0 <= a < b <= len(p.source.encode()) and message.strip(), 'missing reason')
        # Regression floor for hosts with the reviewed startup profile.
        if target == 'macos-aarch64':
            previous = load(RECORD.with_name('disagreements-after.json'))['cases']
            original = previous.get(p.name,{}).get('vet',[None])[0]
            if original == 'safe' or p.name in ('choose','access','replaced'):
                require(result=='safe', 'lost proof for '+p.name)
            if p.name == 'choose-right':
                require(result=='undetermined' and 'initialization' in row['reasons'][0][2],
                        'missing nondefault startup limitation')
    else:
        require(result == 'accepted', 'valid program refused')
    if not p.fault:
        require(re.fullmatch('[0-9a-f]{64}',row['delivery']), 'missing file evidence')
        if row['command']=='transpile' and not native(p):
            require(re.fullmatch('[0-9a-f]{64}',row['certificate']), 'missing certificate')


def audit(data, pin=None):
    require(data['boundary'] == boundary(), 'wrong proof scope or baseline')
    tools = data['toolchain']
    target = tools['target']
    require(all(re.fullmatch('[0-9a-f]{64}',tools[k]) for k in ('compiler','odin_binary'))
            and target and tools['thor'] and tools['odin'], 'missing compiler identity')
    results = data['runs']
    jobs = list(plans())
    require(list(results) == [k for k,_,_ in jobs], 'incomplete request inventory')
    for key,p,commands in jobs:
        run = results[key]
        require(run['request'] == p.identity(target) and run['expectation'] == p.expectation()
                and run['commands'] == list(commands), 'changed request or prediction '+key)
        seen = run['observations']
        require(run == join(p,commands,seen,target), 'incomplete results '+key)
        for row in seen.values():
            check_result(p,row,target)
    validate_history(data['history'],target)
    validate_tracking(data['tracked'],target)
    if pin is not None:
        require(fingerprint(data)==pin,'unreviewed comparison')
    return data


def recorded():
    return audit(load(RECORD),PIN)


def campaign():
    check = boundary()
    env = toolchain()
    runs = {}
    for key,p,cmds in plans():
        try:
            runs[key] = compare(p,cmds)
        except Exception as exc:
            raise ValueError('comparison failed for '+key+': '+str(exc)) from exc
        print(key, ' '.join(x['result'] for x in runs[key]['observations'].values()),flush=True)
    replay = history()
    tracked = {key:track(p) for key,p in tracked_cases()}
    require(toolchain() == env,'compiler changed during comparison')
    return audit(dict(boundary=check,toolchain=env,runs=runs,history=replay,tracked=tracked))


def summary(data):
    runs = data['runs']
    commands = Counter(c for r in runs.values() for c in r['commands'])
    vet = Counter(r['observations']['vet']['result'] for r in runs.values() if 'vet' in r['commands'])
    return dict(requests=len(runs),commands=dict(commands),vet=dict(vet),history=len(data['history']),tracked=len(data['tracked']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=('recorded','check','candidate'))
    parser.add_argument('--out',type=Path)
    args = parser.parse_args()
    if args.mode=='candidate':
        if args.out is None or args.out.exists():
            parser.error('choose a new evidence path with --out')
        data = campaign()
        with args.out.open('x',encoding='utf8') as f:
            json.dump(data,f,indent=2)
            f.write('\n')
    else:
        data = recorded()
        if args.mode=='check':
            live = campaign()
            if live['toolchain']==data['toolchain']:
                require(comparable(live)==comparable(data),'changed outcomes for this toolchain')
            data = live
    print(summary(data))
    print(fingerprint(data))


def comparable(data):
    # Ignore per-workspace digests only after checking their within-run bindings.
    return {name:{cmd:{k:v for k,v in row.items() if k not in ('certificate','delivery')}
                  for cmd,row in item['observations'].items()} for name,item in data['runs'].items()}


if __name__ == '__main__':
    main()
