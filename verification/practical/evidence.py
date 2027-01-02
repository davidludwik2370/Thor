"""Audit observed fn and vet evidence against independent source replay."""
import argparse
from collections import Counter
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import tempfile

from tests.native_paths import rust_binary
from tools.check_semantics import unique
from .checks import ROOT, digest, fingerprint, load, require, save
from . import evidence_cases, evidence_functions, evidence_probes, evidence_projects
from .mutation_campaign import revision


PLAN = '8eb5190d8b186596f0f7396de4f63f716df9c5f4c912e7c7f04cf1572f1f7aec'
ERRORS = {
    'missing': ('thor/fn-owner-cleanup', 'must be released or transferred'),
    'twice': ('thor/fn-safety', 'before this cleanup'),
    'expired': ('thor/fn-safety', 'before this use'),
    'returned': ('thor/fn-safety', 'cannot return result'),
}


def canonical(value):
    # Reject bool/int substitution, extra fields, and non-finite numbers.
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def same(expected, actual, label):
    if canonical(expected) != canonical(actual):
        raise ValueError(f'{label}: expected {str(expected)[:300]}, found {str(actual)[:300]}')


def schedule():
    cases = tuple(evidence_cases.cases())
    require(len(cases) == len({c.name for c in cases}), 'duplicate case')
    same(PLAN, fingerprint([vars(c) for c in cases]), 'review evidence inputs')
    return cases


class Expected:
    def __init__(self, case):
        self.case = case
        f = evidence_functions.Functions(case.source)
        self.model = f
        self.warm = [['analysis', False, [f.digest]], *f.events]
        self.body = self.warm.copy()
        # In this corpus a single owned slice result needs a cold helper plan.
        # Warm vet still has to prove all the original bodies again.
        if not f.faults and any(fn.result == '[]int' for fn in f.functions.values()):
            self.body += [['analysis', True, [f.digest]], *f.events]
        self.witness = None
        if f.faults:
            (kind, self.site), = f.faults
            same(case.fault, kind, 'expected fn rejection')
            self.project, self.route = [], 'rejected'
        else:
            self.project, self.route, self.witness = evidence_projects.project(f)
            same(case.fault, 'unsafe' if self.witness else '', 'expected project outcome')

    def certificate(self, proof):
        f = self.model
        expected = dict(version=1, sha256=f.digest, code=None if f.main.lines else 'done',
                        decision=[True, self.route == 'unsafe', self.route == 'paths', self.route == 'structural'],
                        checked_functions=sorted(f.checked, key=canonical), function_bindings=f.bindings)
        require(isinstance(proof, dict) and isinstance(proof.get('checked_functions'), list),
                'missing production certificate')
        same(expected, dict(proof, checked_functions=sorted(proof['checked_functions'], key=canonical)),
             'source proof input')

    def check(self, record):
        label = self.case.name
        require(set(record) == {'name','source','transpile','vet','certificate','fn_events','vet_events'},
                'record fields')
        same(label, record['name'], 'case name')
        same(self.model.digest, record['source'], 'case source')
        if self.route == 'rejected':
            code, message = ERRORS[self.case.fault]
            for k in ('transpile','vet'):
                result = record[k]
                same([1,code,self.site], result[:3], f'{label} {k} error')
                require(len(result) == 4 and isinstance(result[3], str) and message in result[3], 'wrong fn diagnostic')
            same(None, record['certificate'], 'evidence on rejected program')
        else:
            same([0], record['transpile'], 'transpile')
            verdict = record['vet']
            if self.witness:
                source, free, read, call = self.witness
                same([3, 'unsafe'], verdict[:2], 'expected unsafe witness')
                require(len(verdict) == 3 and isinstance(verdict[2], list) and
                        all(type(n) is int for n in verdict[2]), 'invalid witness trace')
                trace = verdict[2]
                same([read, call], trace[-2:], 'witness read and call')
                require(source in trace and free in trace and trace.index(source) < trace.index(free) < len(trace)-2,
                        'witness origin and release')
            else:
                same([0,'safe',[]], verdict, 'expected complete proof')
            self.certificate(record['certificate'])
        for name, expected in [('fn_events', self.body), ('vet_events', self.warm + self.project)]:
            events = record[name]
            require(isinstance(events, list) and len(events) == len(expected), f'{label}: incomplete or extra {name}')
            for i, (want, got) in enumerate(zip(expected, events)):
                same(want, got, f'{label} {name} event {i}')
        return self.route


def invoke(binary, folder, source, command, *, certificate=False, observe=False, error_count=1):
    cache = folder / ('observed-cache' if observe else 'regular-cache')
    env = dict(os.environ, THOR_ROOT=str(ROOT), THOR_CACHE_DIR=str(cache))
    for key in ('THOR_PROFILE','THOR_VET_PROOF','THOR_OBSERVE','THOR_OBSERVE_LIMITS'):
        env.pop(key, None)
    if certificate:
        env['THOR_VET_PROOF'] = '1'
    log = folder / (command+'.jsonl')
    if observe:
        log.unlink(missing_ok=True)
        env['THOR_OBSERVE'] = str(log)
    outdir = folder / ('observed-output' if observe else 'regular-output')
    options = ['--unverified', '--vet=lifetime,leak'] if command == 'vet' else []
    p = subprocess.run([binary, command, *options, '-thread-count:1', '-json-errors',
                        '--output-dir', outdir, source],
                       cwd=folder, env=env, capture_output=True, text=True, timeout=90)
    require(p.returncode in (0,1,3), f'{command} exited {p.returncode}: {p.stderr[-500:]}')
    events = [json.loads(line, object_pairs_hook=unique) for line in log.read_text().splitlines()] if observe else []
    if command == 'transpile' and p.returncode == 0:
        out = Path(p.stdout.strip()).resolve()
        require(out.is_relative_to(outdir) and out.suffix == '.odin' and out.stat().st_size > 0
                and not p.stderr, 'missing or unexpected transpiler output')
        return [0], digest(out.read_bytes()), None, events
    require(not p.stdout, 'unexpected stdout')
    packet = json.loads(p.stderr, object_pairs_hook=unique)
    errors = [error for error in packet['errors'] if error['type'] == 'error']
    same(len(errors), packet['error_count'], 'diagnostic count')
    if errors:
        same(error_count, len(errors), 'unexpected number of rejections')
        error = errors[0]
        # A single projection can encounter both a retired outer owner
        # and a separately released child at the same source position.
        for other in errors[1:]:
            same([error['pos']['file'],error['pos']['offset'],error.get('code')],
                 [other['pos']['file'],other['pos']['offset'],other.get('code')],
                 'unexpected additional rejection')
        require(p.returncode == 1 and 'memory_safety' not in packet
                and Path(error['pos']['file']).resolve() == source, 'incorrect rejection')
        return [1, error.get('code'), error['pos']['offset'], error['msgs'][0]], packet, None, events
    require(command == 'vet', 'missing fn diagnostic')
    report = packet['memory_safety']
    proof = report.pop('proof_input', None)
    require(certificate == bool(proof) and Path(report['entry']).resolve() == source
            and not report['undetermined'] and report['undetermined_count'] == 0, 'missing or incomplete decision')
    same({'definite': 0, 'unverified': 0}, report['leaks'], 'unexpected leak')
    same(0, report['cleanup_budget_stops'], 'cleanup gap')
    require(all(Path(t['pos']['file']).resolve() == source for t in report['trace']), 'wrong trace source')
    trace = [t['pos']['offset'] for t in report['trace']]
    if proof:
        proof['checked_functions'].sort(key=canonical)
    return [p.returncode,report['verdict'],trace], packet, proof, events


def capture(case, binary, observer, folder):
    src = folder/'main.thor'
    src.write_bytes(case.source.encode())
    # Preserve mtime across equal-length edits as well as the source path.
    if case.name.startswith('edit-'):
        os.utime(src, (1700000000, 1700000000))
    trans, emitted, _, _ = invoke(binary, folder, src, 'transpile')
    result, plain, _, _ = invoke(binary, folder, src, 'vet')
    opted, requested, candidate, _ = invoke(binary, folder, src, 'vet', certificate=True)
    same([result, plain], [opted, requested], 'opt-in changed vet')
    observed, other, _, functions = invoke(observer, folder, src, 'transpile', observe=True)
    same([trans, emitted], [observed, other], 'observer changed transpile')
    other, packet, proof, events = invoke(observer, folder, src, 'vet', certificate=True, observe=True)
    same([result, plain, candidate], [other, packet, proof], 'observer changed vet')
    require(case.source.encode() == src.read_bytes(), 'changed test source')
    return dict(name=case.name, source=digest(src.read_bytes()), transpile=trans, vet=result,
                certificate=candidate, fn_events=functions, vet_events=events)


def identity(binary):
    from . import alias_replay, alias_cases, branch_replay, branch_cases, compose_replay, compose_cases, dispatch_replay, dispatch_cases, limit_replay
    files = (Path(__file__), *(Path(m.__file__) for m in
             (evidence_probes, evidence_cases, evidence_functions, evidence_projects,
              alias_replay, alias_cases, branch_replay, branch_cases, compose_replay, compose_cases, dispatch_replay, dispatch_cases, limit_replay)))
    return dict(version=6, plan=PLAN, limits=limit_replay.PLAN, compose=compose_replay.PLAN, dispatch=dispatch_replay.PLAN, branches=branch_replay.PLAN, aliases=alias_replay.PLAN,
                compiler=digest(binary.read_bytes()),
                rust=revision(ROOT), audit=fingerprint({p.name:digest(p.read_bytes()) for p in files}))


def controls(expected, row):
    """Alter observed facts or decisions, one change per control.

    In particular the two callback bodies have the same signature. Substituting
    the first summary for the second preserves the number of events.
    """
    name = expected.case.name
    events = row['vet_events']

    def index(tag, occurrence=0):
        return [i for i, event in enumerate(events) if event[0] == tag][occurrence]

    if name == 'arms-000':
        yield 'wrong arm owner', ['fn_events', index('exit'), 2], events[index('exit', 1)][2]
        yield 'lost exit', ['vet_events', index('exit', 1)], None
        yield 'unchecked structural statement', ['vet_events', index('struct-checked'), 2], False
        yield 'partial fallback', ['vet_events'], events[:index('structural')]
        yield 'wrong route', ['certificate', 'decision'], [True, False, True, False]
    elif name == 'effects-00-none':
        yield 'missing callback', ['vet_events', index('call', 1), 2], events[index('call')][2]
        yield 'wrong callback effects', ['vet_events', index('consume', 1), 2], events[index('consume')][2]
        yield 'expired read', ['fn_events', index('read', -1), 3], 2
    elif name == 'types-int-u8':
        yield 'stale specialization', ['vet_events', index('reuse'), 2], {'T': 'u8'}
        yield 'unproved input', ['vet_events', index('struct-call'), 3], {'T': 'int'}
        yield 'ambiguous identity', ['certificate', 'checked_functions'], row['certificate']['checked_functions']*2
        yield 'wrong binding', ['certificate', 'function_bindings', 0, 'uses', 0, 1], 0
    elif name == 'repeat-000':
        yield 'wrong generation', ['vet_events', index('transfer', -1), 2], 0
        yield 'interior release', ['vet_events', index('free'), 3], False
        yield 'double cleanup', ['vet_events', index('free', 1)], events[index('free')]
        yield 'missing allocation branch', ['vet_events'], events[:index('path', -1)]
    elif name == 'scoped-110':
        yield 'reversed scoped cleanup', ['fn_events', index('cleanup')], events[index('cleanup', 1)]
        yield 'missing scoped cleanup', ['vet_events', index('cleanup', 1)], None
    elif name == 'edit-1':
        yield 'prior revision read', ['vet_events', index('reuse', 1), 4, 1], [['input', 0]]
    elif name == 'table-0011':
        yield 'wrong saved slot', ['vet_events', index('slot'), 3], 1
        yield 'missing deferred read', ['vet_events', index('index')], None
        yield 'wrong projection', ['vet_events', index('index'), 3], 0
        yield 'missing checked stop', ['vet_events', -1], ['end', 'normal']
    elif name == 'reject-0-missing':
        yield 'accepted leak', ['transpile'], [0]
    elif name == 'witness-10':
        yield 'false safe', ['vet'], [0, 'safe', []]
        yield 'misplaced witness', ['vet', 2, -1], 0


def challenge(expected, row):
    for label, address, value in controls(expected, row):
        changed = deepcopy(row)
        place = changed
        for key in address[:-1]:
            place = place[key]
        if value is None:
            del place[address[-1]]
        else:
            place[address[-1]] = value
        require(canonical(changed) != canonical(row), 'ineffective control '+label)
        try:
            expected.check(changed)
        except ValueError:
            yield label
        else:
            raise ValueError('accepted altered evidence: '+label)


def audit(records):
    refused = []
    routes, events, ends = Counter(), Counter(), Counter()
    for case, row in zip(schedule(), records, strict=True):
        expected = Expected(case)
        routes[expected.check(row)] += 1
        refused.extend(challenge(expected, row))
        events.update(e[0] for e in row['vet_events'])
        ends.update(e[1] for e in row['vet_events'] if e[0] == 'end')
    require(len(refused) == len(set(refused)) == 26, 'missing negative controls')
    return dict(programs=routes.total(), commands=5*routes.total(), routes=dict(routes), refused=refused,
                events=dict(events), path_endings=dict(ends))


def reports(folder):
    from . import alias_replay, branch_replay, compose_replay, dispatch_replay, limit_replay
    with (folder/'observations.jsonl').open() as f:
        result = audit(json.loads(line, object_pairs_hook=unique) for line in f)
    result['branches'] = branch_replay.check(folder)
    result['aliases'] = alias_replay.check(folder)
    result['dispatch'] = dispatch_replay.check(folder)
    result['compose'] = compose_replay.check(folder)
    result['limits'] = limit_replay.check(folder)
    return result


def check(folder, binary):
    manifest = load(folder/'inputs.json')
    same(identity(binary), manifest, 'compiler or checker changed')
    result = reports(folder)
    same(result, load(folder/'summary.json'), 'report totals')
    return result


def run(folder, binary):
    from . import alias_replay, branch_replay, compose_replay, dispatch_replay, limit_replay
    inputs = identity(binary)
    plan = [Expected(c) for c in schedule()]
    folder.mkdir(parents=True)
    save(folder/'inputs.json', inputs)
    with evidence_probes.observer() as observer, (folder/'observations.jsonl').open('x') as f:
        with tempfile.TemporaryDirectory(prefix='thor-evidence-edits-') as shared:
            for item in plan:
                print(item.case.name, flush=True)
                if item.case.name.startswith('edit-'):
                    row = capture(item.case, binary, observer, Path(shared).resolve())
                else:
                    with tempfile.TemporaryDirectory(prefix='thor-evidence-') as tmp:
                        row = capture(item.case, binary, observer, Path(tmp).resolve())
                print(canonical(row), file=f, flush=True)
                item.check(row)
        branch_replay.record(folder, binary, observer)
        alias_replay.record(folder, binary, observer)
        dispatch_replay.record(folder, binary, observer)
        compose_replay.record(folder, binary, observer)
        limit_replay.record(folder, binary, observer)
    save(folder/'summary.json', reports(folder))
    return check(folder, binary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('run','check'))
    parser.add_argument('folder', type=Path)
    args = parser.parse_args()
    result = (run if args.action == 'run' else check)(args.folder, rust_binary())
    print(canonical(result))


if __name__ == '__main__':
    main()
