"""Generate, compare and replay the bounded nested ownership campaign."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from tests.native_paths import rust_binary
from tools.check_semantics import unique
from tools.translation_gate import ROOT, digest, fingerprint, load, require, save
from . import deep_cases as gen
from .composition_run import FLAGS, PROFILES
from .execution_compare import environment
from .modes import host
from .mutation_campaign import revision


@dataclass(frozen=True)
class Request:
    label: str
    files: dict
    cmd: str
    answer: dict
    profile: str = 'checked'
    fresh: bool = False

    def record(self, observation):
        return dict(key=self.label, files={k: digest(v.encode()) for k,v in self.files.items()},
                    command=self.cmd, flags=FLAGS[self.profile], fresh=self.fresh, observed=observation)


def rejection(case, files, fault):
    # Inspect precisely the affected source sites, including both deferred
    # writes. A generic "rejected" is insufficient evidence for these cases.
    target = 'delete(pair[0])' if case.array else 'delete(pair.x)'
    if fault == 'missing':
        errors = [['thor/fn-owner-cleanup', 'must be released or transferred',
                   gen.site(files, 'pair :=', 'pair')]]
    else:
        errors = [['thor/fn-safety', 'before this cleanup', gen.site(files, target, 'delete')]]
        if fault == 'expired':
            errors.extend(['thor/fn-safety', 'before this use', gen.site(files, s, 'v[0]', i)]
                          for s,i in [('defer { v',0), ('defer { v',1), ('return v[0]',0)])
    return dict(status=1, errors=errors)


def positive(name, case, profiles, fresh=False):
    files = gen.functions(case)
    # Run first, so that a fresh cache for #run has no prior vet artifacts.
    for i,profile in enumerate(profiles):
        yield Request(f'{name}/{profile}', files, 'run',
                      dict(status=0, rows=gen.expected(case)), profile, fresh and i == 0)
    yield Request(name+'/vet', files, 'vet', dict(status=0, verdict='safe'))


def fn_history(seed):
    case = gen.generate(seed)
    yield from positive('cold', case, PROFILES, True)
    # Local edits to an imported package leave the entire root source intact.
    if seed % len(gen.AXES) in (1, 15):
        only = ('checked',)
        yield from positive('warm', case, only)
        edit = case.edited()
        change = replace(edit, double_first=not edit.double_first)
        yield from positive('producer', edit, only)
        yield from positive('producer-clean', edit, only, True)
        yield from positive('order', change, only)
        yield from positive('order-clean', change, only, True)
        yield from positive('restore', case, only)
    for fault in gen.FAULTS:
        files = gen.functions(case, fault)
        for cmd in ('transpile', 'vet'):
            yield Request(f'{fault}/{cmd}', files, cmd, rejection(case, files, fault))
    yield Request('repair/vet', gen.functions(case), 'vet', dict(status=0, verdict='safe'))


def caller_request(c, label, fresh):
    files = gen.procedure(c)
    answer = dict(status=0, verdict=c.verdict)
    if c.verdict == 'unsafe':
        answer.update(status=3, allocation=gen.site(files, 'a := make', 'make'),
                      release=gen.site(files, 'delete(a)', 'delete'),
                      access=gen.site(files, 'v[0]', 'v[0]'))
    return Request(label, files, 'vet', answer, fresh=fresh)


def plan(start):
    require(type(start) is int and 0 <= start <= 2**32-len(gen.AXES), 'seed window out of range')
    for seed in range(start, start + len(gen.AXES)):
        yield f'fn-{seed}', list(fn_history(seed))
    for i,c in enumerate(gen.callers()):
        if c.rebind_first:
            bad = replace(c, rebind_first=False)
            yield f'caller-{i//2}', [
                caller_request(c, 'initial', True), caller_request(bad, 'reordered', False),
                caller_request(bad, 'reordered-clean', True), caller_request(c, 'repaired', False),
            ]


def location(root, obj):
    pos = obj['pos']
    return [Path(pos['file']).resolve().relative_to(root).as_posix(), pos['line'], pos['column']]


def observe(root, req, result):
    data = json.loads(result.stderr or '{}', object_pairs_hook=unique)
    errors = [item for item in data.get('errors', []) if item['type'] == 'error']
    memory = data.get('memory_safety')
    record = dict(status=result.returncode)
    if errors:
        require(not memory and 'errors' in req.answer, result.stderr[:1200])
        observed = []
        for e in errors:
            fragments = {s for _,s,_ in req.answer['errors'] if s in e['msgs'][0]}
            require(len(fragments) == 1, str(e)[:400])
            observed.append([e.get('code'), fragments.pop(), location(root, e)])
        record['errors'] = sorted(observed, key=lambda e: e[2])
    elif req.cmd == 'run':
        require(not memory and data.get('error_count', 0) == 0, result.stderr[:1000])
        record['rows'] = result.stdout.splitlines()
    else:
        require(req.cmd == 'vet' and memory and not memory['undetermined'], result.stderr[:1200])
        record['verdict'] = memory['verdict']
        trace = memory['trace']
        if trace:
            use = re.fullmatch(r'Use of allocation (\d+) after its release\.', trace[-1]['message'])
            require(use, 'trace does not end at a released read')
            owner = 'allocation '+use[1]
            origins = [i for i,e in enumerate(trace) if e['message'].startswith('Allocate ')
                       and e['message'].endswith('('+owner+').')]
            releases = [i for i,e in enumerate(trace) if e['message'] == 'Release '+owner+'.']
            require(len(origins) == len(releases) == 1 and origins[0] < releases[0] < len(trace)-1,
                    'missing or reordered allocation witness')
            record.update(allocation=location(root, trace[origins[0]]),
                          release=location(root, trace[releases[0]]), access=location(root,trace[-1]))
    return record


def write_revision(root, files):
    # Force content-sensitive invalidation even on a coarse filesystem.
    for name, content in files.items():
        path = root/name
        path.parent.mkdir(exist_ok=True)
        data = content.encode()
        before = path.stat() if path.exists() else None
        if before and path.read_bytes() == data:
            continue
        path.write_bytes(data)
        if before and before.st_size == len(data):
            os.utime(path, ns=(before.st_atime_ns, before.st_mtime_ns))
            require(path.stat().st_mtime_ns == before.st_mtime_ns, 'mtime changed on equal-length edit')


def execute(req, root, cache, out, binary):
    if req.fresh:
        if cache.exists():
            shutil.rmtree(cache)
    else:
        require(any(p.is_file() for p in cache.rglob('*')), 'expected a populated cache')
    if out.exists():
        shutil.rmtree(out)
    write_revision(root, req.files)
    args = [binary, req.cmd, '.', '--comptime=required', '--cache-dir', cache,
            '--output-dir', out, '-thread-count:1', '-json-errors', *FLAGS[req.profile]]
    if req.cmd == 'vet':
        args.extend(['--unverified', '--vet=lifetime,leak'])
    else:
        require((req.cmd == 'run' and 'rows' in req.answer) or
                (req.cmd == 'transpile' and 'errors' in req.answer), 'unsupported execution')
    result = subprocess.run(args, cwd=root, env=environment(), capture_output=True, text=True, timeout=180)
    require({p.relative_to(root).as_posix():p.read_bytes() for p in root.rglob('*.thor')}
            == {k:v.encode() for k,v in req.files.items()}, 'changed input')
    observed = observe(root, req, result)
    require(fingerprint(observed) == fingerprint(req.answer),
            f'expected {req.answer}, observed {observed}')
    return req.record(observed)


def audit(data, compiler, start=0):
    counts = Counter()
    wanted = {}
    for name,history in plan(start):
        wanted[name] = [req.record(req.answer) for req in history]
        for req in history:
            row = req.answer
            if 'rows' in row:
                counts['native_commands'] += 1
                counts['paired_observations'] += len(row['rows'])
            elif 'errors' in row:
                counts['rejected'] += 1
            else:
                counts[row['verdict']] += 1
    expected = dict(version=1, start=start, compiler=compiler, sources=revision(ROOT),
                    host=host(), histories=wanted)
    require(fingerprint(data) == fingerprint(expected), 'different toolchain, plan or outcomes')
    return dict(histories=len(wanted), commands=sum(map(len,wanted.values())), **counts)


def run(output, binary, start=0, jobs=1):
    compiler = digest(binary.read_bytes())
    data = dict(version=1, start=start, compiler=compiler, sources=revision(ROOT),
                host=host(), histories={})
    output.parent.mkdir(parents=True, exist_ok=True)
    def history_run(item):
        name, history = item
        entries = []
        with tempfile.TemporaryDirectory(prefix='thor-nested-') as tmp:
            work = Path(tmp).resolve()
            root = work/'app'
            root.mkdir()
            for req in history:
                try:
                    entries.append(execute(req, root, work/'cache', work/'out', binary))
                except Exception as exc:
                    save(output.with_suffix(f'.{name}.difference.json'), dict(
                        history=name, request=req.label, completed=entries, files=req.files,
                        expected=req.answer, error=str(exc)[:1800], start=start, compiler=compiler))
                    raise ValueError(f'{name}/{req.label}: {exc}') from exc
        print(name, len(entries), flush=True)
        return name, entries

    require(1 <= jobs <= 3, 'use one to three concurrent projects')
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        data['histories'] = dict(pool.map(history_run, plan(start)))
    require(digest(binary.read_bytes()) == compiler, 'compiler changed during comparison')
    result = audit(data, compiler, start)
    save(output, data)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('action', choices=('run','check','show'))
    cli.add_argument('file', help='report path or history name for show')
    cli.add_argument('--start', type=int, default=0)
    cli.add_argument('--jobs', type=int, choices=(1,2,3), default=1)
    args = cli.parse_args()
    if args.action == 'show':
        history = dict(plan(args.start))[args.file]
        print(json.dumps([vars(req) for req in history], indent=2))
        return
    binary = rust_binary().resolve()
    if args.action == 'run':
        print(run(Path(args.file), binary, args.start, args.jobs))
    else:
        print(audit(load(Path(args.file)), digest(binary.read_bytes()), args.start))


if __name__ == '__main__':
    main()
