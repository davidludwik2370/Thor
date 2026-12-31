"""Run and replay the Stage 3 cross-feature execution comparisons."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from tests.native_paths import EXE_SUFFIX, ROOT, rust_binary
from tools.translation_gate import digest, fingerprint, load, require
from . import composition_run as baseline, compositions as gen, execution_sources as sources
from .checks import check_output
from .modes import host

GROUP = 16
NATIVE_PROFILES = ('checked', 'release')
RUN_PROFILES = (*NATIVE_PROFILES, 'no-assert', 'unchecked')


@dataclass(frozen=True)
class Task:
    key: str
    command: str
    profile: str
    seeds: tuple
    source: str
    expected: tuple

    @property
    def history(self):
        return ('native',) if self.command == 'odin' else ('cold', 'warm')

    @property
    def identity(self):
        policy = {'odin': None, 'transpile': 'normal', 'run': 'required'}[self.command]
        return dict(source=digest(self.source.encode()), command=self.command, seeds=list(self.seeds),
                    flags=baseline.FLAGS[self.profile], comptime=policy)


def predictions(cases, *, runtime=False):
    return tuple((f'{o.folded} ' if runtime else '') + o.line()
                 for c in cases for o in gen.observations(c))


def plan(start):
    # Match the complete product against two independent implementations.
    end = start + len(gen.MATRIX)
    for i in range(start, end, GROUP):
        seeds = tuple(range(i, min(end, i+GROUP)))
        cases = tuple(map(gen.generate, seeds))
        expected = predictions(cases)
        for command, src in (('odin', sources.reference(cases)), ('transpile', gen.source(cases))):
            for profile in NATIVE_PROFILES:
                yield Task(f'{i}/{command}/{profile}', command, profile, seeds, src, expected)

    # Use both corners of every result shape. Hold the original prediction
    # fixed even for the rewritten programs. Print a forced runtime column.
    seeds = tuple(baseline.control_seeds(start))
    cases = tuple(map(gen.generate, seeds))
    expected = predictions(cases, runtime=True)
    for form in sources.FORMS:
        src = sources.variant(cases, form)
        for profile in RUN_PROFILES:
            yield Task(f'{form.name}/{profile}', 'run', profile, seeds, src, expected)


def environment():
    env = dict(os.environ, THOR_ROOT=str(ROOT))
    env.pop('THOR_PROFILE', None)
    return env


class ExecutionDifference(ValueError):
    """Keep the history and observed result for replaying a generated discrepancy."""

    def __init__(self, state, result, message):
        super().__init__(message)
        self.state = state
        self.result = result


def observe(task, compiler, odin):
    with tempfile.TemporaryDirectory(prefix='thor-execution-') as tmp:
        work = Path(tmp).resolve()
        path = work/('main.odin' if task.command == 'odin' else 'main.thor')
        binary, out, cache = work/('result'+EXE_SUFFIX), work/'out', work/'cache'
        path.write_bytes(task.source.encode())
        args = task.identity
        flags = ['-thread-count:1', *args['flags']]

        def call(cmd):
            return subprocess.run(cmd, cwd=work, env=environment(), text=True,
                                  capture_output=True, timeout=180)

        runs = {}
        for state in task.history:
            binary.unlink(missing_ok=True)
            if state == 'warm':
                require(any(f.is_file() for f in cache.rglob('*')), 'missing warm cache')
                shutil.rmtree(out)
            target, extras = path, []
            if task.command != 'odin':
                result = call([compiler, task.command, path, '--cache-dir', cache, '--output-dir', out,
                               '--comptime='+args['comptime'], '-json-errors', *flags])
                if result.returncode:
                    raise ExecutionDifference(state, result, f'{state}: {result.stderr[:1400]}')
                if result.stderr.strip():
                    require(json.loads(result.stderr)['error_count'] == 0, result.stderr[:1400])
                if task.command == 'transpile':
                    target = Path(result.stdout.strip()).resolve()
                    require(target.is_relative_to(out) and target.suffix == '.odin' and target.is_file(),
                            'missing emitted Odin')
                    extras = ['-collection:'+name+'='+str(ROOT/'runtime')
                              for name in ('__thor_runtime','thor')]
                    if b'"__thor_project:' in target.read_bytes():
                        extras.append('-collection:__thor_project='+str(out))
            emission = None
            if task.command != 'run':
                before = target.read_bytes()
                emission = digest(before)
                build = call([odin, 'build', target, '-file', '-out:'+str(binary), *extras, *flags])
                require(target.read_bytes() == before, 'native compilation modified source')
                require(build.returncode == 0 and binary.is_file(), 'Odin: '+build.stderr[:1400])
                result = call([binary])
                require(result.returncode == 0 and not result.stderr, f'exit {result.returncode}: {result.stderr[:800]}')
            require(path.read_bytes() == task.source.encode(), 'changed input')
            try:
                check_output(result.stdout, task.expected)
            except ValueError as exc:
                raise ExecutionDifference(state, result, str(exc)) from exc
            runs[state] = dict(rows=result.stdout.splitlines(), exit=result.returncode, native_source=emission)
        record = dict(**args, runs=runs)
        check_task(task, record)
        return record


def check_task(task, record):
    runs = record['runs']
    require(set(runs) == set(task.history), f'{task.key}: history')
    emission = None
    if task.command == 'odin':
        emission = task.identity['source']
    elif task.command == 'transpile':
        emission = runs['cold']['native_source']
        require(isinstance(emission, str) and re.fullmatch('[a-f0-9]{64}', emission), 'missing Odin digest')
    # One common oracle across profiles, sources, backends and cache states.
    expected = dict(rows=list(task.expected), exit=0, native_source=emission)
    wanted = dict(**task.identity, runs={k: expected for k in task.history})
    require(fingerprint(record) == fingerprint(wanted), f'{task.key}: changed execution')


def tools():
    from tests.test_tls import BINARY
    odin = shutil.which(os.environ.get('THOR_ODIN', 'odin'))
    require(odin, 'Odin is required')
    return dict(compiler=rust_binary().resolve(), odin=Path(odin).resolve(), tls=BINARY.resolve())


def signatures(paths):
    return {k: digest(v.read_bytes()) for k,v in paths.items()}


def execute(start, paths):
    observed = {}
    for task in plan(start):
        print(f'Checking execution {task.key}', flush=True)
        try:
            observed[task.key] = observe(task, paths['compiler'], paths['odin'])
        except Exception as error:
            raise RuntimeError(f'{task.key} ({start=}): {error}') from error
    return observed


def audit(data, hashes):
    from . import execution_editor as editor
    require(set(data) == {'host','start','tools','executions','edits'}, 'unexpected report structure')
    require(data['host'] == host() and data['tools'] == hashes, 'different compiler, Odin, TLS or host')
    start = data['start']
    baseline.inventory(start)
    keys = set()
    counts = dict(odin=0, transpile=0, run=0)
    for task in plan(start):
        require(task.key not in keys and task.key in data['executions'], f'missing or duplicate {task.key}')
        keys.add(task.key)
        check_task(task, data['executions'][task.key])
        counts[task.command] += len(task.history)*len(task.expected)
    require(set(data['executions']) == keys, 'unexpected execution')
    seeds = baseline.control_seeds(start)
    require(set(data['edits']) == set(map(str, seeds)), 'wrong editor seeds')
    errors = rejected = repaired = notes = 0
    for seed in seeds:
        records = data['edits'][str(seed)]
        required = {edit.reason: edit for edit in editor.edits(seed)}
        require(set(records) == set(required), f'{seed}: missing or unexpected edit')
        for name, edit in required.items():
            record = records[name]
            editor.check(edit, record)
            if edit.repaired:
                repaired += 1
            else:
                rejected += 1
                errors += len(record['cli'])
                notes += len(record['cli'])*len(edit.notes)
    return dict(configurations=len(gen.MATRIX), forms=len(sources.FORMS), tasks=len(keys),
                paths=counts, rejections=rejected, errors=errors, related=notes, repairs=repaired)


def run(start, paths):
    from . import execution_editor as editor
    baseline.inventory(start)
    data = dict(start=start, tools=signatures(paths), host=host(), executions=execute(start, paths))
    data['edits'] = {str(seed): editor.compare(seed, paths['compiler'], environment())
                     for seed in baseline.control_seeds(start)}
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='action', required=True)
    fresh = modes.add_parser('run')
    fresh.add_argument('report', type=Path)
    fresh.add_argument('--start', type=int, default=0)
    modes.add_parser('check').add_argument('report', type=Path)
    show = modes.add_parser('show')
    show.add_argument('key', help='task label or edit/SEED/REASON')
    show.add_argument('--start', type=int, default=0)
    args = parser.parse_args()
    if args.action == 'show':
        from . import execution_editor as editor
        baseline.inventory(args.start)
        for task in plan(args.start):
            if args.key == task.key:
                print(task.source, end='')
                return
        for seed in baseline.control_seeds(args.start):
            for edit in editor.edits(seed):
                if args.key == f'edit/{seed}/{edit.reason}':
                    print(edit.src, end='')
                    return
        parser.error(f'unknown comparison {args.key}')
    paths = tools()
    if args.action == 'run':
        require(not args.report.exists(), 'choose a fresh report path')
        data = run(args.start, paths)
    else:
        data = load(args.report)
    result = audit(data, signatures(paths))
    if args.action == 'run':
        with args.report.open('x', encoding='utf8') as f:
            json.dump(data, f, indent=2)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
