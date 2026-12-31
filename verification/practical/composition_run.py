"""Reproduce and check the bounded cross-feature campaign on a local compiler."""
import argparse
from collections import Counter
from dataclasses import asdict
import json
import os
from pathlib import Path
import subprocess
import tempfile

from tests.native_paths import EXE_SUFFIX, ROOT, rust_binary
from tools.translation_gate import digest, fingerprint, load, require
from . import compositions as gen
from .modes import host

PROFILES = ('checked', 'no-assert', 'unchecked')
FLAGS = load(ROOT/'docs/validation/translation-cases.json')['configurations']['profiles']
GROUP = 8
# Opposite corners of every layout, even in a rotated seed window.
_LAYOUT = len(gen.MATRIX) // len(gen.AXES['results'])
NEGATIVE = tuple(i for i in range(len(gen.MATRIX)) if i % _LAYOUT in (0, _LAYOUT-1))


def control_seeds(start):
    return [start + (i-start) % len(gen.MATRIX) for i in NEGATIVE]


MESSAGES = {
    'missing-cleanup': ('thor/fn-owner-cleanup', 'must be released or transferred'),
    'released-result': ('thor/fn-safety', 'cannot return result'),
    'moved-read': (None, 'requires a live owner'),
    'wrong-release': (None, 'requires a live whole owner'),
    'moved-alias': (None, 'requires a live owner'),
    'moved-view': (None, 'requires a live owner'),
    'alias-release': (None, 'requires a live whole owner'),
    'view-transfer': (None, 'transfer requires a live whole owner'),
    'discard-peer': (None, 'owned result cannot be discarded'),
    'lost-peer': (None, 'returned owner needs cleanup'),
    'wrong-type': (None, "of type 'bool' to 'int'"),
    'out-of-scope': (None, 'Undeclared name: score'),
}


def excluded(case, reason):
    bad = gen.invalid(case, reason)
    try:
        gen.observations(bad)
    except gen.p.Invalid as error:
        require(str(error) == reason, f'{case.seed}: expected {reason}, got {error}')
        return bad
    raise ValueError(f'{case.seed}: accepted excluded tree {reason}')


def diagnostic(case, reason, src):
    """Find the mutated site in the emitted test input before checking it."""
    owner = case.producer[0].deferred[0]
    pattern, target = {
        'missing-cleanup': (f'{owner} := fresh(', owner),
        'released-result': ('return', 'return'),
        'moved-read': ('return (row[0]', 'row'),
        'wrong-release': ('defer delete(row)', 'delete'),
        'moved-alias': ('return (alias[0]', 'alias'),
        'moved-view': ('return (view[0]', 'view'),
        'alias-release': ('defer delete(alias)', 'delete'),
        'view-transfer': ('&slot, view, accept',
                          'install' if case.config['guard'] == 'positive' else 'reject'),
        'discard-peer': (':= give_', '_'),
        'lost-peer': (':= give_', 'give_'),
        'wrong-type': ('flag', 'flag'),
        'out-of-scope': ('score', 'score'),
    }[reason]
    lines = src.splitlines()
    start = next(i for i, s in enumerate(lines) if s.startswith(f'give_{case.seed} ::'))
    if reason not in gen.PRODUCER:
        start = next(i for i, s in enumerate(lines) if s.startswith(f'move_{case.seed} ::'))
        if case.config['test'] == 'inverted' and reason not in (*gen.PEERS, 'view-transfer'):
            start = lines.index('    } else {', start)
    elif reason != 'missing-cleanup':
        start = lines.index('    case:' if case.config['branch'] == 'switch' else '    } else {', start)
    line = next(i for i in range(start+1, len(lines)) if pattern in lines[i])
    code, message = MESSAGES[reason]
    site = dict(code=code, message=message, line=line+1, column=lines[line].index(target)+1)
    # Releasing a twice-returned row invalidates both results, at the same
    # return statement. Require both slot identities, in either report order.
    if reason == 'released-result' and case.config['results'] == 'repeated':
        labels = ("'saved'", "'peer'") if case.config['exit'] == 'bare' else ('1', '2')
        site['slots'] = [f'{message} {name}:' for name in labels]
    return site


def controls(seed):
    case = gen.generate(seed)
    for reason in gen.controls(case):
        src = gen.source([excluded(case, reason)], control=reason)
        yield reason, src, diagnostic(case, reason, src)


def batch(seeds):
    cases = tuple(map(gen.generate, seeds))
    expected = [obs.line() for case in cases for obs in gen.observations(case)]
    return gen.source(cases), expected


def inventory(start=0):
    """Counts are about generated trees and modeled paths, never inferred proofs."""
    require(type(start) is int and 0 <= start <= 2**32-len(gen.MATRIX), 'invalid seed window')
    cases, paths, expressions, excluded_counts = [], Counter(), Counter(), Counter()
    for seed in range(start, start+len(gen.MATRIX)):
        case = gen.generate(seed)
        outcomes = gen.observations(case)
        require({o.callback for o in outcomes} == {'first', 'last'} and
                {o.owner for o in outcomes} == {'a', 'b'}, 'missing dispatch or owner path')
        for o in outcomes:
            binding = 'slot' if o.accept else 'row'
            paths[f'{o.callback}/{o.owner}/{binding}'] += 1
        for item in gen.p.items(case.observer):
            if item.expr:
                expressions.update(x.op for x in item.expr.walk())
        for reason in gen.controls(case) + gen.MODEL_ONLY:
            excluded(case, reason)
            excluded_counts[reason] += 1
        cases.append(dict(seed=seed, factors=list(case.factors),
                          tree=fingerprint(asdict(case)), oracle=fingerprint([asdict(o) for o in outcomes])))
    require({tuple(row['factors']) for row in cases} == set(gen.MATRIX), 'factor coverage')
    return dict(version=gen.VERSION, start=start, axes=list(gen.AXES), cases=cases,
                modeled_paths=dict(paths), observer_syntax=dict(expressions),
                exclusions=dict(excluded_counts), control_seeds=control_seeds(start))


def plan(start):
    for i in range(start, start+len(gen.MATRIX), GROUP):
        seeds = range(i, min(i+GROUP, start+len(gen.MATRIX)))
        src, expected = batch(seeds)
        for profile in PROFILES:
            yield f'{i}/{profile}', src, profile, expected, None
    for seed in control_seeds(start):
        for reason, src, site in controls(seed):
            yield f'{seed}/{reason}', src, 'checked', None, site


def evidence(src, profile, expected, site):
    return dict(source=digest(src.encode()), flags=FLAGS[profile], exit=1 if site else 0,
                diagnostic=site, paths=0 if site else len(expected),
                stdout=None if site else fingerprint(expected))


def check_diagnostic(result, path, site):
    errors = [entry for entry in json.loads(result.stderr)['errors'] if entry['type'] == 'error']
    expected = site.get('slots', [site['message']])
    require(result.returncode == 1 and len(errors) == len(expected), result.stderr[:1200])
    for item in errors:
        pos = item['pos']
        require(Path(pos['file']).resolve() == path and pos['line'] == site['line']
                and pos['column'] == site['column'] and item.get('code') == site['code'],
                f'expected {site}, got {item}')
    # Check the multiset so duplicate diagnostics cannot stand in for a
    # missing result, even when the compiler reports both at one location.
    matches = [[msg for msg in expected if msg in e['msgs'][0]] for e in errors]
    require(all(len(row) == 1 for row in matches) and
            Counter(row[0] for row in matches) == Counter(expected),
            f'expected {site}, got {errors}')


class RejectionDifference(ValueError):
    def __init__(self, result, path, message):
        super().__init__(message)
        self.result = result
        self.path = path


def run_one(src, profile, expected, site, compiler):
    require((site is None) != (expected is None), 'need exactly one prediction')
    control = site is not None
    with tempfile.TemporaryDirectory(prefix='thor-composition-') as tmp:
        work = Path(tmp).resolve()
        source, exe = work/'main.thor', work/('observe'+EXE_SUFFIX)
        source.write_bytes(src.encode())
        env = dict(os.environ, THOR_ROOT=str(ROOT))
        env.pop('THOR_PROFILE', None)
        opts = dict(cwd=work, env=env, text=True, capture_output=True)
        cmd = [compiler, 'check' if control else 'build', source, '--output-dir', work/'out',
               '-thread-count:1', '-json-errors', *FLAGS[profile]]
        if not control:
            cmd.append('-out:'+str(exe))
        build = subprocess.run(cmd, timeout=180, **opts)
        require(source.read_bytes() == src.encode(), 'compiler changed source')
        if control:
            # These sources never get an executable, even on unexpected acceptance.
            try:
                check_diagnostic(build, source, site)
            except (ValueError, KeyError, IndexError, TypeError) as exc:
                raise RejectionDifference(build, source, str(exc)) from exc
        else:
            require(build.returncode == 0 and exe.is_file() and
                    json.loads(build.stderr)['error_count'] == 0, build.stderr[:1600])
            run = subprocess.run([exe], timeout=30, **opts)
            require(run.returncode == 0 and not run.stderr, f'exit {run.returncode}: {run.stderr[:800]}')
            lines = run.stdout.splitlines()
            require(len(lines) == len(expected), f'expected {len(expected)} rows, got {len(lines)}')
            for i, (got, want) in enumerate(zip(lines, expected)):
                require(got == want, f'path {i}: {got!r} != {want!r}')
        return evidence(src, profile, expected, site)


def audit(data, compiler):
    start = data['inventory']['start']
    require(data['compiler'] == compiler and data['host'] == host(), 'different compiler or host')
    require(fingerprint(data['inventory']) == fingerprint(inventory(start)), 'changed inventory')
    wanted = {name: evidence(*args) for name, *args in plan(start)}
    require(fingerprint(data['observed']) == fingerprint(wanted), 'missing, extra or different observations')
    return dict(configurations=len(gen.MATRIX), paths=len(gen.MATRIX)*len(gen.ROUTES),
                executions=sum(x['paths'] for x in wanted.values()),
                rejections=sum(x['exit'] for x in wanted.values()),
                diagnostics=sum(len(x['diagnostic'].get('slots', [x['diagnostic']['message']]))
                                for x in wanted.values() if x['diagnostic']))


def run(start, compiler):
    data = dict(inventory=inventory(start), host=host(),
                compiler=digest(compiler.read_bytes()), observed={})
    for name, *args in plan(start):
        print(f'Checking composition {name}', flush=True)
        try:
            data['observed'][name] = run_one(*args, compiler)
        except Exception as error:
            raise RuntimeError(f'composition {name} ({start=}): {error}') from error
    audit(data, digest(compiler.read_bytes()))
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='action', required=True)
    for mode in ('inventory', 'run'):
        child = modes.add_parser(mode)
        child.add_argument('--start', type=int, default=0)
        if mode == 'run':
            child.add_argument('report', type=Path)
    modes.add_parser('check').add_argument('report', type=Path)
    show = modes.add_parser('show')
    show.add_argument('seed', type=int)
    show.add_argument('--exclude', choices=gen.EXCLUSIONS)
    show.add_argument('--model', action='store_true')
    args = parser.parse_args()
    if args.action == 'inventory':
        print(json.dumps(inventory(args.start), indent=2))
    elif args.action == 'show':
        case = gen.generate(args.seed)
        if args.exclude:
            if args.exclude not in gen.controls(case) + gen.MODEL_ONLY:
                parser.error(f'{args.exclude} does not apply to this result layout')
            case = excluded(case, args.exclude)
        if args.model or args.exclude and args.exclude not in gen.CONTROLS:
            print(json.dumps(dict(tree=asdict(case), exclusion=args.exclude,
                                  paths=[] if args.exclude else [asdict(o) for o in gen.observations(case)]),
                             indent=2))
        else:
            print(gen.source([case], control=args.exclude), end='')
    else:
        compiler = rust_binary()
        if args.action == 'run':
            require(not args.report.exists(), 'choose a fresh report path')
            data = run(args.start, compiler)
            with args.report.open('x', encoding='utf8') as file:
                json.dump(data, file, indent=2)
                file.write('\n')
        print(audit(load(args.report), digest(compiler.read_bytes())))


if __name__ == '__main__':
    main()
