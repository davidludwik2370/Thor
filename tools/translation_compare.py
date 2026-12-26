"""Compare complete project replay matrices from different hosts.

This is a consistency check on reports, never a substitute for kernel replay.
Directory basenames identify the same corpus across checkout locations. Require
unique names. Incomplete projects have no source digest or semantic guarantee.
"""

import argparse
from collections import Counter
import itertools
import json
from pathlib import Path, PurePosixPath
import re

if __package__:
    from .translation_artifacts import MODES
    from .translation_interfaces import identity
else:
    from translation_artifacts import MODES
    from translation_interfaces import identity


def check(condition, message):
    if not condition:
        raise ValueError(message)


def linked(row, name):
    """Check the evidence supporting a verified row before comparing it."""
    ws, resolution, api = row['workspace'], row['resolution'], row['interfaces']
    check(row['theorem'] == 'ThorLink.project' and ws['theorem'] == 'ThorWorkspace.project'
          and resolution['status'] == 'checked', f'{name} lacks linked resolution')
    files = row['files']
    check(files and sorted(files) == sorted(ws['inputs']) and
          len(files) == len(set(ws['outputs'])) == len(ws['outputs']), f'{name} incomplete inventory')
    sources = {path: f['source_sha256'] for path, f in files.items()}
    check(all(re.fullmatch('[a-f0-9]{64}', v) for v in sources.values()), f'{name} missing source hash')
    check(api['schema'] == 2 and api['ledger'] == 'ThorInterfaces.uses'
          and api['comptime'] == row['comptime']
          and sorted(api['bindings']) == sorted(resolution['external'])
          and sorted(api['helper_contracts']) == sorted(api['helpers'])
          and identity({k: v for k, v in api.items() if k != 'evidence_sha256'}) == api['evidence_sha256'],
          f'{name} inconsistent interface report')
    # A platform may use different SDK sources or output bytes. Require
    # the same selected sources and the same assumptions at the boundary.
    cross_host = identity([sources, sorted(ws['outputs']), api['bindings'], api['helper_contracts'],
                           row['buffer_safety']['status'], row['buffer_safety']['vet_projection']])
    outputs = {path: f['odin_sha256'] for path, f in files.items()}
    check(all(re.fullmatch('[a-f0-9]{64}', v) for v in outputs.values()), f'{name} missing output hash')
    return cross_host, identity([outputs, api['evidence_sha256']])


def matrix(rows, count, repeat, modes):
    results, paths, hosts = {}, {}, set()
    for row in rows:
        path = row['file'].replace('\\', '/')
        name = PurePosixPath(path).name
        key = (name, row['comptime'], row['iteration'])
        check(name and paths.setdefault(name, path) == path, f'ambiguous project name {name}')
        check(key not in results, f'duplicate result {key}')
        check(row['scope'] == 'project' and row['status'] in ('verified', 'unsupported'),
              f'{key} failed replay or has no semantic result')
        hosts.add(row['host'])
        results[key] = linked(row, name) if row['status'] == 'verified' else None
    check(len(hosts) == 1 and len(paths) == count, 'expected a single host and a complete project set')
    check(set(results) == set(itertools.product(paths, modes, range(1, repeat + 1))),
          'incomplete or extra mode or repetition')
    for (name, mode, _), fingerprint in results.items():
        check(fingerprint == results[name, mode, 1], f'{name} {mode} changed on repeat')
    return hosts.pop(), {(name, mode): value and value[0]
                         for (name, mode, iteration), value in results.items() if iteration == 1}


def compare(reports, count, repeat=2, modes=MODES):
    check(len(reports) >= 2 and count > 0 and repeat > 0 and modes and len(set(modes)) == len(modes),
          'expected two or more matrices, positive sizes and unique modes')
    hosts, baseline = [], None
    for report in reports:
        host, observed = matrix(report, count, repeat, modes)
        hosts.append(host)
        if baseline is None:
            baseline = observed
        check(observed.keys() == baseline.keys(), f'{host} project set differs')
        for key, proof in observed.items():
            check(proof == baseline[key], f'{host} {key} changed verdict, sources or contracts')
    counts = {m: dict(Counter('verified' if v else 'unsupported'
                              for (_, mode), v in baseline.items() if mode == m)) for m in modes}
    return dict(hosts=hosts, projects=count, repetitions=repeat, per_mode=counts,
                scope='Verified rows agree on selected input hashes, contracts and verdicts. '
                      'Unsupported rows agree on status only. No backend equivalence is inferred.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('reports', type=Path, nargs='+')
    parser.add_argument('--projects', type=int, required=True)
    parser.add_argument('--repeat', type=int, default=2)
    parser.add_argument('--comptime', action='append', choices=MODES)
    args = parser.parse_args()
    try:
        reports = [map(json.loads, p.read_text(encoding='utf8').splitlines()) for p in args.reports]
        summary = compare(reports, args.projects, args.repeat, args.comptime or MODES)
    except (ValueError, OSError, KeyError, TypeError, AttributeError) as error:
        parser.error(str(error))
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
