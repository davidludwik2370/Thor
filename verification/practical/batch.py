"""Run local coverage in isolated shards. Share only freshly built Lean imports."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from tools import check_vet_source, translation_gate as gate
from verification.part_c import check
from .roster import selection


def graph():
    files = {p.stem: p for p in (gate.ROOT / 'proofs').glob('*.lean')}
    deps = {n: set(re.findall(r'^import +(\w+)', p.read_text(), re.M)) & files.keys()
            for n, p in files.items()}
    return files, deps


def shared_kernel(cache):
    """Same temporary Lean session and module visibility as check_vet_source.
    Reuse .olean files only for the declared imports. Actual replay files
    and all theorem checks still go through Lean in each test.
    """
    original = check_vet_source.kernel
    _, deps = graph()

    @contextmanager
    def session(models):
        models = tuple(models)
        names = set()
        for model in models:
            if model == 'ThorInput':
                names.update(('ThorTokens', 'ThorFrontAlphabet', 'ThorFrontLex'))
            if model not in deps or not deps[model] <= names:
                with original(models) as engine:
                    yield engine
                return
            names.add(model)
        with original(()) as (lean, script):
            for name in names:
                shutil.copyfile(cache/(name+'.olean'), script.parent/(name+'.olean'))
            yield lean, script
    return session


def lists(floor):
    raw = subprocess.check_output([sys.executable, 'tools/test_compiler.py', '--list',
                                   '--match', selection(floor)], cwd=gate.ROOT)
    return json.loads(raw, object_pairs_hook=gate.spec.unique)


def split(roster, jobs):
    modules = defaultdict(list)
    for name in roster['selected'] + [row['test'] for row in roster['archived']]:
        modules[name.split('.')[1]].append(name)
    loads = [0] * jobs
    shards = [[] for _ in loads]
    # Keep each class and module together. Compiler fixtures usually cost
    # more than the tests comparing small proof records.
    def weight(key):
        return len(modules[key]) * (1 if key.startswith('test_translation_') else 4)
    for key in sorted(modules, key=weight, reverse=True):
        i = loads.index(min(loads))
        shards[i].extend(modules[key])
        loads[i] += weight(key)
    return [names for names in shards if names]


def merge(parts):
    packet = dict(outcomes={}, selected=[], archived=[], test_seconds={}, errors=[], failures=[],
                  skipped=[], tests=0, success=True, mode='native', seconds=0)
    for p in parts:
        gate.require(not any(p.get(k) for k in ('aborted','report_error','cleanup_error')),
                     'incomplete native shard')
        for key in ('floor', 'compiler', 'mode'):
            gate.require(packet.setdefault(key, p[key]) == p[key], 'inconsistent shard '+key)
        for key in ('outcomes', 'test_seconds'):
            gate.require(not packet[key].keys() & p[key].keys(), 'repeated test in shards')
            packet[key].update(p[key])
        for key in ('selected', 'archived', 'errors', 'failures', 'skipped'):
            packet[key].extend(p[key])
        packet['success'] &= p['success']
        packet['tests'] += p['tests']
        packet['seconds'] += p['seconds']
    return packet


def main(out, jobs):
    if not 1 <= jobs <= 8:
        raise ValueError('choose 1–8 workers')
    out.mkdir(parents=True, exist_ok=False)
    floor = gate.reviewed(gate.inventory(), gate.projects())
    roster = lists(floor)
    files, deps = graph()
    key = check.import_key(files)
    with tempfile.TemporaryDirectory(prefix='thor-evidence-') as tmp:
        cache = Path(tmp)
        print(f'Building {len(files)} Lean dependencies once', flush=True)
        check.build_imports(files, deps, cache)
        imports = check.artifacts(cache, files)

        def run(item):
            i, names = item
            target = out/f'part-{i}.json'
            plan = out/f'part-{i}-names.json'
            gate.save(plan, names)
            with (out/f'part-{i}.log').open('w') as log:
                result = subprocess.run([sys.executable, '-m', 'verification.practical.suite',
                                         target, plan, cache], stdout=log, stderr=log, cwd=gate.ROOT)
            row = gate.load(target)
            gate.require(result.returncode in (0, 1) and row['success'] == (result.returncode == 0),
                         f'incomplete test shard {i}')
            print(f"Shard {i} completed {row['tests']} tests", flush=True)
            return row

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            report = merge(list(pool.map(run, enumerate(split(roster, jobs)))))
        gate.require(check.import_key(graph()[0]) == key and check.artifacts(cache, files) == imports,
                     'Lean inputs or compiled imports changed')
    gate.save(out/'tests.json', report)
    return not report['success']


if __name__ == '__main__':
    raise SystemExit(main(Path(sys.argv[1]).resolve(), int(sys.argv[2])))
