"""Small, reproducible mode matrix using the existing bounded order generator."""
import itertools
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

from tests import test_evaluation_order as order
from tools import translation_gate as gate
from verification.phase3 import definition_audit

# Each shape has two positions. These labels identify what was included in
# the generated source. Short-circuiting can deliberately skip the inner form.
KINDS = {
    'switch': ['switch-result', 'switch-compare', 'eval-choice'],
    'fallback': ['eval-choice'],
    'format': ['format-fields', 'format-life'],
    'collect': ['collection-build'],
    'callback': ['eval-order'],  # ordinary proc, not a checked fn
    'ternary': ['expr-ternary', 'eval-choice'],
    'array': ['expr-array', 'index-sequence'],
}
RULES = {
    'run': ['eval-order', 'phase-cache'],
    'build': ['phase-run', 'fn-callback', 'fn-tail', 'binding-immutable', 'phase-cache'],
    'vet': ['vet-verdict', 'fn-input', 'fn-result', 'storage-clean', 'eval-defer'],
}
HISTORIES = ('cold', 'warm')
BUILD = """package main
import "core:fmt"
twice :: fn(x: int) -> int { 2*x }
apply :: fn(x: int, callback: fn(int) -> int) -> int { callback(x) }
VALUE :: #run apply(21, twice)
main :: proc() {
    result :> VALUE
    fmt.println(result)
}
"""
# Same owner boundary as ProjectMemoryVerdictTests.test_checked_fn_owner_boundary.
VET = """package main
collect :: fn(xs: []int) -> (out: [dynamic]int) {
    for x in xs { if x > 0 { append(&out, x*x) } }
    return
}
main :: proc() {
    samples: [4]int
    samples[0] = 3
    positive := collect(samples[0:2])
    defer delete(positive)
    for x in positive { _ = x+1 }
}
"""


def host():
    arch = platform.machine().lower()
    return platform.system().lower() + '_' + {'aarch64': 'arm64', 'x86_64': 'amd64'}.get(arch, arch)


def programs():
    if tuple(KINDS) != order.KINDS or tuple(order.STATES) != (0, 1, 2):
        raise ValueError('review evaluation shape dimensions')
    pairs = list(order.shapes())
    domain = list(itertools.product(KINDS, repeat=2))
    if pairs != [p for p in domain if p != ('collect', 'collect')]:
        raise ValueError('review nested comprehension exclusion')
    procs, calls, expected = [], [], {}
    for pair in pairs:
        name = '_'.join(pair) + '_case'
        procs.append(f'{name} :: proc(log: ^Log, a, b: int) -> int {{ return {order.expression(pair)} }}')
        calls.append(f'for a in 0..<3 {{ for b in 0..<3 {{ log: Log; v := {name}(&log, a, b); report(v, log) }} }}')
        for a, b in itertools.product(order.STATES, repeat=2):
            trace = []
            value = order.reference(pair, (a, b), trace)
            expected[f'{pair[0]}/{pair[1]}/{a}/{b}'] = order.line(value, trace)
    source = order.PRELUDE + '\n'.join(procs + ['main :: proc() {', *calls, '}\n'])
    return {'run': source, 'build': BUILD, 'vet': VET}, expected


def cells(config):
    return itertools.product(RULES, config['profiles'], config['modes'], HISTORIES)


def expected_verdict(flags):
    return 'undetermined' if '-no-bounds-check' in flags else 'safe'


def options(config, command, profile):
    # Vet has safety settings, but no optimization pass. Exercise its
    # unchecked settings separately and test the unsupported release CLI.
    flags = config['profiles'][profile]
    if command == 'vet' and profile == 'unchecked':
        return [f for f in flags if not f.startswith('-o:')]
    return flags


def differences(expected, actual):
    lines = actual.splitlines()
    if len(lines) != len(expected):
        raise ValueError(f'expected {len(expected)} trace lines, got {len(lines)}')
    return [key for (key, want), got in zip(expected.items(), lines) if want != got]


def execute(work, compiler, command, mode, flags, history, source, expected):
    log = work / (history + '.json')
    binary = work / 'result'
    argv = [compiler, command, work/'main.thor', '--output-dir', work/'output',
            '--cache-dir', work/'cache', '--comptime='+mode, *flags]
    if command == 'build':
        argv.append('-out:' + str(binary))
    if command == 'vet':
        argv.extend(('--vet=lifetime,leak', '--unverified', '-json-errors'))
    env = dict(os.environ, THOR_PROFILE=str(log), THOR_ROOT=str(gate.ROOT))
    run = subprocess.run(argv, cwd=work, env=env, text=True, capture_output=True, timeout=120)
    if (work/'main.thor').read_text() != source:
        raise ValueError('source changed')
    if command == 'vet' and '-o:speed' in flags:
        if run.returncode == 2 and '-o is not supported by thor vet' in run.stderr:
            return dict(status='unsupported', reason='vet rejects -o', exit=2)
        raise ValueError('expected the vet optimization flag diagnostic')
    if run.returncode:
        raise ValueError(f'{command} exited {run.returncode} {(run.stdout + run.stderr)[:900]}')
    counters = gate.load(log)['counters']
    hits = counters.get('parser.syntax_cache_hits', 0)
    row = dict(syntax_hits=hits, status='passed')
    if command == 'run':
        bad = differences(expected, run.stdout)
        if bad:
            row.update(status='failed', mismatches=bad)
    elif command == 'build':
        execution = subprocess.run([binary], cwd=work, text=True, capture_output=True, timeout=15)
        if (execution.returncode, execution.stdout.splitlines()) != (0, ['42']):
            raise ValueError(f'build result {execution.returncode} {execution.stdout[:200]}')
        binary.rename(work / history)
    else:
        verdict = json.loads(run.stderr)['memory_safety']['verdict']
        row.update(verdict=verdict)
        if verdict != expected_verdict(flags):
            row.update(status='failed')
    return row


def run(dest):
    if dest.exists():
        raise ValueError('choose a fresh matrix path')
    config = definition_audit.audit(gate.inventory())['configurations']
    sources, expected = programs()
    compiler = gate.ROOT / gate.COMPILER
    packet = dict(host=host(), compiler=gate.digest(compiler.read_bytes()),
                  plan=gate.fingerprint([config, sources, expected]), cells={})
    for command, profile, mode in itertools.product(RULES, config['profiles'], config['modes']):
        with tempfile.TemporaryDirectory(prefix='thor-measure-') as tmp:
            work = Path(tmp).resolve()
            source = sources[command]
            (work/'main.thor').write_text(source)
            for history in HISTORIES:
                name = '/'.join((command, profile, mode, history))
                try:
                    row = execute(work, compiler, command, mode, options(config, command, profile),
                                  history, source, expected)
                except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
                    row = dict(status='failed', error=str(exc)[:1000])
                packet['cells'][name] = row
                print(name, str(row)[:200], flush=True)
                gate.save(dest, packet)
    return any(r['status'] == 'failed' for r in packet['cells'].values())


if __name__ == '__main__':
    raise SystemExit(run(Path(sys.argv[1])))
