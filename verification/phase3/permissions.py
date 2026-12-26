"""Differential check of slice permissions across an evaluation barrier.

Never execute the disputed program. A successful compiler exit for the
wrapped argument is a counterexample, not a passing conformance check.
"""
import json
from pathlib import Path
import subprocess
import tempfile

from .standalone import THOR

FIXTURE = Path(__file__).parent / 'fixtures/permissions/main.thor'


def probe():
    errors = []
    with tempfile.TemporaryDirectory(prefix='phase3-slice-') as temp:
        cwd = Path(temp)
        raw = FIXTURE.read_text()
        for value in ('a', '#runtime(a)', '#runtime(a[:])'):
            text = raw.replace('proxy(a, b)', f'proxy(b, {value})')
            (cwd / 'main.thor').write_text(text)
            start = text.index('proxy(b, ') + len('proxy(b, ')
            expected = [(start, start + len(value)), (197, 198), (166, 171), (83, 89)]
            for command in ('check', 'build', 'vet'):
                plain = subprocess.run([THOR, command], cwd=cwd, timeout=90,
                                       capture_output=True, text=True)
                reply = subprocess.run([THOR, command, '--diagnostic-format=json'], cwd=cwd,
                                       timeout=90, capture_output=True, text=True)
                if plain.returncode != reply.returncode:
                    raise RuntimeError(f'Diagnostic format changed {command} exit for {value}')
                if reply.returncode == 0 and value != 'a':
                    errors.append((command, value))
                    continue
                if reply.returncode != 1:
                    raise RuntimeError(f'Unexpected {command} exit for {value}\n{reply.stderr}')
                if 'main.thor(15:14)' not in plain.stderr or 'Cannot pass a read-only slice' not in plain.stderr:
                    raise RuntimeError(f'Wrong {command} diagnostic for {value}\n{plain.stderr}')
                first = json.loads(reply.stderr)['errors'][0]
                positions = [m['pos'] for m in [first, *first.get('related', [])]]
                spans = [(p['offset'], p['end_offset']) for p in positions]
                if "Cannot pass a read-only slice to 'proxy'" not in first['msgs'][0] or spans != expected:
                    raise RuntimeError(f'Wrong {command} rejection for {value}\n{reply.stderr}')
    return errors


if __name__ == '__main__':
    accepted = probe()
    for action, argument in accepted:
        print(f'thor {action} accepted proxy(b, {argument}) with a read-only destination')
    raise SystemExit(int(bool(accepted)))
