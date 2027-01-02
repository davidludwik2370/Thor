"""Surface first-attempt Odin failures even when a serial retry succeeds."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import sys
import time

from tools.build_odin_backend import MARKER

JOURNAL = 'THOR_ODIN_FAILURE_DIR'


def prefer_private(root, env):
    # Match Thor's bundled tool for tests that run Odin independently.
    # Don't override an explicitly configured compiler or SDK.
    backend = root/'odin'
    if (not env.get('THOR_ODIN') and not env.get('ODIN_ROOT')
            and (backend/MARKER).is_file() and (backend/'odin').is_file()):
        path = env.get('PATH', os.defpath)
        if path.split(os.pathsep)[0] != str(backend):
            env['PATH'] = str(backend) + os.pathsep + path


@contextmanager
def native_run(root, output):
    # Multiple test_compiler invocations can share a report directory.
    # Use a new directory per invocation and leave clean runs file-free.
    parent = Path(os.environ.get(JOURNAL) or
                  (output.parent if output else root/'dist/validation')/'odin-failures')
    journal = parent.resolve()/f'{time.time_ns()}-{os.getpid()}'
    previous = {key: os.environ.get(key) for key in (JOURNAL, 'PATH')}
    try:
        os.environ[JOURNAL] = str(journal)
        prefer_private(root, os.environ)
        yield journal
    finally:
        for key, value in previous.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value


def summarize(folder):
    # A partial file means a fault too, including an interrupted retry.
    result = dict(incidents=0, retries=0, recovered=0, incomplete=0)
    if not folder.exists():
        return result
    for file in folder.rglob('odin-*.jsonl'):
        result['incidents'] += 1
        try:
            rows = [json.loads(line) for line in file.read_bytes().splitlines()]
            if not rows or not all(isinstance(x, dict) for x in rows):
                raise ValueError
            first = rows[0]
            if first.get('attempt') != 1 or type(first.get('retry_planned')) is not bool:
                raise ValueError
            if first['retry_planned']:
                if (len(rows) != 2 or rows[1].get('attempt') != 2
                        or type(rows[1].get('recovered')) is not bool):
                    raise ValueError
                result['retries'] += 1
                result['recovered'] += int(rows[1]['recovered'])
            elif len(rows) != 1:
                raise ValueError
        except (ValueError, OSError):
            result['incomplete'] += 1
    if result['incidents']:
        result['directory'] = str(folder)
    return result


def clean(report, folder):
    stats = report['odin_failures'] = summarize(folder)
    if stats['incidents']:
        print(f"Odin had {stats['incidents']} abnormal exits, {stats['recovered']} recovered. "
              f"See {folder}", file=sys.stderr, flush=True)
        return False
    return True
