"""Opt-in Lean frontend worker for generated, import-only test sessions."""
from contextlib import contextmanager
from collections import Counter
import ctypes
import os
from pathlib import Path
import re
import select
import subprocess
import sys
import tempfile
import time

from tools import check_vet_source as source

DRIVER = Path(__file__).with_name('ReplayWorker.lean')
LIMIT = 8
MEMORY_MIB = 1024
POLL_SECONDS = 0.05


class _Usage(ctypes.Structure):
    # Darwin sys/resource.h, rusage_info_v0. Resident size alone can
    # shrink under pressure even as the compressed footprint grows.
    _fields_ = [('uuid', ctypes.c_ubyte * 16)] + [
        (name, ctypes.c_uint64) for name in (
            'user', 'system', 'package_wakeups', 'interrupt_wakeups',
            'pageins', 'wired', 'resident', 'footprint', 'start', 'exit')]


def _memory_bytes(pid):
    if sys.platform == 'darwin':
        usage = _Usage()
        if ctypes.CDLL(None).proc_pid_rusage(pid, 0, ctypes.byref(usage)) != 0:
            return 0
        return usage.footprint
    if sys.platform == 'linux':
        fields = dict(re.findall(r'^(VmRSS|VmSwap):\s+(\d+) kB$',
                                 Path(f'/proc/{pid}/status').read_text(), re.M))
        return (int(fields['VmRSS']) + int(fields['VmSwap'])) * 1024
    return 0


def memory_ok(pid):
    try:
        return 0 < _memory_bytes(pid) < MEMORY_MIB * 1024**2
    except (AttributeError, KeyError, OSError, ValueError):
        return False


class Worker:
    def __init__(self, scratch):
        self.log = scratch/'messages'
        self.process = None
        self.count = 0
        self.hits = Counter()
        self.active = None
        self.disabled = False

    def eligible(self, root):
        if self.disabled:
            return False
        # A changed import list can load a second entire environment in
        # the same Lean process. Pin one hot header per private workspace.
        # Lean still parses and validates it on every request.
        text = (Path(root)/'Replay.lean').read_bytes()
        match = re.match(rb'(?:import [A-Za-z0-9_.]+\r?\n)+', text)
        if not match or re.search(rb'(?m)^\s*import\b', text[match.end():]):
            return False
        key = root, match[0]
        self.hits[key] += 1
        if self.active is None and self.hits[key] >= 3:
            self.active = key
        return self.active == key

    def release(self, root):
        if self.active and self.active[0] == root:
            self.close()
            self.active = None
        self.hits = Counter({k:n for k,n in self.hits.items() if k[0]!=root})

    def close(self):
        p, self.process = self.process, None
        if p is None:
            return
        with p:
            try:
                p.stdin.close()
                if p.wait(timeout=15):
                    raise RuntimeError(f'Lean worker exited with status {p.returncode}')
            finally:
                if p.poll() is None:
                    p.kill()

    def check(self, root):
        if self.count >= LIMIT:
            self.close()
        if self.process is None:
            env = os.environ.copy()
            env.pop('LEAN_PATH', None)
            self.process = subprocess.Popen(['lean', f'-M{MEMORY_MIB}', '--run', DRIVER, self.log], cwd=source.ROOT,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0, env=env)
            self.count = 0
        p = self.process
        self.log.unlink(missing_ok=True)
        request = (root+'\n').encode()
        if p.stdin.write(request) != len(request):
            raise RuntimeError('incomplete Lean request')
        deadline = time.monotonic() + 180
        while not select.select([p.stdout], [], [], POLL_SECONDS)[0]:
            if time.monotonic() >= deadline or not memory_ok(p.pid):
                # No partial reply counts. Fall back to the ordinary CLI
                # for the whole script if memory is high or unmeasurable.
                self.disabled = True
                self.process = None
                with p:
                    p.kill()
                if time.monotonic() >= deadline:
                    raise subprocess.TimeoutExpired(p.args, 180)
                return None
        reply = p.stdout.read(1)
        if reply not in (b'0', b'1'):
            raise RuntimeError(f'unexpected Lean worker response {reply!r}')
        self.count += 1
        messages = self.log.read_text()
        over_budget = reply == b'1' and 'excessive memory consumption detected' in messages
        self.disabled = over_budget or not memory_ok(p.pid)
        if self.count >= LIMIT or self.disabled or reply == b'1':
            # A failed elaboration invalidates the header. Never reload an
            # environment into the same process after an error.
            self.close()
            if self.active:
                self.active = (root, None)
        if over_budget:
            return None
        if reply == b'1':
            raise RuntimeError(messages)
        return messages


@contextmanager
def session():
    """Fresh CLI by default. Only one shard may reuse a given tier's library."""
    library = os.getenv('THOR_TEST_LEAN_IMPORTS')
    if (os.getenv('THOR_TEST_REUSE_LEAN') != '1' or os.getenv('THOR_TEST_FRESH_LEAN')
            or not library or not memory_ok(os.getpid())):
        yield
        return
    import fcntl
    with (Path(library)/'imports.json').open('rb') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            yield
            return
        with tempfile.TemporaryDirectory(prefix='thor-replay-') as scratch:
            worker = Worker(Path(scratch))
            token = source.replay_worker.set(worker)
            try:
                yield
            finally:
                source.replay_worker.reset(token)
                worker.close()
