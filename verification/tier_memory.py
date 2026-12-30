"""Independent macOS memory guard for one local Thor test run."""
from collections import deque
import ctypes
import json
import os
import signal
import subprocess
import time

from verification import replay_worker

MIB = 1024**2
POLL = 0.25
REPORT = 5
WARNING_SECONDS = 30
BURST_SECONDS = 1


def limits(ram):
    """MiB. Leave room for the desktop, especially on smaller hosts."""
    if ram <= 2048:
        raise ValueError('insufficient or unknown physical memory')
    return dict(footprint=ram-max(ram//4, 2048),
                compressor_growth=ram//4, swap_growth=min(ram//16, 2048),
                warning_footprint=ram//8, burst_growth=min(ram//8, 4096))


def metric(name, offset=0):
    """Read a Darwin integer, or xsu_used in struct xsw_usage."""
    data = ctypes.create_string_buffer(64)
    length = ctypes.c_size_t(len(data))
    result = ctypes.CDLL(None).sysctlbyname(name, data, ctypes.byref(length), None, 0)
    if result or not offset+4 <= length.value <= len(data):
        raise OSError(f'cannot read {name!r}')
    return int.from_bytes(data.raw[offset:min(offset+8, length.value)], 'little')


def system():
    return dict(ram=metric(b'hw.memsize')//MIB,
                pressure=metric(b'kern.memorystatus_vm_pressure_level'),
                swap=metric(b'vm.swapusage', 16)//MIB,
                compressor=metric(b'vm.compressor_bytes_used')//MIB)


def members(group):
    """Include children starting their own sessions, count each PID once."""
    lib = ctypes.CDLL(None)
    buf = (ctypes.c_int * 2048)()
    size = ctypes.sizeof(buf)

    def read(count):
        if count < 0 or count >= size:
            raise OSError('cannot enumerate test processes')
        return {pid for pid in buf[:count//ctypes.sizeof(ctypes.c_int)] if pid > 1}

    # PROC_PGRP_ONLY also finds any running children reparented to launchd.
    seen = read(lib.proc_listpids(2, group, buf, size)) | {group}
    todo = list(seen)
    while todo:
        children = read(lib.proc_listchildpids(todo.pop(), buf, size)) - seen
        todo.extend(children)
        seen.update(children)
    return seen


def sample(group):
    total = largest = lean = 0
    count = 0
    lib = ctypes.CDLL(None)
    for pid in members(group):
        size = replay_worker._memory_bytes(pid)
        if not size:  # short-lived process already exited
            continue
        total += size
        largest = max(size, largest)
        count += 1
        if size > lean:
            name = ctypes.create_string_buffer(256)
            lib.proc_name(pid, name, len(name))
            if name.value == b'lean':
                lean = size
    return dict(system(), footprint=total//MIB, largest=largest//MIB, lean=lean//MIB, processes=count)


class MemoryGuard:
    def __init__(self, initial):
        self.initial = initial
        self.limits = limits(initial['ram'])
        self.swap_low = initial['swap']
        self.warning_start = None
        self.recent = deque([(0, 0)])

    def observe(self, row, elapsed):
        # Only ordinary warnings can have a grace period. Critical pressure
        # and unrecognized readings stop the run even for a small test tree.
        if row['pressure'] not in (1, 2):
            return 'macOS memory pressure'
        cap = self.limits
        size = row['footprint']
        if size >= cap['footprint']:
            return 'combined test footprint'
        # Existing swap may predate the run. Count it again if the system
        # reclaims it and then starts swapping while the tests are running.
        self.swap_low = min(self.swap_low, row['swap'])
        if row['swap'] - self.swap_low >= cap['swap_growth']:
            return 'system swap growth'
        if row['compressor'] - self.initial['compressor'] >= cap['compressor_growth']:
            return 'system compressed memory growth'
        while self.recent and elapsed - self.recent[0][0] > BURST_SECONDS:
            self.recent.popleft()
        self.recent.append((elapsed, size))
        if size - min(v for _, v in self.recent) >= cap['burst_growth']:
            return 'rapid test footprint growth'
        # A system warning can linger for minutes after a large process
        # finishes. Count only continuous overlap with a heavy test tree.
        if row['pressure'] == 2 and size >= cap['warning_footprint']:
            if self.warning_start is None:
                self.warning_start = elapsed
            if elapsed - self.warning_start >= WARNING_SECONDS:
                return 'sustained macOS memory pressure'
        else:
            self.warning_start = None
        return None


def terminate_group(proc):
    # Only signal the private session started below. Reap the leader even
    # if it exited while a compiler was still running.
    try:
        os.killpg(proc.pid, signal.SIGTERM)
        time.sleep(1)
        # Reap an exited leader first. Darwin can return EPERM for a
        # process group containing only the unreaped zombie.
        proc.poll()
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    proc.wait()


def save(output, record):
    tmp = output/'memory.tmp'
    tmp.write_text(json.dumps(record, indent=2)+'\n')
    tmp.replace(output/'memory.json')
    if record['stop'] or record['exit'] != 0:
        path = output/'summary.json'
        data = json.loads(path.read_bytes()) if path.is_file() else {}
        data.update(status='failed', memory_stop=record['stop'])
        tmp.write_text(json.dumps(data, indent=2)+'\n')
        tmp.replace(path)


def supervise(cmd, output):
    """Run in a separate process group so a blocked scheduler cannot stall the guard."""
    start = time.monotonic()
    record = dict(units='MiB', peak={}, samples=0, stop=None, exit=None,
                  warning_seconds=WARNING_SECONDS, burst_seconds=BURST_SECONDS)
    proc = None
    previous = signal.getsignal(signal.SIGTERM)

    def interrupt(*_):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, interrupt)
    try:
        initial = record['initial'] = system()
        guard = MemoryGuard(initial)
        record['limits'] = guard.limits
        if initial['pressure'] != 1 or not replay_worker._memory_bytes(os.getpid()):
            record['stop'] = 'macOS memory pressure' if initial['pressure'] != 1 else 'footprint unavailable'
            raise RuntimeError('cannot start test suite: '+record['stop'])
        with (output/'memory.jsonl').open('x') as log:
            proc = subprocess.Popen(cmd, start_new_session=True)
            last, missing, pressure = -REPORT, 0, initial['pressure']
            while proc.poll() is None:
                row = sample(proc.pid)
                elapsed = time.monotonic()-start
                missing = 0 if row['processes'] else missing+1
                reason = guard.observe(row, elapsed)
                if missing >= 4:
                    reason = 'footprint unavailable'
                record['samples'] += 1
                high = record['peak']
                for k, v in row.items():
                    high[k] = max(v, high.get(k, 0))
                if elapsed-last >= REPORT or reason or pressure != row['pressure']:
                    print(json.dumps(dict(elapsed=round(elapsed,2), current=row, high=high,
                                          swap_low=guard.swap_low, stop=reason)), file=log, flush=True)
                    last, pressure = elapsed, row['pressure']
                if reason:
                    record['stop'] = reason
                    raise RuntimeError(f'Stopping test suite for {reason}. See {output}/memory.json')
                time.sleep(POLL)
            record['exit'] = proc.returncode
    except BaseException as exc:
        record['stop'] = record['stop'] or type(exc).__name__
        if proc is not None:
            terminate_group(proc)
            record['exit'] = proc.returncode
        raise
    finally:
        signal.signal(signal.SIGTERM, previous)
        record['seconds'] = round(time.monotonic()-start, 2)
        save(output, record)
    print('Peak test footprint: %d MiB' % record['peak'].get('footprint', 0), flush=True)
    return record['exit']


if __name__ == '__main__':
    # The supervisor creates the output and scratch directories.
    from pathlib import Path
    import sys
    from tools import test_tiers
    output, scratch, *argv = sys.argv[1:]
    test_tiers.Run(test_tiers.arguments(argv), Path(output)).run(Path(scratch))
