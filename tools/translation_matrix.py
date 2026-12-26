"""Replay linked projects or audit artifacts in one private Lean session."""

import argparse
from collections import Counter, OrderedDict
from contextlib import nullcontext
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import platform
import subprocess
import time
import tempfile
from types import SimpleNamespace

if __package__:
    from . import verify_translation as verifier
else:
    import verify_translation as verifier


class Replay:
    """Never persist successes, never memoize a failure or an entire project.

    Each instance owns one private set of compiled Lean dependencies. Re-read
    sources, project selection, target bytes and library digests on every call.
    A new session starts empty even if the compiler and the inputs are the same.
    """

    def __init__(self, engine, limit=16 * 1024 * 1024):
        self.lean, self.script = engine
        self.limit = limit
        self.size = self.hits = self.checks = 0
        self.entries = OrderedDict()
        self.goals_checked = self.goals_reused = 0

    def remember(self, key, output, size):
        if 0 < size <= self.limit:
            while self.size + size > self.limit:
                self.size -= self.entries.popitem(last=False)[1][1]
            self.entries[key] = (output, size)
            self.size += size

    def check_terms(self, header, terms):
        """Replay independent, closed resolution goals in a single batch.

        The producer has already redone both name and type traversals, including
        all overloads, permissions and substitutions. No goal refers to an
        earlier example. Insert the misses only after the entire batch passes.
        """
        pending = {}
        for term in terms:
            key = (header, term)
            if key in self.entries:
                self.entries.move_to_end(key)
                self.hits += 1
                self.goals_reused += 1
            else:
                pending[key] = None
        if not pending:
            return
        self.script.write_text(header + ''.join(goal for _, goal in pending), encoding='utf8')
        self.checks += 1
        self.lean(str(self.script))
        self.goals_checked += len(pending)
        for key in pending:
            self.remember(key, '', len(header.encode()) + len(key[1].encode()))

    def check(self, filename):
        if Path(filename) != self.script:
            raise ValueError('unexpected proof script')
        data = self.script.read_bytes()
        if data in self.entries:
            self.entries.move_to_end(data)
            self.hits += 1
            return self.entries[data][0]
        self.checks += 1
        output = self.lean(filename)
        size = len(data) + len(output.encode())
        self.remember(data, output, size)
        return output

    __call__ = check

    def kernel(self, models):
        if models != verifier.PROJECT_MODELS:
            raise ValueError('proof dependencies differ')
        return nullcontext((self, self.script))


def certify(session, args, result):
    """Exercise both sides of the file boundary with no persistent build trees."""
    with tempfile.TemporaryDirectory(prefix='thor-emit-') as tmp:
        output = Path(tmp, 'saved')
        start = time.monotonic()
        proc = subprocess.run(
            [str(args.compiler.resolve()), 'transpile', str(args.file.resolve()), '--certificate',
             '--comptime=' + args.comptime, '--output-dir', str(output)],
            text=True, capture_output=True, timeout=120,
        )
        result['emit_seconds'] = time.monotonic() - start
        if proc.returncode:
            raise RuntimeError(f'thor transpile failed\n{proc.stderr or proc.stdout}')
        result['certificate_bytes'] = (output / 'thor-certificate.json').stat().st_size
        args.certificate = output
        start = time.monotonic()
        try:
            return verifier.verify_project(args, result, verifier.Unit, session.kernel, verifier.PROJECT_MODELS)
        finally:
            result['replay_seconds'] = time.monotonic() - start
            result.pop('candidate', None)  # The temporary path expires here.


def one(session, compiler, path, mode, *, profile=None, target=None, certificates=False):
    args = SimpleNamespace(compiler=compiler, file=path, comptime=mode, odin=None)
    result = dict(file=str(path), comptime=mode)
    start = time.monotonic()
    hits, checks = session.hits, session.checks
    reused, checked = session.goals_reused, session.goals_checked
    try:
        if profile is None:
            if target is not None:
                raise ValueError('target requires artifact mode')
            if certificates:
                detail = certify(session, args, result)
            else:
                detail = verifier.verify_project(args, result, verifier.Unit, session.kernel, verifier.PROJECT_MODELS)
            result.update(status='verified', detail=detail)
        else:
            result.update(scope='artifact inventory', profile=profile, requested_target=target, semantic_verdict=None)
            guard = verifier.artifacts.ArtifactInputs()
            audit = verifier.artifacts.collect(compiler, path, mode, profile, target, guard=guard)
            verifier.artifacts.replay_graphs([audit], session, session.script)
            verifier.artifacts.replay_partitions([audit], session, session.script)
            guard.check()
            result.update(**audit, status='accounted', detail='Local graph and output intervals checked')
    except verifier.Malformed as exc:
        result.update(status='malformed', detail=str(exc))
    except verifier.Outside as exc:
        result.update(status='unsupported', detail=str(exc))
    except verifier.Mismatch as exc:
        result.update(status='mismatch', detail=str(exc))
    except subprocess.TimeoutExpired as exc:
        result.update(status='timeout', detail=str(exc))
    except (ValueError, RuntimeError, subprocess.SubprocessError, OSError) as exc:
        result.update(status='error', detail=str(exc))
    result.update(goals_reused=session.goals_reused - reused, goals_checked=session.goals_checked - checked)
    result.update(seconds=time.monotonic() - start, hits=session.hits - hits, checks=session.checks - checks)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('projects', nargs='+', type=Path)
    cli.add_argument(
        '--compiler',
        type=Path,
        default=verifier.ROOT / 'rust/target/release' / ('thor-rust.exe' if os.name == 'nt' else 'thor-rust'),
    )
    cli.add_argument('--comptime', action='append', choices=verifier.artifacts.MODES)
    scope = cli.add_mutually_exclusive_group()
    scope.add_argument('--certificates', action='store_true',
                       help='emit certificates into temporary directories and independently replay each one')
    scope.add_argument('--artifacts', action='store_true', help='check artifacts only, without a semantic verdict')
    cli.add_argument('--profile', choices=verifier.artifacts.PROFILES)
    cli.add_argument('--target', action='append', choices=verifier.artifacts.TARGETS)
    cli.add_argument('--repeat', type=int, choices=range(1, 11), default=1)
    cli.add_argument('--output', type=Path, required=True, help='new JSON lines report')
    args = cli.parse_args()
    if (args.profile or args.target) and not args.artifacts:
        cli.error('--profile and --target require --artifacts')
    profile = (args.profile or 'checked') if args.artifacts else None
    modes = args.comptime or ['normal']
    start = time.monotonic()
    codes = {'verified': 0, 'accounted': 0, 'unsupported': 2, 'mismatch': 1, 'timeout': 3, 'malformed': 3, 'error': 3}
    counts = Counter()
    with args.output.open('x', encoding='utf-8') as log, verifier.kernel(verifier.PROJECT_MODELS) as engine:
        session = Replay(engine)
        setup = time.monotonic() - start
        binary = hashlib.sha256(args.compiler.read_bytes()).hexdigest()
        for i in range(args.repeat):
            for mode, target in product(modes, args.target or [None]):
                for path in args.projects:
                    row = one(session, args.compiler, path.resolve(), mode, profile=profile,
                              target=target, certificates=args.certificates)
                    row.update(
                        iteration=i + 1,
                        setup_seconds=setup,
                        compiler_sha256=binary,
                        platform=platform.platform(),
                    )
                    print(json.dumps(row, sort_keys=True), file=log, flush=True)
                    counts[row['status']] += 1
                    tag = f'{mode} {target or "host"} {profile}' if profile else mode
                    print(i + 1, tag, path.name, row['status'], round(row['seconds'], 3), flush=True)
    print(dict(counts), f'{session.checks} Lean batches checked, {session.hits} script or goal hits')
    # A mismatch must remain visible even in a partially unsupported corpus.
    return next(codes[k] for k in ('error', 'malformed', 'timeout', 'mismatch', 'unsupported', 'verified', 'accounted') if counts[k])


if __name__ == '__main__':
    raise SystemExit(main())
