#!/usr/bin/env python3
"""Local quick, full and release test tiers. Never reuse a previous test verdict."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import odin_failures, storage, translation_gate as gate
from verification import lean_build, tier_tests as tests
from verification.practical import batch

PY = sys.executable
VSCODE = ROOT/'editors/vscode'


def plan(tier):
    return dict(native=tests.native_roster(tier),
                verification=tests.verification_roster() if tier == 'release' else [])


class Run:
    def __init__(self, args, output):
        self.tier, self.jobs, self.output = args.tier, args.jobs, output
        self.env = dict(os.environ, THOR_TEST_PREBUILT='1', THOR_TEST_TLS_PREBUILT='1')
        self.env.pop('THOR_TEST_LEAN_IMPORTS', None)
        self.journal = output.resolve()/'odin-failures'
        self.env[odin_failures.JOURNAL] = str(self.journal)
        odin_failures.prefer_private(ROOT, self.env)
        self.started = time.monotonic()
        self.summary = dict(tier=args.tier, jobs=args.jobs, status='running', steps={}, results={})
        self.times = tests.history(args.timings)
        self.local = args.local_projects
        self.isolate_audit = sys.platform == 'darwin'
        self.lock = threading.Lock()

    def save(self):
        self.summary['wall_seconds'] = time.monotonic()-self.started
        tmp = self.output/'summary.tmp'
        with self.lock:
            gate.save(tmp,self.summary)
        tmp.replace(self.output/'summary.json')

    def log(self, message):
        print(f'[{time.monotonic()-self.started:7.1f}s] {message}', flush=True)

    def command(self, name, *cmd, cwd=ROOT, env=None):
        start = time.monotonic()
        path = self.output/(name+'.log')
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open('x') as log:
            p = subprocess.run(cmd, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, env=env or self.env)
        with self.lock:
            self.summary['steps'][name] = dict(seconds=time.monotonic()-start, exit=p.returncode)
        if p.returncode:
            raise RuntimeError(f'{name} failed, see {path}')
        return time.monotonic()-start

    def prepare(self):
        self.log('Building Rust and TLS')
        self.command('compiler',PY,'tools/build_compiler.py')
        self.command('tls-build',PY,'tools/build_tls.py')
        self.summary['compiler'] = gate.digest((ROOT/gate.COMPILER).read_bytes())
        self.summary['floor'] = gate.fingerprint(gate.load(gate.FLOOR))
        if self.tier != 'quick':
            self.command('install-build','cargo','build','--locked','--offline','--release',
                         '--manifest-path','install/Cargo.toml','-j','2')

    def native_extras(self):
        self.log('Running the Rust, Odin runtime, TLS and editor tests')
        for project in ('rust','install'):
            self.command('cargo-'+project,'cargo','test','--locked','--offline',
                         '--manifest-path',project+'/Cargo.toml','-j','2')
        for path in sorted({p.parent for p in (ROOT/'runtime').rglob('*_test.odin')}):
            self.command('runtime-'+path.name, 'odin','test',path,'-collection:thor=runtime',
                         '-define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true')
        self.command('tls-checked',PY,'tools/build_tls.py','test')
        self.command('editor-unit','npm','test',cwd=VSCODE)

    def release_extras(self, scratch):
        self.command('tls-noassert',PY,'tools/build_tls.py','test','-disable-assert')
        self.command('tls-unchecked',PY,'tools/build_tls.py','test','-disable-assert',
                     '-no-bounds-check','-no-type-assert')
        self.command('demo',ROOT/'thor','run',ROOT/'demo','--output-dir',scratch/'demo')
        self.command('editor-package',VSCODE/'node_modules/.bin/vsce','package',
                     '--allow-missing-repository','--no-rewrite-relative-links',
                     '-o',scratch/'thor.vsix',cwd=VSCODE)

    def live_editor(self):
        # Run focus-dependent checks while the starting desktop is available.
        env = dict(self.env, THOR_TEST_COMPILER=str(ROOT/'thor'))
        self.log('Running live VS Code checks in temporary profiles')
        self.command('vscode',PY,'tools/test_vscode.py',env=env)
        self.command('standalone',PY,'tools/test_vscode.py','--standalone-run',env=env)
        self.command('debug',PY,'tools/test_vscode_debug.py',env=env)

    def python_tests(self, kind, names, jobs):
        start = time.monotonic()
        out = self.output/kind
        out.mkdir()
        # Without a full history, use smaller work units so idle workers
        # can pick up the tail. Known timings let us amortize import costs.
        known = sum(n in self.times for n in names)
        batches = 2 if known == len(names) else (4 if known >= .9 * len(names) else 12)
        chunks = tests.partition(names, jobs*batches, self.times)
        self.log(f'{len(names)} {kind} tests across {jobs} workers')
        def run(item):
            i, ids = item
            stem = f'batch-{i:02d}'
            path = out/(stem+'.json')
            inputs = out/(stem+'-plan.json')
            gate.save(inputs, ids)
            self.command(kind+'/'+stem,PY,'-m','verification.tier_tests',inputs,path)
            result = gate.load(path)
            gate.require(result['success'] and set(ids) == result['outcomes'].keys(),
                         'incomplete batch '+stem)
            return result
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = [pool.submit(run,item) for item in enumerate(chunks)]
            # Let other workers finish even when one batch has a failure.
        report = tests.reconcile(names,[f.result() for f in futures])
        for key in ('compiler','floor'):
            gate.require(report[key]==self.summary[key], 'changed '+key)
        gate.save(out/'tests.json',report)
        info = dict(counts=dict(Counter(report['outcomes'].values())), wall_seconds=time.monotonic()-start,
                    worker_seconds=report['seconds'], roster=gate.fingerprint(names))
        self.summary['results'][kind] = info
        self.log(f"{kind} {info['counts']}")
        return report

    def release_checks(self, report):
        out = self.output/'coverage'
        (out/'native').mkdir(parents=True)
        floor = gate.load(gate.FLOOR)
        sample = tests.project(report,batch.lists(floor))
        gate.save(out/'native/tests.json',sample)
        self.log('Checking release coverage and project replays')
        self.command('gate',PY,'tools/translation_gate.py','check')
        self.command('part-c','verification/part_c/sol','require-proofs')
        self.command('coverage/proof',PY,'tools/check_vet_proof.py','--compiler',ROOT/gate.COMPILER,
                     '--premises',out/'premises.json')
        self.command('coverage/modes',PY,'-m','verification.practical.modes',out/'matrix.json')
        self.command('closure',PY,'-m','verification.practical.closure','recorded')
        self.independent_checks()
        self.safety_evidence()
        self.command('coverage/projects',PY,'-m','verification.tier_tests','projects',out,self.local)
        self.command('coverage/capture',PY,'-m','verification.practical.measure','capture',
                     '--raw',out,'--local-projects',self.local,'--output',out/'view')
        self.command('coverage/check',PY,'-m','verification.practical.measure','check',
                     '--output',out/'view')

    def safety_evidence(self):
        from verification.practical import evidence
        directory = self.output/'coverage'/'safety-evidence'
        self.command('coverage/safety-evidence', PY, '-u', '-m', 'verification.practical.evidence',
                     'run', directory)
        binary = ROOT/gate.COMPILER
        result = evidence.check(directory, binary)
        gate.require(gate.load(directory/'inputs.json')['compiler'] == self.summary['compiler'],
                     'wrong release compiler in safety evidence')
        with self.lock:
            self.summary['safety_evidence'] = result
        branches = result['branches']
        aliases = result['aliases']
        dispatch = result['dispatch']
        compose = result['compose']
        limits = result['limits']
        controls = sum(len(panel['refused']) for panel in (result, branches, aliases, dispatch, compose, limits))
        self.log(f"Safety evidence {result['routes']}, {branches['programs']} branch programs, "
                 f"{aliases['programs']} alias programs, {dispatch['programs']} dispatch programs, "
                 f"{compose['programs']} composition programs, {limits['programs']} limit programs, {controls} controls rejected")

    def independent_checks(self):
        from verification.practical import independent
        path = self.output/'coverage'/'independent.json'
        self.command('coverage/independent', PY, '-u', '-m', 'verification.practical.independent',
                     'run', path)
        result = independent.audit(gate.load(path), self.summary['compiler'])
        with self.lock:
            self.summary['independent'] = result
        self.log(f'Independent translations {result}')

    def campaign(self, jobs):
        self.log(f'Running the full generated release campaign across {jobs} workers')
        self.command('campaign',PY,'-u','-m','verification.practical.validate','release',
                     self.output/'campaign','--jobs',str(jobs),env=dict(self.env))
        # One serial lane after the original generator completes. Require
        # each report independently so one pass cannot mask missing cases.
        from verification.practical import composition_run
        path = self.output/'compositions.json'
        self.command('compositions', PY, '-u', '-m', 'verification.practical.composition_run',
                     'run', path)
        data = gate.load(path)
        gate.require(data['inventory']['start'] == 0, 'expected the fixed composition seeds')
        result = composition_run.audit(data, self.summary['compiler'])
        with self.lock:
            self.summary['compositions'] = result
        self.log(f'Compositions {result}')
        self.deep_ownership_checks(jobs)
        self.execution_checks()
        self.continuous_checks()

    def deep_ownership_checks(self, jobs):
        from verification.practical import deep_run
        path = self.output/'deep-ownership.json'
        self.command('deep-ownership', PY, '-u', '-m', 'verification.practical.deep_run',
                     'run', path, '--jobs', str(min(3, jobs)))
        result = deep_run.audit(gate.load(path), self.summary['compiler'])
        with self.lock:
            self.summary['deep_ownership'] = result
        self.log(f'Nested ownership {result}')

    def continuous_checks(self):
        from verification.practical import continuous
        folder = self.output/'continuous'
        cycle = datetime.now(timezone.utc).date().toordinal()
        self.command('continuous', PY, '-u', '-m', 'verification.practical.continuous',
                     'run', folder, '--cycle', str(cycle), '--size', 'release')
        result = continuous.check(folder, ROOT/gate.COMPILER)
        gate.require(result['run']['compiler'] == self.summary['compiler'] and
                     result['run']['size'] == 'release' and result['run']['cycle'] == cycle,
                     'wrong compiler, sample or cycle in continuous comparison')
        with self.lock:
            self.summary['continuous'] = result
        self.log(f"Continuous comparisons {result['trials']} probes, cycle {cycle}")

    def execution_checks(self):
        from verification.practical import execution_compare
        path = self.output/'execution.json'
        self.command('execution', PY, '-u', '-m', 'verification.practical.execution_compare',
                     'run', path)
        data = gate.load(path)
        gate.require(data['start'] == 0, 'expected the fixed comparison seeds')
        hashes = execution_compare.signatures(execution_compare.tools())
        gate.require(hashes['compiler'] == self.summary['compiler'], 'compiler changed during release')
        result = execution_compare.audit(data, hashes)
        with self.lock:
            self.summary['execution'] = result
        self.log(f'Execution comparisons {result}')

    def memory_checks(self, native):
        from verification.practical import release_memory as memory
        start = time.monotonic()
        required = memory.regressions(native['outcomes'])
        directory = self.output/'memory-checks'
        directory.mkdir()
        # Keep the native batches separate from the large Lean reductions.
        # Each worker alternates parallel static checks with serial executions.
        lanes = min(3, self.jobs)
        jobs = min(4, self.jobs // lanes)
        self.log(f'Checking memory safety and live compiler correspondence ({lanes} groups at a time)')

        def group(name):
            self.command('memory-checks/'+name, PY,'-u','-m',
                         'verification.practical.release_memory',name,directory,str(jobs))

        with ThreadPoolExecutor(lanes) as pool:
            pending = [pool.submit(group,name) for name in memory.GROUPS]
            pending.append(pool.submit(self.command,'memory-checks/correspondence',PY,'-u','-m',
                                       'verification.practical.correspondence','candidate',
                                       '--out',directory/'correspondence.json'))
            for job in pending:
                job.result()
        report = memory.reconcile(directory,self.summary['compiler'])
        report.update(regressions=required, wall_seconds=time.monotonic()-start)
        gate.save(directory/'summary.json',report)
        self.summary['memory_checks'] = report
        self.log(f"Memory checks {report['totals']}, live {report['correspondence']}")

    def verification(self, roster, native, early):
        self.log('Running the Lean audit and verification pilots')
        # The two-worker campaign becomes serial once every generated
        # suite has finished. This is a scheduling hint only. Always wait
        # for validation, including mutations and reduction, before capture.
        reserved = 0
        if early is not None and not self.isolate_audit:
            from verification.practical import validate
            serial = early.done() or all((self.output/'campaign'/(name+'.json')).is_file()
                                         for name in validate.SUITES)
            reserved = 1 if serial else 2
        available = self.jobs - reserved
        # Keep four independent pilot lanes on the largest hosts. Extra
        # capacity goes to Lean to offset the staggered large reductions.
        proof_jobs = max(1, available//2, available-4)
        pilot_jobs = available-proof_jobs or 1
        if self.isolate_audit:
            # A single kernel reduction can hold 8 GiB. Do not overlap the
            # proof pool with pilots, project replays or a pending campaign.
            if early is not None:
                early.result()
            proof_jobs = min(3, self.jobs)
            pilot_jobs = min(4, self.jobs)
        def finish_release():
            early.result()
            self.release_checks(native)
        with ThreadPoolExecutor(2) as pool:
            if early is not None and not self.isolate_audit:
                coverage = pool.submit(finish_release)
            proof = pool.submit(self.command,'phase3',PY,'-u','-m','verification.tier_tests',
                                'proofs',str(proof_jobs))
            if self.isolate_audit or available == 1:
                proof.result()
            self.python_tests('verification',roster['verification'],pilot_jobs)
            proof.result()
            self.save()
            if early is not None:
                if self.isolate_audit:
                    self.release_checks(native)
                else:
                    coverage.result()
            else:
                campaign = pool.submit(self.campaign, min(6,max(1,self.jobs-1)))
                if self.jobs == 1:
                    campaign.result()
                self.release_checks(native)
                campaign.result()
        self.save()

    def full(self, scratch, roster):
        self.summary['lean'] = lean_build.resolve_lean(scratch)
        self.env['PATH'] = os.environ['PATH']
        odin_failures.prefer_private(ROOT, self.env)
        lib = scratch/'imports'
        lib.mkdir()
        release = self.tier == 'release'
        # On larger hosts, start two independent generation lanes as
        # soon as the compiler is ready. No campaign result is cached.
        pipeline = release and self.jobs >= 9
        lanes = self.jobs - (2 if pipeline else 0)
        def setup_checks():
            self.native_extras()
            if release:
                # The TLS profiles share one output and must run in order.
                # They can run while Lean builds its independent imports.
                self.release_extras(scratch)
        with ThreadPoolExecutor(2) as pool:
            early = pool.submit(self.campaign, 2) if pipeline else None
            self.log('Preparing the shared Lean library')
            extras = pool.submit(setup_checks)
            if lanes == 1:
                extras.result()
            index, stats = lean_build.populate(lib,max(1,lanes-1),release)
            self.summary['library'] = stats
            extras.result()
            self.env['THOR_TEST_LEAN_IMPORTS'] = str(lib)
            self.save()
            if early is not None and early.done():
                early.result()
            native = self.python_tests('native',roster['native'],lanes)
            lean_build.validate(lib,index)
            live = sum(self.summary['steps'][name]['seconds']
                       for name in ('vscode','standalone','debug') if name in self.summary['steps'])
            self.summary['full_wall_seconds'] = time.monotonic() - self.started - live
            self.save()
            if release:
                self.verification(roster,native,early)
                lean_build.validate(lib,index)
                self.memory_checks(native)

    def run(self, scratch):
        self.log(f'{self.tier} results in {self.output}')
        self.save()
        try:
            if self.tier == 'release':
                # The safety record checks its entire chain back to selected
                # proofs. Catch stale inputs before compiling, and still replay
                # every proof against fresh Lean output in verification().
                from verification.practical import hardening_proof, safety_proof
                self.log('Checking recorded proof inputs before building')
                safety_proof.recorded()
                hardening_proof.recorded()
            self.prepare()
            if self.tier == 'release':
                self.live_editor()
            roster = plan(self.tier)
            gate.save(self.output/'roster.json',roster)
            if self.tier == 'quick':
                self.python_tests('native',roster['native'],self.jobs)
            else:
                self.full(scratch,roster)
            gate.require(gate.digest((ROOT/gate.COMPILER).read_bytes())==self.summary['compiler'],
                         'compiler changed during tests')
            gate.require(odin_failures.clean(self.summary, self.journal),
                         'abnormal Odin exit during tests (including recovered retries)')
            self.summary['status'] = 'passed'
        finally:
            try:
                storage.prune(ROOT, apply=True)
            except Exception:
                self.summary['status'] = 'failed'
                raise
            finally:
                if 'odin_failures' not in self.summary:
                    odin_failures.clean(self.summary, self.journal)
                if self.summary['status']=='running':
                    self.summary['status']='failed'
                self.save()
                self.log(self.summary['status'])


def arguments(argv):
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('tier', choices=('quick','full','release'))
    parser.add_argument('--jobs', type=int, choices=range(1,11))
    parser.add_argument('--output', type=Path, help='new report directory')
    parser.add_argument('--timings', type=Path, help='balance work using a previous run directory or tests.json')
    parser.add_argument('--list', action='store_true', help='list Python test names without running them')
    parser.add_argument('--local-projects', type=Path, default=Path.home()/'Code/Thor',
                        help='local projects for the 52-project release replay')
    args = parser.parse_args(argv)
    if not args.jobs:
        # Ten concurrent jobs slowed both native and pilot batches on the
        # reference Mac. Keep the extra campaign concurrency opt-in.
        args.jobs = min(os.cpu_count() or 1, 8)
    return args


def main():
    args = arguments(sys.argv[1:])
    os.chdir(ROOT)
    if args.list:
        print(json.dumps(plan(args.tier),indent=2))
        return
    stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
    output = args.output or ROOT/'dist/validation/tiers'/(stamp+'-'+args.tier)
    (ROOT/'dist/validation').mkdir(parents=True,exist_ok=True)
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    # The supervisor owns scratch so even a memory stop cleans large imports.
    with tempfile.TemporaryDirectory(prefix='.tier-',dir=ROOT/'dist/validation') as tmp:
        if sys.platform == 'darwin':
            from verification import tier_memory
            cmd = [PY,'-m','verification.tier_memory',str(output),tmp,*sys.argv[1:]]
            raise SystemExit(tier_memory.supervise(cmd,output))
        Run(args, output).run(Path(tmp))


if __name__ == '__main__':
    main()
