"""Integrity checks for tier scheduling, Lean sharing and coverage accounting."""
from contextlib import ExitStack
import ast
import graphlib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

from tools import check_vet_source as source
from tools import test_tiers as runner
from verification import lean_build, tier_memory as memory, tier_tests as tiers
from verification.phase3 import library


def shared_odin_outputs(source):
    """Find direct Odin invocations that can race in the test runner's cwd."""
    for call in ast.walk(ast.parse(source)):
        if not isinstance(call, ast.Call) or not call.args:
            continue
        if ast.unparse(call.func) not in ('subprocess.run', 'subprocess.check_output',
                                         'subprocess.check_call', 'subprocess.Popen'):
            continue
        command = call.args[0]
        if not isinstance(command, (ast.List, ast.Tuple)) or len(command.elts) < 3:
            continue
        executable, action, *args = command.elts
        tool = ast.unparse(executable)
        if tool != "'odin'" and "'THOR_ODIN'" not in tool:
            continue
        if ast.unparse(action) not in ("'run'", "'build'", "'test'"):
            continue
        if any(ast.unparse(arg) == "'-help'" or '-out:' in ast.unparse(arg) for arg in args):
            continue
        if any(k.arg == 'cwd' and ast.unparse(k.value) not in ('None', "'.'", 'ROOT')
               for k in call.keywords):
            continue
        yield call.lineno


class TierTests(unittest.TestCase):
    def test_direct_odin_output_isolation(self):
        # Absolute source paths still write main.bin and debug files in cwd.
        cases = """subprocess.run(['odin', 'run', src, '-file'])
subprocess.check_output([os.environ.get('THOR_ODIN', 'odin'), 'run', path], cwd=ROOT)
subprocess.run(['odin', 'build', src, '-out:'+str(binary)])
subprocess.run(['odin', 'run', src], cwd=src.parent)
subprocess.run(['odin', 'check', src])
subprocess.run(['odin', 'build', '-help'])
"""
        self.assertEqual(list(shared_odin_outputs(cases)), [1, 2])
        issues = []
        for path in Path(__file__).parent.rglob('test_*.py'):
            source = path.read_text(encoding='utf-8')
            if 'odin' in source and 'subprocess.' in source:
                issues.extend((path.name, line) for line in shared_odin_outputs(source))
        self.assertEqual(issues, [], 'Set cwd to a private directory or specify a unique -out path')

    def test_partition(self):
        group = ['tests.test_tools.A.test1', 'tests.test_tools.B.test2']
        pilots = [tiers.PILOT+'Pilot.test'+str(i) for i in range(10)]
        names = group + pilots
        chunks = tiers.partition(names, 4, {group[0]: 100})
        self.assertCountEqual(sum(chunks, []), names)
        self.assertEqual(sum(group[0] in c or group[1] in c for c in chunks), 1)
        self.assertGreater(sum(any(n in c for n in pilots) for c in chunks), 1)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for kind, name in (('native',group[0]), ('verification',pilots[0])):
                (root/kind).mkdir()
                (root/kind/'tests.json').write_text(json.dumps({'test_seconds':{name:61}}))
            times = tiers.history(root)
            self.assertEqual(times,{group[0]:61,pilots[0]:61})
            self.assertEqual(tiers.history(root/'native/tests.json'),{group[0]:61})
            self.assertCountEqual(sum(tiers.partition(names,4,times), []), names)
        slow = [tiers.PILOT+'Pilot.'+n for n in list(tiers.PILOT_COSTS)[:4]]
        chunks = tiers.partition(pilots+slow, 4)
        self.assertTrue(all(len(set(chunk) & set(slow)) == 1 for chunk in chunks))
        for bad in ([], names + group):
            with self.assertRaises(ValueError):
                tiers.partition(bad, 4)

    def test_report_preserves_unexecuted_and_failed_cases(self):
        names = ['nested', 'skipped', 'pass']
        packet = dict(mode='native', floor='floor', compiler='compiler', tests=3, seconds=4,
                      test_seconds=dict.fromkeys(names, 1), selected=names, archived=[],
                      outcomes=dict(nested='failed', skipped='skipped', **{'pass':'passed'}),
                      failures=[dict(test='nested (i=3)')], errors=[], success=False,
                      skipped=[dict(test='skipped',reason='platform')])
        report = tiers.reconcile(names, [packet])
        part = tiers.project(report, dict(selected=names[:2],archived=[]))
        self.assertFalse(part['success'])
        self.assertEqual(part['failures'], packet['failures'])
        self.assertEqual(part['skipped'], packet['skipped'])
        for broken in ([packet,packet], [dict(packet, aborted=True)],
                       [dict(packet, outcomes={'nested':'passed'})]):
            with self.assertRaises(ValueError):
                tiers.reconcile(names, broken)
        with self.assertRaises(ValueError):
            tiers.project(report, dict(selected=['unknown'], archived=[]))

    def test_topological_compile_once(self):
        graph = library.dependencies(dict(a='import Lean', b='import a', c='import a',
                                          d='import b\nimport c'))
        seen = []
        def build(n):
            self.assertTrue(graph[n] <= set(seen))
            seen.append(n)
        library.schedule(graph, build, 3)
        self.assertCountEqual(seen, graph)
        with self.assertRaises(graphlib.CycleError):
            library.schedule(dict(a={'b'}, b={'a'}), build, 1)
        with self.assertRaises(ValueError):
            library.schedule(dict(a={'none'}), build, 2)
        with self.assertRaises(ValueError):
            library.dependencies(dict(b='import a',a=''))
        def fail(n):
            self.assertEqual(n,'a')
            raise RuntimeError(n)
        with self.assertRaisesRegex(RuntimeError,'a'):
            library.schedule(graph, fail, 3)

    def test_expensive_leaf_is_scheduled_before_short_chain(self):
        graph = dict(a=set(), b={'a'}, x=set(), y={'x'})
        seen = []
        library.schedule(graph, seen.append, 1, {'y': 30})
        self.assertEqual(seen, ['x', 'y', 'a', 'b'])

    def test_release_imports_cross_groups_as_soon_as_ready(self):
        # Only the actual imports of the extra proof need to finish first.
        graph = dict(common=set(), extra={'common'}, slow=set())
        seen = []
        def run(cmd, root, search):
            name = Path(cmd[-1]).stem
            self.assertEqual(cmd[0:3], ['lean','-DwarningAsError=true','-o'])
            self.assertTrue(graph[name] <= set(seen))
            seen.append(name)
        with patch.object(library.base, 'run', side_effect=run):
            library.compile_imports(Path('objects'), 'objects', graph, 1)
        self.assertEqual(seen, ['common', 'extra', 'slow'])

    @unittest.skipUnless(os.name == 'posix', 'Part C uses POSIX file locks')
    def test_release_publishes_only_checked_common_imports(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            cache = root/'cache'
            cache.mkdir()
            (cache/'old').write_text('last successful build')
            (root/'A.olean').write_bytes(b'object')
            (root/'B.olean').write_bytes(b'other')
            common = {'A': root/'A.lean'}
            artifacts = {
                'A.olean': hashlib.sha256(b'object').hexdigest()}
            with patch.object(lean_build.base, 'CACHE', cache), \
                 patch.object(lean_build.base, 'import_key', return_value='key'):
                with self.assertRaisesRegex(ValueError, 'inputs changed'):
                    lean_build.publish_common(root, common, artifacts, 'stale')
                with self.assertRaisesRegex(ValueError, 'fresh Part C imports'):
                    lean_build.publish_common(root, common, {'A.olean': 'wrong'}, 'key')
                self.assertTrue((cache/'old').is_file())
                lean_build.publish_common(root, common, artifacts, 'key')
                self.assertEqual({p.name for p in cache.iterdir()}, {'A.olean','index.json'})
                self.assertEqual(json.loads((cache/'index.json').read_bytes()), ['key', artifacts])
                self.assertEqual((cache/'A.olean').read_bytes(), b'object')

    def test_toolchain_version_mismatch_keeps_original(self):
        with tempfile.TemporaryDirectory() as d, patch.dict(os.environ):
            tool = Path(d)/'lean'
            tool.touch()
            original = os.environ['PATH']
            with patch.object(lean_build.base,'version',return_value='expected'), \
                    patch('shutil.which',return_value='launcher'), \
                    patch('subprocess.run',return_value=subprocess.CompletedProcess([],0,str(tool))), \
                    patch('subprocess.check_output',return_value='other'):
                lean_build.resolve_lean(Path(d))
            self.assertEqual(os.environ['PATH'],original)

    @unittest.skipIf(os.name == 'nt', 'POSIX launcher layout')
    def test_resolving_lean_keeps_native_compiler_and_linker(self):
        with tempfile.TemporaryDirectory() as d, patch.dict(os.environ):
            tools = Path(d)/'toolchain'
            tools.mkdir()
            for name in ('lean','clang','ld64.lld','elan'):
                for directory in (Path(d),tools):
                    path = directory/name
                    path.touch(mode=0o755)
            os.environ['PATH'] = d
            with patch.object(lean_build.base,'version',return_value='same'), \
                    patch('subprocess.run',return_value=subprocess.CompletedProcess([],0,str(tools/'lean'))), \
                    patch('subprocess.check_output',return_value='same'):
                info = lean_build.resolve_lean(Path(d))
            for name in ('clang','ld64.lld'):
                self.assertEqual(Path(lean_build.shutil.which(name)),Path(d)/name)
            self.assertTrue(Path(info['executable']).samefile(tools/'lean'))


class Imports(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = self.root = Path(temp.name)
        (root/'proofs').mkdir()
        for name in ('A','B','C'):
            (root/'proofs'/(name+'.lean')).write_bytes(b'source')
            (root/(name+'.olean')).write_bytes(b'object')
        self.index = dict(root=str(root),lean='tool',modules={
            n:dict(source=hashlib.sha256(b'source').hexdigest(),
                   object=hashlib.sha256(b'object').hexdigest(),
                   imports=['A'] if n=='B' else []) for n in ('A','B','C')})
        (root/'imports.json').write_text(json.dumps(self.index))
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(patch.object(source,'ROOT',root))
        stack.enter_context(patch.dict(os.environ,THOR_TEST_LEAN_IMPORTS=str(root)))
        stack.enter_context(patch('shutil.which',return_value='tool'))
        self.compiler = stack.enter_context(patch('subprocess.run',
                    return_value=subprocess.CompletedProcess([],0,'ok')))

    def test_declared_imports_only_and_replay_always_runs(self):
        with source.kernel(['A','A']) as (lean, script):
            self.assertTrue((script.parent/'A.olean').is_file())
            self.assertFalse((script.parent/'C.olean').exists())
            lean('-o',str(script.parent/'B.olean'),'proofs/B.lean')
            self.compiler.assert_not_called()
            for _ in range(2):
                lean(str(script))
            self.assertEqual(self.compiler.call_count,2)
        # A real Lean invocation must still see the missing dependency.
        with source.kernel(['B']):
            self.assertEqual(self.compiler.call_count,3)
        with patch.dict(os.environ,THOR_TEST_LEAN_IMPORTS=''):
            with source.kernel(['A']):
                self.assertEqual(self.compiler.call_count,4)

    def test_changed_source_or_object_rejected(self):
        with source.kernel(['A']):
            pass
        for path in (self.root/'A.olean',self.root/'proofs/A.lean'):
            original = path.read_bytes()
            path.write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError,'changed Lean test input'):
                with source.kernel(['A']):
                    pass
            path.write_bytes(original)

    def test_wrong_toolchain_rejected(self):
        with patch('shutil.which',return_value='other'):
            with self.assertRaisesRegex(ValueError,'wrong Lean test library'):
                with source.kernel(['A']):
                    pass


class Scheduling(unittest.TestCase):
    def test_concurrent_generation_requires_explicit_capacity(self):
        with patch.object(os, 'cpu_count', return_value=10):
            default = runner.arguments(['release'])
            explicit = runner.arguments(['release','--jobs','10'])
        self.assertEqual((default.jobs,explicit.jobs), (8,10))

    def test_large_reductions_share_with_light_only(self):
        a, b = sorted(library.LARGE - library.SOLO)[:2]
        solo = min(library.SOLO)
        graph = {a:set(), b:set(), 'light':set(), solo:{a}, 'last':{b, solo}}
        lock, both = threading.Lock(), threading.Barrier(2, timeout=10)
        active, done = set(), []
        def build(name):
            with lock:
                self.assertTrue(graph[name] <= set(done))
                if name in library.SOLO:
                    self.assertFalse(active)
                if name in library.LARGE:
                    self.assertTrue(active.isdisjoint(library.LARGE))
                self.assertTrue(active.isdisjoint(library.SOLO))
                active.add(name)
            if name in (a, 'light'):
                both.wait()
            with lock:
                active.remove(name)
                done.append(name)
        library.schedule(graph, build, 3, {a:100, b:40, solo:15})
        self.assertCountEqual(done, graph)

    def test_pipeline_has_one_campaign_and_coverage_follows_success(self):
        for jobs in (1, 8, 9, 10):
            with self.subTest(jobs=jobs), tempfile.TemporaryDirectory() as temp, ExitStack() as stack:
                task = runner.Run(runner.arguments(['release','--jobs',str(jobs)]), Path(temp))
                task.isolate_audit = False
                stack.enter_context(patch.object(runner.lean_build, 'resolve_lean'))
                populate = stack.enter_context(patch.object(runner.lean_build, 'populate', return_value=({}, {})))
                stack.enter_context(patch.object(runner.lean_build, 'validate'))
                for op in ['save','log']:
                    stack.enter_context(patch.object(task, op))
                events = []
                task.native_extras = lambda: events.append('setup')
                task.release_extras = lambda scratch: events.append('profiles')
                running, ready = threading.Event(), threading.Event()
                def campaign(count):
                    events.append(('campaign', count))
                    running.set()
                    if jobs >= 9 and not ready.wait(10):
                        raise ValueError('pilot did not start')
                    events.append('generated')
                def tests(kind, names, count):
                    events.append((kind,count))
                    if kind == 'native' and jobs >= 9 and not running.wait(10):
                        raise ValueError('generation did not overlap')
                    if kind == 'verification':
                        ready.set()
                    return names
                task.campaign = campaign
                task.command = lambda *cmd: events.append((cmd[0], int(cmd[-1])))
                task.python_tests = tests
                task.release_checks = lambda native: events.append(('coverage', native))
                task.memory_checks = lambda native: events.append(('memory', native))
                task.full(Path(temp), dict(native='n',verification='v'))
                lanes = jobs-2 if jobs >= 9 else jobs
                audit = min(4, max(1,lanes//2))
                self.assertEqual(populate.call_args.args[1], max(1,lanes-1))
                self.assertCountEqual(events,[('campaign', 2 if jobs >= 9 else min(6,max(1,jobs-1))),
                    'setup', 'profiles', 'generated', ('native',lanes), ('phase3',audit),
                    ('verification',max(1,lanes-audit)), ('coverage','n'), ('memory','n')])
                self.assertEqual(events[-1], ('memory','n'))
                self.assertLess(events.index('setup'), events.index('profiles'))
                self.assertLess(events.index('profiles'), events.index(('native',lanes)))
                if jobs >= 9 or jobs == 1:
                    self.assertLess(events.index('generated'), events.index(('coverage','n')))

    def test_isolated_audit_drains_other_work_and_preserves_all_checks(self):
        from unittest.mock import Mock
        for jobs in (1, 2, 8, 9, 10):
            with self.subTest(jobs=jobs), tempfile.TemporaryDirectory() as temp:
                task = runner.Run(runner.arguments(['release','--jobs',str(jobs)]), Path(temp))
                self.assertEqual(task.isolate_audit, sys.platform == 'darwin')
                task.isolate_audit = True
                order = []
                task.command = lambda *cmd: order.append((cmd[0],int(cmd[-1])))
                task.python_tests = lambda kind, roster, count: order.append((kind,roster,count))
                task.campaign = lambda count: order.append(('campaign',count))
                task.release_checks = lambda native: order.append(('coverage',native))
                early = Mock() if jobs >= 9 else None
                if early:
                    early.result.side_effect = lambda: order.append('drained')
                with patch.object(task,'log'):
                    task.verification({'verification':'v'},'n',early)
                expected = [('phase3',min(jobs,3)), ('verification','v',min(jobs,4))]
                self.assertEqual(order[:3] if early else order[:2],
                                 ['drained', *expected] if early else expected)
                self.assertCountEqual(order, [*expected, ('coverage','n'),
                    'drained' if early else ('campaign',min(6,max(1,jobs-1)))])

    def test_isolated_audit_stops_before_pilots_on_failure(self):
        task = runner.Run(runner.arguments(['release']),Path('.'))
        task.isolate_audit = True
        with patch.object(task,'command',side_effect=ValueError('proof failed')), \
                patch.object(task,'python_tests') as pilots, patch.object(task,'log'), \
                patch.object(task,'release_checks') as coverage:
            with self.assertRaisesRegex(ValueError,'proof failed'):
                task.verification({'verification':'v'},'n',None)
            pilots.assert_not_called()
            coverage.assert_not_called()

    def test_lean_thread_limit_preserves_checked_source_and_warnings(self):
        from verification.phase3 import check
        code = 'example : True := by trivial\n'
        for host, flags in [('darwin',['-j1']),('linux',[])]:
            with self.subTest(host=host), tempfile.TemporaryDirectory() as tmp, \
                    patch.object(check.sys,'platform',host), patch.object(check.base,'run') as run:
                root = Path(tmp)
                check.lean(root,'imports','Sample',code)
                self.assertEqual((root/'Sample.lean').read_text(),code)
                run.assert_called_once_with(['lean',*flags,'-DwarningAsError=true','-o','Sample.olean',
                                             str(root/'Sample.lean')], root, 'imports')

    def test_serial_campaign_releases_one_lane_but_still_requires_validation(self):
        from concurrent.futures import Future
        from verification.practical import validate
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'campaign'
            path.mkdir()
            for name in validate.SUITES:
                (path/(name+'.json')).touch()
            task = runner.Run(runner.arguments(['release','--jobs','10']), Path(tmp))
            task.isolate_audit = False
            running = Future()
            calls = []
            def tests(kind, names, count):
                calls.append((kind, count))
                running.set_exception(ValueError('failed control'))
            task.python_tests = tests
            task.command = lambda *cmd: calls.append((cmd[0], int(cmd[-1])))
            with patch.object(task, 'release_checks') as check, patch.object(task,'log'):
                with self.assertRaisesRegex(ValueError,'failed control'):
                    task.verification({'verification':['v']},{},running)
                check.assert_not_called()
            self.assertCountEqual(calls,[('phase3',5),('verification',4)])

    def test_campaign_failure_cannot_publish_coverage(self):
        from concurrent.futures import Future
        failed = Future()
        failed.set_exception(ValueError('incomplete generation'))
        task = runner.Run(runner.arguments(['release','--jobs','10']), Path('.'))
        with patch.object(task, 'release_checks') as check, patch.object(task,'command'), \
                patch.object(task,'python_tests'), patch.object(task,'save'), patch.object(task,'log'):
            with self.assertRaisesRegex(ValueError,'incomplete generation'):
                task.verification({'verification':['v']},{},failed)
            check.assert_not_called()


class MemoryGuard(unittest.TestCase):
    normal = dict(ram=32768, pressure=1, swap=0, compressor=6100)

    def test_resources_scale_with_ram_and_keep_desktop_headroom(self):
        for gib, tree, swap in [(4, 2, 256), (8, 6, 512), (16, 12, 1024),
                                (32, 24, 2048), (64, 48, 2048)]:
            cap = memory.limits(gib*1024)
            self.assertEqual(cap['footprint'], tree*1024)
            self.assertEqual(cap['compressor_growth'], gib*256)
            self.assertEqual(cap['swap_growth'], swap)
        with self.assertRaises(ValueError):
            memory.limits(0)

    def test_thresholds_use_combined_footprint_and_compressor_delta(self):
        for key, value in [('footprint',24576), ('compressor',6100+8192), ('swap',2048)]:
            with self.subTest(key=key):
                guard = memory.MemoryGuard(self.normal)
                row = dict(self.normal, footprint=0, pressure=2)
                row[key] = value-1
                below = guard.observe(row, 10)
                self.assertIsNone(below)
                row[key] = value
                reason = guard.observe(row, 10.25)
                self.assertIsNotNone(reason)

    def test_swap_uses_low_water_mark_including_preexisting_swap(self):
        row = dict(self.normal, swap=4096, footprint=120)
        guard = memory.MemoryGuard(row)
        observations = [guard.observe(dict(row, swap=v), i)
                        for i,v in enumerate((4096, 1024, 3071, 3072))]
        self.assertEqual(observations, [None, None, None, 'system swap growth'])

    def test_warning_ends_on_recovery_or_when_large_job_finishes(self):
        guard = memory.MemoryGuard(self.normal)
        observations = []
        for t,level,size in [(5,2,5128), (34,2,5128), (35,1,5128),
                             (36,2,5128), (50,2,185), (440,2,185),
                             (450,2,4096), (479.9,2,4096), (480,2,4096)]:
            row = dict(self.normal, pressure=level, footprint=size, compressor=9200)
            observations.append(guard.observe(row,t))
        self.assertEqual(observations, [None]*8+['sustained macOS memory pressure'])

    def test_critical_pressure_unknown_levels_and_fast_growth_are_immediate(self):
        guard = memory.MemoryGuard(self.normal)
        for level in (4, 0, 3, 8):
            result = guard.observe(dict(self.normal, pressure=level, footprint=1), 2)
            self.assertEqual(result, 'macOS memory pressure')
        row = dict(self.normal, pressure=2)
        observations = [guard.observe(dict(row, footprint=size),t)
                        for t,size in [(4,3000), (4.75,5500), (5,7096)]]
        self.assertEqual(observations, [None,None,'rapid test footprint growth'])
        slow = memory.MemoryGuard(self.normal)
        for t,size in [(0,0), (1,2800), (1.25,4900), (2.5,8600)]:
            result = slow.observe(dict(row, footprint=size),t)
            self.assertIsNone(result)

    def test_refuses_to_start_under_pressure(self):
        with tempfile.TemporaryDirectory() as temp, patch.object(memory, 'system',
                return_value=dict(self.normal,pressure=2)), patch.object(subprocess,'Popen') as launch:
            path = Path(temp)
            with self.assertRaisesRegex(RuntimeError, 'pressure'):
                memory.supervise(['unused'],path)
            launch.assert_not_called()
            self.assertEqual(json.loads((path/'summary.json').read_text())['status'],'failed')

    @unittest.skipUnless(sys.platform=='darwin', 'Darwin process footprint')
    def test_live_private_group_and_exit_code(self):
        with tempfile.TemporaryDirectory() as temp, patch.object(memory,'system',return_value=self.normal):
            path = Path(temp)
            status = memory.supervise([sys.executable, '-c',
                'import time;time.sleep(0.35);raise SystemExit(7)'], path)
            report = json.loads((path/'memory.json').read_text())
            self.assertEqual(status, 7)
            self.assertEqual(report['exit'], 7)
            self.assertGreater(report['peak']['footprint'], 0)
            self.assertIsNone(report['stop'])

    @unittest.skipUnless(os.name=='posix','POSIX private process group')
    def test_stops_private_group_and_preserves_evidence(self):
        for count in (0, 1):
            row = dict(self.normal, processes=count, footprint=count * 24576)
            with self.subTest(count=count), tempfile.TemporaryDirectory() as temp, \
                    patch.object(memory, 'system',return_value=self.normal), \
                    patch.object(memory.replay_worker,'_memory_bytes',return_value=1), \
                    patch.object(memory,'sample',return_value=row), patch.object(memory,'POLL',0.01):
                path = Path(temp)
                (path/'summary.json').write_text('{"status":"passed","results":{"native":1}}')
                with self.assertRaisesRegex(RuntimeError,'footprint'):
                    memory.supervise([sys.executable,'-c','import time;time.sleep(15)'], path)
                report = json.loads((path/'memory.json').read_text())
                summary = json.loads((path/'summary.json').read_text())
                self.assertEqual(report['samples'],1 if count else 4)
                self.assertLess(report['exit'], 0)
                self.assertEqual(summary['status'],'failed')
                self.assertEqual(summary['results'],{'native':1})
                self.assertEqual(summary['memory_stop'],report['stop'])
