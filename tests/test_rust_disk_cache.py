"""Default cache sharing, bounds and cache-independent compiler behavior."""
import json
import os
from pathlib import Path
import platform
import subprocess
import time
import unittest
from tests import test_rust_compiler as native
from tests.cache_paths import entries

class RustDiskCacheTests(unittest.TestCase):
    setUpClass=classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp=native.RustCompilerTests.setUp

    def invoke(self,source,*,flags=(),env=None,command='check',profile=None):
        environment={**os.environ,**(env or {})}
        if profile:environment['THOR_PROFILE']=str(profile)
        result=subprocess.run([str(native.RUST),command,str(source),'--comptime=required',
            '--output-dir',str(self.root/'generated'/source.parent.name),'-thread-count:2',*flags],
            cwd=self.root,env=environment,text=True,capture_output=True,timeout=90)
        self.assertEqual(result.returncode,0,result.stdout+result.stderr)
        return result

    def test_default_cache_is_shared_without_creating_per_project_caches(self):
        environment={**os.environ,'HOME':str(self.root/'home'),'XDG_CACHE_HOME':str(self.root/'xdg'),
                     'LOCALAPPDATA':str(self.root/'local')}
        environment.pop('THOR_CACHE_DIR',None)
        expected=(self.root/'home/Library/Caches/Thor' if platform.system()=='Darwin' else
                  self.root/'local/Thor/cache' if os.name=='nt' else self.root/'xdg/thor')
        for name in ['alpha','beta']:
            source=self.root/name/'main.thor';source.parent.mkdir()
            source.write_text('package main\nimport "thor:basic"\nmain::proc(){basic.print(42)}\n')
            profile=self.root/(name+'.json')
            # Use the complete environment so inherited cache overrides cannot
            # defeat this test of platform defaults.
            result=subprocess.run([str(native.RUST),'check',str(source),'--comptime=required',
                '--output-dir',str(self.root/'generated'/name),'-thread-count:2'],cwd=self.root,
                env={**environment,'THOR_PROFILE':str(profile)},capture_output=True,text=True,timeout=90)
            self.assertEqual(result.returncode,0,result.stdout+result.stderr)
            self.assertFalse((source.parent/'.thor-cache').exists())
        self.assertTrue(entries(expected,'syntax-*'))
        warm=json.loads((self.root/'beta.json').read_text())['counters']
        self.assertGreater(warm.get('parser.syntax_cache_hits',0),0)
        self.assertLessEqual(warm.get('parser.processes',0),2,warm)
        self.assertFalse(entries(expected,'parser-v*'))

    def test_killing_a_cold_build_allows_the_next_build_to_warm_the_cache(self):
        self.source.write_text('package main\nimport "core:fmt"\n'
                               'answer :: proc(x: int) -> int { return x+1 }\n'
                               'VALUE :: #run answer(41)\nmain :: proc() { fmt.println(VALUE) }\n')
        cache = self.root/'cache'
        environment = {**os.environ, 'THOR_CACHE_DIR': str(cache)}
        # Wait for the real frontend to start publishing, without guessing a
        # build duration. The unit test separately kills inside the locked section.
        with subprocess.Popen([str(native.RUST), 'build', str(self.source),
                               '--output-dir', str(self.root/'interrupted'), '-thread-count:1'],
                              cwd=self.root, env=environment, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as child:
            try:
                deadline = time.monotonic() + 60
                while not entries(cache, 'syntax-*'):
                    if child.poll() is not None or time.monotonic() >= deadline:
                        self.fail('cold compiler did not reach cache publication')
                    time.sleep(0.005)
                self.assertIsNone(child.poll(), 'expected to interrupt a live build')
            finally:
                child.kill()
                child.communicate(timeout=30)
        result = self.invoke(self.source, command='run', env=environment)
        self.assertEqual(result.stdout.strip(), '42')
        warm = self.invoke(self.source, command='run', env=environment, flags=['--cache-report'])
        report, output = warm.stdout.splitlines()
        self.assertEqual(output, '42')
        self.assertGreater(json.loads(report)['thor_cache']['hits'], 0)

    def test_concurrent_builds_share_cache_and_produce_complete_programs(self):
        from concurrent.futures import ThreadPoolExecutor
        from threading import Barrier

        self.source.write_text('package main\nimport "core:fmt"\n'
                               'answer :: proc(n: int) -> int { return 2*n }\n'
                               'VALUE :: #run answer(21)\nmain :: proc() { fmt.println(VALUE) }\n')
        env = {**os.environ, 'THOR_CACHE_DIR': str(self.root/'cache')}
        barrier = Barrier(2)

        def build(index, concurrent):
            executable = self.root/('app' + str(index) + ('.exe' if os.name == 'nt' else ''))
            if concurrent:
                barrier.wait(timeout=15)
            result = subprocess.run([str(native.RUST), 'build', str(self.source),
                                     '--output-dir', str(self.root/('out' + str(index))),
                                     '-out:' + str(executable), '--cache-report', '-thread-count:2'],
                                    cwd=self.root, env=env, text=True, capture_output=True, timeout=90)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            run = subprocess.run([str(executable)], capture_output=True, text=True, timeout=15)
            self.assertEqual((run.returncode, run.stdout.strip()), (0, '42'), run.stderr)
            return json.loads(result.stdout.splitlines()[0])['thor_cache']

        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = [pool.submit(build, index, True) for index in range(2)]
            for future in futures:
                self.assertEqual(future.result()['corrupt'], 0)
        warm = build(0, False)
        self.assertGreater(warm['hits'], 0)
        self.assertEqual(warm['corrupt'], 0)

    def test_eviction_rebuilds_identical_checked_and_unchecked_programs(self):
        cache=self.root/'cache';environment={'THOR_CACHE_DIR':str(cache)}
        self.source.write_text('''package main
import "core:fmt"
VALUE :: #run answer()
answer :: fn()->int{return 42}
main :: proc(){values~:=[answer() for n in 0..<3];if len(values)!=3||values[1]!=VALUE{panic("bad result")};fmt.println(VALUE)}
''')
        for flags in [[],native.UNCHECKED]:
            first=self.invoke(self.source,command='run',env=environment,flags=flags)
            for path in entries(cache,'syntax-*')+entries(cache,'eval-v1'):path.unlink()
            second=self.invoke(self.source,command='run',env=environment,flags=flags)
            self.assertEqual(first.stdout,second.stdout)
            self.assertEqual(second.stdout.strip(),'42')

    def test_vet_reuses_helpers_across_output_dirs_but_rechecks_edits_and_flags(self):
        cache=self.root/'isolated'
        env={**os.environ,'THOR_CACHE_DIR':str(cache)}
        def project(n):
            self.source.write_text(f'''package main
import "core:fmt"
FLAG :: #config(FLAG, false)
offset :: proc(x:int)->int {{
    when FLAG {{ return x + 1 }}
    return x
}}
RESULT :: #run offset({n})
main :: proc() {{ fmt.println(RESULT) }}
''')
        def vet(i,enabled=False):
            profile=self.root/f'vet-{i}.json'
            result=subprocess.run([str(native.RUST),'vet',str(self.app),
                '--output-dir',str(self.root/f'out-{i}'),'-json-errors','--unverified',
                '-define:FLAG='+str(enabled).lower()],cwd=self.root,
                env={**env,'THOR_PROFILE':str(profile)},capture_output=True,text=True,timeout=90)
            self.assertEqual(result.returncode,0,result.stderr)
            return json.loads(profile.read_text())['counters']
        project(41)
        cold=vet(1)
        same=vet(2)
        self.assertGreater(cold.get('evaluation.helper_compilations',0),0,cold)
        self.assertEqual(same.get('evaluation.helper_compilations',0),0,same)
        changed_flag=vet(3,True)
        self.assertGreater(changed_flag.get('evaluation.helper_compilations',0),0,changed_flag)
        project(42)
        changed_source=vet(4,True)
        self.assertGreater(changed_source.get('evaluation.helper_compilations',0),0,changed_source)
        final=vet(5,True)
        self.assertEqual(final.get('evaluation.helper_compilations',0),0,final)

    def test_file_build_project_names_remain_part_of_cache_identity(self):
        # The same dependency is parsed under two entry-project names. Its
        # build-project-name tag must retain distinct exclusion results.
        shared=self.root/'shared';shared.mkdir()
        (shared/'shared.thor').write_text('#+build-project-name alpha\npackage shared\nVALUE :: 42\n')
        cache=self.root/'cache';environment={**os.environ,'THOR_CACHE_DIR':str(cache)}
        for name in ['alpha','beta','alpha']:
            source=self.root/name/'main.thor';source.parent.mkdir(exist_ok=True)
            source.write_text('package main\nimport "../shared"\nmain::proc(){_=shared.VALUE}\n')
            result=subprocess.run([str(native.RUST),'check',str(source),'--output-dir',str(self.root/'out'/name)],
                env=environment,cwd=self.root,capture_output=True,text=True,timeout=60)
            self.assertEqual(result.returncode==0,name=='alpha',result.stdout+result.stderr)

if __name__=='__main__':unittest.main()
