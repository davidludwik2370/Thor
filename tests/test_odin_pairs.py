"""The paired native backend may avoid compilation, never a Thor observation."""
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from verification import native_pair
from verification.practical import checks


class PairSelection(unittest.TestCase):
    @unittest.skipUnless(os.name=='posix', 'requires POSIX native pair runner')
    def test_matching_private_backend_and_other_path(self):
        with tempfile.TemporaryDirectory() as folder:
            root=Path(folder).resolve()
            private=root/'odin/odin'
            private.parent.mkdir()
            private.touch()
            with patch.dict(os.environ, {'THOR_ROOT':str(root)}, clear=True):
                with patch.object(shutil,'which',return_value=str(private)), native_pair.environments(root,'build-run') as pair:
                    self.assertEqual([env['THOR_PAIR_ODIN'] for env in pair], [str(private)]*2)
                with patch.object(shutil,'which',return_value=str(root/'other/odin')), native_pair.environments(root,'build-run') as pair:
                    self.assertEqual(pair,(None,None))

    def test_fallbacks(self):
        for setting in ({'THOR_TEST_REBUILD_ODIN':'1'}, {'THOR_ODIN':'my-compiler'}):
            with patch.dict(os.environ, setting), native_pair.environments(Path.cwd(),'run') as pair:
                self.assertEqual(pair,(None,None))
        for command in (None,'vet','transpile','odin','check'):
            with native_pair.environments(Path.cwd(),command) as pair:
                self.assertEqual(pair,(None,None))


@unittest.skipUnless(os.name=='posix' and shutil.which('odin'), 'requires native POSIX Odin')
class NativePair(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix='native test ')
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.report = self.work/'events'
        settings = patch.dict(os.environ,THOR_TEST_ODIN_REPORT=str(self.report))
        settings.start()
        self.addCleanup(settings.stop)
        os.environ.pop('THOR_TEST_REBUILD_ODIN',None)
        os.environ.pop('THOR_ODIN',None)
        self.package = self.work/'.thor-rust-build'/self.work.name
        self.package.mkdir(parents=True)
        self.source = self.package/'main.odin'
        self.source.write_text('package main\nimport "core:fmt"\nmain :: proc() { fmt.println(42) }\n')

    def events(self):
        return self.report.read_text().splitlines() if self.report.exists() else []

    def build(self, env, *flags, fail=False, warn=False):
        output = Path(env['THOR_PAIR_OUTPUT'])
        result = subprocess.run([env['THOR_ODIN'],'build',self.package,*flags,
                                 '-collection:__thor_project='+str(self.package),'-json-errors',
                                 '-out:'+str(output),'-max-error-count:10000'],
                                cwd=self.work, env=dict(os.environ,**env), capture_output=True, timeout=60)
        if fail:
            self.assertNotEqual(result.returncode,0)
            self.assertIn(b'error',result.stderr.lower())
        elif warn:
            self.assertEqual(result.returncode,0,result.stderr)
            self.assertIn(b'"warning"',result.stderr)
        else:
            self.assertEqual((result.returncode,result.stderr),(0,b''),result.stderr)
        return output

    def launch(self, output, expected='42\n'):
        run = subprocess.run([output],cwd=self.work,capture_output=True,text=True,timeout=10)
        self.assertEqual((run.returncode,run.stdout,run.stderr),(0,expected,''))

    def test_build_run_across_profiles(self):
        for flags in ((),('-disable-assert',),
                      ('-disable-assert','-no-bounds-check','-no-type-assert','-o:speed')):
            with self.subTest(flags=flags), native_pair.environments(self.work,'build-run') as pair:
                first, second = pair
                a = self.build(first,*flags)
                self.launch(a)
                b = self.build(second,*flags)
                self.launch(b)
                self.assertFalse(a.samefile(b))
                self.assertEqual(a.read_bytes(),b.read_bytes())
            self.assertFalse(Path(first['THOR_PAIR_DIR']).exists())
        self.assertEqual(self.events(),['checked','no-assert','speed'])

    def test_same_size_and_timestamp_on_import(self):
        lib = self.package/'lib'
        lib.mkdir()
        dep = lib/'value.odin'
        dep.write_text('package lib\nanswer :: 42\n')
        self.source.write_text('package main\nimport "core:fmt"\nimport "__thor_project:lib"\n'
                               'main :: proc() { fmt.println(lib.answer) }\n')
        with native_pair.environments(self.work,'build-run') as (first,second):
            self.launch(self.build(first))
            old = dep.stat()
            dep.write_text('package lib\nanswer :: 23\n')
            os.utime(dep,ns=(old.st_atime_ns,old.st_mtime_ns))
            self.launch(self.build(second),'23\n')
        self.assertEqual(self.events(),[])

    def test_extra_file_and_new_error(self):
        with native_pair.environments(self.work,'build-run') as (first,second):
            self.build(first)
            (self.package/'another.odin').write_text('package main\nmain :: proc() {}\n')
            self.build(second,fail=True)
        self.assertEqual(self.events(),[])

    def test_previously_excluded_file_becomes_active(self):
        extra = self.package/'extra.odin'
        extra.write_text('#+build windows\npackage main\nmain :: proc() {}\n')
        with native_pair.environments(self.work,'build-run') as (first,second):
            self.build(first)
            extra.write_text('package main\nmain :: proc() {}\n')
            self.build(second,fail=True)
        self.assertEqual(self.events(),[])

    def test_missing_and_corrupt_evidence(self):
        for name in ('image','deps.json','record'):
            with self.subTest(name=name), native_pair.environments(self.work,'build-run') as pair:
                first,second = pair
                self.build(first)
                saved = Path(first['THOR_PAIR_DIR'])/name
                self.assertTrue(saved.is_file())
                saved.write_bytes(b'broken')
                self.launch(self.build(second))
        self.assertEqual(self.events(),[])

    def test_flags_environment_and_retry(self):
        with native_pair.environments(self.work,'build-run') as (first,second):
            self.build(first)
            self.launch(self.build(second,'-disable-assert'))
            self.launch(self.build(second))
        with native_pair.environments(self.work,'build-run') as (first,second):
            self.build(first)
            self.launch(self.build(dict(second,PAIR_TEST_INPUT='different')))
        self.assertEqual(self.events(),[])

    def test_failed_compilation_is_never_shared(self):
        self.source.write_text('package main\nmain :: proc() { missing() }\n')
        with native_pair.environments(self.work,'build-run') as (first,second):
            self.build(first,fail=True)
            self.build(second,fail=True)
        self.assertEqual(self.events(),[])

    def test_backend_termination_reaches_the_caller(self):
        # A normally terminating child with an exit code of 245 must not
        # be mistaken for a compiler fault, or vice versa.
        stub = self.work/'backend'
        for action, expected in [('exit 245',245), ('kill -TERM $$',-signal.SIGTERM)]:
            with self.subTest(action=action), native_pair.environments(self.work,'build-run') as pair:
                stub.write_text('#!/bin/sh\n'+action+'\n')
                stub.chmod(0o755)
                env = dict(os.environ,**pair[0])
                env['THOR_PAIR_ODIN'] = str(stub)
                result = subprocess.run([env['THOR_ODIN'],'build',self.package,'-json-errors',
                                         '-out:'+env['THOR_PAIR_OUTPUT'],'-max-error-count:10000'],
                                        env=env,cwd=self.work,capture_output=True,timeout=10)
                self.assertEqual(result.returncode,expected,result.stderr)
                self.assertFalse((Path(env['THOR_PAIR_DIR'])/'record').exists())

    def test_warnings_are_reported_twice(self):
        self.source.write_text('package main\n@(deprecated="old")\nold :: proc() {}\n'
                               'main :: proc() { old() }\n')
        with native_pair.environments(self.work,'build-run') as (first,second):
            self.build(first,warn=True)
            self.build(second,warn=True)
        self.assertEqual(self.events(),[])

    def test_redirected_import_with_old_files_intact(self):
        self.source.write_text('package main\nimport "core:fmt"\nimport lib "__thor_project:lib"\n'
                               'main :: proc() { fmt.println(lib.answer) }\n')
        link = self.package/'lib'
        with native_pair.environments(self.work,'build-run') as pair:
            for n,env in enumerate(pair):
                path = self.work/f'lib{n}'
                path.mkdir()
                (path/'answer.odin').write_text(f'package lib\nanswer :: {n}\n')
                link.unlink(missing_ok=True)
                link.symlink_to(path,target_is_directory=True)
                self.launch(self.build(env),f'{n}\n')
        self.assertEqual(self.events(),[])

    def test_unrecognized_options_bypass_both_passes(self):
        with native_pair.environments(self.work,'build-run') as pair:
            for env in pair:
                self.launch(self.build(env,'-thread-count:2'))
                self.assertFalse((Path(env['THOR_PAIR_DIR'])/'record').exists())
        self.assertEqual(self.events(),[])

    def test_loaded_data_is_rebuilt(self):
        data = self.package/'hello.txt'
        data.write_text('hello')
        self.source.write_text('package main\nimport "core:fmt"\n'
                               'main :: proc() { fmt.println(#load("hello.txt", string)) }\n')
        with native_pair.environments(self.work,'build-run') as (first,second):
            self.launch(self.build(first),'hello\n')
            data.write_text('world')
            self.launch(self.build(second),'world\n')
        self.assertEqual(self.events(),[])

    def test_real_cold_and_warm_observations(self):
        case = checks.Case('pair','test',self.source.read_text(),('42',))
        for command in ('build','run','transpile'):
            result = checks.observe(checks.Job(case,command,'checked','normal'))
            self.assertEqual(result,{'cold':'matched','warm':'matched'})
        self.assertEqual(self.events(),['checked','checked'])
