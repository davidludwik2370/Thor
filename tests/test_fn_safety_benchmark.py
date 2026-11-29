import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tools import benchmark_fn_safety as benchmark


class BenchmarkCacheTests(unittest.TestCase):
    def test_sdk_and_project_use_the_same_disposable_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            cache = base / 'cold'
            profile = base / 'profile.json'
            env = {'THOR_CACHE_DIR': 'developer-cache', 'THOR_ROOT': 'developer-checkout',
                   'THOR_PROFILE': 'developer-profile'}
            with patch.dict(os.environ, env), patch.object(benchmark.subprocess, 'run') as run:
                run.return_value = subprocess.CompletedProcess([], 0, '', '')
                benchmark.invoke(base / 'compiler', base / 'project', 'strict', cache,
                                 base / 'output', profile)
                command = run.call_args.args[0]
                child = run.call_args.kwargs['env']
                self.assertEqual(command[command.index('--cache-dir') + 1], str(cache))
                self.assertEqual(child['THOR_CACHE_DIR'], str(cache))
                self.assertEqual(child['THOR_PROFILE'], str(profile))
                self.assertNotIn('THOR_ROOT', child)
                self.assertEqual(os.environ['THOR_CACHE_DIR'], 'developer-cache')
