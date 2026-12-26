"""Production builds and test discovery are independent of the retired compiler."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from tests import test_rust_compiler as native


class PythonRetirementTests(unittest.TestCase):
    def test_legacy_compiler_removed(self):
        for name in ('thor-python', 'thorlang/compiler.py', 'thorlang/driver.py'):
            self.assertFalse((native.ROOT / name).exists(), name)

    def test_test_discovery_is_native_only(self):
        result = subprocess.run([sys.executable, 'tools/test_compiler.py', '--list', '--match',
                                 'test_legacy_compiler_removed$'], cwd=native.ROOT, text=True,
                                 capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)
        import json
        inventory = json.loads(result.stdout)
        self.assertEqual(inventory['archived'], [])
        self.assertEqual(inventory['selected'], [__name__+'.PythonRetirementTests.test_legacy_compiler_removed'])

    def test_reference_mode_retired(self):
        result = subprocess.run([sys.executable, 'tools/test_compiler.py', '--reference', '--list'],
                                cwd=native.ROOT, text=True, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 2)
        self.assertIn('--reference', result.stderr)

    def test_runtime_preparation_does_not_import_the_python_compiler(self):
        with tempfile.TemporaryDirectory() as directory:
            trap=Path(directory)/'sitecustomize.py'
            trap.write_text('''import sys
class Block:
 def find_spec(self,fullname,path=None,target=None):
  if fullname=='thorlang' or fullname.startswith('thorlang.'):
   raise ImportError('frozen compiler imported by production runtime preparation')
sys.meta_path.insert(0,Block())
''')
            result=subprocess.run([sys.executable,str(native.ROOT/'tools/build_runtime.py'),
                '--compiler',str(native.RUST),'--odin',os.environ.get('THOR_ODIN','odin')],
                env={**os.environ,'PYTHONPATH':directory},capture_output=True,text=True,timeout=90)
            self.assertEqual(result.returncode,0,result.stdout+result.stderr)
            view=Path(result.stdout.strip())
            self.assertTrue(view.is_dir(),result.stdout)
            self.assertTrue(view.name.startswith('runtime-rust-'),view)


if __name__=='__main__':
    unittest.main()
