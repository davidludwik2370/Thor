"""The persistent parser and one-shot CLI must export the same AST and diagnostics."""
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest

from tests import test_rust_compiler as native


class FrontendWorkerTests(unittest.TestCase):
    def test_framed_requests_match_separate_processes_in_all_check_modes(self):
        cases = [
            ('unicode λ.thor', [], 'package main\nquad::fn(x:int)->int {4*x}\n'),
            ('syntax.thor', [], 'package main\nbroken :: proc( {'),
            ('windows_windows.odin', ['--package', '--target-os=linux'], 'invalid excluded source'),
            ('twice.odin', ['--odin'], 'package a\nVALUE::1\nVALUE::2\n'),
            ('normal.thor', ['--project-name=demo', '--test'], '#+test\npackage a\nVALUE::2\n'),
            ('large.odin', ['--odin'], 'package a\n' + ''.join(f'N{i}::{i}\n' for i in range(750))),
            ('empty.thor', [], ''),
        ]
        with tempfile.TemporaryDirectory(prefix='thor-parser-worker-') as temp:
            directory = Path(temp)
            binary = directory / ('parser.exe' if os.name == 'nt' else 'parser')
            # Use a separate name on every build, including Windows with its
            # executable file-sharing rules.
            for index, flags in enumerate(([], ['-disable-assert'], native.UNCHECKED)):
                executable = binary.with_name(str(index) + binary.name)
                build = subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'build', native.ROOT/'frontend',
                    '-custom-attribute:synchronizes', '-out:'+str(executable), *flags], capture_output=True, timeout=120)
                self.assertEqual(build.returncode, 0, build.stderr)
                frames = bytearray()
                expected = []
                for name, options, source in cases:
                    args = [str(directory / name), *options, '--stdin']
                    data = source.encode('utf-8')
                    single = subprocess.run([executable, *args], input=data, capture_output=True, timeout=30)
                    expected.append((single.returncode, json.loads(single.stdout)))
                    argv = '\0'.join(args).encode('utf-8')
                    frames.extend(struct.pack('<QQ', len(argv), len(data)) + argv + data)
                worker = subprocess.run([executable, '--worker-v1'], input=frames, capture_output=True, timeout=60)
                self.assertEqual(worker.returncode, 0, worker.stderr)
                pos = 0
                for name, (status, payload) in zip(cases, expected):
                    with self.subTest(name=name[0], flags=flags):
                        size, code = struct.unpack_from('<QQ', worker.stdout, pos)
                        pos += 16
                        response = json.loads(worker.stdout[pos:pos+size])
                        self.assertEqual(code, status)
                        self.assertEqual(response, payload)
                        pos += size
                self.assertEqual(pos, len(worker.stdout))
                partial = subprocess.run([executable, '--worker-v1'], input=frames[:17], capture_output=True, timeout=10)
                self.assertNotEqual(partial.returncode, 0)
