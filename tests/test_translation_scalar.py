"""8.12b. Exercise the ordinary build, actual Odin input and scalar kernel."""
import itertools
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as base
from tests.native_paths import EXE_SUFFIX
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel
from tools.check_vet_proof import scalar_driver


def pair(steps=(('result', '4', '*'),), symbol='quad', param='x', pkg='main'):
    header = f'package {pkg}\n' + ('@(export)\n' if pkg != 'main' else '')
    source = header + f'{symbol} :: fn({param}: int) -> int {{\n'
    target = header + f'{symbol} :: proc({param}: int) -> int {{\n'
    prev = param
    for name, constant, op in steps:
        source += f'    {name} :> {constant} {op} {prev}\n'
        target += f'    {name} := {constant} {op} {prev}\n'
        prev = name
    end = '\n}\n' + ('main :: proc() {}\n' if pkg == 'main' else '')
    return source + '    ' + prev + end, target + '    return ' + prev + end


class Models(unittest.TestCase):
    def test_closed_and_mutated_translations(self):
        with kernel(tuple(modules('ThorScalarDriver'))) as (lean, scratch):
            lean('tests/translation_scalar.lean')
            # The same five sections checked by the release proof audit.
            root = scratch.parent
            (root/'rust/src').mkdir(parents=True)
            main = (base.ROOT/'rust/src/main.rs').read_text()
            project = (base.ROOT/'rust/src/project.rs').read_text()
            (root/'rust/src/main.rs').write_text(main)
            for before,after in [(None,None),('library != o.flags','library == o.flags'),
                                 ('self.generated_file(&o.entry)?',
                                  'self.generated_relative(&o.entry)?.with_extension("odin")'),
                                 ('if live.contains','if !live.contains'),
                                 ('command.arg("-file")','command.arg("-test")')]:
                updated = project if before is None else project.replace(before,after)
                (root/'rust/src/project.rs').write_text(updated)
                scratch.write_text('import ThorScalarDriver\n'+scalar_driver(root))
                if before is None:
                    lean(str(scratch))
                else:
                    with self.assertRaisesRegex(RuntimeError,'(?s)decide.*is false'):
                        lean(str(scratch))
            (root/'rust/src/project.rs').write_text(project+project)
            with self.assertRaisesRegex(ValueError,'expected one scalar'):
                scalar_driver(root)
            # Independently load changed copies. Even valid Rust that prints
            # a different operand or accepts a stale source must fail review.
            impl = (base.ROOT/'rust/src/scalar.rs').read_text()
            for before,after in [('out.extend_from_slice(prev);','out.extend_from_slice(file.param);'),
                                 ('false) != raw','false) == raw'), ('input.get(7..)','input.get(8..)')]:
                self.assertIn(before,impl)
                (scratch.parent/'changed.rs').write_text(impl.replace(before,after,1))
                scratch.write_text('import ThorScalarRust\n'
                                   'set_option maxRecDepth 10000\n'
                                   'set_option maxHeartbeats 1000000\n'
                                   'example : (include_str "changed.rs").toList = '
                                   'ThorScalarRust.shipped.toList := by decide +kernel\n')
                with self.assertRaisesRegex(RuntimeError, '(?s)decide.*is false'):
                    lean(str(scratch))

    def test_native_grammar_and_failed_recognition(self):
        # Compile the shipped module directly for bulk positive and negative
        # cases. Test every one-byte deletion without executing a bad program.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root/'runner.rs'
            src.write_text('#[path = '+json.dumps(str(base.ROOT/'rust/src/scalar.rs'))+']\n'+r'''
mod scalar;
use std::io::{self, Read, Write};
fn main() {
    let mut data = Vec::new();
    io::stdin().read_to_end(&mut data).unwrap();
    let mut input = data.as_slice();
    let mut output = io::stdout().lock();
    while !input.is_empty() {
        let n = u32::from_le_bytes(input[..4].try_into().unwrap()) as usize;
        let result = scalar::translate(&input[5..5+n], input[4] != 0).unwrap_or_default();
        output.write_all(&(result.len() as u32).to_le_bytes()).unwrap();
        output.write_all(&result).unwrap();
        input = &input[5+n..];
    }
}
''')
            cases = []
            for size, pkg, op in itertools.product([1, 2, 7, 80], ['main','arith'], '*+-'):
                steps = [(f'item_{i}', str(i*7919), op) for i in range(size)]
                raw, odin = pair(steps, 'f_123', 'Argument', pkg)
                cases.append((raw.encode(),pkg!='main',odin.encode()))
            src0, _ = pair()
            raw = src0.encode()
            for i in range(len(raw)):
                # Some deletions inside the declaration name are valid!
                cut = raw[:i]+raw[i+1:]
                start = raw.index(b'quad')
                if start <= i < start+4:
                    sym = cut[start:start+3].decode()
                    cases.append((cut,False,pair(symbol=sym)[1].encode()))
                else:
                    cases.append((cut,False,b''))
            for invalid in ('', '0name', '_', 'fn', 'for', 'int', 'return', 'a.b', 'x', 'quad',
                            'or_panic', 'nil', 'true', 'context', 'héllo'):
                cases.append((pair([(invalid,'4','*')])[0].encode(),False,b''))
            for value in ('', '04', '-1', '1_000', '1.0', '0xff', '1e2', '1234567890'):
                cases.append((pair([('y',value,'*')])[0].encode(),False,b''))
            for bad in (raw+b'x', raw.replace(b'*', b'/'), raw.replace(b'* x', b'* y'),
                        raw.replace(b'    result\n',b'    other\n'), raw.replace(b'fn(',b'proc('),
                        raw.replace(b'int)',b'i32)'), raw.replace(b' :>',b' :='),
                        pair([('a','1','+'),('a','2','*')])[0].encode(), pair([])[0].encode(),
                        raw.replace(b'4',b'\xff'), raw.replace(b'\n',b'\r\n'),raw.replace(b'int',b'bool')):
                cases.append((bad,False,b''))
            cases += [(raw,True,b''),(pair(pkg='calc')[0].encode(),False,b'')]
            rng = random.Random(812)
            for n in range(256):
                cases.append((bytes([255])+rng.randbytes(n),bool(n%2),b''))
            data = b''.join(len(s).to_bytes(4,'little')+bytes([lib])+s for s,lib,_ in cases)
            expected = b''.join(len(o).to_bytes(4,'little')+o for _,_,o in cases)
            for flags in ([], ['-O','-C','debug-assertions=off']):
                exe = root/('runner'+EXE_SUFFIX)
                subprocess.run(['rustc','--edition=2021',*flags,src,'-o',exe],check=True,timeout=100)
                result = subprocess.run([exe],input=data,capture_output=True,check=True,timeout=45)
                self.assertEqual(expected,result.stdout)


class Native(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not base.using_prebuilt_compiler(base.RUST):
            subprocess.run(['python3','tools/build_compiler.py'],check=True,cwd=base.ROOT)

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.dir = self.work/'source'
        self.dir.mkdir()
        self.src = self.dir/'test.thor'
        self.out = self.work/'generated'
        self.cache = self.work/'cache'
        self.profile = self.work/'profile.json'
        self.bin = self.work/('prog'+EXE_SUFFIX)
        self.odin = shutil.which(os.environ.get('THOR_ODIN','odin'))

    def build(self, text, flags=(), *, direct=True, valid=True, extra=(), directory=False):
        if text is not None:
            self.src.write_bytes(text.encode())
        self.profile.unlink(missing_ok=True)
        result = subprocess.run([base.RUST,'build',self.dir if directory else self.src,*flags,
                                 '--cache-dir',self.cache,'--output-dir',self.out,'-out:'+str(self.bin),*extra],
                                cwd=self.work,text=True,capture_output=True,timeout=120,
                                env=dict(os.environ,THOR_ROOT=str(base.ROOT),THOR_PROFILE=str(self.profile)))
        self.assertEqual(result.returncode == 0, valid, result.stdout+result.stderr)
        data = json.loads(self.profile.read_bytes())['counters']
        self.assertEqual(data.get('emit.scalar_files',0),int(direct),result.stderr)
        if not valid:
            return result.stderr
        output = self.out/self.dir.name/self.src.with_suffix('.odin').name
        return output.read_bytes().decode()

    def test_plain_build_and_histories(self):
        for flags in MODES:
            raw, target = pair()
            first = self.build(raw, flags)
            self.assertEqual(first,target)
            subprocess.run([self.bin],check=True,timeout=10)
            # Replay a prior or interrupted output. Parser cache contents
            # and a stale output do not serve as evidence about this request.
            delivered = self.out/self.dir.name/'test.odin'
            delivered.write_bytes(target.replace('4 *','8 +').encode())
            changed = self.build(raw,flags)
            self.assertEqual(changed,target)
            other, want = pair([('alpha','999999999','-'),('beta','0','+'),('last','23','*')])
            different = self.build(other,flags)
            self.assertEqual(different,want)
            warm = self.build(other,flags)
            self.assertEqual(warm,want)
            fresh = self.build(raw,flags,extra=['--no-cache'])
            self.assertEqual(fresh,target)

    def test_size_boundary_and_o_modes(self):
        # Keep expression depth constant at either side of the byte bound.
        baseline = len(pair(symbol='f')[0])
        for size in (65535,65536,65537):
            raw,expected = pair(symbol='f'*(size-baseline+1))
            self.assertEqual(len(raw.encode()),size)
            text = self.build(raw,direct=size<=65536)
            if size <= 65536:
                self.assertEqual(text,expected)
            else:
                self.assertIn('return result',text)
        for option in ('-o:none','-o:size','-o:speed','-use-single-module'):
            raw,expected = pair(symbol='scale_2',param='n2')
            actual = self.build(raw,flags=['-file',option])
            self.assertEqual(actual,expected)

    def test_normal_checking_is_retained(self):
        raw,_ = pair()
        for bad in (raw.replace('4 * x','4 * missing'), raw.replace('    result\n','    x = 9\n    result\n'),
                    raw.replace('    result\n','    result = 2\n    result\n'),
                    raw.replace('4 * x','4 * \'z\' + nope'), raw.replace('    result\n','')):
            err = self.build(bad,valid=False,direct=False)
            self.assertIn(self.src.name,err)
        for code in (raw+'\n', raw.replace('fn(', 'proc(').replace('    result\n','    return result\n'),
                     raw.replace('4 * x','x * 4'),raw.replace('    result\n','    return result\n')):
            self.build(code,direct=False)
        self.build(raw,direct=False,directory=True)
        self.build(raw,direct=False,extra=['--source-maps'])
        self.build(raw,direct=False,extra=['-vet'])
        self.build(raw,direct=False,extra=['-debug','--track-allocations=off','--no-sanitize'])

    def test_policy_checking_observes_implicit_return(self):
        raw,_ = pair()
        for flags in MODES:
            for expr in ('result','1 + result','result < 0 ? -result : result','return result'):
                text = raw.replace('    result\n','    '+expr+'\n')
                self.build(text,flags,direct=False,extra=['-vet'])
            unused = raw.replace('    result\n','    dropped := 7\n    result\n')
            err = self.build(unused,flags,direct=False,valid=False,
                             extra=['-vet-unused-variables','-warnings-as-errors'])
            self.assertIn('dropped',err)
            self.assertIn('test.thor(4:',err)
            self.assertNotIn('Missing return',err)

    @unittest.skipIf(os.name == 'nt', 'backend observer uses a POSIX script')
    def test_handoff_with_unchanged_timestamps(self):
        monitor = Path(__file__).with_name('index_odin_observer.py').resolve()
        previous = None
        for i,flags in enumerate(MODES):
            for j,factor in enumerate(('4','4','5','4')):
                raw, want = pair([('result',factor,'*')])
                self.src.write_bytes(raw.encode())
                if previous is None:
                    previous = self.src.stat().st_mtime_ns
                os.utime(self.src,ns=(previous,previous))
                snap = self.work/f'invocation-{i}-{j}'
                with patch.dict(os.environ,THOR_INDEX_ODIN=self.odin,THOR_INDEX_SNAPSHOT=str(snap)):
                    image = self.build(None,flags,extra=['--odin',str(monitor)])
                args = json.loads((snap/'args.json').read_bytes())
                self.assertEqual(args[:3],['build',str(self.out/self.dir.name/'test.odin'),'-file'])
                manifest = json.loads((self.out/'thor-manifest.json').read_bytes())
                native = manifest['odin_flags']
                self.assertEqual(native[:len(flags)],flags)
                self.assertEqual(args[3:3+len(native)],native)
                self.assertEqual(manifest['generated'],['source/test.odin'])
                self.assertEqual((snap/'test.odin').read_bytes(),want.encode())
                self.assertEqual(image,want)

    def test_managed_directory_rules(self):
        self.out.mkdir()
        other = self.out/'unrelated'
        other.write_text('untouched')
        err = self.build(pair()[0],direct=False,valid=False)
        self.assertIn('not managed',err)
        self.assertEqual(other.read_text(),'untouched')
        (self.out/'thor-manifest.json').write_text('[')
        err = self.build(pair()[0],direct=False,valid=False)
        self.assertIn('invalid generated-output manifest',err)
        self.assertEqual(other.read_text(),'untouched')

    def test_case_only_rename_and_genuine_retirement(self):
        raw, expected = pair()
        for direct in (True,False):
            source = raw if direct else raw+'\n'
            self.build(source,direct=direct)
            old = self.src
            self.src = old.with_name('TEST.thor' if old.name == 'test.thor' else 'test.thor')
            old.rename(self.src)
            image = self.build(source,direct=direct)
            if direct:
                self.assertEqual(image,expected)
            names = list((self.out/self.dir.name).glob('*.odin'))
            self.assertEqual(len(names),1)
            # A folding filesystem may still expose the old spelling to
            # Odin. Both initial paths must preserve user-facing locations.
            bad = source.replace('    result\n','    result = 1\n    result\n')
            err = self.build(bad,direct=False,valid=False)
            self.assertIn(self.src.name+'(4:5)',err)
            self.assertIn("Cannot write immutable storage 'result'",err)
            self.assertIn('result = 1',err)
            self.assertNotIn('.odin(',err)
            self.assertNotIn('__thor_',err)
            self.src = old.with_name('renamed.thor')
            self.build(raw)
            self.assertEqual([f.name for f in (self.out/self.dir.name).glob('*.odin')],['renamed.odin'])
            self.src = old

    def test_object_library(self):
        steps = [('added','999999999','+'),('sub','1','-'),('product','37','*')]
        raw, target = pair(steps, 'compute', 'arg0', 'arithmetic')
        for flags in MODES:
            text = self.build(raw,['-build-mode:obj','-use-single-module','-no-entry-point',*flags])
            self.assertEqual(text,target)
            # Call the exact delivered procedure in a native Odin program.
            # Detect wraparound and swapped operands without assertions.
            program = self.work/'driver.odin'
            args = [-2**63,-2**63+1,-88,-1,0,1,19,2**63-1]
            code = 'package main\nimport "core:fmt"\nimport arith "generated/source"\n'
            code += 'main :: proc() {\n'+''.join(f'    fmt.println(arith.compute({a}))\n' for a in args)+'}\n'
            program.write_bytes(code.encode())
            got = subprocess.check_output([self.odin,'run',program,'-file',*flags],cwd=self.work,text=True,timeout=60)
            expected = [((1 - (999999999 + a)) * 37 + 2**63) % 2**64 - 2**63 for a in args]
            self.assertEqual([int(x) for x in got.splitlines()],expected)
