"""Signed value reads through the production compiler and the hybrid proof."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import re
import struct
import subprocess
import unittest

from tests import test_rust_compiler as base
from tests.cache_paths import entries
from tools import translation_index, translation_input, verify_translation
from tools.translation_sites import Mismatch, Outside

LAST = 'package main\nlast :: proc(xs: []int) -> int { return xs[-1] }\nmain :: proc() {}\n'
PICK = 'package main\npick :: proc(xs, ys: []int, i: int) -> int { return ys[i] }\nmain :: proc() {}\n'
MODES = [[], ['-disable-assert'], base.UNCHECKED]

# The shorter, replacement header has a different last element. The write to
# the old storage must be visible even though the header itself was captured.
ORDER = '''package main
import "core:fmt"
base :: proc(xs: []int, log: ^int) -> []int {
    log^ = log^ * 10 + 1
    return xs
}
change :: proc(xs: ^[]int, other: []int, log: ^int) -> int {
    log^ = log^ * 10 + 2
    xs^[2] = 41
    xs^ = other
    return -1
}
main :: proc() {
    a := []int{3, 5, 8}
    b := []int{13}
    log := 0
    v := base(a, &log)[change(&a, b, &log)]
    fmt.println(v, a[0], log)
}
'''


class IndexPilot(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)

    def emitted(self, src):
        self.source.write_text(src)
        run = self.invoke('rust', command='transpile', directory=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        return (self.root/'rust/input/main.odin').read_text()

    def expect(self, source, output, flags=()):
        self.source.write_text(source)
        run = self.invoke('rust', directory=True, flags=flags)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.strip(), output)

    def test_snapshot(self):
        for flags in MODES:
            with self.subTest(flags=flags):
                self.expect(ORDER, '41 13 12', flags)

    def test_nested(self):
        # Generate fresh captures under a stack of other generated helpers.
        expr = 'i'
        for _ in range(6):
            expr = f'offsets[{expr}]'
        program = '''package main
import "core:fmt"
main :: proc() {
    offsets := []int{-2, -1, 0}
    data := []int{11, 22, 33}
    for i in -3..<3 {
        fmt.println(data[EXPR])
    }
}
'''.replace('EXPR', expr)
        for flags in MODES:
            with self.subTest(flags=flags):
                self.expect(program, '11\n22\n33\n11\n22\n33', flags)

    def test_all_positions(self):
        # Include non-zero starts, singleton views and the first negative
        # index. Compare against Python indexing for every admissible pair.
        program = '''package main
import "core:fmt"
get :: proc(xs: []int, i: int) -> int { return xs[i] }
main :: proc() {
    data := []int{2,3,5,7,11,13,17,19}
    for a in 0..<len(data) {
        for b in a+1..=len(data) {
            xs := data[a:b]
            for i in -len(xs)..<len(xs) { fmt.println(get(xs,i)) }
        }
    }
}
'''
        data = [2, 3, 5, 7, 11, 13, 17, 19]
        expected = '\n'.join(str(data[a:b][i]) for a in range(len(data))
                             for b in range(a+1, len(data)+1) for i in range(a-b, b-a))
        for flags in MODES:
            with self.subTest(flags=flags):
                self.expect(program, expected, flags)

    def test_signed_width(self):
        get = '''package main
import "core:fmt"
get :: proc(xs: []int, i: i128) -> int { return xs[i] }
main :: proc() { fmt.println(get([]int{7, 9}, INDEX)) }
'''
        for flags in MODES:
            with self.subTest(flags=flags):
                self.expect(get.replace('INDEX', 'i128(-2)'), '7', flags)
        # Each of the first two would select cell zero if narrowed to a
        # 64-bit machine index before normalization. Check the guard itself.
        for idx in ('i128(1) << 64', '-(i128(1) << 64)', 'min(i128)', 'max(i128)'):
            with self.subTest(idx=idx):
                self.source.write_text(get.replace('INDEX', idx))
                run = self.invoke('rust', directory=True, flags=['-disable-assert'])
                self.assertNotEqual(run.returncode, 0)
                self.assertIn('normalized sequence bound is out of range', run.stderr)

    def test_builtin_scope(self):
        # A user procedure named len must never choose the saved length.
        program = '''package main
import "core:fmt"
len :: proc(xs: []int) -> int { return 1 }
get :: proc(xs: []int, i: int) -> int { return xs[i] }
main :: proc() {
    xs := []int{2, 5, 11}
    fmt.println(get(xs, -1), len(xs))
}
'''
        for flags in MODES:
            with self.subTest(flags=flags):
                self.expect(program, '11 1', flags)

    def test_traps(self):
        # Dynamic bound prevents Odin constant diagnostics from masquerading
        # as successful runtime checks. Never run invalid unchecked reads.
        for xs, idx in [('', '-1'), ('', '0'), ('7, 9', '-3'), ('7, 9', '2'),
                        ('7, 9', 'min(int)'), ('7, 9', 'max(int)')]:
            with self.subTest(xs=xs, idx=idx):
                source = '''package main
import "core:fmt"
get :: proc(xs: []int, i: int) -> int { return xs[i] }
main :: proc() { fmt.println(get([]int{VALUES}, INDEX)) }
'''.replace('VALUES', xs).replace('INDEX', idx)
                self.source.write_text(source)
                run = self.invoke('rust', flags=['-disable-assert'], directory=True)
                self.assertNotEqual(run.returncode, 0)
                if idx in ('0', '2'):
                    self.assertRegex(run.stderr.lower(), r'bounds check failed: .* is out of range|index out of range|index out of bounds')
                else:
                    self.assertIn('normalized sequence bound is out of range', run.stderr)
                    produced = self.emitted(source)
                    self.assertIn('main.thor",3,51,"get"', produced)

    def test_call_and_layout(self):
        for param, space in [('xs', ' '), ('items', '\t'), ('longer_name', '  ')]:
            source = LAST.replace('xs', param).replace('return ', 'return'+space)
            source = source.replace('package main\n', 'package main\nimport "core:fmt"\n')
            source = source.replace('proc() {}', 'proc() { fmt.println(last([]int{3, 41})) }')
            self.expect(source, '41')

    def test_cache_identity(self):
        # All versions use the same paths, offsets, types and output name.
        for name in ['ys', 'ys', 'xs', 'xs', 'ys']:
            source = PICK.replace('ys[i]', name+'[i]')
            source = source.replace('package main\n', 'package main\nimport "core:fmt"\n')
            source = source.replace('proc() {}',
                                    'proc() { fmt.println(pick([]int{2}, []int{5}, -1)) }')
            self.expect(source, '2' if name == 'xs' else '5')

    def test_checked_mode(self):
        for mark, flag in [('', 'true'), ('#no_bounds_check ', 'false'), ('', 'true')]:
            output = self.emitted(LAST.replace('return xs', mark+'return xs'))
            self.assertIn('checked='+flag+')] ', output.replace('\n', ' '))
            self.assertEqual(output.count('.normalize('), 1)

    def test_shared_cache(self):
        # The output trees must be independent even on a simultaneous miss.
        # Follow with a request that changes one same-typed binding.
        def transpile(n):
            out = self.root / f'job-{n}'
            run = subprocess.run([base.RUST, 'transpile', self.app, '--output-dir', out,
                                  '--cache-dir', self.root/'shared'], capture_output=True,
                                 text=True, timeout=60)
            self.assertEqual(run.returncode, 0, run.stderr)
            return (out/'input/main.odin').read_bytes()

        previous = None
        for data in (PICK, PICK.replace('ys[i]', 'xs[i]')):
            self.source.write_text(data)
            with ThreadPoolExecutor(max_workers=3) as pool:
                images = list(pool.map(transpile, range(3)))
            reference = self.emitted(data).encode()
            self.assertEqual(images, [reference]*3)
            self.assertNotEqual(reference, previous)
            previous = reference

    def test_publication_retry(self):
        self.source.write_text(LAST)
        older = self.app/'older.thor'
        other = self.app/'other.thor'
        older.write_text('package main\nold_value :: 42\n')
        other.write_text('package main\nother_value :: 24\n')
        out = self.root/'retry'
        package = out/'input'

        def publish(*opts, success=True):
            run = subprocess.run([base.RUST, 'transpile', self.app, '--output-dir', out,
                                  '--cache-dir', self.root/'cache', *opts],
                                 cwd=self.root, capture_output=True, timeout=120)
            self.assertEqual(run.returncode == 0, success, run.stderr)
            if not success:
                self.assertIn(b'Cannot publish', run.stderr)
            return json.loads((out/'thor-manifest.json').read_bytes())['generated']

        original = publish()
        keep = package/'personal.txt'
        keep.write_text('preserve')
        older.unlink()
        target = package/'main.odin.map.json'
        target.unlink()
        target.mkdir()
        for opts in (['--certificate'], []):
            pending = publish(*opts, success=False)
            self.assertTrue(set(original) <= set(pending))
            self.assertEqual(len(pending), len(set(pending)))
            other.unlink(missing_ok=True)
        target.rmdir()
        older.write_text('package main\nold_value :: 100\n')
        final = publish()
        self.assertEqual(set(final), {name for name in original if '/other.' not in name})
        self.assertEqual(sorted(p.name for p in package.glob('*.odin*')),
                         sorted(Path(name).name for name in final))
        self.assertIn('100', (package/'older.odin').read_text())
        self.assertEqual(keep.read_text(), 'preserve')
        self.assertEqual(publish(), final)

    def test_dispatch(self):
        # Reject a bypass even if the general emitter currently spells the
        # same bytes. The proof pins both production kernels separately.
        src = (base.ROOT/'rust/src/access.rs').read_text()
        route = '''if index && !pointer && matches!(shape, Type::Slice(_)) {
                    if let Some(bound) = bounds[0] {
                        let len = this.native("len");
                        let body = index_read::slice_read(this, id, base, bound, &p, &module, &len)?;
                        return Ok(match this.transfer_tail(id) {
                            Some(ok) => Code::concat([body, ok]),
                            None => body,
                        });
                    }
                }'''
        self.assertEqual(src.count('index_read::slice_read('), 1)
        self.assertIn(route, src)

    def test_runtime_guard(self):
        src = (base.ROOT/'runtime/sequence/sequence.odin').read_text()
        body = src.split('normalize_signed ::', 1)[1].split('normalize_unsigned ::', 1)[0]
        body = ' '.join(re.sub(r'//[^\n]*', '', body).split())
        self.assertEqual(body.split('{ ', 1)[1],
            'value := i128(index) result := value < 0 ? i128(length)+value : value '
            'when !ODIN_NO_BOUNDS_CHECK { if checked && (result<0 || result>i128(length)) { '
            'runtime.panic_contextless("Bounds check failed: normalized sequence bound is out of range",location) '
            '} } return result }')

    def test_kernel(self):
        # Use the active source and independent output bytes, with no
        # compiler-supplied identities or witness controlling resolution.
        fixtures = [('last', LAST), ('left', PICK.replace('ys[i]', 'xs[i]')), ('right', PICK)]
        rows = ['import ThorIndexBridge', 'open ThorIndexBytes ThorIndexPlan ThorInput',
                'set_option maxRecDepth 32000', 'set_option maxHeartbeats 8000000']
        for name, src in fixtures:
            out = self.emitted(src)
            salt = hashlib.sha256(bytes(self.source)).hexdigest()[:12]
            path = re.search(r'(\{"(?:[^"\\]|\\.)*")', out)[1][1:]
            # The independent reader's project paths are unescaped ASCII.
            if not str(self.source).isascii() or '\\' in str(self.source) or '"' in str(self.source):
                self.skipTest('The pilot uses ASCII paths without quoting')
            self.assertEqual(json.loads(path), str(self.source))
            args = f'.{name} "{salt}" {path}'
            actual = json.dumps(out)
            rows.extend([
                f'example : raw .{name} = word {json.dumps(src)} := by decide +kernel',
                f'example : output {args} = word {actual} := by decide +kernel',
                f'example : imageAt {args} = some (word {actual}) := by decide +kernel',
            ])
            if name == 'right':
                for old, new in [('normalize(len(', 'normalize(1+len('),
                                 ('checked=true', 'checked=false'),
                                 ('(ys, i, type_of', '(xs, i, type_of'),
                                 ('bound_0 := ', 'bound_0 := -'),
                                 ('return (', 'return -(')]:
                    altered = out.replace(old, new)
                    self.assertNotEqual(altered, out)
                    rows.append(f'example : output {args} ≠ word {json.dumps(altered)} := by decide +kernel')
        # The changed producer proofs must reduce to inequivalence. A parser
        # error, timeout or missing lemma cannot make this regression pass.
        rows.extend([
            'example : handwritten ≠ printKernel { kernel with second := .base } := by decide +kernel',
            'example : handwritten ≠ printKernel { kernel with mode := .bound } := by decide +kernel',
            'example : production ≠ printBody ([Step.saveIndex, .saveBase, .load].flatMap emit) := by decide +kernel',
            'example : production ≠ printBody ([Step.saveBase, .saveBase, .saveIndex, .load].flatMap emit) := by decide +kernel',
        ])
        models = translation_input.EVALUATION_MODELS
        with verify_translation.kernel((*models[:models.index('ThorEvaluation')+1],
                                        'ThorIndexPlan', 'ThorIndex', 'ThorIndexBytes',
                                        'ThorIndexDecode', 'ThorIndexBridge')) as (lean, file):
            file.write_text('\n'.join(rows)+'\n')
            lean(str(file))


    def ast(self):
        result = subprocess.run([base.RUST, 'ast', self.app, '--no-cache'], cwd=self.root,
                                timeout=60, check=True, capture_output=True)
        return json.loads(result.stdout)

    def test_packet_and_maps(self):
        out = self.root/'saved'
        for src in (PICK, LAST):
            raw = src.encode()
            self.source.write_bytes(raw)
            ast = self.ast()
            subprocess.run([base.RUST, 'transpile', self.app, '--output-dir', out,
                            '--cache-dir', self.root/'cache', '--certificate'],
                           cwd=self.root, capture_output=True, timeout=60, check=True)

            def collect():
                return translation_index.observe(self.source, raw, ast, out, certificate=True)

            collect()
            node = next(n for n in ast['sources'][0]['frontend']['nodes'] if n['kind'] == 'Index')
            for key, value in [('type_assert_check', -1), ('type_assert_check', 1),
                               ('type_assert_check', False), ('field_tag', 'x'), ('struct_flags', 'packed'),
                               ('immutable', True), ('subtype_field', True), ('by_ptr', True),
                               ('future_policy', False), ('bounds_check', 0.5), ('bounds_check', True)]:
                changed = {**node, 'parent': -1, key: value}
                with self.subTest(key=key, value=value), self.assertRaises(
                        Mismatch if key == 'bounds_check' else Outside):
                    translation_index.wire_text([changed])
            parent = node['parent']
            node['parent'] = 0
            with self.assertRaisesRegex(Mismatch, 'Return'):
                collect()
            node['parent'] = parent
            path = out/'input/main.odin.map.json'
            saved = path.read_bytes()
            for change, error in [('sequence-bound', 'bound origin'), ('capture', 'capture regions'),
                                  ('expansion', 'expansion origin'), ('exact', 'exact source bytes')]:
                mapping = json.loads(saved)
                if change == 'sequence-bound':
                    bound = next(x for x in mapping['segments'] if x[5] == change)
                    bound[3:5] = node['roles']['expr']
                elif change == 'capture':
                    mapping['regions'][1][0] += 1
                elif change == 'expansion':
                    mapping['expansions'][0][-1] += 1
                else:
                    mapping['segments'][0][3] += 1
                path.write_text(json.dumps(mapping))
                with self.assertRaisesRegex(Mismatch, error):
                    collect()
            path.write_bytes(saved)
            evidence = out/'thor-certificate.json'
            doc = json.loads(evidence.read_bytes())
            step = next(row for row in doc['files'][0]['steps'] if row['rule'] == 'explicit')
            inputs = step['inputs']
            step['inputs'] = [node['roles']['index']]
            evidence.write_text(json.dumps(doc))
            with self.assertRaisesRegex(Mismatch, 'return step spans'):
                collect()
            step['inputs'] = inputs
            evidence.write_text(json.dumps(doc))
            extra = out/'input/old.odin'
            extra.write_text('package main\n')
            with self.assertRaisesRegex(Mismatch, 'unexpected project source'):
                collect()
            extra.unlink()
            manifest = out/'thor-manifest.json'
            data = json.loads(manifest.read_bytes())
            data['odin_flags'].append('-no-bounds-check')
            manifest.write_text(json.dumps(data))
            with self.assertRaisesRegex(Mismatch, 'unexpected compiler flag'):
                collect()
            data['odin_flags'].pop()
            manifest.write_text(json.dumps(data))
            collect()

        # Valid Thor, outside the contiguous-digit grammar. A refusal
        # must not be reported as an incorrect translation.
        for literal in ('- 17', '-1234567890'):
            raw = LAST.replace('-1', literal).encode()
            self.source.write_bytes(raw)
            ast = self.ast()
            with self.assertRaisesRegex(Outside, 'contiguous negative decimal'):
                translation_index.projection(self.source, raw, ast)

    def production_runs(self):
        # Record the exact bytes at Odin invocation time, then run real Odin.
        # The subprocess may also be asked to build the parser itself.
        actual = shutil.which(os.environ.get('THOR_ODIN', 'odin'))
        self.assertIsNotNone(actual)
        # A stable observer path lets repeated tests reuse the bounded
        # frontend cache. Snapshot files belong to this test alone.
        monitor = Path(__file__).with_name('index_odin_observer.py').resolve()
        profile = self.root/'compiler.json'
        wrapper = ['--odin', str(monitor)]
        cache = self.root/'shared'
        seen = {}
        cases = [LAST, PICK.replace('ys[i]', 'xs[i]'), PICK,
                 LAST.replace('xs', 'values').replace('[-1]', '[-17]').replace('return ', 'return   '),
                 PICK.replace('xs', 'before').replace('ys', 'after').replace('i:', 'offset:')
                     .replace('[i]', '[offset]'),
                 PICK.replace('xs, ys: []int, i: int', 'i, j: int, a, b, c: []int, d: []int')
                     .replace('ys[i]', 'c[j]'), PICK]
        for i, src in enumerate(cases):
            raw = src.encode()
            self.source.write_bytes(raw)
            ast = self.ast()
            routes = [('transpile', []), ('transpile', ['--certificate']),
                      ('build', []), ('run', []),
                      ('transpile', ['--no-cache'])]
            for j, (command, opts) in enumerate(routes):
                root = self.root/f'output-{j}'
                backend = self.root/f'backend-{i}-{j}' if command in ('build', 'run') else None
                profile.unlink(missing_ok=True)
                run = subprocess.run([base.RUST, command, self.app, '--output-dir', root,
                                      '--cache-dir', cache, *([] if '--no-cache' in opts else wrapper), *opts],
                                     cwd=self.root, capture_output=True, timeout=120,
                                     env=dict(os.environ, THOR_PROFILE=str(profile), THOR_INDEX_ODIN=actual,
                                              THOR_INDEX_SNAPSHOT=str(backend)))
                self.assertEqual(run.returncode, 0, run.stderr)
                counters = json.loads(profile.read_bytes())['counters']
                hits = sum(counters.get(key, 0) for key in ('parser.syntax_cache_hits', 'parser.cache_hits'))
                self.assertEqual(hits, int('--no-cache' not in opts and (j > 0 or raw in seen)),
                                 (i, j, counters))
                record = translation_index.observe(self.source, raw, ast, root,
                                                   certificate='--certificate' in opts, backend=backend)
                reference = seen.setdefault(raw, record)
                self.assertEqual(record, reference)
                if i == 0 and command == 'build':
                    for name in ('main.odin', 'sequence.odin'):
                        observed = backend/name
                        data = observed.read_bytes()
                        observed.write_bytes(data + b' ')
                        with self.assertRaisesRegex(Mismatch, 'backend bytes'):
                            translation_index.observe(self.source, raw, ast, root, backend=backend)
                        observed.write_bytes(data)
        return list(seen.values())

    def cached_tables(self):
        """Read actual records. Lean computes and checks each table boundary."""
        payloads, contexts = {}, {}
        for path in entries(self.root/'shared', 'syntax-*'):
            record = path.read_bytes()
            body, checksum = record[:-64], record[-64:]
            self.assertEqual(hashlib.sha256(body).hexdigest().encode(), checksum)
            magic = b'thor-syntax-2\0'
            self.assertTrue(body.startswith(magic))
            rest = body[len(magic):]
            fields = []
            for _ in range(3):
                size = int.from_bytes(rest[:8], 'little')
                self.assertGreaterEqual(len(rest), size+8)
                fields.append(rest[8:8+size])
                rest = rest[8+size:]
            schema, context, src = fields
            key = hashlib.sha256(context+src).hexdigest()
            self.assertEqual(path.name, f'syntax-{schema.decode()}-{key}.bin')
            contexts[src] = context
            payloads[src] = rest
        return payloads, contexts

    def native_replay(self, records, contexts, rows):
        """Check actual standalone and worker responses before AST normalization."""
        fingerprints = {ctx[:64] for ctx in contexts.values()}
        self.assertEqual(len(fingerprints), 1)
        parser = next(p for p in (base.ROOT/'.thor-cache').glob('frontend-*')
                      if p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest().encode() in fingerprints)
        argv = [json.loads(contexts[r.raw][64:]) for r in records]
        requests = bytearray()
        for args, r in zip(argv, records):
            data = b'\0'.join(os.fsencode(a) for a in args)
            requests += struct.pack('<QQ', len(data), len(r.raw)) + data + r.raw
        output = subprocess.check_output([parser, '--worker-v1'], input=requests, timeout=60)
        subprocess.run(['cargo', 'build', '--quiet', '--locked', '--release', '--offline',
                        '--manifest-path', base.ROOT/'rust/Cargo.toml', '--example', 'index_observer'],
                       cwd=base.ROOT, check=True, timeout=600)
        observer = base.rust_binary('index_observer', example=True)
        proofs = []
        before = self.source.read_bytes()
        try:
            for i, (args, record) in enumerate(zip(argv, records)):
                self.source.write_bytes(record.raw)
                size, status = struct.unpack_from('<QQ', output)
                frame, output = output[:16+size], output[16+size:]
                self.assertEqual((len(frame), status), (16+size, 0))
                single = subprocess.check_output([parser, *args], input=record.raw, timeout=60)
                self.assertEqual(json.loads(single), json.loads(frame[16:]))
                for packet, worker in ((single, False), (frame, True)):
                    payload = packet[16:] if worker else packet
                    # Keep the native order of roles and lists, including
                    # absent roles. Do not serialize a normalized JSON tree.
                    text = f'word {json.dumps(payload.decode("ascii"))}'
                    if worker:
                        text = f'({list(packet[:16])} ++ {text})'
                        expression = f'(ThorIndexProtocol.unframe {text}).bind ThorIndexProtocol.read'
                    else:
                        expression = f'ThorIndexProtocol.read ({text})'
                    src = json.dumps(record.raw.decode())
                    proofs.append('import ThorIndexProtocol\nopen ThorInput\n'
                                  'set_option maxRecDepth 90000\nset_option maxHeartbeats 16000000\n'
                                  f'example : {expression} = ThorIndexExternal.frontend (word {src}) '
                                  ':= by decide +kernel\n')
                packet_path = self.root/'response.json'
                packet_path.write_bytes(frame[16:])
                observed = json.loads(subprocess.check_output([observer, self.source, packet_path],
                                                              timeout=60))
                self.assertEqual(observed['text'].encode(), record.out)
                self.assertEqual(observed['second'], observed['first'][::-1])
                (b, tag, base_symbol, value), (j, key_type, key_symbol, const) = observed['first']
                self.assertEqual((tag, value), ('slice', None))
                self.assertEqual(key_type, 'int' if key_symbol else 'literal')

                def symbol(parts, ty):
                    scope, field, name_id, ordinal, annotation, param, name = parts
                    self.assertIs(param, True)
                    return (f'⟨{scope},{field},{name_id},{ordinal},{annotation},'
                            f'word {json.dumps(name)},.{ty}⟩')

                base_decl = symbol(base_symbol, 'slice')
                key_decl = 'some ' + symbol(key_symbol, 'int') if key_symbol else 'none'
                literal = f'some ({const})' if const is not None else 'none'
                # Check admission without using the compiler's output or an expected site.
                # Each independent kernel invocation releases its elaboration data.
                proofs.append('import ThorIndexGeneral\nopen ThorInput\n'
                              'set_option maxRecDepth 90000\nset_option maxHeartbeats 24000000\n'
                              f'example : ThorIndexGeneral.admit (word {src}) = true := by decide +kernel\n')
                rows.extend([
                    f'namespace Run{i}',
                    'open ThorIndexResolve',
                    'set_option synthInstance.maxSize 1024',
                    'example : ThorIndexExternal.projected src = some wire := by decide +kernel',
                    'def resolved := resolveIndex src (ThorIndexArena.snapshot wire)',
                    'example : resolved.map Resolution.site = ThorIndexSource.project src '
                    ':= by decide +kernel',
                    'example : resolved.map (fun r => (r.indexId,r.baseId,r.keyId,r.base,r.key,r.constant))'
                    f' = some ({observed["index"]},{b},{j},{base_decl},{key_decl},{literal}) '
                    ':= by decide +kernel',
                    f'end Run{i}',
                ])
        finally:
            self.source.write_bytes(before)
        self.assertEqual(output, b'')
        return proofs

    def live_branches(self):
        """Match the whole active branch against Lean, deriving captures from source."""
        cases = [
            ('span', 'xs: []int, i, j: int', '-> []int', 'return xs[i:j]', '.header', '(.view true true)'),
            ('low', 'xs: []int, i: int', '-> []int', 'return xs[i:]', '.header', '(.view true false)'),
            ('high', 'xs: []int, i: int', '-> []int', 'return xs[:i]', '.header', '(.view false true)'),
            ('pick', 'xs: []int, i: int', '-> int', 'return xs[i]', '.header', '.read'),
            ('put', 'xs: []int, i: int', '', 'xs[i] = 1', '.header', '.address'),
            ('addr', 'xs: []int, i: int', '-> ^int', 'return &xs[i]', '.header', '.address'),
            ('arr', 'xs: [3]int, i: int', '-> int', 'return xs[i]', '.reuse', '.read'),
            ('fixed', '', '', 'xs := [3]int{}; i := -1; xs[i] = 1', '.reference', '.address'),
            ('bytes', 'xs: string, i: int', '-> u8', 'return xs[i]', '.header', '.read'),
            ('dyn_read', 'xs: [dynamic]int, i: int', '-> int', 'return xs[i]', '.header', '.read'),
        ]
        pre = '__thor_' + hashlib.sha256(str(self.source).encode()).hexdigest()[:12] + '_'
        rows = ['namespace Branches', 'open ThorIndexRendering']
        for checked in (True, False):
            marker = '' if checked else '#no_bounds_check '
            lines = []
            for name, params, result, stmt, _, _ in cases:
                # Keep the local directive on the assignment, after its declarations.
                setup, sep, action = stmt.rpartition('; ')
                lines.append(f'{name} :: proc({params}) {result} {{ {setup}{sep}{marker}{action} }}\n')
            raw = 'package main\n' + ''.join(lines) + 'main :: proc() {}\n'
            output = self.emitted(raw)
            for line_no, (line, (name, _, _, stmt, storage, kind)) in enumerate(zip(lines, cases), 2):
                start = raw.index(line) + line.index('xs[')
                stem = f'{pre}access_{start}_'
                helper = 'address' if kind == '.address' else 'access'
                end = raw.index(']', start) + 1
                head = f'\n{pre}{helper}_{start}_{end} :: proc'
                self.assertEqual(output.count(head), 1, name)
                body = output.split(head)[1].split('\n', 1)[1].split('\n}', 1)[0]
                if kind == '.address' and storage == '.header':
                    # A rejected array arm is dead for a statically known slice.
                    guard = rf'when false {{ return {pre}expression_error_{start}_\d+_end}} else {{(.+)}}'
                    matched = re.fullmatch(guard, body, re.DOTALL)
                    self.assertIsNotNone(matched, body)
                    body = matched.group(1)

                def capture(k):
                    return f'({pre}capture_{k}{"^" if name == "fixed" else ""})'

                def location(token):
                    column = line.index(token, line.index('xs[')) + 1
                    return f'{{"{self.source}",{line_no},{column},"{name}"}}'

                hi = capture(2) if name == 'span' else capture(1) if name == 'high' else ''
                low = '' if name == 'high' else capture(1)
                loc0 = location('i') if low else ''
                loc1 = location('j' if name == 'span' else 'i') if hi else ''
                fields = [stem, pre+'sequence', 'len', loc0, checked, capture(0), low]
                args = '⟨' + ','.join(map(json.dumps, fields)) + '⟩'
                grammar = f'grammar {args} {json.dumps(hi)} {json.dumps(loc1)} {storage} {kind}'
                rows.append(f'example : {json.dumps(body)} = {grammar} := by decide +kernel')
                if name == 'span':
                    a, b, c, d = body.splitlines()
                    for change in ('\n'.join([a, c, b, d]), '\n'.join([a, b, b, c, d]),
                                   '\n'.join([a, c, d]), body.replace('bound_1', 'bound_0'),
                                   body.replace(loc1, loc0), body.replace('checked=true', 'checked=false')
                                   if checked else body.replace('checked=false', 'checked=true')):
                        rows.append(f'example : {json.dumps(change)} ≠ {grammar} := by decide +kernel')
                if name == 'put':
                    rows.append(f'example : {json.dumps(body.replace("return &", "return "))} '
                                f'≠ {grammar} := by decide +kernel')
        return rows + ['end Branches']

    @unittest.skipIf(os.name == 'nt', 'backend observer uses a POSIX script')
    def test_production_handoff(self):
        records = self.production_runs()
        payloads, contexts = self.cached_tables()
        rows = ['open ThorIndexFrontend ThorIndexDispatch ThorIndexProduction',
                'set_option maxRecDepth 60000', 'set_option maxHeartbeats 12000000']
        # Also vary parameter groups, declaration order, identifier lengths, salt inputs,
        # whitespace and the number of digits in a negative bound.
        for n, record in enumerate(records):
            rows.append(f'example : ThorIndexRows.buildRows Run{n}.src = some Run{n}.wire '
                        ':= by decide +kernel')
        # Instantiate the path-parametric theorem with the three actual
        # frontend packets. A valid model result must always be accepted
        # and a valid observation must be exactly that result.
        for n, case in enumerate(('last', 'left', 'right')):
            rows.extend([
                f'namespace Run{n}',
                'open ThorIndexSource ThorIndexBytes',
                f'example : wire = ThorIndexRows.rows .{case} := by decide +kernel',
                # The submitted prefix must be exactly the generated bytes,
                # including intern IDs, linked roles, fields and list order.
                f'def tableBytes : Bytes := {list(payloads[records[n].raw][:701 if n == 0 else 727])}',
                'theorem codec : ThorIndexArena.write wire = tableBytes := by decide +kernel',
                'example : ThorIndexArena.read tableBytes = some (ThorIndexArena.snapshot wire) '
                ':= by decide +kernel',
                'example : ThorIndexArena.packetOf tableBytes = some packet := by decide +kernel',
                'example (cfg : ThorIndexProduction.Options) (f : ThorEvaluation.Calls) '
                '(k : Int → ThorIndex.Work Nat) : produce cfg ThorIndexRows.buildRows src salt path = some dst '
                f':= by obtain ⟨out,_,got,eq,_⟩ := closed cfg .{case} salt path '
                'f k; '
                'rw [eq] at got; exact got.trans (by decide +kernel)',
                'theorem admissible : ImageInputs (word salt) (word path) := by '
                'unfold ImageInputs; decide +kernel',
                f'example : packet = ThorIndexRoute.packet .{case} ∧ '
                f'received = packageFile filename (layout (raw .{case}) '
                f'(expected .{case}) salt path) := '
                f'(exact_pair .{case} salt path filename packet received admissible).mp delivered',
                f'example : options (packageFile filename (output .{case} salt path)) = true := by '
                f'rw [← same_image]; exact (all_paths .{case} salt path filename _ admissible).mpr rfl',
                f'end Run{n}',
            ])
        # Check the reader directly so a mismatch with an existing file
        # cannot explain rejection of an inadmissible salt or path.
        rows.append('open Run2')
        rows.append('def good : Context := ⟨.slice,.formalInt,1,1,true,false,false,false,'
                    'false,false,false,false⟩')
        rows.append('example : context src wire (normalize wire) packet = some good := by decide +kernel')
        for update in ('addressedAssertion := true', 'typeOperand := true', 'native := true',
                       'storage := .map', 'storage := .pointer', 'storage := .scalar', 'results := 2',
                       'key := .untypedComposite', 'migrated := true', 'key := .fixed 0',
                       'key := .fixed 2', 'key := .nonnegativeRange', 'key := .unsigned',
                       'key := .enumeration', 'storage := .fixedArray, byRefRow := true',
                       'storage := .literalString', 'constant := true', 'index := false', 'writing := true'):
            rows.append('example : choose {good with ' + update +
                        '} (some 1) = none := by decide +kernel')
        for salt, path in [('"abc"', 'path'), ('"abcdeX012345"', 'path'),
                           ('salt', '""'), ('salt', '"a\\\"b"'), ('salt', '"a\\\\b"')]:
            rows.append(f'example : ThorIndexBytes.imageAt .right {salt} {path} = none := by decide +kernel')
        # False premises must evaluate to false, not merely fail to compile.
        # Run1 and Run2 differ by a single, equally typed slice choice.
        rows.extend([
            'example : parse src Run1.wire = none := by decide +kernel',
            'example : parse src (wire.modify 20 (fun r => {r with parent := some 18})) = none '
            ':= by decide +kernel',
            'example : warm src wire ((normalize wire).modify 19 (fun l => '
            '{l with roles := [("expr",8),("index",21)]})) = none := by decide +kernel',
            'example : prefer (· == 8) [5,8,9] = some 8 := by decide +kernel',
            'example : prefer (· == 7) [5,8,9] = some 5 := by decide +kernel',
            'example : ThorIndexArena.read (tableBytes.dropLast) = none := by decide +kernel',
            'example : ThorIndexArena.read (tableBytes ++ [0]) = none := by decide +kernel',
            'example : ThorIndexArena.read (tableBytes.set 1 0) = none := by decide +kernel',
            'example : ThorIndexArena.read (List.replicate 10 128) = none := by decide +kernel',
            'example : issue src (ThorIndexArena.snapshot Run1.wire) = none := by decide +kernel',
            'example : choose good (some 1) = some 1 := by decide +kernel',
            'example : choose {good with key := .fixed (-1)} (some 1) = some 1 := by decide +kernel',
            'example : choose good (none : Option Nat) = none := by decide +kernel',
            'example : render order ≠ render order.reverse := by decide +kernel',
            # The spelling and resolved slot both agree when the use is
            # relocated to its declaration. The occurrence must agree too.
            'def stale : ThorIndexRoute.Packet := {packet with base := (30,32)}',
            'example : ThorIndexRoute.route src stale = ThorIndexSource.project src := by decide +kernel',
            'example : ThorIndexRoute.extract src stale = none := by decide +kernel',
            'example : accepts src stale salt path filename received = false := by decide +kernel',
            'def interpret := ThorIndexOdin.readFile src (ThorIndexSource.expected .right) salt path',
            'example : ThorIndexRoute.inherited [0,1,0,-1] (-1) = 1 := by decide +kernel',
            'example : ThorIndexRoute.inherited [0,0,0,0] (-1) = -1 := by decide +kernel',
            'example : interpret dst = some (ThorIndexBytes.term .right) := by decide +kernel',
            'example : interpret Run1.dst = some (ThorIndexBytes.term .left) := by decide +kernel',
            'example : ThorIndexRoute.dispatchSource [.index,.slice] ≠ ThorIndexRoute.dispatchSource '
            'ThorIndexRoute.decision := by decide +kernel',
            'example : options (packageFile filename Run1.dst) = false := by decide +kernel',
            'example : options (packageFile (word "wrong.odin") dst) = false := by decide +kernel',
            'example : options {packageFile filename dst with checked := false} = false := by decide +kernel',
            'example : options {packageFile filename dst with runtimeDecl := ""} = false := by decide +kernel',
            'example : options {packageFile filename dst with files := []} = false := by decide +kernel',
            'example : options (packageFile filename (dst ++ [10])) = false := by decide +kernel',
        ])
        for old, new in [(b'checked=true', b'checked=false'), (b'.element(ys)', b'.element(xs)'),
                         (b'ys, i, type_of', b'ys, x, type_of'), (b'normalize(len(', b'normalize(cap('),
                         (b'capture_0)', b'capture_1)'), (b'sequence.element(', b'sequence.changed(')]:
            altered = records[2].out.replace(old, new)
            self.assertNotEqual(altered, records[2].out)
            rows.append(f'example : interpret (word {json.dumps(altered.decode())}) = none := by decide +kernel')
        for update in ('modes := [0,-1,0,0]', 'typeMode := -1', 'negative := true',
                       'base := packet.bound', 'bound := packet.base', 'decls := packet.decls.reverse',
                       'brace := packet.brace + 1', 'value := packet.base', 'modes := [0,1,0,0]',
                       'decls := [((26,28),.slice),((65,67),.slice),((41,42),.int)]'):
            rows.append('example : ThorIndexRoute.extract src {packet with ' + update +
                        '} ≠ ThorIndexSource.project src := by decide +kernel')
        # Deterministically vary the model response for the same input. Neither the
        # protocol nor the cache relies on iteration order within a map.
        for idx in (0, 2):
            rows.extend([
                f'namespace Reorder{idx}',
                'set_option maxRecDepth 90000', 'set_option maxHeartbeats 16000000',
                'open ThorIndexExternal ThorIndexProtocol',
                'def reverseKeys (x : ThorIndexFrontend.Row) : ThorIndexFrontend.Row :=',
                '  {x with wire := ⟨x.wire.roles.reverse,x.wire.groups.reverse⟩}',
                f'def original := ThorIndexExternal.frontend Run{idx}.src',
                'def reordered := original.map fun x => {x with nodes := x.nodes.map reverseKeys}',
                'example : (reordered.map encode) ≠ (original.map encode) := by decide +kernel',
                'example : (reordered.map encode).bind ThorIndexProtocol.read = original '
                ':= by decide +kernel',
                f'end Reorder{idx}',
            ])
        # Isolate framing and per-row faults. A malformed packet must
        # fail even when a later resolver would choose the expected slot.
        rows.extend([
            'namespace Adversarial',
            'open ThorIndexProtocol ThorIndexResolve ThorIndexState',
            'example : unframe [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = none := by decide +kernel',
            'example : unframe (frame 1 [42]) = none := by decide +kernel',
            'example : unframe (frame 0 [42] ++ [42]) = none := by decide +kernel',
            'example : attributes optionalInterval (word "{\\"k\\":[0,1],\\"k\\":[-1,-1]}") = none '
            ':= by decide +kernel',
            'example : attributes optionalInterval (word "{\\"b\\":[1,2],\\"a\\":[-1,-1]}") = '
            'some ([("a",none),("b",some (1,2))],[]) := by decide +kernel',
            'example : optionalInterval (word "[-1,0]") = none := by decide +kernel',
            'example : intervalBytes (word "[7,6]") = none := by decide +kernel',
            'example : number (word "01") = none := by decide +kernel',
            'def original := ThorIndexArena.snapshot Run2.wire',
            'def wrongOwner := original.modify 8 (fun n => {n with parent := some 11})',
            'example : resolveIndex Run2.src wrongOwner = none := by decide +kernel',
            'def wrongUse := original.modify 20 (fun n => {n with ident := "xs"})',
            'example : resolveIndex Run2.src wrongUse = none := by decide +kernel',
            'def xs : Symbol := ⟨3,6,7,0,9,word "xs",.slice⟩',
            'def ys : Symbol := ⟨3,6,8,1,9,word "ys",.slice⟩',
            'def inner : Symbol := {xs with scope := 17, ident := 18}',
            'example : search [(xs,0),(inner,1)] (word "xs") [17,3] = some (inner,1) := by decide +kernel',
            'example : search [(inner,1)] (word "xs") [3,0] = none := by decide +kernel',
            'example : unique [ys,xs,ys] = [(8,word "ys"),(7,word "xs")] := by decide +kernel',
            'example : key (shape .right) "a" ≠ key (shape .right) "b" := by decide +kernel',
            'example : key (shape .right) "a" ≠ key {(shape .right) with block := 0} "a" '
            ':= by decide +kernel',
            'example : assembleFile Run2.src (shape .right) "a" '
            '(reserve empty (shape .right) "a") = none := by decide +kernel',
            'end Adversarial',
        ])

        replies = self.native_replay(records, contexts, rows)
        rows.extend(self.live_branches())
        # A malformed or differently typed key cannot produce an admission proof.
        for rejected in (PICK.replace('ys[i]', 'ys[xs]'), PICK.replace('ys[i]', 'ys[z]'),
                         PICK.replace('xs, ys', 'ys, ys'), LAST.replace('-1', '-0')):
            rows.append(f'example : ThorIndexGeneral.admit (word {json.dumps(rejected)}) = false '
                        ':= by decide +kernel')
        translation_index.check(records, regressions=rows, replies=replies)
