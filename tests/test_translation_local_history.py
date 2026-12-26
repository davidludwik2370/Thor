"""8.1g. Check real local declarations across parser, resolver and build histories."""
import hashlib
import json
import os
import subprocess
import unittest

from tests import test_rust_compiler as base, test_translation_local_native as native
from tests.cache_paths import entries
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import ALLOC, MODES, SUMMARY, TRACKER, program
from tools.check_vet_source import kernel


class Native(unittest.TestCase):
    setUpClass = classmethod(native.Native.setUpClass.__func__)
    setUp = native.Native.setUp
    invoke = native.Native.invoke
    observe = native.Native.observe

    def profile(self, command, flags=()):
        path = self.root/'profile.json'
        path.unlink(missing_ok=True)
        proc = self.invoke('rust', command, flags=flags, directory=True,
                           env={**os.environ, 'THOR_PROFILE': str(path)})
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        return proc.stdout, json.loads(path.read_bytes())['counters']

    def delivered(self, flags=()):
        # A failed or incomplete emission must never inherit yesterday's bytes.
        for old in (self.root/'rust').rglob('main.odin'):
            old.unlink()
        _, counts = self.profile('transpile', flags)
        file, = (self.root/'rust').rglob('main.odin')
        return file.read_bytes(), counts

    def packet(self, flags):
        text, counts = self.profile('ast', flags)
        unit, = (x for x in json.loads(text)['sources'] if x['path'].endswith('main.thor'))
        packet = self.root/'observed.json'
        packet.write_text(json.dumps(unit['frontend']), encoding='utf8')
        rows = subprocess.check_output([self.observer, '--locals', self.source, packet], timeout=60)
        return unit['frontend'], json.loads(rows), counts

    def test_history_replay(self):
        source = (base.ROOT/'tests/translation_local_history.lean').read_text(encoding='utf8')
        cases = [source]
        for case in native.declarations():
            with self.subTest(declaration=case[0], header=case[1]):
                check, evidence, text = self.observe(*case)
                source_bytes = self.source.read_bytes()
                expected = text.encode()
                direct = subprocess.check_output(
                    [self.observer, '--locals', self.source, self.root/'raw.json'], timeout=60)
                cold, symbols, cold_counts = self.packet(['--no-cache'])
                warm, reused, counts = self.packet([])
                self.assertEqual(cold_counts.get('parser.syntax_cache_hits', 0), 0)
                self.assertGreater(counts.get('parser.syntax_cache_hits', 0), 0)
                self.assertEqual(warm, cold)
                self.assertEqual(symbols, json.loads(direct))
                self.assertEqual(reused, symbols)
                for flags in (['--no-cache'], ['-thread-count:1'], ['-thread-count:2']):
                    result, counts = self.delivered(flags)
                    self.assertEqual(result, expected)
                    hits = counts.get('parser.syntax_cache_hits', 0)
                    self.assertEqual(hits > 0, '--no-cache' not in flags)
                self.assertEqual(self.source.read_bytes(), source_bytes)
                query = check.removeprefix('check ')
                cases.append(f'example (h : History) (w : Image) : replayFrom h w {query} {evidence} = true := by\n'
                             f'  rw [replayFresh]\n  decide +kernel')
        with kernel(tuple(modules('ThorLocalHistory'))) as (lean, script):
            lean('-R', 'tests', '-o', str(script.with_name('translation_local_native.olean')),
                 'tests/translation_local_native.lean')
            script.write_text('\n'.join(cases)+'\n', encoding='utf8')
            lean(str(script))

    def test_same_width_edit_overlay_and_recovery(self):
        code = 'package main\nmain :: proc() {\n    /* π */ x := 4\n    x += 1\n}\n'
        frozen = code.replace(':=', ':>')
        replacement = self.root/'draft.thor'
        overlay = self.root/'overlay.json'
        overlay.write_text(json.dumps({'Replace': {str(self.source): str(replacement)}}))
        self.source.write_bytes(code.encode())
        original, _ = self.delivered()
        replacement.write_bytes(frozen.encode())
        for disk, flags in [(code, ['--overlay', str(overlay)]), (frozen, []), (code, [])]:
            self.source.write_bytes(disk.encode())
            for mode in MODES:
                with self.subTest(disk=disk, mode=mode, overlay=bool(flags)):
                    if not flags and disk == code:
                        file, _ = self.delivered(mode)
                        self.assertEqual(file, original)
                        self.profile('build', mode)
                    else:
                        # Transpilation emits a deferred error token. The final
                        # compiler diagnoses it only in a selected branch.
                        why = []
                        outputs = []
                        for policy in ([], ['--no-cache'], []):
                            options = [*mode, *flags, *policy]
                            file, _ = self.delivered(options)
                            outputs.append(file)
                            p = self.invoke('rust', 'build', directory=True, flags=options)
                            self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
                            self.assertIn('(4:5)', p.stderr)
                            self.assertIn('immutable', p.stderr.lower())
                            why.append(p.stderr)
                        self.assertEqual(why, [why[0]] * 3)
                        self.assertNotEqual(original, outputs[0])
                        self.assertEqual(outputs, [outputs[0]] * 3)
                    self.assertEqual(self.source.read_bytes(), disk.encode())

    def test_raw_fallback_rebuilds_normalized_declarations(self):
        # Move between real serialized packets at the same pathname. Include
        # valid data for an earlier request, then an incomplete publication.
        for sep in (':=', ':>'):
            self.source.write_bytes(f'package main\nmain :: proc() {{ x {sep} 2; _ = x }}\n'.encode())
            expected, _ = self.delivered()
            rows = entries(self.root/'cache', 'syntax-*')
            current, = (p for p in rows if self.source.read_bytes() in p.read_bytes())
            record = current.read_bytes()
            offset = len(b'thor-syntax-2\0')
            fields = []
            for _ in range(3):
                size = int.from_bytes(record[offset:offset+8], 'little')
                offset += 8
                fields.append(record[offset:offset+size])
                offset += size
            _, context, source = fields
            self.assertEqual(source, self.source.read_bytes())
            key = hashlib.sha256(context + source).hexdigest()
            self.assertTrue(current.stem.endswith(key))
            bucket = hashlib.sha256(('parser-v2:' + key).encode()).hexdigest()[0]
            raw = self.root/'cache'/'store-v3'/bucket/('parser-v2-' + key + '.bin')
            raw.parent.mkdir(parents=True, exist_ok=True)
            worker = next(p for p in (base.ROOT/'.thor-cache').glob('frontend-*')
                          if p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest().encode()
                          == context[:64])
            packet = subprocess.check_output([worker, *json.loads(context[64:])],
                                             input=source, timeout=60).strip()
            body = b'thor-syntax-2\0'
            for field in (b'odin-frontend-raw-v2', context, source):
                body += len(field).to_bytes(8, 'little') + field
            body += packet
            sealed = body + hashlib.sha256(body).hexdigest().encode()
            if sep == ':=':
                prior, prior_raw = record, sealed
                continue
            for arena, fallback, raw_hit in [(prior, prior_raw, 0), (prior, sealed, 1),
                                             (record[:-1], sealed[:-1], 0)]:
                current.write_bytes(arena)
                raw.write_bytes(fallback)
                result, counts = self.delivered()
                self.assertEqual(result, expected)
                # SDK requests may also hit. Exactly one request (main)
                # must have used a different path.
                self.assertEqual(counts.get('parser.syntax_cache_hits', 0) + 1,
                                 counts['parser.source_requests'])
                self.assertEqual(counts.get('parser.cache_hits', 0), raw_hit)
                self.assertEqual(counts.get('parser.worker_requests', 0), 1 - raw_hit)
                warm, counts = self.delivered()
                self.assertEqual(warm, expected)
                self.assertEqual(counts['parser.syntax_cache_hits'], counts['parser.source_requests'])

    def test_guarded_write_across_alternating_flags(self):
        self.source.write_text('''package main
main :: proc() {
    x :> 7
    when #config(CHANGE,false) {
        x += 1
    }
    if x != 7 { panic("unexpected write") }
}
''', encoding='utf8')
        for mode in MODES:
            for selected in (False, True, True, False):
                flags = [*mode, '-define:CHANGE=' + str(selected).lower()]
                with self.subTest(flags=flags):
                    first = self.invoke('rust', 'build', directory=True, flags=flags)
                    fresh = self.invoke('rust', 'build', directory=True, flags=[*flags, '--no-cache'])
                    self.assertEqual((first.returncode, first.stderr), (fresh.returncode, fresh.stderr))
                    self.assertEqual(first.returncode, int(selected), first.stderr)
                    if selected:
                        self.assertIn('(5:9)', first.stderr)
                        self.assertIn("Cannot write immutable storage 'x'", first.stderr)

    def test_changed_dependency_and_configuration(self):
        self.source.write_text('''package main
import "core:fmt"
import "choice"
identity :: proc(x: $T) -> T { return x }
main :: proc() {
    first :> identity(choice.VALUE)
    next: int = int(first) + 2
    fmt.println(first, size_of(first), next)
}
''', encoding='utf8')
        lib = self.app/'choice'
        lib.mkdir()
        dep = lib/'choice.thor'
        definition = '''package choice
when #config(USE_SMALL,false) {
    VALUE :: i8(7)
} else when ODIN_DEBUG {
    VALUE :: i16(8)
} else {
    VALUE :: i32(9)
}
'''
        small = ['-define:USE_SMALL=true']
        for body, flags, expected in [
                (definition, [], '9 4 11'), (definition, ['-debug'], '8 2 10'),
                (definition, small, '7 1 9'), (definition.replace('i8(7)', 'i8(4)'), small, '4 1 6'),
                (definition, base.UNCHECKED, '9 4 11'), (definition, small, '7 1 9')]:
            with self.subTest(flags=flags, expected=expected):
                dep.write_text(body, encoding='utf8')
                for policy in ([], [], ['--no-cache']):
                    out, counts = self.profile('run', [*flags, *policy])
                    self.assertEqual(out.strip(), expected)
                    if not policy:
                        self.assertGreater(counts.get('resolver.context_reuses', 0), 0)

    def test_owner_cleanup_on_restored_and_uncached_programs(self):
        body = TRACKER + '''{
    _, left~, right~, _ :> mark(1), both(pick(alloc)), mark(3)
    if len(left) != 1 || len(right) != 2 { panic("wrong lengths") }
}
''' + SUMMARY
        self.source.write_text(program(body, ALLOC), encoding='utf8')
        for mode in MODES:
            for policy in (['--clear-cache'], [], ['--no-cache'], []):
                with self.subTest(flags=mode, policy=policy):
                    out, counts = self.profile('run', [*mode, *policy])
                    self.assertEqual(out.strip(), '123 2')
                    if not policy:
                        self.assertGreater(counts.get('parser.syntax_cache_hits', 0), 0)

    def test_compile_time_inputs_replace_and_restore(self):
        self.source.write_text('''package main
import "core:fmt"
read_value :: proc(n: int) -> int { return n + OFFSET }
main :: proc() {
    result :> #run read_value(4)
    fmt.println(result)
}
''', encoding='utf8')
        conf = self.app/'defaults.thor'
        for setting, flags, expect in [(1, [], '5'), (3, [], '7'), (3, ['-define:BASE=7'], '11'),
                                       (1, base.UNCHECKED, '5'), (1, [], '5')]:
            with self.subTest(flags=flags, setting=setting):
                conf.write_text(f'package main\nOFFSET :: #config(BASE,{setting})\n', encoding='utf8')
                first, _ = self.profile('run', flags)
                warm, counters = self.profile('run', flags)
                clean, _ = self.profile('run', ['--no-cache', *flags])
                self.assertEqual([x.strip() for x in (first, warm, clean)], [expect] * 3)
                self.assertGreater(counters.get('evaluation.request_hits', 0), 0)
