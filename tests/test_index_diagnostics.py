"""Index and extent diagnostics at Thor command boundaries (Stage 4.7)."""
import json
from pathlib import Path
import re
import unittest

from tests import test_rust_compiler as native
from verification.practical import composition_run


def program(body, declarations=''):
    return (f'package main\n{declarations}main :: proc() {{\n    /* café 🌊 */ {body}\n}}\n'
            .replace('\n', '\r\n'))


def location(text, fragment):
    """Both coordinate systems in the JSON protocol, computed from the input."""
    before, sep, after = text.partition(fragment)
    if not sep or fragment in after:
        raise ValueError(f'non-unique test span {fragment!r}')

    def pos(prefix):
        return (len(prefix.encode()), prefix.count('\n')+1,
                len(prefix.rsplit('\n', 1)[-1].encode('utf-16-le'))//2+1)

    start, line, col = pos(before)
    end, last, finish = pos(before+fragment)
    return dict(offset=start, line=line, column=col, end_offset=end, end_line=last, end_column=finish)


class IndexDiagnostics(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def command(self, action, *extra):
        flags = ['-thread-count:1', '-json-errors', *extra]
        if action == 'build':
            flags.append('-out:'+str(self.root/'result'))
        return self.invoke('rust', action, flags=flags, directory=True)

    def span(self, row, file, text, fragment):
        self.assertEqual(Path(row['pos']['file']).resolve(), file)
        expected = location(text, fragment)
        self.assertEqual({k: row['pos'][k] for k in expected}, expected, row)

    def reject(self, text, fragment, reason, *, file=None, at=None, commands=None):
        inputs = {p:p.read_bytes() for p in self.app.glob('*.thor')}
        for action in commands or ('check', 'build', 'run', 'vet', 'apply'):
            with self.subTest(action=action, fragment=fragment):
                result = self.command('vet', '--apply') if action == 'apply' else self.command(action)
                self.assertEqual(result.returncode, 1, result)
                after = {p:p.read_bytes() for p in self.app.glob('*.thor')}
                self.assertEqual(after, inputs)
                report = json.loads(result.stderr)
                self.assertEqual(report['error_count'], 1, report)
                errors = [e for e in report['errors'] if e['type'] == 'error']
                self.assertEqual(len(errors), 1, report)
                error = errors[0]
                self.assertIn(reason, error['msgs'][0])
                self.assertNotIn('__thor_', result.stderr)
                self.span(error, file or self.source, text, fragment)
                if at:
                    self.assertEqual(error['stage'], 'evaluation')
                    related, = error['related']
                    self.span(related, *at)

    def test_commands_preserve_the_original_error_and_apply_does_not_edit(self):
        # Native checking follows emission. Transpilation alone can succeed.
        for body, fragment, reason in [
            ('a := [1,2,3]; _ = a[1+2]', '1+2', 'out of bounds'),
            ('a := [1,2,3]; _ = a[-2-2]', '-2-2', 'Negative sequence index'),
            ('a := [1,2,3]; _ = a[2:0+1]', '0+1', 'Invalid slice indices'),
            ('a := [1,2,3]; i := 0; if a[i+missing] > 0 do return', 'missing', 'Undeclared name'),
            ('a := [1,2,3]; i := 0; a[i+1] += false', 'false', 'Cannot convert'),
            ('n := 2; a: [n+1]int; _ = a', 'n+1', 'Array count must be a constant'),
        ]:
            with self.subTest(body=body):
                text = program(body)
                self.source.write_bytes(text.encode())
                emitted = self.command('transpile')
                self.assertEqual(emitted.returncode, 0, emitted)
                self.reject(text, fragment, reason)

    def test_endpoint_selection_for_nested_and_multiline_slices(self):
        for expr, high, reason in [
            ('a[0:3][2:1+0]', '1+0', 'Invalid slice indices'),
            ('b[a[2: /* hi */ H+0][0]]', 'H+0', 'Invalid slice indices'),
            ('a[1+1:\n    /* 🌊 */ (1+0)]', '(1+0)', 'Invalid slice indices'),
            ('a[-1:0+1]', '0+1', 'The slice starts'),
            ('a[0:-2-2]', '-2-2', 'upper slice bound'),
            ('a[0:1+3]', '1+3', 'out of bounds'),
            ('a[false:2]', 'false', 'lower slice bound'),
            ('a[0:true]', 'true', 'upper slice bound'),
        ]:
            with self.subTest(expr=expr):
                text = program('a := [1,2,3]; b := a; _=b; _='+expr, 'H :: 1\n')
                self.source.write_bytes(text.encode())
                self.reject(text, high, reason, commands=('check',))
        text = program('a := [1,2,3]; _=a[2:1][2:0]')
        self.source.write_bytes(text.encode())
        result = self.command('check')
        self.assertEqual(result.returncode, 1)
        errors = json.loads(result.stderr)['errors']
        self.assertEqual([e['pos']['offset'] for e in errors],
                         [text.encode().index(b'2:'+digit)+2 for digit in (b'1', b'0')])

    def test_across_files_generic_instantiation_and_equal_width_recovery(self):
        helper = self.app/'sizes.thor'
        decl = 'package main\r\ngrow :: proc(a: [$N]$T)->int { /* 🌊 */ b: [N-3]T; return len(b) }\r\n'
        helper.write_bytes(decl.encode())
        main = program('a: [2]int; _ = grow(a)')
        self.source.write_bytes(main.encode())
        self.reject(decl, 'N-3', 'Invalid negative array count', file=helper)
        self.source.write_bytes(main.replace('[2]', '[3]').encode())
        for action in ('check', 'build', 'run', 'vet'):
            result = self.command(action)
            self.assertEqual(result.returncode, 0, result)
            self.assertEqual(json.loads(result.stderr)['error_count'], 0)
        helper.write_bytes(decl.replace('N-3', 'N-4').encode())
        self.reject(decl.replace('N-3', 'N-4'), 'N-4', 'Invalid negative', file=helper, commands=('check',))

    def test_required_evaluation_has_distinct_call_and_origin_ranges(self):
        helper = self.app/'read.thor'
        call = '#run item([2]int{11,13},1)'
        main = program('_ = '+call)
        self.source.write_bytes(main.encode())
        # At length Odin reports the final access. Beyond either end the
        # sequence helper reports the beginning of the normalized bound.
        for expr in ('i+1', 'i+2', 'i-4'):
            decl = 'package main\r\nitem :: proc(a:[$N]$T,i:int)->T { /* 🌊 */ return a['+expr+'] }\r\n'
            helper.write_bytes(decl.encode())
            self.reject(main, call, '#run execution failed', at=(helper, decl, expr),
                        commands=('transpile', 'check', 'build', 'run', 'vet'))
        helper.write_bytes(decl.replace('i-4', 'i-1').encode())
        result = self.command('run')
        self.assertEqual(result.returncode, 0, result)

    def test_checked_runtime_failure_is_not_a_compile_error(self):
        for expr, bound in [('a[i+2]', 'i+2'), ('a[i-6]', 'i-6'), ('a[0:i+2]', 'i+2')]:
            text = program('a := [1,2,3]; i:=2; _='+expr)
            self.source.write_bytes(text.encode())
            check = self.command('check')
            self.assertEqual(check.returncode, 0, check)
            for profile in ('checked', 'no-assert'):
                with self.subTest(expr=expr, profile=profile):
                    result = self.command('run', *composition_run.FLAGS[profile])
                    self.assertNotEqual(result.returncode, 0)
                    report, failure = result.stderr.split('\n', 1)
                    self.assertEqual(json.loads(report)['error_count'], 0)
                    # Odin omits caller locations from contextless panics with
                    # -disable-assert. The bounds check itself must still fire.
                    if profile == 'checked':
                        col = text.splitlines()[2].index(bound)+1
                        self.assertIn(f'main.thor(3:{col})', failure)
                    self.assertIn('Bounds check failed', failure)

    def test_native_final_bounds_failure_maps_to_original_operation(self):
        # A normalized index equal to length is a valid slice endpoint. The
        # final element access (or a reversed slice) traps in Odin itself.
        # Run passes the program's stderr through, so check the reported
        # source position against the debug map emitted alongside the binary.
        for body, fragment, message in [
            ('_=a[a[i+1]]', 'i+1', 'Bounds check failed'),
            ('a[i+1]=0', 'i+1', 'Bounds check failed'),
            ('a[i+1]+=1', 'i+1', 'Bounds check failed'),
            ('_=a[i+1:i-1]', 'a[i+1:i-1]', 'Invalid slice indices'),
        ]:
            with self.subTest(body=body):
                text = program('a := [1,2,3]; i:=2; '+body)
                self.source.write_bytes(text.encode())
                result = self.command('run', '-debug')
                self.assertNotEqual(result.returncode, 0)
                report, failure = result.stderr.split('\n', 1)
                self.assertEqual(json.loads(report)['error_count'], 0)
                self.assertIn(message, failure)
                self.assertIn('out of range', failure)
                pos = re.search(r'main\.odin\((\d+):(\d+)\)', failure)
                self.assertIsNotNone(pos, failure)
                line, column = map(int, pos.groups())
                file = self.root/'rust/input/main.odin'
                rows = file.read_bytes().splitlines(keepends=True)
                at = sum(map(len, rows[:line-1])) + len(rows[line-1].decode()[:column-1].encode())
                mapping = json.loads(file.with_suffix('.odin.map.json').read_bytes())
                origins = [(Path(p).resolve(), start, end) for a,b,p,start,end,_,_ in mapping['segments']
                           if a <= at < b]
                expected = location(text, fragment)
                self.assertEqual(origins, [(self.source, expected['offset'], expected['end_offset'])])

    def test_repaired_valid_program_runs_in_all_profiles(self):
        text = program('a := [11,13,17]; i:=1; j:=1; tail:=a[i+j:3]; '
                       'if len(tail)!=1 || tail[0]!=17 || a[i-j]!=11 { panic("wrong read") }')
        self.source.write_bytes(text.encode())
        for profile in composition_run.PROFILES:
            with self.subTest(profile=profile):
                result = self.command('run', *composition_run.FLAGS[profile])
                self.assertEqual(result.returncode, 0, result)
                self.assertEqual(json.loads(result.stderr)['error_count'], 0)
