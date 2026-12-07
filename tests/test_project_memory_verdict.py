"""Closed-executable vet decisions. All unsafe fixtures are only checked."""
import json
import unittest
import platform
from pathlib import Path
import subprocess
from tests import test_rust_compiler as base


def ends_at(event, name):
    return bool(event['pos']) and event['pos']['file'].endswith(name)


class ProjectMemoryVerdictTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def check(self, body, verdict, *, declarations='', flags=(), files=None):
        self.source.write_text(f'package main\n{declarations}\nmain :: proc() {{\n{body}\n}}\n')
        for name, contents in (files or {}).items():
            path = self.app / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(contents)
        run = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified', '-json-errors', *flags], directory=bool(files))
        self.assertEqual(run.returncode, {'safe': 0, 'undetermined': 0, 'unsafe': 3}[verdict], run.stderr)
        packet = json.loads(run.stderr)
        self.assertEqual(packet['memory_safety']['verdict'], verdict)
        return packet['memory_safety']

    def test_empty_checked_and_unchecked_release_policy(self):
        for flags in [(), ('-disable-assert',)]:
            with self.subTest(flags=flags):
                self.check('', 'safe', flags=flags)
        report = self.check('', 'undetermined', flags=[flag for flag in base.UNCHECKED if not flag.startswith('-o:')])
        self.assertTrue(any('-no-bounds-check' in item['message'] for item in report['undetermined']))

    def test_checked_fn_accepts_live_view_and_explores_scalar_result(self):
        self.check('v ~:= make([]int, 3)\nv[0] = 2\nif first(v[:]) == 2 { _ = v[1] }',
                   'safe', declarations='first :: fn(xs: []int) -> int { xs[0] }')

    def test_definite_use_after_free_witness_follows_helper_and_alias(self):
        report = self.check('v := make([]int, 3)\nview := v[1:]\ndelete(v)\nconsume(view)',
                            'unsafe', declarations='consume :: proc(xs: []int) { _ = xs[0] }')
        trace = report['trace']
        messages = '\n'.join(item['message'] for item in trace)
        for word in ['Enter main', 'Allocate', "Bind 'view'", 'Release', "Call 'consume'", 'after its release']:
            self.assertIn(word, messages)
        self.assertEqual(trace[-1]['pos']['line'], 2)
        self.assertTrue(ends_at(trace[-1], 'main.thor'))

    def test_unreachable_helper_and_untaken_branch(self):
        bug = 'v := make([]int, 1); delete(v); _ = v[0]'
        for body in ['', 'if false { bad() }', 'if true { return }; bad()']:
            with self.subTest(body=body):
                self.check(body, 'safe', declarations=f'bad :: proc() {{ {bug} }}')
        self.check('if true { bad() }', 'unsafe', declarations=f'bad :: proc() {{ {bug} }}')

    def test_bounded_alias_branch_and_cleanup_matrix(self):
        # One real branch, two backing allocations. The independent oracle
        # compares the selected allocation with the one released on that path.
        for condition in (True, False):
            for left_arm in ('a', 'b'):
                for right_arm in ('a', 'b'):
                    for released in ('a', 'b'):
                        for release_first in (False, True):
                            with self.subTest(case=(condition, left_arm, right_arm, released, release_first)):
                                selected = left_arm if condition else right_arm
                                body = [
                                    'a := make([]int, 2)', 'b := make([]int, 2)',
                                    'view := a[:]',
                                    f'if {str(condition).lower()} {{ view = {left_arm}[:] }} else {{ view = {right_arm}[:] }}',
                                ]
                                read, cleanup = 'observe(view)', f'delete({released})'
                                body.extend((cleanup, read) if release_first else (read, cleanup))
                                self.check('\n'.join(body), 'unsafe' if release_first and selected == released else 'safe',
                                           declarations='observe :: proc(s: []int) { _ = s[0] }')

    def test_second_release_and_scoped_cleanup(self):
        for body in ['v := make([]int, 2); defer delete(v); delete(v)',
                     'v ~:= make([]int, 2); delete(v)',
                     'v := make([]int, 2); other := v; delete(v); delete(other)']:
            with self.subTest(body=body):
                trace = self.check(body, 'unsafe')['trace']
                self.assertIn('second time', trace[-1]['message'])

    def test_safe_defer_and_early_return(self):
        self.check('helper(true); helper(false)', 'safe', declarations=
                   'helper :: proc(b: bool) { v := make([]int, 1); defer delete(v); if b { return }; _ = v[0] }')

    def test_loop_and_cell_values(self):
        self.check('v ~:= make([]int, 2); for i in 0..<2 { v[i] = i }; if v[1] != 1 { delete(v) }', 'safe')

    def test_native_checked_trap_ends_path(self):
        self.check('v := make([]int, 2); _ = v[2]; delete(v); delete(v)', 'safe')

    def test_assert_elision_changes_reachability(self):
        body = 'v := make([]int, 2); assert(len(v) == 99); delete(v); delete(v)'
        self.check(body, 'safe')
        self.check(body, 'unsafe', flags=['-disable-assert'])

    def test_leak_findings_are_independent(self):
        report = self.check('v := make([]int, 2); _ = v', 'safe')
        self.assertEqual(report['leaks']['unverified'], 1)
        self.assertEqual(report['undetermined'], [])
        report = self.check('v := make([]int, 2, allocator=runtime.heap_allocator()); _ = v',
                            'undetermined', declarations='import "base:runtime"')
        self.assertEqual(report['leaks']['definite'], 1)

    def test_stale_input_to_checked_function_cannot_be_certified(self):
        out = self.check('v := make([]int, 2); delete(v); _ = first(v)', 'undetermined',
                         declarations='first :: fn(xs: []int) -> int { xs[0] }')
        self.assertTrue(any('live input' in e['message'] for e in out['undetermined']))

    def test_unresolved_callback_includes_actual_location(self):
        out = self.check('cb := helper; cb()', 'undetermined', declarations='helper :: proc() {}')
        self.assertTrue(any("'helper'" in e['message'] and e['pos']['line'] == 4 for e in out['undetermined']))

    def test_checked_fn_outcome_cannot_invent_a_witness(self):
        r = self.check('v := make([]int, 1); if never() { delete(v); delete(v) }', 'undetermined',
                       declarations='never :: fn() -> bool { false }')
        self.assertFalse(r['trace'])
        self.assertTrue(any('whether it returns' in e['message'] and e['pos']['line']==2 for e in r['undetermined']))
        self.assertTrue(any('Reachability' in e['message'] for e in r['undetermined']))

    def test_ignored_allocation_failure_branch_cannot_get_safe(self):
        r = self.check('v := make([]int, 2); w := make([]int, 1); if len(v) == 0 { delete(w); delete(w) }',
                       'undetermined')
        self.assertTrue(any('allocation failure' in e['message'] and e['pos']['line']==4 for e in r['undetermined']))

    def reviewed_sdk(self):
        version = subprocess.check_output(['odin', 'version'], text=True)
        known_host = (platform.system() in ('Darwin', 'Linux')
                      and platform.machine().lower() in ('arm64', 'aarch64', 'amd64', 'x86_64'))
        if not known_host or not any(':' + revision in version for revision in ('8169255', '537fac5')):
            self.skipTest('This configuration has no reviewed SDK startup profile')

    def test_native_package_initialization_and_threads(self):
        r = self.check('', 'undetermined', files={'native.odin': 'package main\n@(init) startup :: proc "contextless" () {}'})
        self.assertTrue(any(ends_at(e, 'native.odin') for e in r['undetermined']))

    def test_style_diagnostics_are_orthogonal_to_memory(self):
        self.check('', 'safe', flags=['-strict-style'])
        self.check('v := make([]int, 1); delete(v); _ = v[0]', 'unsafe', flags=['-strict-style'])

    def test_thread_type_does_not_start_workers(self):
        self.reviewed_sdk()
        declarations = 'import "core:thread"\nworker :: proc() { _ = size_of(thread.Thread) }'
        self.check('', 'safe', declarations=declarations)
        r = self.check('thread.start(nil)', 'undetermined', declarations=declarations)
        self.assertTrue(any('thread.start' in e['message'] for e in r['undetermined']))

    def test_sdk_output_and_arguments(self):
        self.reviewed_sdk()
        self.check('fmt.println(os.args[0]); fmt.println(os.args[1:])', 'safe',
                   declarations='import "core:os"\nimport "core:fmt"')
        for imp, body in [('import * "thor:basic"', 'print("Hello world")'),
                          ('import text "core:fmt"', 'text.println(2)'),
                          ('import "core:fmt" / println', 'println("plain", true)')]:
            with self.subTest(imp=imp):
                self.check(body, 'safe', declarations=imp)

    def test_output_after_release_and_after_changed_state(self):
        self.reviewed_sdk()
        r = self.check('v := make([]int,2); view := v[:]; fmt.println("ready"); delete(v); fmt.println(view)',
                       'unsafe', declarations='import "core:fmt"')
        self.assertIn('after its release', r['trace'][-1]['message'])
        empty = self.check('v := make([]int,2); view := v[:0]; delete(v); fmt.println(view)',
                           'undetermined', declarations='import "core:fmt"')
        self.assertFalse(empty['trace'])
        self.assertTrue(any('length is zero' in e['message'] for e in empty['undetermined']))
        self.check('v := make([]int,2); fmt.println(v); delete(v)', 'safe', declarations='import "core:fmt"')
        self.check('v := make([]int,1); fmt.println(os.args[99]); delete(v); delete(v)', 'undetermined',
                   declarations='import "core:os"\nimport "core:fmt"')
        self.check('os.args = nil; fmt.println(os.args)', 'undetermined', declarations='import "core:os"\nimport "core:fmt"')

    def test_source_overlay_and_configuration_invalidate_sdk_witness(self):
        self.reviewed_sdk()
        sdk = Path(subprocess.check_output(['odin', 'root'], text=True).strip())
        original = sdk / 'core/fmt/fmt_os.odin'
        replacement = self.root / 'fmt.odin'
        replacement.write_text(original.read_text() + '\n// changed snapshot\n')
        overlay = self.root / 'overlay.json'
        overlay.write_text(json.dumps({'Replace': {str(original): str(replacement)}}))
        body = 'fmt.println(1); v := make([]int,1); delete(v); delete(v)'
        for flags in (['--overlay', str(overlay)], ['-define:EXAMPLE=true'], ['-disable-assert']):
            with self.subTest(flags=flags):
                r = self.check(body, 'undetermined', declarations='import "core:fmt"', flags=flags)
                self.assertFalse(r['trace'])
                self.assertTrue(any('startup' in e['message'].lower() or 'initialization' in e['message'].lower()
                                    for e in r['undetermined']))

    def test_fixed_input_buffer_and_escape_boundary(self):
        self.reviewed_sdk()
        imports = 'import "core:os"\nimport "core:fmt"'
        body = '''
            buf: [64]byte
            n, err := os.read(os.stdin, buf[:])
            if err != nil { fmt.eprintln(err); return }
            text := string(buf[:n])
            fmt.println(text)
        '''
        self.check(body, 'safe', declarations=imports)
        self.check(body + '\nescaped = text', 'undetermined', declarations=imports + '\nescaped: string')
        self.check(body + '\n_ = &buf[0]', 'undetermined', declarations=imports)
        self.check('buf: [64]byte; n, err := os.read(os.stdout, buf[:]); _ = n; _ = err',
                   'undetermined', declarations=imports)
        self.check('buf := make([]byte,64); delete(buf); n, err := os.read(os.stdin,buf); _ = n; _ = err',
                   'undetermined', declarations=imports)

    def test_formatting_names_do_not_authorize_custom_calls(self):
        body = 'println(1)'
        bad = 'println :: proc(n: int) { v := make([]int, n); delete(v); _ = v[0] }'
        self.check(body, 'unsafe', declarations=bad)
        self.check('output.println(1)', 'unsafe', declarations='import output "output"',
                   files={'output/output.thor':'package output\n'+bad})
        self.check('v := make([]int,1); fmt.printf("%v",v); delete(v)', 'undetermined',
                   declarations='import "core:fmt"')

    def test_scalar_loop_invariant_and_disqualifying_operations(self):
        header = 'lo, hi: u64; hi = 1_000_000; for i in 0..<hi { if i > 5 { lo += square(i) } }; _ = lo'
        decl = 'square :: fn(x: u64) -> u64 { x*x }'
        self.check(header, 'safe', declarations=decl)
        self.check(header+'; p := new(int); _ = p', 'undetermined', declarations=decl)
        self.check('for i in 0..<4 { if i == 2 { v := make([]int,1); delete(v); _ = v[0] } }', 'unsafe')
        self.check('for i in 0..<3 { global = i }', 'undetermined', declarations='global: int')

    def test_comments_and_inert_global_have_no_startup_effect(self):
        self.check('', 'safe', declarations='// an executable starts below\n// documentation only\n\nglobal: u32 = 7')
        self.check('', 'undetermined', declarations='global: [4]int')
        self.check('', 'undetermined', declarations='@(init) setup :: proc "contextless" () { }')

    def test_directive_names_in_comments_and_strings_do_not_hide_witnesses(self):
        markers = '// #no_bounds_check\n_ = "#no_type_assert"; /* #run */ '
        self.check(markers, 'safe')
        self.check(markers + 'v := make([]int, 1); delete(v); _ = v[0]', 'unsafe')
        self.check('text := "#"; for i in 0..<100000 { _ = i }', 'safe')
        self.check('#no_bounds_check { _ = 1 }', 'undetermined')

    def test_local_dependency_initialization_is_checked(self):
        dep = {'library/library.thor': 'package library\nnoop :: proc() {}'}
        self.check('library.noop()', 'safe', declarations='import "library"', files=dep)
        dep['library/library.thor'] += '\n@(init) install :: proc "contextless" () {}'
        r = self.check('library.noop()', 'undetermined', declarations='import "library"', files=dep)
        self.assertTrue(any(ends_at(e, 'library.thor') for e in r['undetermined']))

    def test_procedure_attribute_suppression_does_not_certify(self):
        r = self.check('helper()', 'undetermined', declarations=
                       '@(vet_ignore={.lifetime_unknown}) helper :: proc() { v := new(int); _ = v }')
        self.assertTrue(any('new' in e['message'] for e in r['undetermined']))

    def test_branch_budget_and_recursion_give_reasons(self):
        report = self.check('for i in 0..<9 { v := make([]int, 1); delete(v) }', 'undetermined')
        self.assertTrue(any('budget' in e['message'] for e in report['undetermined']))
        report = self.check('f(2)', 'undetermined', declarations='f :: proc(i: int) { if i > 0 { f(i-1) } }')
        self.assertTrue(any('Recursive' in e['message'] for e in report['undetermined']))

    def test_unsupported_configuration_attributes(self):
        r = self.check('', 'undetermined', flags=['-no-entry-point'])
        self.assertTrue(any('entry point' in e['message'] for e in r['undetermined']))
        self.check('v : int; _ = v', 'safe')
        r = self.check('v : rawptr; _ = v', 'undetermined')
        self.assertTrue(any(e['pos']['line'] == 4 for e in r['undetermined']))

    def test_invalid_source_returns_compiler_error(self):
        self.source.write_text('package main\nmain :: proc() { missing() }')
        result = self.invoke('rust', 'vet', ['-json-errors'])
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertNotIn('memory_safety', json.loads(result.stderr))

    def test_safe_default_and_removed_flag(self):
        self.source.write_text('package main\nmain :: proc() {}')
        ordinary = self.invoke('rust', 'vet', [])
        self.assertEqual(ordinary.returncode, 0, ordinary.stderr)
        self.assertEqual(len(ordinary.stderr.splitlines()), 1, ordinary.stderr)
        self.assertIn('Memory safety: safe', ordinary.stderr)
        packet = self.invoke('rust', 'vet', ['-json-errors'])
        self.assertEqual(json.loads(packet.stderr)['memory_safety']['leaks'], {'definite': 0, 'unverified': 0})
        removed = self.invoke('rust', 'vet', ['--memory-safety'])
        self.assertNotEqual(removed.returncode, 0, removed.stderr)
        self.assertIn('memory-safety', removed.stderr)
        self.assertNotIn('Memory safety:', removed.stderr)

    def test_unsafe_trace_always_exits_three(self):
        self.source.write_text('package main\nconsume :: proc(xs: []int) { _ = xs[0] }\n'
                               'main :: proc() { v := make([]int, 2); alias := v[:]; delete(v); consume(alias) }')
        for args in ([], ['--unverified'], ['--unverified=summary'], ['-ignore-warnings']):
            with self.subTest(args=args):
                text = self.invoke('rust', 'vet', args)
                self.assertEqual(text.returncode, 3, text.stderr)
                self.assertIn('Memory safety: unsafe', text.stderr)
                self.assertIn('Trace:', text.stderr)
                self.assertIn('after its release', text.stderr)
                result = self.invoke('rust', 'vet', [*args, '-json-errors'])
                self.assertEqual(result.returncode, 3, result.stderr)
                trace = json.loads(result.stderr)['memory_safety']['trace']
                self.assertIn("Call 'consume'", trace[-2]['message'])
                self.assertEqual(trace[-1]['pos']['line'], 2)

    def test_undetermined_reasons_require_unverified_in_text_and_json(self):
        self.source.write_text('package main\nmain :: proc() {}')
        for modes, show in (([], False), (['--unverified'], True), (['--unverified=error'], True),
                            (['--unverified', '--unverified=summary'], False)):
            with self.subTest(modes=modes):
                args = ['-no-entry-point', *modes]
                text = self.invoke('rust', 'vet', args)
                self.assertEqual(text.returncode, 0, text.stderr)
                self.assertIn('Memory safety: undetermined', text.stderr)
                self.assertEqual('Undetermined:' in text.stderr, show)
                self.assertEqual('no closed executable entry point' in text.stderr, show)
                self.assertEqual('Use --unverified' in text.stderr, not show)
                result = self.invoke('rust', 'vet', [*args, '-json-errors'])
                self.assertEqual(result.returncode, 0, result.stderr)
                report = json.loads(result.stderr)['memory_safety']
                self.assertEqual(report['undetermined_count'], 1)
                self.assertEqual(len(report['undetermined']), int(show))

    def test_project_verdict_only_for_readonly_vet_with_both_memory_checks(self):
        self.source.write_text('package main\nmain :: proc() {}')
        for command, flags, expected in (
                ('vet', ['--vet=lifetime,leak'], True), ('vet', ['--vet=immutable'], False),
                ('vet', ['--vet=lifetime'], False), ('vet', ['--vet=leak'], False),
                ('vet', ['--apply'], False), ('vet', ['--ask'], False), ('check', ['--vet'], False)):
            with self.subTest(command=command, flags=flags):
                result = self.invoke('rust', command, [*flags, '-json-errors'])
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual('memory_safety' in json.loads(result.stderr or '{}'), expected)

    def test_native_test_harness_gets_its_own_scope_reason(self):
        r = self.check('', 'undetermined', declarations='import "core:testing"\n@(test) sample :: proc(t: ^testing.T) {}',
                       flags=['-build-mode:test'])
        self.assertTrue(any('native test runner' in e['message'] for e in r['undetermined']))

    def test_promoted_leak_warning_keeps_separate_safe_verdict(self):
        self.source.write_text('package main\nmain :: proc() { v := make([]int,2); _ = v }')
        r = self.invoke('rust', 'vet', ['--unverified=error', '-json-errors'])
        self.assertEqual(r.returncode, 1, r.stderr)
        packet = json.loads(r.stderr)
        self.assertEqual(packet['memory_safety']['verdict'], 'safe')
        self.assertEqual(packet['memory_safety']['leaks']['unverified'], 1)
        self.assertTrue(any(e.get('code')=='thor/leak-unknown' and e['type']=='error' for e in packet['errors']))

    def test_plain_vet_keeps_lint_suppression_without_hiding_the_verdict(self):
        for attribute, suppressed in (('@(vet_ignore={.leak_unknown})', True), ('', False),
                                      ('@(vet_ignore={.leak_unknown})', True)):
            self.source.write_text('package main\nhelper :: proc() { ' + attribute +
                                   ' v := make([]int,2); _ = v }\nmain :: proc() {}')
            result = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
            self.assertEqual(result.returncode, 0, result.stderr)
            packet = json.loads(result.stderr)
            self.assertEqual(packet['memory_safety']['verdict'], 'safe')
            self.assertEqual(packet['memory_safety']['leaks']['unverified'], 0 if suppressed else 1)
            self.assertEqual(any(e.get('code') == 'thor/leak-unknown' for e in packet['errors']), not suppressed)

    def test_native_runtime_behavior_in_supported_build_configurations(self):
        self.source.write_text('package main\nmain :: proc() { v ~:= make([]int,2); v[1]=7; if v[1]!=7 { panic("wrong value") } }')
        for flags in [[], ['-disable-assert'], base.UNCHECKED]:
            with self.subTest(flags=flags):
                result = self.invoke('rust', 'run', flags)
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_repeated_runs_deduplicate_reasons_and_preserve_verdict(self):
        first = self.check('v ~:= make([]int, 3); _ = v[0]', 'safe')
        second = self.check('v ~:= make([]int, 3); _ = v[0]', 'safe')
        self.assertEqual(first, second)
