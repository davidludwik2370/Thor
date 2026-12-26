"""Exercise diagnostic-to-proof workflows on real source, including re-edits."""
import json
import re
import sys
import unittest

from tests import test_rust_compiler as base
from tests.test_contract_tls import CLAUSES, MOVE, SAMPLE
from tests.test_vet_capabilities import example
from tests.test_worker_interactions import INLINE


def inferred(name):
    return re.sub(r'@\(contract=\{[^{}]*\}\)\s*', '', example(name))


def excerpt(text, diagnostic):
    pos = diagnostic['pos']
    return text.encode()[pos['offset']:pos['end_offset']].decode()


class ContractGuidance(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def packet(self, source, action='vet', status=0, flags=()):
        self.source.write_text(source, newline='')
        result = self.invoke('rust', action, ['--vet=lifetime,leak', '--unverified',
                                              '-json-errors', *flags], directory=True)
        self.assertEqual(result.returncode, status, result.stderr)
        return json.loads(result.stderr)

    def proved(self, source):
        after = self.packet(source)
        verdict = after['memory_safety']
        if sys.platform == 'win32':
            self.assertEqual(verdict['verdict'], 'undetermined', after)
            reasons = [e['message'] for e in verdict['undetermined']
                       if not e['message'].startswith('Unverified lifetime:')]
            self.assertEqual(reasons, [
                'Standard package initialization has no reviewed profile for this target or configuration.'
            ])
        else:
            self.assertEqual(verdict['verdict'], 'safe', after)
            self.assertFalse(after['errors'], after)
            self.assertNotIn('unverified', after)

    def follow(self, text, name, expected):
        before = self.packet(text)
        self.assertEqual(before['memory_safety']['verdict'], 'undetermined', before)
        hints = [e for e in before['errors'] if '@(contract=' in e.get('help', '')]
        self.assertEqual(len(hints), 1, before)
        hint = hints[0]
        self.assertNotIn('fix', hint)
        self.assertEqual(hint['certainty'], 'unverified')
        location = hint['related'][-1]
        self.assertEqual(excerpt(text, location), name, hint)
        annotation = re.search(r'@\(contract=\{[^{}]*\}\)', hint['help']).group()
        self.assertEqual(annotation, expected)
        start = location['pos']['offset']
        raw = text.encode()
        annotated = (raw[:start] + annotation.encode() + b'\n' + raw[start:]).decode()
        self.proved(annotated)
        # TLS checks a package without requiring an executable entry point.
        for variant, count in [(annotated, 0), (text, len(before['errors'])), (annotated, 0)]:
            checked = self.packet(variant, 'check', flags=['-no-entry-point', '--editor-info'])
            self.assertNotIn('memory_safety', checked)
            self.assertEqual(len(checked['errors']), count, checked)
        return annotated

    def test_recursive_view_uses_formal_names(self):
        text = '// π\n' + inferred('recursive-view').replace('suffix', 'narrow').replace('xs', 'items')
        self.follow(text, 'narrow', '@(contract={.read(items), .return_view(items)})')
        self.source.write_text(text)
        result = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified'], directory=True)
        self.assertEqual(result.stderr.count('Unverified lifetime:'), 1, result.stderr)
        self.assertIn('narrow(items[1:])\n               ^^^^^^^^^^^^^^^^^', result.stderr)
        strict = self.packet(text, 'vet', 1, ['--unverified=error'])
        self.assertEqual(strict['errors'][0]['type'], 'error')
        self.assertIn('.return_view(items)', strict['errors'][0]['help'])

    def test_insert_count_in_either_polarity_and_caller_cleanup(self):
        for inverted in (False, True):
            text = inferred('conditional-transfer').replace('push', 'store')
            flag = 'ok'
            if inverted:
                text = text.replace('ok: bool', 'failed: bool').replace('== 1', '== 0').replace('!store', 'store')
                flag = '!failed'
            with self.subTest(inverted=inverted):
                annotated = self.follow(text, 'store',
                        f'@(contract={{.take(data) if {flag}, .owns(list, data) if {flag}}})')
                bad = annotated.replace('delete(row)', '_ = row[0]')
                rejected = self.packet(bad, 'check', 1)
                self.assertIn('contract:', rejected['errors'][0]['msgs'][0])

    def test_no_hint_for_an_unrelated_recursive_result_or_an_unmatched_count(self):
        recursive = inferred('recursive-view').replace('return xs }', 'return make([]int, 2) }')
        guarded = inferred('conditional-transfer').replace('== 1', '== 2')
        for text in (recursive, guarded):
            with self.subTest(text=text):
                before = self.packet(text)
                self.assertTrue(before['errors'], before)
                self.assertFalse(any('@(contract=' in e.get('help', '') for e in before['errors']), before)

    def test_local_proof_preserves_unrelated_findings(self):
        unrelated = '    spare := make([]int, 3)\n    _ = spare[0]\n'
        text = SAMPLE.replace('    delete(data)', unrelated + '    delete(data)')
        packet = self.packet(text, 'check', flags=['-no-entry-point'])
        leaks = [e for e in packet['errors'] if e.get('code', '').startswith('thor/leak')]
        self.assertEqual(len(leaks), 1, packet)
        self.assertIn('make([]int, 3)', excerpt(text, leaks[0]))
        unchecked = self.packet(example('recursive-view'), 'build', flags=base.UNCHECKED)
        self.assertTrue(any(e['code'] == 'thor/lifetime-unknown' for e in unchecked['errors']))
        text = example('recursive-view') + 'other :: proc(f:proc(v:[]int)) { a~:=make([]int,3); f(a) }\n'
        other = self.packet(text, 'check')
        self.assertEqual([excerpt(text, e) for e in other['errors']], ['f(a)'])

    def test_precise_clause_write_result_and_pair_locations(self):
        conflict = SAMPLE.replace('return xs', 'xs[0] = 9; return xs')
        error = self.packet(conflict, 'check', 1)['errors'][0]
        self.assertEqual(excerpt(conflict, error), '.read(xs)')
        self.assertEqual(excerpt(conflict, error['related'][0]), 'xs[0] = 9')
        self.assertIn('.write(xs)', error['msgs'][0])
        self.packet(conflict.replace('.read(xs)', '.write(xs)'), 'check')
        borrowed = SAMPLE.replace('.return_view(xs)', '.return_owned')
        error = self.packet(borrowed, 'check', 1)['errors'][0]
        self.assertEqual(excerpt(borrowed, error), '.return_owned')
        self.assertIn('.return_view(xs)', error['msgs'][0])
        mismatched = MOVE.replace('.take(data) if !failed', '.take(data)')
        error = self.packet(mismatched, 'check', 1)['errors'][0]
        self.assertEqual(excerpt(mismatched, error), '.owns(dst, data) if !failed')
        self.assertIn('.take(data) if !failed', error['msgs'][0])

    def test_source_of_invalidation_and_worker_lender_in_all_build_modes(self):
        stale = SAMPLE.replace('    _ = view[0]\n    delete(data)', '    delete(data)\n    _ = view[0]')
        worker = INLINE.replace('for &row in part', 'delete(part); for &row in part')
        for text, use, origin, explanation in [
            (stale, 'view', 'delete(data)', 'live owner'),
            (worker, 'delete(part)', 'w.partition(rows[:length],parts,fill)', 'borrows'),
        ]:
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(use=use, flags=flags):
                    packet = self.packet(text, 'build', 1, flags)
                    error = packet['errors'][0]
                    self.assertIn(explanation, error['msgs'][0])
                    self.assertEqual(excerpt(text, error), use)
                    self.assertEqual(excerpt(text, error['related'][0]), origin)

    def test_stale_record_workers_distinguish_release_and_prior_transfer_from_conflicts(self):
        for before, prior in (
            ('delete(a)', 'delete(a)'),
            ('delete(b)', 'delete(b)'),
            ('first := w.spawn(payload, inspect)\n    result := w.join(first)', 'payload'),
        ):
            for op in ('read', 'write', 'spawn'):
                after = 'received := w.join(job)' if op == 'spawn' else 'w.wait(job)'
                text = f'''package main
import w "thor:workers"
Pair :: struct {{left, right: []int}}
inspect :: proc(p: Pair) {{ _ = p.right[0] }}
main :: proc() {{
    a := make([]int, 1)
    b := make([]int, 1)
    payload := Pair{{a, b}}
    {before}
    job := w.{op}(payload, inspect)
    {after}
}}
'''
                for flags in ([], ['-disable-assert'], base.UNCHECKED):
                    with self.subTest(before=before, op=op, flags=flags):
                        packet = self.packet(text, 'build', 1, flags)
                        issue = packet['errors'][0]
                        self.assertIn('already released or moved', issue['msgs'][0])
                        self.assertNotIn('conflicting workers', issue['msgs'][0])
                        self.assertEqual(excerpt(text, issue), 'payload')
                        self.assertEqual(issue['pos']['offset'], text.index('payload', text.index('job :=')))
                        origin = issue['related'][0]
                        self.assertEqual(excerpt(text, origin), prior)
                        self.assertEqual(origin['pos']['offset'], text.index(before) + before.index(prior))

    def test_worker_argument_distinguishes_conditional_transfer_from_invalid_view(self):
        transfer = MOVE.split('main ::')[0]
        borrow = SAMPLE.split('main ::')[0] + '''
@(contract={.exclusive(xs)})
access :: proc(xs: []int) { _ = xs[0] }
'''
        for helpers, source, operation, reason in (
            (transfer, 'a', 'dst: []int; failed := put(&dst, a, true)', 'may have been released or moved'),
            (borrow, 'suffix(a)', 'access(a)', 'invalidated view'),
        ):
            with self.subTest(reason=reason):
                text = helpers.replace('package main', 'package main\nimport w "thor:workers"') + f'''
Pair :: struct {{ left, right: []int }}
inspect :: proc(p: Pair) {{ _ = p.right[0] }}
main :: proc() {{
    a := make([]int, 4)
    b := make([]int, 1)
    saved := {source}
    payload := Pair{{saved, b}}
    {operation}
    job := w.read(payload, inspect)
    w.wait(job)
    delete(b)
}}
'''
                packet = self.packet(text, 'check', 1)
                issue = packet['errors'][0]
                self.assertIn(reason, issue['msgs'][0])
                self.assertNotIn('conflicting workers', issue['msgs'][0])
                self.assertEqual(excerpt(text, issue), 'payload')
                if helpers == transfer:
                    self.assertEqual(excerpt(text, issue['related'][0]), 'put(&dst, a, true)')

    def test_trace_highlights_exact_access_with_tabs_and_crlf_and_respects_terse(self):
        src = 'package main\r\nmain :: proc() {\r\n\tdata := make([]int, 1)\r\n\tdelete(data)\r\n\t_ = data[0]\r\n}\r\n'
        packet = self.packet(src, status=3)
        last = packet['memory_safety']['trace'][-1]
        self.assertIn('data', excerpt(src, last))
        for flags in ([], ['-terse-errors'], ['-error-pos-style:unix']):
            result = self.invoke('rust', 'vet', flags, directory=True)
            self.assertEqual(result.returncode, 3, result.stderr)
            trace = result.stderr.split('Memory safety: unsafe')[-1]
            self.assertIn('Trace:', trace)
            self.assertIn('main.thor:5:' if '-error-pos-style:unix' in flags else 'main.thor(5:', trace)
            if '-terse-errors' in flags:
                self.assertNotIn('^^', trace)
            else:
                self.assertIn('        _ = data[0]\n            ^^^^', trace)

    def test_readme_covers_every_clause_offered_by_tls(self):
        section = (base.ROOT/'README.md').read_text().split('### Ownership contracts\n')[1].split('\n### ')[0]
        self.assertEqual(set(re.findall(r'^\| `\.(\w+)', section, re.M)), CLAUSES)
        for token in ('if ok', 'if !failed', '.return_view(part, xs)', '.return_owned(r.saved.data)'):
            self.assertIn(token, section)

    def test_readme_examples_vet_and_scalar_output_checks_its_argument(self):
        from tests import test_readme_examples as docs
        snippets = {name: docs.program(src, 'file')
                    for name, engine, src in docs.BLOCK.findall(docs.README.read_text())
                    if name in ('ownership-contracts', 'checked-workers') and engine == 'thor'}
        self.assertEqual(set(snippets), {'ownership-contracts', 'checked-workers'})
        for text in snippets.values():
            self.proved(text)
        recursive = snippets['ownership-contracts']
        before = self.packet(recursive.replace('@(contract={.read(xs), .return_view(xs)})', ''))
        self.assertEqual(before['memory_safety']['verdict'], 'undetermined')
        self.assertTrue(any('.return_view(xs)' in e.get('help', '') for e in before['errors']))
        stale = recursive.replace('values ~:=', 'values :=').replace('fmt.println(last', 'delete(values)\n    fmt.println(last')
        failure = self.packet(stale, 'check', 1)['errors'][0]
        self.assertIn('live owner', failure['msgs'][0])
        self.assertEqual(excerpt(stale, failure), 'last')

    def test_worker_parent_can_print_scalars_but_must_join_first(self):
        source = """package main
import w "thor:workers"
import out "core:fmt"
bump :: proc(xs: []int) { xs[0] += 1 }
main :: proc() {
    data := make([]int, 2)
    job := w.write(data, bump)
    w.wait(job)
    out.println(data[0])
    delete(data)
}
"""
        self.proved(source)
        bad = source.replace('    w.wait(job)\n', '').replace('delete(data)', 'w.wait(job); delete(data)')
        issue = self.packet(bad, 'check', 1)['errors'][0]
        self.assertIn('exclusive', issue['msgs'][0])
        self.assertIn('data', excerpt(bad, issue))
        # Do not assume an evaluation order for sibling computations.
        order = source.replace('out.println(data[0])', 'out.println(data[0], data[1])')
        issue = self.packet(order, 'check', 1)['errors'][0]
        self.assertIn('separate statement', issue['msgs'][0])
        # A worker does not inherit the parent output permission.
        callback = source.replace('xs[0] += 1', 'out.println(xs[0])')
        issue = self.packet(callback, 'check', 1)['errors'][0]
        self.assertIn('worker', issue['msgs'][0])

    def test_returned_owner_transfer_links_to_original_call(self):
        text = """package main
@(contract={.take(payload), .return_owned})
forward :: proc(payload: []int) -> []int { return payload }
main :: proc() {
    original := make([]int, 4)
    alias := original[:]
    moved := forward(original)
    _ = alias[0]
    delete(moved)
}
"""
        issue = self.packet(text, 'check', 1)['errors'][0]
        self.assertEqual(excerpt(text, issue), 'alias')
        self.assertEqual(excerpt(text, issue['related'][0]), 'forward(original)')
        self.packet(text.replace('alias[0]', 'moved[0]').replace('    alias := original[:]\n', ''), 'check')

    def test_callback_type_hint_is_checked_against_each_concrete_target(self):
        source = """package main
visit :: proc(f: proc(chunk: []int)) {
    data ~:= make([]int, 2)
    f(data)
}
peek :: proc(xs: []int) { _ = xs[0] }
main :: proc() { visit(peek) }
"""
        check = self.packet(source, 'check')
        issue = check['errors'][0]
        self.assertIn('named callback type', issue['help'])
        self.assertIn('@(contract={.read(chunk)})', issue['help'])
        self.assertEqual(excerpt(source, issue['related'][-1]), 'f')
        typed = source.replace('f: proc(chunk: []int)', 'f: Reader').replace(
            'visit ::', '@(contract={.read(chunk)})\nReader :: proc(chunk: []int)\nvisit ::')
        clean = self.packet(typed, 'check')
        self.assertFalse(clean['errors'], clean)
        bad = typed.replace('_ = xs[0]', 'xs[0] = 8')
        mismatch = self.packet(bad, 'check', 1)['errors'][0]
        self.assertIn('Callback ownership', mismatch['msgs'][0])
        self.assertEqual(excerpt(bad, mismatch), 'visit(peek)')
