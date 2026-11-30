"""Bounded cleanup diagnostics through a real TLS session and unsaved overlays."""
import itertools
import unittest

from tests import test_deferred_exits as model
from tests import test_tls as lsp
from tests.native_paths import file_uri_key


def span(lines, row, token):
    start = lines[row].index(token)
    units = lambda s: len(s.encode('utf-16-le')) // 2
    return {'start': {'line': row, 'character': units(lines[row][:start])},
            'end': {'line': row, 'character': units(lines[row][:start + len(token)])}}


def document(reverse=False, repair=False):
    lines = [model.PRELUDE[0], 'import "core:slice"', *model.PRELUDE[1:]]
    expected = {}
    for index, (form, bind, owner) in enumerate(itertools.product(
            ('bare', 'explicit', 'or_return'), ('a', 'b'), ('a', 'b'))):
        target = ('b' if owner == 'a' else 'a') if reverse else owner
        cleanup = 'skip' if repair else f'delete({target})'
        # The later defer rebinds out before the earlier cleanup runs.
        case = form, cleanup, 'skip' if form == 'or_return' else 'out=' + bind, 'out=' + bind
        block, findings, _ = model.fixture(index, case)
        if repair:
            block[1] += '; defer delete(a); defer delete(b); defer out=slice.clone(out)'
        start = len(lines)
        block = [line.replace('defer ', '/* 💧 */ defer ')
                 .replace('a:=make', '/* 🌱 */ a:=make') for line in block]
        lines.extend(block)
        for row, (causes, kind) in findings.items():
            cause, = causes
            if kind != 'out':
                raise ValueError('this fixture has one cleanup per path')
            token = ('gate(flag) or_return' if 'or_return' in block[row] else
                     block[row][block[row].index('return'):])
            expected[start + row] = (span(lines, start + row, token),
                                     span(lines, start + cause, cleanup),
                                     span(lines, start + 1, 'make([]int,' + ('2)' if target == 'a' else '3)')))
    text = '\r\n'.join(lines) + '\r\n'
    # Equal-width result names distinguish checker publications across edits.
    return (text.replace('out', 'buf') if reverse else text), expected


class DeferredExitTLSTests(unittest.TestCase):
    setUpClass = classmethod(lsp.TLSTests.setUpClass.__func__)
    open = lsp.TLSTests.open
    hover = lsp.TLSTests.hover
    position = staticmethod(lsp.TLSTests.position)

    def test_all_exit_locations_notes_and_unsaved_repairs(self):
        original, _ = document()
        client, path = self.open(original.replace('\r\n', '\n'), checker_args='--comptime=required')
        saved = path.read_bytes()
        uri = path.as_uri()
        for version, settings in enumerate(({}, {'reverse': True}, {'repair': True}), 1):
            text, expected = document(**settings)
            if version > 1:
                client.notifications.clear()
                client.send('textDocument/didChange', {
                    'textDocument': {'uri': uri, 'version': version},
                    'contentChanges': [{'text': text}]})
            if not expected:
                client.diagnostic(uri, empty=True)
                hover = self.hover(client, path, text, 'case_0 ::')
                self.assertIn('[]int', hover['contents']['value'])
                continue
            name = 'buf' if settings.get('reverse') else 'out'
            message = f"cannot return result '{name}'"
            findings = client.diagnostic(uri, code='thor/fn-safety', contains=message)
            findings = [f for f in findings if f.get('code') != 'thor/fn-owner-cleanup']
            self.assertEqual(len(findings), len(expected), findings)
            seen = set()
            for finding in findings:
                row = finding['range']['start']['line']
                self.assertIn(row, expected, finding)
                primary, cleanup, origin = expected[row]
                self.assertEqual(finding['range'], primary)
                self.assertEqual(finding['severity'], 1)
                self.assertEqual(finding.get('code'), 'thor/fn-safety')
                self.assertIn(message, finding['message'])
                notes = {note['message']: note['location']
                         for note in finding.get('relatedInformation', [])}
                for note_text, target in [('This cleanup released the storage.', cleanup),
                                        ('This storage originated here.', origin)]:
                    self.assertEqual(file_uri_key(notes[note_text]['uri']), file_uri_key(uri))
                    self.assertEqual(notes[note_text]['range'], target)
                seen.add(row)
            self.assertEqual(seen, set(expected))
        self.assertEqual(path.read_bytes(), saved)

    def test_duplicate_cleanup_points_to_execution_order_after_edit(self):
        original = """package main
pick::fn()->(left:[]int,right:[]int){
    a:=make([]int,1); b:=make([]int,2); trash:=make([]int,3)
    left,right=a,b
    defer left,right=right,left
    /* first registered, last to run */ defer delete(trash)
    return
}
main::proc(){}
"""
        client, path = self.open(original, checker_args='--comptime=required')
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        extra = '    /* later 🧹 */ defer delete(trash)\n'
        text = original.replace('    return', extra + '    return')
        client.notifications.clear()
        client.send('textDocument/didChange', {
            'textDocument': {'uri': uri, 'version': 2}, 'contentChanges': [{'text': text}]})
        findings = client.diagnostic(uri, contains='before this cleanup')
        self.assertEqual(len(findings), 1, findings)
        fault = findings[0]
        lines = text.splitlines()
        self.assertEqual(fault['code'], 'thor/fn-safety')
        self.assertEqual(fault['range'], span(lines, 5, 'delete(trash)'))
        release = next(n for n in fault['relatedInformation'] if 'cleanup released' in n['message'])
        self.assertEqual(release['location']['range'], span(lines, 6, 'delete(trash)'))
        self.assertEqual(file_uri_key(release['location']['uri']), file_uri_key(uri))
        client.notifications.clear()
        client.send('textDocument/didChange', {
            'textDocument': {'uri': uri, 'version': 3}, 'contentChanges': [{'text': original}]})
        client.diagnostic(uri, empty=True)

    def test_nested_status_expression_explains_unverified_exit(self):
        text = """package main
gate::fn(ok:bool)->(int,bool){return 3,ok}
pick::fn(flag:bool)->(out:[]int,ok:bool){
    out=make([]int,1)
    /* 🌱 */ out[0]=1+(gate(flag) or_return)
    return out,true
}
main::proc(){}
"""
        client, path = self.open(text, checker_args='--comptime=required')
        findings = client.diagnostic(path.as_uri(), code='thor/fn-safety-unverified')
        gap = next(f for f in findings if 'this or_return exit' in f['message'])
        self.assertEqual(gap['range'], span(text.splitlines(), 4, 'gate(flag) or_return'))
        self.assertIn('status check and early return as separate statements', gap['message'])
        fixed = text.replace('out[0]=1+(gate(flag) or_return)',
                             'n,good:=gate(flag); if !good {return}; out[0]=1+n')
        client.notifications.clear()
        client.send('textDocument/didChange', {
            'textDocument': {'uri': path.as_uri(), 'version': 2}, 'contentChanges': [{'text': fixed}]})
        client.diagnostic(path.as_uri(), empty=True)

    def test_shared_return_tracks_arm_cleanup_in_unsaved_edits(self):
        safe = ('x', 'y', 'y', 'x')
        prefix = model.PRELUDE
        def document(choices, result_name='out'):
            body, witnesses = model.shared_return_case(0, choices)
            return prefix + [line.replace('out', result_name) for line in body], witnesses

        lines, _ = document(safe)
        client, path = self.open('\n'.join(lines), checker_args='--comptime=required')
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        # Keep the shared return at the same offset and move the faulty release
        # between arms. Each new diagnostic must identify the edited path.
        for version, choices in enumerate([('x', 'x', 'y', 'x'), ('x', 'y', 'y', 'y'),
                                           ('y', 'y', 'x', 'x'), safe], 2):
            # TLS may also publish the preceding checker result while a new
            # unsaved check is in flight. Identify the edit by its result name.
            name = f'v{version:02d}'
            lines, witnesses = document(choices, name)
            client.notifications.clear()
            client.send('textDocument/didChange', {
                'textDocument': {'uri': uri, 'version': version},
                'contentChanges': [{'text': '\r\n'.join(lines)}]})
            if not witnesses:
                client.diagnostic(uri, empty=True)
                continue
            message = f"cannot return result '{name}'"
            errors = client.diagnostic(uri, code='thor/fn-safety', contains=message)
            errors = [e for e in errors if e.get('code') != 'thor/fn-owner-cleanup']
            self.assertTrue(errors)
            for error in errors:
                self.assertEqual(error['code'], 'thor/fn-safety')
                self.assertEqual(error['severity'], 1)
                self.assertIn(message, error['message'])
                self.assertEqual(error['range'], span(lines, len(prefix) + 10, 'return'))
                notes = {n['message']: n['location'] for n in error['relatedInformation']}
                cleanup = notes['This cleanup released the storage.']
                origin = notes['This storage originated here.']
                for loc in (cleanup, origin):
                    self.assertEqual(file_uri_key(loc['uri']), file_uri_key(uri))
                row = cleanup['range']['start']['line']
                alloc = origin['range']['start']['line']
                self.assertIn((row - len(prefix), alloc - len(prefix)), witnesses)
                self.assertEqual(cleanup['range'], span(lines, row, lines[row].split('defer ')[1]))
                self.assertEqual(origin['range'], span(lines, alloc, lines[alloc].split(':=')[1]))
