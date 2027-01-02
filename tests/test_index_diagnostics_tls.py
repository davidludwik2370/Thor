"""Index diagnostics through the live Thor language server, including unsaved overlays."""
import unittest

from tests import test_tls as base
from tests.test_index_diagnostics import program


class IndexDiagnosticsTLS(unittest.TestCase):
    setUpClass = classmethod(base.TLSTests.setUpClass.__func__)
    open = base.TLSTests.open
    position = staticmethod(base.TLSTests.position)

    def expected(self, text, token):
        self.assertEqual(text.count(token), 1)
        return {'start': self.position(text, token, 0), 'end': self.position(text, token, len(token))}

    def edit(self, client, file, version, text):
        client.notifications.clear()
        client.send('textDocument/didChange', {
            'textDocument': {'uri': file.as_uri(), 'version': version},
            'contentChanges': [{'text': text}],
        })

    def diagnostic(self, client, file, text, token, message):
        errors = client.diagnostic(file.as_uri(), contains=message, timeout=30)
        self.assertEqual(len(errors), 1, errors)
        error = errors[0]
        self.assertEqual(error['severity'], 1)
        self.assertEqual(error['range'], self.expected(text, token))
        self.assertNotIn('__thor_', error['message'])
        return error

    def test_reversed_bounds_move_and_recover_with_no_disk_edits(self):
        def sample(expr):
            return program('a := [1,2,3]; _=a['+expr+']')
        original = sample('0:3][2:0+1')
        client, main = self.open(original)
        self.diagnostic(client, main, original, '0+1', 'Invalid slice indices')
        for v, (expr, token, why) in enumerate([
            ('0:1+3', '1+3', 'out of bounds'),
            ('2:1+0', '1+0', 'Invalid slice indices'),
            ('-1:0+1', '0+1', 'The slice starts'),
            ('2:\n    /* 🌊 */ (1+0)', '(1+0)', 'Invalid slice indices'),
        ], 2):
            text = sample(expr)
            self.edit(client, main, v, text)
            self.diagnostic(client, main, text, token, why)
        self.edit(client, main, 6, sample('2:1+1'))
        client.diagnostic(main.as_uri(), empty=True)
        disk = main.read_bytes()
        self.assertEqual(disk, original.encode())

    def test_computed_read_edit_moves_to_destination_then_clears(self):
        text = program('a := [1,2,3]; i := 0; if a[i+missing] > 0 do return')
        client, main = self.open(text)
        self.diagnostic(client, main, text, 'missing', 'Undeclared name')
        write = program('a := [1,2,3]; i := 0; a[i+1] += false')
        self.edit(client, main, 2, write)
        self.diagnostic(client, main, write, 'false', 'Cannot convert')
        # Unsupported by the independent proof reader, but legal Thor.
        unsigned = program('a := [1,2,3]; i: uint = 1; if a[i] == 2 do return')
        self.edit(client, main, 3, unsigned)
        client.diagnostic(main.as_uri(), empty=True)
        disk = main.read_bytes()
        self.assertEqual(disk, text.encode())

    def test_generic_extent_recovers_and_reappears_at_its_definition(self):
        decl = 'package main\r\ngrow :: proc(a: [$N]$T)->int { /* 🌊 */ b: [N-3]T; return len(b) }\r\n'
        text = program('a: [2]int; _ = grow(a)')
        client, main = self.open(text, files={'sizes.thor': decl})
        helper = main.parent/'sizes.thor'
        self.diagnostic(client, helper, decl, 'N-3', 'Invalid negative array count')
        self.edit(client, main, 2, text.replace('[2]', '[3]'))
        client.diagnostic(helper.as_uri(), empty=True)
        self.edit(client, main, 3, text)
        self.diagnostic(client, helper, decl, 'N-3', 'Invalid negative array count')
        self.edit(client, main, 4, text.replace('[2]', '[4]'))
        client.diagnostic(helper.as_uri(), empty=True)
        disk = main.read_bytes()
        self.assertEqual(disk, text.encode())

    def test_staged_call_and_related_bound_after_unsaved_edits(self):
        decl = 'package main\r\nitem :: proc(a:[$N]$T,i:int)->T { /* 🌊 */ return a[i+2] }\r\n'
        call = '#run item([2]int{11,13},1)'
        text = program('_ = '+call)
        client, main = self.open(text, files={'read.thor': decl})
        for version, arg in [(1, '1'), (3, '0')]:
            changed_call = call[:-2]+arg+')'
            changed = text.replace(call, changed_call)
            if version > 1:
                self.edit(client, main, version, changed)
            error = self.diagnostic(client, main, changed, changed_call, '#run execution failed')
            note, = error['relatedInformation']
            self.assertEqual(note['message'], 'Compile-time execution failed here.')
            self.assertEqual(note['location'], {'uri': (main.parent/'read.thor').as_uri(),
                                               'range': self.expected(decl, 'i+2')})
            self.edit(client, main, version+1, text.replace(',1)', ',-1)'))
            client.diagnostic(main.as_uri(), empty=True)
        disk = main.read_bytes()
        self.assertEqual(disk, text.encode())
