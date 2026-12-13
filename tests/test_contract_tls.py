"""Live TLS contract completion, hover, unsaved edits and source ranges."""
import unittest

from tests import test_vet_ignore_sets_tls as rules

CLAUSES = {'read', 'write', 'consume', 'take', 'owns', 'drain', 'return_view', 'return_owned'}
SAMPLE = """package main
@(contract={.read(xs), .return_view(xs)})
suffix :: proc(xs: []int) -> []int { return xs[1:] }
main :: proc() {
    data := make([]int, 4)
    view := suffix(data)
    _ = view[0]
    delete(data)
}
"""


MOVE = """package main
@(contract={.take(data) if !failed, .owns(dst, data) if !failed})
put :: proc(dst: ^[]int, data: []int, accept: bool) -> (failed: bool) {
    if !accept { return true }
    dst^ = data
    return false
}
main :: proc() {
    dst: []int
    a := make([]int, 2)
    failed := put(&dst, a, true)
    if failed { delete(a) } else { delete(dst) }
}
"""


class ContractTLSTests(unittest.TestCase):
    setUpClass = classmethod(rules.VetIgnoreSetTLSTests.setUpClass.__func__)
    open = rules.VetIgnoreSetTLSTests.open
    position = staticmethod(rules.VetIgnoreSetTLSTests.position)
    hover = rules.VetIgnoreSetTLSTests.hover
    complete = rules.VetIgnoreSetTLSTests.complete

    def test_dot_completion_in_mixed_and_unfinished_attributes(self):
        for entry in ['.|', '.read(a), .|', '/* .drain */ |']:
            with self.subTest(entry=entry):
                src = 'package main\n@(private, contract={' + entry + '})\nf :: proc(a, b: []int) {}\n'
                _, _, _, result = self.complete(src)
                self.assertEqual({i['label'] for i in result['items']}, CLAUSES)
                for item in result['items']:
                    self.assertIn('.' + item['label'], item['documentation']['value'])
                    expected = item['label'] if '.|' in entry else '.' + item['label']
                    self.assertEqual(item['textEdit']['newText'], expected)

    def test_prefix_hover_and_utf16(self):
        src = SAMPLE.replace('.read', '/*😀*/ .re|ad').replace('\n', '\r\n')
        client, path, text, result = self.complete(src, trigger=None)
        self.assertEqual({i['label'] for i in result['items']}, {'read', 'return_view', 'return_owned'})
        expected = {'start': self.position(text, 'read', 0), 'end': self.position(text, 'read', 4)}
        for suggestion in result['items']:
            self.assertEqual(suggestion['textEdit']['range'], expected)
        actual = self.hover(client, path, text, 'read')
        self.assertIn('.read(xs)', actual['contents']['value'])
        self.assertEqual(actual['range'], expected)
        view = self.hover(client, path, text, 'return_view')
        self.assertIn('borrows', view['contents']['value'])

    def test_formals_belong_to_the_correct_procedure(self):
        source = """package main
other :: proc(no: []int) {}
@(contract={.write(|)})
example :: proc(xs, ys: []int, count: int) {}
"""
        _, _, _, result = self.complete(source, trigger=None)
        self.assertEqual({i['label'] for i in result['items']}, {'xs', 'ys'}, result)

    def test_transfer_position_aware_completion(self):
        for marker,expected in [
            ('.take(|data)', {'data'}),
            ('.owns(|dst, data)', {'dst', 'list', 'fixed'}),
            ('.owns(dst, |data)', {'data'}),
            ('.owns(dst, |)', {'data'}),
            ('.take(data) if |', {'failed'}),
            ('.take(data) if !|', {'failed'}),
            ('.owns(dst, data) if |failed', {'failed'}),
            ('.owns(dst, data) if !fa|iled', {'failed'}),
            ('.take(data) if !failed, .owns(dst, data) if !failed, .|', CLAUSES),
        ]:
            with self.subTest(marker=marker):
                text = ('package main\n@(contract={' + marker + '})\n'
                        'put :: proc(dst: ^[]int, list: ^[dynamic][]int, fixed: ^[dynamic; 2][]int, '
                        'data: []int, n: int, other: [][]int) -> (failed: bool) { return true }\n')
                _, _, _, result = self.complete(text, trigger=None)
                self.assertEqual({i['label'] for i in result['items']}, expected, result)

    def test_transfer_hover_and_unsaved_diagnostics(self):
        client,path = self.open(MOVE, vet=False)
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        for name, note in [('take','whole'), ('owns', 'caller keeps')]:
            result = self.hover(client, path, MOVE, name)
            self.assertIn(note, result['contents']['value'])
        for version, (old, new, match, token) in enumerate([
            ('if failed {', 'if !failed {', 'live owner', 'a) } else'),
            ('return false', 'return true', 'different ownership', 'if !accept'),
            ('!failed, .owns', '!typo, .owns', 'named bool', '.take'),
        ], 2):
            changed = MOVE.replace(old, new)
            client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': version},
                                                   'contentChanges': [{'text': changed}]})
            errors = client.diagnostic(uri, contains=match)
            error = next(e for e in errors if match in e['message'])
            self.assertEqual(error['range']['start'], self.position(changed, token, 0), error)

    def test_unrelated_text_does_not_offer_contract_clauses(self):
        for source in ['// @(contract={.|})', 'x :: "@(contract={.|})"', '@(vet_ignore={.|})',
                       '@(contract={.read(xs)})\nf :: proc(xs: []int) { _ = xs.| }']:
            with self.subTest(source=source):
                _, _, _, result = self.complete('package main\n' + source + '\n')
                items = result.get('items', []) if isinstance(result, dict) else result or []
                self.assertFalse(any(i.get('detail') == 'Thor ownership contract' for i in items))

    def test_unsaved_caller_body_and_clause_diagnostics_without_vet(self):
        client, path = self.open(SAMPLE, vet=False)
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        for version, (old, new, match, token) in enumerate([
            ('_ = view[0]', 'delete(data); _ = view[0]', 'live owner', 'view[0]'),
            ('return xs', 'xs[0] = 1; return xs', 'written', 'contract='),
            ('.read(xs)', '.read(typo)', 'Unknown parameter', '.read(typo)'),
        ], 2):
            changed = SAMPLE.replace(old, new)
            client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': version},
                                                  'contentChanges': [{'text': changed}]})
            errors = client.diagnostic(uri, contains=match)
            error = next(e for e in errors if match in e['message'])
            self.assertEqual(error['range']['start'], self.position(changed, token, 0), error)
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 5},
                                              'contentChanges': [{'text': SAMPLE}]})
        client.diagnostic(uri, empty=True)
        self.assertEqual(path.read_text(), SAMPLE)
