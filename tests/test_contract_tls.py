"""Live TLS contract completion, hover, unsaved edits and source ranges."""
import unittest

from tests import test_vet_ignore_sets_tls as rules

CLAUSES = {'read', 'write', 'exclusive', 'consume', 'take', 'owns', 'drain', 'return_view', 'return_owned'}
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
            ('return xs', 'xs[0] = 1; return xs', 'written', '.read(xs)'),
            ('.read(xs)', '.read(typo)', 'Unknown parameter', '.read(typo)'),
        ], 2):
            changed = SAMPLE.replace(old, new)
            client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': version},
                                                  'contentChanges': [{'text': changed}]})
            errors = client.diagnostic(uri, contains=match)
            error = next(e for e in errors if match in e['message'])
            self.assertEqual(error['range']['start'], self.position(changed, token, 0), error)
            if match in ('written', 'live owner'):
                previous = 'xs[0] = 1' if match == 'written' else 'delete(data)'
                note = error['relatedInformation'][0]['location']
                self.assertEqual(note['range']['start'], self.position(changed, previous, 0))
                self.assertEqual(note['range']['end'], self.position(changed, previous, len(previous)))
                if match == 'written':
                    self.assertIn('.write(xs)', error['message'])
                    self.assertEqual(error['range']['end'], self.position(changed, token, len(token)))
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 5},
                                              'contentChanges': [{'text': SAMPLE}]})
        client.diagnostic(uri, empty=True)
        self.assertEqual(path.read_text(), SAMPLE)

    def test_exclusive_and_multiple_source_completion(self):
        for marker, expected in [
            ('.exclusive(|)', {'a', 'b', 'c'}),
            ('.return_view(a, |)', {'b', 'c'}),
            ('.return_view(a, /* comment */ b, |)', {'c'}),
            ('.return_view(a, b, |c), .exclusive(a)', {'c'}),
            ('.return_view(a, b, c), .|', CLAUSES),
        ]:
            with self.subTest(marker=marker):
                src = ('package main\n@(contract={' + marker + '})\n'
                       'pick :: proc(a,b,c: []int, n:int, rows:[][]int) {}\n')
                _, _, _, result = self.complete(src, trigger=None)
                self.assertEqual({item['label'] for item in result['items']}, expected, result)

    def test_exclusive_hover_and_cross_arm_diagnostic_while_typing(self):
        from tests.test_project_ownership_flow import CHOOSE, EDIT, INIT, DONE, program
        text = program(CHOOSE + EDIT, INIT+'v:=choose(a,b,len(a)>0); _=v[0]; increment(b); '+DONE)
        client, path = self.open(text, vet=False)
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        for name, word in [('exclusive', 'overlap'), ('return_view', 'last use')]:
            hover = self.hover(client, path, text, name)
            self.assertIn(word, hover['contents']['value'])
        for version, (before, after, match) in enumerate([
            ('_=v[0]; increment(b)', 'increment(b); _=v[0]', 'exclusive'),
            ('_=v[0]; increment(b)', 'delete(a); _=v[0]', 'invalidated all aliases'),
        ], 2):
            changed = text.replace(before, after)
            client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': version},
                                                   'contentChanges': [{'text': changed}]})
            errors = client.diagnostic(uri, contains=match)
            found = next(e for e in errors if match in e['message'])
            self.assertEqual(found['range']['start'], self.position(changed, 'v[0]', 0), found)
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 4},
                                               'contentChanges': [{'text': text}]})
        client.diagnostic(uri, empty=True)

    def test_next_iteration_diagnostic_points_to_stale_view(self):
        from tests.test_project_ownership_flow import CHOOSE, program
        text = program(CHOOSE, """
    a := make([dynamic]int, 4)
    part := choose(a[:], a[:], true)
    for i in 0..<2 { _ = part[i] }
    append(&a, 1)
    delete(a)
""")
        client, path = self.open(text, vet=False)
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        changed = text.replace('part[i] }\n    append(&a, 1)', 'part[i]; append(&a, 1) }')
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                               'contentChanges': [{'text': changed}]})
        errors = client.diagnostic(uri, contains='growth')
        found = next(e for e in errors if 'growth' in e['message'])
        self.assertEqual(found['range']['start'], self.position(changed, 'part[i]', 0))
        self.assertEqual(found['range']['end'], self.position(changed, 'part[i]', len('part')))
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 3},
                                               'contentChanges': [{'text': text}]})
        client.diagnostic(uri, empty=True)
        self.assertEqual(path.read_text(), text)

    def test_generic_ownership_fields(self):
        from tests.test_project_ownership_advanced import GENERIC
        for path, partial, expected in [
            ('.consume(b.value.numbers)', '.consume(b.|)', 'value'),
            ('.consume(b.value.numbers)', '.consume(b.value.|)', 'numbers'),
            ('.read(b.value)', '.read(b.|)', 'value')]:
            _,_,_,result=self.complete(GENERIC.replace(path,partial),trigger=None)
            self.assertEqual({i['label'] for i in result['items']}, {expected},partial)

    def test_nested_result_paths(self):
        from tests.test_project_ownership_advanced import BUNDLE
        for fragment, names in [
            ('.return_owned(|)', {'result'}),
            ('.return_owned(result.|)', {'inner','part'}),
            ('.return_owned(result.inner.|)', {'data'}),
            ('.return_view(result.part, |)', {'xs'}),
        ]:
            text=BUNDLE.replace('.return_owned(result.inner.data)',fragment)
            _,_,_,result=self.complete(text,trigger=None)
            self.assertEqual({i['label'] for i in result['items']}, names, fragment)

    def test_record_paths_callback_signatures_and_named_results(self):
        for marker, expected in [
            ('.read(p.|)', {'inner','other'}),
            ('.consume(p.inner.|)', {'xs', 'ys'}),
            ('.return_owned(|)', {'part','fresh'}),
            ('.return_view(|)', {'part','fresh'}),
            ('.return_view(part, |)', {'p', 'xs'}),
            ('.return_view(part, xs, p.inner.|)', {'xs', 'ys'}),
            ('.return_view(part, p.inner.xs, p.inner.|)', {'ys'}),
            ('.return_view(part, p.inner.xs, |)', {'p', 'xs'}),
        ]:
            text=('package main\nInner :: struct { xs, ys: []int, n:int }\n'
                  'Pair :: struct { inner: Inner, other: []int }\n'
                  '@(contract={'+marker+'})\npick :: proc(p:Pair, xs:[]int) -> (part, fresh: []int, n:int) {}\n')
            with self.subTest(marker=marker):
                _,_,_,result=self.complete(text,trigger=None)
                self.assertEqual({i['label'] for i in result['items']},expected,result)
        cb='package main\n@(contract={.read(|)})\nReader :: proc(a: []int, n:int) -> int\n'
        _,_,_,result=self.complete(cb,trigger=None)
        self.assertEqual({i['label'] for i in result['items']},{'a'})

    def test_shared_package_completions(self):
        text = 'package main\nimport "thor:shared"\nmain :: proc(){ x:=shared.| }\n'
        _, _, _, result = self.complete(text)
        names = {item['label'] for item in result['items']}
        self.assertTrue({'create','try_read','try_write','release','upgrade','downgrade','create_copy','replace_copy','free_snapshot','snapshot','copy_slice','child','create_child'} <= names, names)

    def test_worker_api_and_unsaved_alias_diagnostic(self):
        from tests.test_safe_rust_compatibility import PARALLEL
        text = 'package main\nimport w "thor:workers"\nmain :: proc(){ x:=w.| }\n'
        _, _, _, result = self.complete(text)
        names = {item['label'] for item in result['items']}
        self.assertTrue({'spawn', 'join', 'read', 'write', 'split_write', 'wait',
                         'cell', 'start_cell', 'retain', 'downgrade', 'upgrade', 'read_lock',
                         'lock', 'unlock', 'channel', 'listen', 'send', 'counter', 'start_counter',
                         'store', 'load', 'add', 'Shared', 'Read_Guard', 'Write_Guard',
                         'partition', 'write_range', 'message', 'queue', 'submit', 'receive', 'close',
                         'cancel', 'compare_exchange', 'exchange', 'fetch_add', 'fetch_sub',
                         'fetch_and', 'fetch_or', 'fetch_xor'} <= names, names)
        _, _, _, copies = self.complete(text.replace("thor:workers","thor:worker_copy"))
        self.assertTrue({'cell_copy', 'snapshot', 'replace_copy', 'free_snapshot'}
                        <= {item['label'] for item in copies['items']}, copies)
        for name, message, token in [('exclusive worker', 'exclusive access', 'a[0]; w.wait'),
                                     ('shared readers','before writing','a[0]=1'),
                                     ('independent intervals','overlap live work','w.write_range(a,1'),
                                     ('locked snapshot','before calling free_snapshot','p.data[0]') ]:
            pair = next(p for p in PARALLEL if p.name == name)
            client, path = self.open(pair.thor, vet=False)
            uri = path.as_uri()
            client.diagnostic(uri, empty=True)
            changed = pair.invalid('thor')
            client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                                   'contentChanges': [{'text': changed}]})
            errors = client.diagnostic(uri, contains=message)
            error = next(e for e in errors if message in e['message'])
            self.assertEqual(error['range']['start'], self.position(changed, token, 0), error)
            self.assertEqual(path.read_text(), pair.thor)

    def test_unsaved_partial_move_callback_and_relocation_errors(self):
        from tests.test_project_contract_composition import RECORD, CALLBACK, DYNAMIC
        from tests.test_project_ownership_advanced import BUNDLE, GENERIC, CURSOR, ROUTE
        # Give the wrapper's contract a unique spelling for the diagnostic range check.
        wrapper = ROUTE.replace("contract={.read(p.a)", "contract={ .read(p.a)", 1)
        for text, before, after, message, token in [
            (BUNDLE, "_=b.inner.data[0]", "_=alias.part[0]", "live owner", "alias.part[0]"),
            (GENERIC, "_=u[0]", "_=v[0]", "live owner", "v[0]\n    delete(y.value)"),
            (CURSOR, "_=c.remaining[0]", "delete(a); _=c.remaining[0]", "live owner", "c.remaining[0]"),
            (ROUTE, "via(pair,pick)", "via(pair,nil)", "nil or unknown target", "nil"),
            (wrapper, "r.part.data,x.a,x.b", "r.part.data,x.a",
             "Describe each returned slice field", "contract={.read(p.a)"),
            (RECORD, "_=view[0]", "_=alias.b[0]", "live owner", "alias.b[0]"),
            (DYNAMIC, "append(&a.data,2)", "append(&a.data,2); _=b[2]", "live owner", "b[2]"),
            (CALLBACK, "return tail(xs)", "xs[0]=9; return tail(xs)", "Callback ownership", "invoke(a,get)"),
        ]:
            with self.subTest(message=message, token=token):
                client, path = self.open(text, vet=False)
                uri = path.as_uri()
                client.diagnostic(uri, empty=True)
                changed = text.replace(before, after)
                client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                                      'contentChanges': [{'text': changed}]})
                errors = client.diagnostic(uri, contains=message)
                error = next(e for e in errors if message in e['message'])
                self.assertEqual(error['range']['start'], self.position(changed, token, 0), error)
                self.assertEqual(path.read_text(), text)

    def test_deferred_contract_read_after_unsaved_cleanup_reordering(self):
        from tests.test_memory_interactions import deferred
        cleanup = 'defer delete(a)'
        read = 'defer { /* 😀 */ n = saved[0] }'
        good = deferred(cleanup + '\n        ' + read)
        bad = deferred(read + '\n        ' + cleanup)
        client, path = self.open(good, vet=False)
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        for version, text in enumerate((bad, good), 2):
            client.notifications.clear()
            client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': version},
                                                   'contentChanges': [{'text': text}]})
            if text == good:
                client.diagnostic(uri, empty=True)
                continue
            errors = client.diagnostic(uri, contains='requires a live owner')
            error = next(e for e in errors if 'requires a live owner' in e['message'])
            self.assertEqual(error['range']['start'], self.position(text, 'saved[0]', 0), error)
            self.assertEqual(error['range']['end'], self.position(text, 'saved[0]', len('saved')), error)
        self.assertEqual(path.read_text(), good)

    def test_worker_argument_points_to_earlier_release_not_a_pending_worker(self):
        good = '''package main
import w "thor:workers"
Pair :: struct { left, right: []int }
inspect :: proc(p: Pair) { _ = p.right[0] }
main :: proc() {
    a := make([]int, 1)
    b := make([]int, 1)
    payload := Pair{a, b}
    /* 😀 */ job := w.read(payload, inspect)
    w.wait(job)
    delete(a)
    delete(b)
}
'''
        client, path = self.open(good, vet=False)
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        bad = good.replace('    delete(a)\n', '').replace('job :=', 'delete(a); job :=')
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                              'contentChanges': [{'text': bad}]})
        errors = client.diagnostic(uri, contains='already released or moved')
        error = next(e for e in errors if 'already released or moved' in e['message'])
        self.assertNotIn('conflicting workers', error['message'])
        self.assertEqual(error['range']['start'], self.position(bad, 'payload, inspect', 0))
        self.assertEqual(error['range']['end'], self.position(bad, 'payload, inspect', len('payload')))
        location = error['relatedInformation'][0]['location']
        self.assertEqual(location['uri'], uri)
        self.assertEqual(location['range']['start'], self.position(bad, 'delete(a)', 0))
        self.assertEqual(location['range']['end'], self.position(bad, 'delete(a)', len('delete(a)')))
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 3},
                                              'contentChanges': [{'text': good}]})
        client.diagnostic(uri, empty=True)

    def test_worker_callback_points_to_operation_and_borrow(self):
        from tests.test_worker_interactions import INLINE
        client, path = self.open(INLINE, vet=False)
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        api = self.hover(client, path, INLINE, 'partition')
        self.assertIn('workers.partition :: proc', api['contents']['value'])
        self.assertIn('borrows end before return', api['contents']['value'])
        worker = self.hover(client, path, INLINE, 'fill')
        self.assertIn('#mut part: []Row', worker['contents']['value'])
        definition = client.request('textDocument/definition', {
            'textDocument': {'uri': uri}, 'position': self.position(INLINE, 'partition')})
        self.assertTrue(definition['uri'].endswith('/workers/jobs.odin'), definition)
        changed = INLINE.replace('for &row in part', '/* 😀 */ delete(part); for &row in part')
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                              'contentChanges': [{'text': changed}]})
        errors = client.diagnostic(uri, contains='borrows')
        error = next(e for e in errors if 'borrows' in e['message'])
        self.assertEqual(error['range']['start'], self.position(changed, 'delete(part)', 0))
        self.assertEqual(error['range']['end'], self.position(changed, 'delete(part)', 12))
        note = error['relatedInformation'][0]
        self.assertEqual(note['location']['range']['start'], self.position(changed, 'w.partition', 0))
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 3},
                                              'contentChanges': [{'text': INLINE}]})
        client.diagnostic(uri, empty=True)
