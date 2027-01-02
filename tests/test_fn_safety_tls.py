"""Checked fn diagnostics preserve original LSP ranges and unsaved recovery."""
import json
import unittest
from tests import test_tls as base

class FnSafetyTLSTests(unittest.TestCase):
    setUpClass=classmethod(base.TLSTests.setUpClass.__func__)
    open=base.TLSTests.open
    hover=base.TLSTests.hover
    position=staticmethod(base.TLSTests.position)

    def test_repeated_error_does_not_blame_skipped_cleanup(self):
        text = """package main
f :: fn() -> int {
    saved := make([]int,1)
    defer delete(saved)
    row := make([]int,1)
    delete(row)
    for i in 0..<20 { _ = row[0] }
    return 0
}
main :: proc() {}
"""
        client, path = self.open(text, checker_args='--comptime=required')
        uri = path.as_uri()
        findings = client.diagnostic(uri, code='thor/fn-safety')
        errors = [issue for issue in findings if issue['severity'] == 1]
        self.assertEqual([issue['code'] for issue in errors], ['thor/fn-safety'])
        self.assertEqual(errors[0]['range']['start'], self.position(text, 'row[0]', 0))
        client.notifications.clear()
        client.send('textDocument/didChange', {
            'textDocument': {'uri':uri, 'version':2},
            'contentChanges': [{'text':text.replace('delete(row)', 'defer delete(row)')}]})
        client.diagnostic(uri, empty=True)

    def test_repeated_condition_tracks_the_saved_view_across_edits(self):
        from verification.practical import memory_cases

        examples = {p.name: p.source for p in memory_cases.routes() if p.checked}
        bad = examples['route-slot-index-copy-b-now-fn']
        good = examples['route-slot-index-copy-a-now-fn']
        client, path = self.open(bad, checker_args='--comptime=required')
        uri = path.as_uri()
        for version, text in enumerate((bad, good, bad), 1):
            if version > 1:
                client.notifications.clear()
                client.send('textDocument/didChange', {
                    'textDocument': {'uri': uri, 'version': version},
                    'contentChanges': [{'text': text}]})
            if text == good:
                client.diagnostic(uri, empty=True)
                continue
            findings = client.diagnostic(uri, code='thor/fn-safety')
            errors = [f for f in findings if f['severity'] == 1]
            self.assertEqual([f['code'] for f in errors], ['thor/fn-safety'])
            self.assertEqual(errors[0]['range']['start'], self.position(text, 'saved[0]', 0))
            self.assertIn('released', errors[0]['message'])

    def test_named_format_owner_error_and_unsaved_repair(self):
        text = 'package main\nf::fn(n:int)->string{ /* 🪴 */ x:=f"{n}"; return f"{n}" }\nmain::proc(){}\n'
        client, path = self.open(text, checker_args='--comptime=required')
        uri = path.as_uri()
        findings = client.diagnostic(uri, code='thor/fn-owner-cleanup')
        issue, = findings
        self.assertEqual(issue['severity'], 1)
        self.assertEqual(issue['range']['start'], self.position(text, 'x:=', 0))
        self.assertEqual(issue['range']['end'], self.position(text, 'x:=', 1))
        self.assertEqual(issue.get('relatedInformation', []), [])
        early_exit = text.replace('x:=f"{n}"; return f"{n}"',
                                  'label:=\n    f"{n}"; if n==0 { return f"early {n}" }; return label')
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                               'contentChanges': [{'text': early_exit}]})
        issue, = client.diagnostic(uri, code='thor/fn-owner-cleanup', contains="named allocation 'label'")
        self.assertEqual(issue['range']['start'], self.position(early_exit, 'label:=', 0))
        locations = [note['location'] for note in issue['relatedInformation']]
        self.assertEqual([base.file_uri_key(loc['uri']) for loc in locations], [base.file_uri_key(uri)] * 2)
        self.assertEqual([loc['range'] for loc in locations], [
            {'start': self.position(early_exit, token, 0),
             'end': self.position(early_exit, token, len(token))}
            for token in ('f"{n}"', 'return f"early {n}"')])
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 3},
                                               'contentChanges': [{'text': text.replace('x:=', 'x ~:=')}]})
        client.diagnostic(uri, empty=True)

    def test_whole_array_transfer_and_unsaved_overwrite_or_release(self):
        safe = ('package main\nf::fn(i:int)->[2][]int{\n'
                '    row:=make([]int,1); rows:[2][]int; rows[i]=row\n'
                '    return rows\n}\nmain::proc(){}\n')
        client, path = self.open(safe, checker_args='--comptime=required')
        uri = path.as_uri()
        client.diagnostic(uri, empty=True)
        for version, (edit, code, token) in enumerate((
                ('rows[i]=nil', 'thor/fn-owner-cleanup', 'row:='),
                ('delete(row)', 'thor/fn-safety', 'return rows'),
                ('', None, None)), 2):
            text = safe.replace('    return rows', f'    {edit}\n    return rows')
            client.notifications.clear()
            client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': version},
                                                   'contentChanges': [{'text': text}]})
            if code:
                findings = client.diagnostic(uri, code=code)
                issue, = [f for f in findings if f.get('code') == code]
                self.assertEqual(issue['range']['start'], self.position(text, token, 0))
                self.assertEqual(issue['severity'], 1)
            else:
                client.diagnostic(uri, empty=True)

    def test_relocated_branch_view_and_unsaved_repair(self):
        text = """package main
read_view :: proc(flag: bool) -> int {
    xs := make([dynamic]int, 1, 2)
    view := xs[:]
    if flag { reserve(&xs, 16) }
    n := view[0]
    reserve(&xs, 128)
    delete(xs)
    return n
}
checked :: fn(flag: bool) -> int { read_view(flag) }
main :: proc() {}
"""
        client, path = self.open(text, checker_args='--comptime=required')
        uri = path.as_uri()
        findings = client.diagnostic(uri, code='thor/fn-safety')
        start = self.position(text, 'view[0]', 0)
        self.assertTrue(any(f.get('code') == 'thor/fn-safety' and f['range']['start'] == start
                            for f in findings), findings)
        fixed = text.replace('reserve(&xs, 16) }', 'reserve(&xs, 16); view = xs[:] }')
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                               'contentChanges': [{'text': fixed}]})
        client.diagnostic(uri, empty=True)

    def test_known_nil_diagnostic_recovers_with_a_runtime_callback(self):
        text = "package main\napply::fn(input:fn()->int)->int{cb:fn()->int;return cb()}\nmain::proc(){}\n"
        client, path = self.open(text, checker_args='--comptime=required')
        findings = client.diagnostic(path.as_uri(), code='thor/fn-safety')
        issue = next(f for f in findings if 'callback is nil' in f['message'])
        self.assertEqual(issue['range']['start'], self.position(text, 'cb()', 0))
        fixed = text.replace('cb:fn()->int;', 'cb:=input;')
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': path.as_uri(), 'version': 2},
                                               'contentChanges': [{'text': fixed}]})
        client.diagnostic(path.as_uri(), empty=True)

    def test_proc_passing_released_view_reports_the_call_and_recovers(self):
        text = """package main
size :: fn(row:[]int)->int {len(row)}
main :: proc(){
    row:=make([]int,3); view:=row[1:]; delete(row)
    _=size(view)
}
"""
        client, path = self.open(text, checker_args='--vet=lifetime --comptime=required')
        uri = path.as_uri()
        findings = client.diagnostic(uri, code='thor/lifetime')
        fault = next(f for f in findings if f.get('code') == 'thor/lifetime')
        self.assertEqual(fault['range']['start'], self.position(text, 'size(view)', 0))
        self.assertEqual(fault['range']['end'], self.position(text, 'size(view)', len('size(view)')))
        changed = text.replace('delete(row)', 'defer delete(row)')
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
                                              'contentChanges': [{'text': changed}]})
        client.diagnostic(uri, empty=True)

    def test_alias_lifetime_error_and_unsaved_recovery(self):
        text='// 😀 source\npackage main\nf::fn()->int{a:=make([]int,1);b:=a;delete(a);b[0]}\nmain::proc(){}\n'
        client,path=self.open(text,checker_args='--fn-safety=prototype --comptime=required')
        findings=client.diagnostic(path.as_uri(),code='thor/fn-safety')
        issue=next(f for f in findings if f.get('code')=='thor/fn-safety')
        self.assertEqual(issue['range']['start'],self.position(text,'b[0]',0))
        self.assertEqual(issue['range']['end'],self.position(text,'b[0]',4))
        changed=text.replace('delete(a);b[0]','x:=b[0];delete(a);return x')
        client.notifications.clear()
        client.send('textDocument/didChange',{'textDocument':{'uri':path.as_uri(),'version':2},'contentChanges':[{'text':changed}]})
        client.diagnostic(path.as_uri(),empty=True)
        self.assertIn('fn',json.dumps(self.hover(client,path,changed,'f::')))

    def test_parallel_job_diagnostic_recovers_when_cells_are_disjoint(self):
        text = ('package main\nimport "thor:basic"\nset::proc(p:^int){p^=5}\n'
                'read::fn()->int{a:[2]int;basic.pmap([]^int{&a[0],&a[0]},set);a[0]}\nmain::proc(){}\n')
        client, path = self.open(text, checker_args='--comptime=required')
        findings = client.diagnostic(path.as_uri(), code='thor/fn-safety-unverified')
        issue = next(f for f in findings if 'disjoint' in f['message'])
        self.assertEqual(issue['range']['start'], self.position(text, 'basic.pmap', 0))
        fixed = text.replace('&a[0],&a[0]', '&a[0],&a[1]')
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': path.as_uri(), 'version': 2},
                                               'contentChanges': [{'text': fixed}]})
        client.diagnostic(path.as_uri(), empty=True)

    def test_proof_gap_is_information_and_strict_gap_is_error(self):
        text='package main\nf::fn()->int{r:struct{n:int};p:=&r.n;return p^}\nmain::proc(){}\n'
        for mode,severity,extra in [('prototype',3,' -no-bounds-check'),('strict',1,'')]:
            client,path=self.open(text,checker_args='--fn-safety='+mode+' --comptime=required'+extra)
            findings=client.diagnostic(path.as_uri(),code='thor/fn-safety-unverified')
            issue=next(f for f in findings if f.get('code')=='thor/fn-safety-unverified')
            self.assertEqual(issue['severity'],severity)
            self.assertIn('incomplete check',issue['message'])

    def test_switch_heap_and_recursive_errors_recover_after_unsaved_edits(self):
        cases=[
            ('f::fn(n:int)->int{xs:=make([]int,1);switch n{case 0:delete(xs);case:};xs[0]}',
             'f::fn(n:int)->int{xs:=make([]int,1);switch n{case 0:delete(xs);return 1;case:};v:=xs[0];delete(xs);return v}','xs[0]'),
            ('f::fn()->int{rows:=make([][]int,1);alias:=rows;xs:=make([]int,1);alias[0]=xs;delete(xs);rows[0][0]}',
             'f::fn()->int{rows:=make([][]int,1);alias:=rows;xs:=make([]int,1);alias[0]=xs;v:=rows[0][0];delete(xs);delete(rows);return v}','rows[0][0]'),
            ('f::fn(n:int)->int{if n>0{return f(n-1)};xs:=make([]int,1);delete(xs);xs[0]}',
             'f::fn(n:int)->int{if n>0{return f(n-1)};xs:=make([]int,1);v:=xs[0];delete(xs);return v}','xs[0]'),
        ]
        for bad,safe,needle in cases:
            with self.subTest(body=bad):
                text='// 😀 source\npackage main\n'+bad+'\nmain::proc(){}\n'
                client,path=self.open(text,checker_args='--fn-safety=strict --comptime=required')
                findings=client.diagnostic(path.as_uri(),code='thor/fn-safety')
                issue=next(f for f in findings if f.get('code')=='thor/fn-safety')
                self.assertEqual(issue['range']['start'],self.position(text,needle,0))
                changed=text.replace(bad,safe)
                client.notifications.clear()
                client.send('textDocument/didChange',{'textDocument':{'uri':path.as_uri(),'version':2},'contentChanges':[{'text':changed}]})
                client.diagnostic(path.as_uri(),empty=True)
                self.assertIn('fn',json.dumps(self.hover(client,path,changed,'f::')))

    def test_forwarded_nil_checks_the_invocation_in_its_own_body(self):
        text = ('package main\napply::fn(cb:fn(int)->int)->int{cb(3)}\n'
                'f::fn()->int{cb:fn(int)->int;apply(cb)}\nmain::proc(){}\n')
        client, path = self.open(text, checker_args='--comptime=required')
        client.diagnostic(path.as_uri(), empty=True)
        changed = text.replace('apply(cb)', 'cb(3)')
        client.notifications.clear()
        client.send('textDocument/didChange', {'textDocument': {'uri': path.as_uri(), 'version': 2},
                                               'contentChanges': [{'text': changed}]})
        findings = client.diagnostic(path.as_uri(), code='thor/fn-safety')
        issue = next(f for f in findings if 'callback is nil' in f['message'])
        self.assertEqual(issue['range']['start'], self.position(changed, 'int;cb(3)', len('int;')))

    def test_managed_growth_opaque_and_nullable_contracts_recover(self):
        cases=[
            ('Box::struct{value:Integer}\nf::fn()->int{a:=Box{3};b:=a;delete(a.value);if b.value==3{return 3};return 0}',
             'Box::struct{value:Integer}\nf::fn()->int{a:=Box{3};b:=a.value;delete(a.value);v:=b==3;delete(b);if v{return 3};return 0}','b.value==3'),
            ('f::fn()->int{xs:=make([dynamic]int,1,4);view:=xs[:];reserve(&xs,8);v:=view[0];delete(xs);return v}',
             'f::fn()->int{xs:=make([dynamic]int,1,4);view:=xs[:];reserve(&xs,4);v:=view[0];delete(xs);return v}','view[0]'),
            ('f::fn(cb:fn()->[][]int)->int{out:=cb();delete(out[0]);v:=out[0][0];delete(out);return v}',
             'f::fn(cb:fn()->[][]int)->int{out:=cb();v:=out[0][0];delete(out[0]);delete(out);return v}','out[0][0]'),
            ('drop::proc(p:^int,xs:[]int){if p==nil{delete(xs)}}\nf::fn()->int{p:^int;xs:=make([]int,1);drop(p,xs);xs[0]}',
             'drop::proc(p:^int,xs:[]int){if p==nil{delete(xs)}}\nf::fn()->int{p:^int;xs:=make([]int,1);v:=xs[0];drop(p,xs);return v}','xs[0]'),
        ]
        cases.append((
            'f::fn(cb:fn()->[][]int)->[][]int{out:=cb();delete(out[0]);return out}',
            'f::fn(cb:fn()->[][]int)->[][]int{out:=cb();delete(out[0]);out[0]=make([]int,1);return out}',
            'return out',
        ))
        for bad,safe,needle in cases:
            with self.subTest(body=bad):
                text='// 😀 source\npackage main\n'+bad+'\nmain::proc(){}\n'
                client,path=self.open(text,checker_args='--fn-safety=strict --comptime=required')
                findings=client.diagnostic(path.as_uri(),code='thor/fn-safety')
                issue=next(f for f in findings if f.get('code')=='thor/fn-safety')
                self.assertEqual(issue['range']['start'],self.position(text,needle,0))
                changed=text.replace(bad,safe)
                client.notifications.clear()
                client.send('textDocument/didChange',{'textDocument':{'uri':path.as_uri(),'version':2},'contentChanges':[{'text':changed}]})
                client.diagnostic(path.as_uri(),empty=True)

    def test_default_header_pointer_error_and_unsaved_recovery(self):
        bad='f::fn()->int{xs:=make([]int,1);p:^[]int=new_clone(xs);delete(xs);v:=p[0];free(p);return v}'
        safe=bad.replace('delete(xs);v:=p[0]', 'v:=p[0];delete(xs)')
        text='// 😀 source\npackage main\n'+bad+'\nmain::proc(){}\n'
        client,path=self.open(text,checker_args='--comptime=required')
        findings=client.diagnostic(path.as_uri(),code='thor/fn-safety')
        issue=next(f for f in findings if f.get('code')=='thor/fn-safety')
        self.assertEqual(issue['range']['start'],self.position(text,'p[0]',0))
        client.notifications.clear()
        client.send('textDocument/didChange',{'textDocument':{'uri':path.as_uri(),'version':2},'contentChanges':[{'text':text.replace(bad,safe)}]})
        client.diagnostic(path.as_uri(),empty=True)

    def test_default_gap_is_actionable_and_not_a_vet_suppression(self):
        text='package main\n@(vet_ignore={.lifetime_unknown})\nf::fn()->int{r:struct{n:int};p:=&r.n;return p^}\nmain::proc(){}\n'
        client,path=self.open(text,checker_args='--comptime=required')
        findings=client.diagnostic(path.as_uri(),code='thor/fn-safety-unverified')
        issue=next(f for f in findings if f.get('code')=='thor/fn-safety-unverified')
        self.assertEqual(issue['severity'],1)
        self.assertIn('cannot prove',issue['message'])
        self.assertIn('make ownership explicit',issue['message'])

if __name__=='__main__':unittest.main()
