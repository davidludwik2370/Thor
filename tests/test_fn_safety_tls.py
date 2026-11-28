"""Experimental fn diagnostics preserve original LSP ranges and unsaved recovery."""
import json
import unittest
from tests import test_tls as base

class FnSafetyTLSTests(unittest.TestCase):
    setUpClass=classmethod(base.TLSTests.setUpClass.__func__)
    open=base.TLSTests.open
    hover=base.TLSTests.hover
    position=staticmethod(base.TLSTests.position)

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

    def test_proof_gap_is_information_and_strict_gap_is_error(self):
        text='package main\nf::fn(x:$T)->T{x}\nmain::proc(){}\n'
        for mode,severity in [('prototype',3),('strict',1)]:
            client,path=self.open(text,checker_args='--fn-safety='+mode+' --comptime=required')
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

    def test_callback_contract_error_points_to_the_calling_fn(self):
        text='// 😀 source\npackage main\napply::fn(cb:fn(int)->int)->int{cb(3)}\nf::fn()->int{cb:fn(int)->int;apply(cb)}\nmain::proc(){}\n'
        client,path=self.open(text,checker_args='--fn-safety=strict --comptime=required')
        findings=client.diagnostic(path.as_uri(),code='thor/fn-safety')
        issue=next(f for f in findings if f.get('code')=='thor/fn-safety')
        self.assertEqual(issue['range']['start'],self.position(text,'apply(cb)',0))
        changed=text.replace('cb:fn(int)->int;','cb:=fn(x:int)->int{x*x};')
        client.notifications.clear()
        client.send('textDocument/didChange',{'textDocument':{'uri':path.as_uri(),'version':2},'contentChanges':[{'text':changed}]})
        client.diagnostic(path.as_uri(),empty=True)

if __name__=='__main__':unittest.main()
