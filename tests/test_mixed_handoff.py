"""Ownership oracles use independent branch and storage identities.

Only positive programs execute. A rejected twin must fail for the intended
reason, even after a warm build or an unrelated change to the same file.
"""
from itertools import product
import json
import unittest

from tests import test_rust_compiler as native
from verification.practical.disagreements import owners, replaced

SOURCES = {case.name.removeprefix('contract-'): case.source for case in owners()}
PROFILES = ((), ('-disable-assert',), native.UNCHECKED)


class Handoff(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def reject(self, src, reason, *, commands=('build', 'vet')):
        self.source.write_text(src)
        for command in commands:
            with self.subTest(action=command):
                process = self.invoke('rust', command, ['--diagnostic-format=json'])
                self.assertEqual(process.returncode, 1, process.stderr)
                errors = json.loads(process.stderr)['errors']
                self.assertTrue(errors)
                self.assertIn(reason, '\n'.join(m for e in errors for m in e['msgs']), errors)
                if reason != 'Undeclared name: N':
                    self.assertEqual(errors[0]['stage'], 'thor')

    def good(self, src, expected, *, safe=True):
        self.source.write_text(src)
        for flags in PROFILES:
            process = self.invoke('rust','run',flags)
            self.assertEqual(process.returncode, 0, process.stderr)
            self.assertEqual(process.stdout, expected)
        report = self.invoke('rust','vet',['--unverified','-json-errors'])
        self.assertEqual(report.returncode, 0, report.stderr)
        info = json.loads(report.stderr)['memory_safety']
        if safe:
            self.assertEqual(info['verdict'], 'safe', info)
            self.assertEqual(info['cleanup_budget_stops'], 0, info)
        self.assertEqual(info['leaks']['definite'], 0, info)

    def test_invalidating_all_copy_paths_against_live_return(self):
        text = SOURCES['product-handoff']
        for kind, old in [('owner','b'),('view','b[:]'),('subview','b[1:]')]:
            for use in ('fmt.println(old[0])', 'old[0] = 1', 'delete(old)'):
                with self.subTest(alias=kind, use=use):
                    variant = replaced(text, 'p, s := split(a, b)',
                                       f'old := {old}; p, s := split(a, b); {use}')
                    self.reject(variant, 'live owner')
        for before,after,reason in [
            ('split(a, b)', 'split(a, a)', 'may alias'),
            ('delete(s)', 'delete(b)', 'live owner'),
            ('delete(s)', '', 'cleanup or transfer'),
            ('delete(a)', 'delete(a); fmt.println(p[0])', 'live owner'),
            ('delete(a)', 'delete(p)', 'whole owner'),
            ('return xs[1:], data','return data[1:], data','ownership differs'),
            ('return xs[1:], data','return xs[1:], data[:]','borrowed'),
            ('return xs[1:], data','defer delete(data);return xs[1:], data','released'),
        ]:
            with self.subTest(after=after):
                self.reject(replaced(text,before,after),reason)

    def test_slots_read_only_on_unwind_and_return_owner_follows_the_selected_arm(self):
        text = replaced(SOURCES['product-handoff'], 'split(a, b)', 'split(a, b, false)')
        text = replaced(text, 'data: []int)', 'data: []int, left: bool)')
        text = replaced(text, 'return xs[1:], data', '''defer fmt.println(len(part))
    defer fmt.println(len(saved))
    if left {
        part, saved = xs[:1], data
        return
    }
    return xs[1:], data''')
        for reverse, flag in product((False,True),repeat=2):
            source = text
            if flag:
                source = replaced(source,'b, false','b, true').replace('a[1] = 31','a[0] = 31')
            if reverse:
                for before,after in [('part: []int, saved: []int','saved: []int, part: []int'),
                                     ('return xs[1:], data','return data, xs[1:]'),
                                     ('p, s :=','s, p :=')]:
                    source = replaced(source,before,after)
            with self.subTest(reverse=reverse, left=flag):
                self.good(source, '2\n' + ('1' if flag else '2') + '\n31\n47\n')
                self.reject(replaced(source,'        return\n','        delete(data); return\n'),
                            'live owner')
                self.reject(replaced(source,'defer fmt.println(len(saved))','defer delete(saved)'),
                            'named result')

    def test_swaps_replacement_and_drain(self):
        for key,before,after,reason in [
            ('product-swap','r.second, r.first','r.first, r.first','same owner'),
            ('product-replace','delete(c.inner.data)','delete(b.inner.data)','live owner'),
            ('product-replace','delete(c.inner.data)','','before replacing'),
            ('product-branch','part = xs[:1]','part = xs[:1];delete(saved)','released'),
            ('product-group','fmt.println(back[1])','delete(back)','whole owner'),
            ('mixed-projected','copy_first(row, b)','for entry in rows {delete(entry)};copy_first(row,b)','live owner'),
            ('mixed-list','row := rows[0]','row := rows[0]; delete(a)','live owner'),
            ('row-alias','clear_rows(rows)\n    delete(rows)','clear_rows(rows); alias[0]=0\n    delete(rows)','live owner'),
            ('parallel-write','.write(xs)','.read(xs)','is written'),
            ('captured-run','$N:int','N:int','fn safety'),
            ('captured-call','$N:int','N:int','Undeclared name: N'),
        ]:
            with self.subTest(case=key, after=after):
                self.reject(replaced(SOURCES[key],before,after),reason)

    def test_fns_branch_cleanup_callbacks_and_specialization(self):
        src = '''package main
import "core:fmt"
Read :: fn([]int) -> int
first :: fn(a: []int) -> int { a[0] }
forward :: fn(a: []$T, read: fn([]T)->T) -> T { read(a) }
choose :: fn(left:bool, cb:Read) -> []int {
    a := make([]int,2)
    b := make([]int,2)
    a[1]=7
    b[1]=4
    saved:=a[1:]
    other:=b[1:]
    if left {
        defer delete(b)
        a[0]=forward(other,cb)
        return a
    }
    defer delete(a)
    b[0]=forward(saved,cb)
    return b
}
main::proc(){
    x:=choose(true,first)
    defer delete(x)
    y:=choose(false,first)
    defer delete(y)
    fmt.println(x[0], x[1], y[0], y[1])
}
'''
        self.good(src,'4 7 7 4\n',safe=False)
        for owner, freed, view in [('a','b','other'),('b','a','saved')]:
            for change in ('early','double','kept','lost'):
                variant = {'early':f'delete({freed})', 'double':f'defer delete({freed});defer delete({freed})',
                           'kept':f'defer delete({owner})', 'lost':''}[change]
                with self.subTest(owner=owner,change=change):
                    self.reject(replaced(src,f'defer delete({freed})',variant),
                                'fn ownership' if change=='lost' else 'fn safety')

    def test_caller_lifetime_trace_requires_an_executed_in_bounds_read(self):
        from tests.test_practical_ownership import ACCESS
        calls = ['delete(a)\n    _ = first(view)', '_ = first(view)\n    delete(a)', '_ = first(view)']
        reads = ('v[0]', 'v[1]', 'v[-1]', 'v[-2]')
        other = ('len(v)', 'v[2]', 'v[-3]', 'v[0] if false else 0')
        for alias, expr, timing in product(('a', 'saved'), reads + other, range(3)):
            with self.subTest(alias=alias, expr=expr, timing=timing):
                src = ACCESS.replace('saved[1:]', alias+'[1:]').replace(calls[1], calls[timing])
                self.source.write_text(src.replace('v[0]', expr))
                report = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
                unsafe = timing == 0 and expr in reads
                self.assertEqual(report.returncode, 3 if unsafe else 0, report.stderr)
                info = json.loads(report.stderr)['memory_safety']
                expected = 'unsafe' if unsafe else 'undetermined' if timing == 0 else 'safe'
                self.assertEqual(info['verdict'], expected, info)
                if unsafe:
                    self.assertEqual([e['pos']['line'] for e in info['trace'][-3:]], [7, 2, 8])
                self.assertEqual(info['leaks']['unverified'], int(timing == 2), info)
