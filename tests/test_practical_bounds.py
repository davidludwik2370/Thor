"""Exhaustion and compiler controls for the Step 6 finite families."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import subprocess
import unittest

from tests import test_rust_compiler as native
from verification.practical import bounded as b, checks as ch


class FiniteModels(unittest.TestCase):
    def test_every_program_counted_once_per_family(self):
        groups = list(b.products())
        self.assertEqual(len(groups),18)
        for key,probes in groups:
            read = key.startswith('read-')
            self.assertEqual(len(probes),64 if read else 100,key)
            # Ignore generated names so a repeated decision cannot pad the set.
            shapes = {p.text[1:] for p in probes}
            self.assertEqual(len(shapes),len(probes),key)
            self.assertEqual(sum(not p.errors for p in probes),16,key)
        plan = list(b.plan())
        self.assertEqual(len(plan),380)
        for profile in ch.PROFILES:
            jobs = [j for j in plan if j.profile==profile]
            totals = Counter()
            for job in jobs:
                totals[job.status] += job.units
                if job.case.error:
                    self.assertNotIn('fmt.println(',job.case.source)
                    self.assertNotIn('#run',job.case.source)
                    self.assertEqual(job.command,'build')
            self.assertEqual(totals,{'matched':288,'rejected':936})

    def test_read_oracle_for_each_entry(self):
        for mode,kind,cleanup in product(b.MODES,b.CALLS,('explicit','defer')):
            for left,right in product(b.READ_ARMS,repeat=2):
                p = b.read_fixture('test',(left,right),mode,kind,cleanup)
                for i,(owner,tail,stale) in enumerate((left,right)):
                    values = b.ROWS[owner][int(tail):]
                    wants_last = kind in ('argument','generic') or kind=='selected' and i==0
                    expected = None if stale else values[-1 if wants_last else 0]
                    self.assertEqual(p.values[i],expected)
                self.assertEqual(bool(p.errors),left[2] or right[2])
                for line,code,_ in p.errors:
                    self.assertIn('answer :=',p.text[line-1])
                    self.assertEqual(code,'thor/fn-safety')

    def test_returns_classify_missing_and_released_separately(self):
        for mode in b.MODES:
            for left,right in product(b.RETURN_ARMS,repeat=2):
                p = b.transfer_fixture('test',(left,right),mode)
                missing = {p.text[line-1][0] for line,code,_ in p.errors if code=='thor/fn-owner-cleanup'}
                expired = {line for line,code,_ in p.errors if code=='thor/fn-safety'}
                dropped = {owner for owner,action in (left,right) if action.endswith(owner)}
                self.assertEqual(bool(expired),bool(dropped))
                for owner in b.ROWS:
                    kept = all(owner==result or action.endswith(owner) for result,action in (left,right))
                    self.assertEqual(owner not in missing,kept)
                for line in expired:
                    self.assertTrue(p.text[line-1].startswith('return'))

    def test_isolation_and_partial_rejection(self):
        name,probes = next(b.products())
        valid = next(p for p in probes if not p.errors)
        invalid = [p for p in probes if p.errors]
        with self.assertRaisesRegex(ValueError,'mixed'):
            b.assemble(name,name,[valid,invalid[0]])
        batch = b.assemble(name,name,invalid[:3])
        job = ch.Job(batch,'build','checked','normal')
        path = Path('x.thor').resolve()
        errors = [dict(type='error',pos=dict(file=str(path),line=line),code=code,msgs=[msg])
                  for line,code,msg in batch.error.expected]
        for bad in [errors[:-1],errors+errors[:1],errors[1:]+[dict(errors[0],code='other')]]:
            response = subprocess.CompletedProcess([],1,'',json.dumps(dict(errors=bad)))
            with self.assertRaises(ValueError):
                ch.diagnostic(response,job,path)


def loop(yes,no,result,*,limit=1,read=False):
    ret = '[2][]int' if result=='rows' else 'int'
    body = '_ = x[0]' if read else ''
    return f"""package main
select :: fn(flag:bool, index:int) -> {ret} {{
    x := make([]int,1)
    x[0] = 5
    rows: [2][]int
    for k in 0..<{limit} {{
        {body}
        if flag {{ {yes} }} else {{ {no} }}
    }}
    return {result}
}}
main :: proc() {{}}
"""


class Continuations(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    def check(self,source,flags=()):
        self.source.write_text(source)
        result = self.invoke('rust','check',['-json-errors',*flags])
        diagnostics = json.loads(result.stderr)['errors']
        errors = {(item['pos']['line'],item['code']) for item in diagnostics if item['type']=='error'}
        self.assertEqual(result.returncode,int(bool(errors)),result.stderr)
        return errors

    def test_last_iteration_preserves_both_continuations(self):
        for reverse,branch in product([False,True],['','; continue']):
            arms = ('rows[index] = x'+branch,'delete(x)')
            if reverse:
                arms = arms[::-1]
            for flags in [[],['-disable-assert'],['-disable-assert','-no-bounds-check','-no-type-assert']]:
                with self.subTest(arms=arms,flags=flags):
                    good = self.check(loop(*arms,'rows'),flags)
                    self.assertEqual(good,set())
                    leaked = self.check(loop(*arms,'0'),flags)
                    self.assertEqual(leaked,{(3,'thor/fn-owner-cleanup')})
                    stale = self.check(loop(*arms,'x[0]'),flags)
                    self.assertEqual(stale,leaked|{(10,'thor/fn-safety')})

    def test_next_iteration_sees_all_previous_lifetimes(self):
        for reverse,branch in product([False,True],['','; continue']):
            arms = ('rows[index] = x'+branch,'delete(x)')
            if reverse:
                arms = arms[::-1]
            errors = self.check(loop(*arms,'rows',limit=2,read=True))
            self.assertIn((7,'thor/fn-safety'),errors)
            self.assertIn((8,'thor/fn-safety'),errors)

    def test_cleanup_requires_whole_live_owner(self):
        program = """package main
keep_one :: fn(flag:bool) -> int {
    a := make([]int,2)
    b := make([]int,2)
    keeper, view: []int
    if flag { keeper=a; view=a[1:]; delete(b) } else { keeper=b; view=b; delete(a) }
    defer delete(keeper)
    return view[0]
}
main :: proc() {}
"""
        original = self.check(program)
        self.assertEqual(original,set())
        for before,after,line in [('keeper=a','keeper=b',7),('delete(keeper)','delete(view)',7),
                                  ('delete(keeper)','delete(keeper); delete(keeper)',7),
                                  ('view=a[1:]','view=b[1:]',8)]:
            errors = self.check(program.replace(before,after))
            self.assertIn((line,'thor/fn-safety'),errors,(before,after))

    def test_source_batch_in_both_modes(self):
        for family,probes in b.products():
            if family not in ('read-joined-generic-defer','transfer-early'):
                continue
            for reject in (True,False):
                sample = [p for p in probes if bool(p.errors)==reject][:10]
                case = b.assemble('test',family,sample)
                job = ch.Job(case,'build' if reject else 'run','unchecked','normal')
                result = ch.observe(job)
                self.assertEqual(result,dict.fromkeys(ch.HISTORIES,job.status),family)

