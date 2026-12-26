"""Offline edits to the development outline, never to the release proof tree."""
from collections import Counter
import copy
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from verification.part_c import check as q

FIXTURE = '''import Kernel
namespace PartC
--! C1 leaf
theorem first (n : Nat) : n = n := by
  sorry
--! C1 leaf first
theorem second (n : Nat) : n = n := by
  sorry
--! C2 join first second
theorem combined (n : Nat) : n = n ∧ n = n := by
  exact ⟨first n, second n⟩
end PartC
'''
TASKS = {m[4]:dict(kind=m[2],step=m[1],needs=(m[3] or '').split()) for m in q.MARK.finditer(FIXTURE)}
GOOD = {'first':'rfl','second':'have h := first n\nexact h'}


class KernelTests(unittest.TestCase):
    def compile(self, source):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            return q.elaborate(source,TASKS,root,root)

    def test_live_chain(self):
        original = self.compile(FIXTURE)
        expected,state = q.check_rows(TASKS, original, {})
        self.assertEqual(state,dict(first='open',second='open',combined='conditional'))
        partial = self.compile(q.assemble(FIXTURE,TASKS,{'first':'rfl'}))
        _,state = q.check_rows(TASKS,partial,{'first':'rfl'},expected)
        self.assertEqual(state,dict(first='proved',second='open',combined='conditional'))
        result = self.compile(q.assemble(FIXTURE,TASKS,GOOD))
        _,state = q.check_rows(TASKS,result,GOOD,expected)
        self.assertEqual(set(state.values()),{'proved'})
        self.assertEqual(result['second']['deps'],['first'])
        q.enforce('require-proofs',TASKS,state)

    def test_unclosed_dependency(self):
        bodies={'second':'exact first n'}
        rows=self.compile(q.assemble(FIXTURE,TASKS,bodies))
        with self.assertRaisesRegex(ValueError,'depends on unfinished'):
            q.check_rows(TASKS,rows,bodies)

    def test_weakened_goal_is_a_different_term(self):
        expected,_=q.check_rows(TASKS,self.compile(FIXTURE),{})
        edited=FIXTURE.replace('theorem combined (n : Nat)', 'theorem combined (n : Nat) (_pre : False)')
        changed=self.compile(edited)
        with self.assertRaisesRegex(ValueError,'signatures'):
            q.check_rows(TASKS,changed,{},expected)

    def test_hidden_admission(self):
        clean=q.assemble(FIXTURE,TASKS,dict(GOOD,first='exact hidden n'))
        edited=clean.replace('namespace PartC','namespace PartC\nprivate theorem hidden (n : Nat) : n = n := by sorry')
        rows=self.compile(edited)
        with self.assertRaisesRegex(ValueError,'unfinished'):
            q.check_rows(TASKS,rows,GOOD)

    def test_reject_new_axiom(self):
        with self.assertRaisesRegex(ValueError,'new axiom'):
            self.compile(FIXTURE.replace('namespace PartC','namespace PartC\naxiom extra : True'))

    def test_declared_dependency_only(self):
        rows=self.compile(q.assemble(FIXTURE,TASKS,GOOD))
        restricted=copy.deepcopy(TASKS)
        restricted['second']['needs']=[]
        with self.assertRaisesRegex(ValueError,'undeclared'):
            q.check_rows(restricted,rows,GOOD)

    def test_invalid_proof(self):
        with self.assertRaisesRegex(ValueError,'first'):
            self.compile(q.assemble(FIXTURE,TASKS,dict(first='exact Nat.zero')))

    def test_command_in_body(self):
        with self.assertRaises(ValueError):
            self.compile(q.assemble(FIXTURE,TASKS,dict(first='rfl\nend PartC\ndef extra := 0')))


class GateTests(unittest.TestCase):
    def setUp(self):
        self.rows={n:dict(signature='type',deps=r['needs'],isTheorem=True,axioms=[]) for n,r in TASKS.items()}

    def test_missing_and_extra(self):
        del self.rows['combined']
        with self.assertRaisesRegex(ValueError,'omitted'):
            q.check_rows(TASKS,self.rows,GOOD)
        self.rows['unregistered']={}
        with self.assertRaisesRegex(ValueError,'omitted'):
            q.check_rows(TASKS,self.rows,GOOD)

    def test_dropped_proof_edge(self):
        self.rows['combined']['deps']=['first']
        with self.assertRaisesRegex(ValueError,'dropped'):
            q.check_rows(TASKS,self.rows,GOOD)

    def test_dependency_rules(self):
        self.rows['first']['deps']=['second']
        with self.assertRaisesRegex(ValueError,'forward'):
            q.check_rows(TASKS,self.rows,GOOD)
        self.rows['first']['deps']=[]
        tasks=copy.deepcopy(TASKS)
        tasks['second']['needs']=[]
        with self.assertRaisesRegex(ValueError,'undeclared'):
            q.check_rows(tasks,self.rows,GOOD)

    def test_prohibited_axioms(self):
        for name in ('sorryAx','custom','Lean.ofReduceBool'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.rows['first']['axioms']=[name]
                q.check_rows(TASKS,self.rows,GOOD)

    def test_disconnected_bridge(self):
        tasks={'isolated':{'kind':'bridge'}}
        rows={k:{'deps':[]} for k in ['releaseRoot','production','isolated']}
        with self.assertRaisesRegex(ValueError,'release root omitted'):
            q.audit_roots(tasks,rows)
        rows['releaseRoot']['deps']=['isolated','production']
        with self.assertRaisesRegex(ValueError,'production omitted'):
            q.audit_roots(tasks,rows)

    def test_body_files(self):
        with tempfile.TemporaryDirectory() as d:
            directory=Path(d)
            for filename,text in [('first.proof',''),('combined.proof','trivial'),
                                  ('unknown.proof','trivial'),('first.lean','rfl')]+[
                ('first.proof',s) for s in ('admit','exact sorry','native_decide','axiom x','run_tac foo')]:
                f=directory/filename
                f.write_text(text)
                with self.subTest(text=text), self.assertRaises(ValueError):
                    q.submissions(TASKS,directory)
                f.unlink()
            (directory/'first.proof').symlink_to(q.HERE/'check.py')
            with self.assertRaises(ValueError):
                q.submissions(TASKS,directory)

    def test_cache(self):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)
            file=path/'Only.olean'
            file.write_bytes(b'1')
            before=q.artifacts(path,['Only'])
            file.write_bytes(b'2')
            after=q.artifacts(path,['Only'])
            self.assertNotEqual(before,after)
            (path/'Outline.olean').write_bytes(b'3')
            with self.assertRaisesRegex(ValueError,'unexpected'):
                q.artifacts(path,['Only'])

    def test_queue(self):
        self.assertEqual(q.waiting(TASKS,{}),['first'])
        self.assertEqual(q.waiting(TASKS,{'first':'rfl'}),['second'])
        self.assertEqual(q.waiting(TASKS,GOOD),[])

    def test_release_distinct_from_queue(self):
        state={'first':'open','second':'open','combined':'conditional'}
        with self.assertRaisesRegex(ValueError,'open proof'):
            q.enforce('require-c',TASKS,state)
        state={n:'proved' for n in TASKS}
        q.enforce('require-c',TASKS,state)
        with self.assertRaisesRegex(ValueError,'Unproved'):
            q.enforce('require-complete',TASKS,dict(state,releaseRoot='conditional'))
        with self.assertRaisesRegex(ValueError,'D5'):
            q.enforce('require-complete',TASKS,dict(state,releaseRoot='proved'))

    def test_local_change_and_rebaseline(self):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/'review.json'
            raw=q.canonical(dict(schema=1,lean='test',inputs={'a':'old'}))
            path.write_bytes(raw)
            with patch.object(q,'LOCK',path),patch.object(q,'version',return_value='test'), \
                    patch.object(q,'inputs',return_value={'a':'edited'}):
                with self.assertRaisesRegex(ValueError,'reviewed files'):
                    q.preflight(q.digest(raw))
                path.write_bytes(raw+b' ')
                with self.assertRaisesRegex(ValueError,'digest mismatch'):
                    q.preflight(q.digest(raw))


class RegisterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.src,cls.tasks,cls.work=q.plan()
        cls.report=q.coverage()

    def test_outline(self):
        counts=Counter(r['kind'] for r in self.tasks.values())
        self.assertEqual(counts,dict(binding=4,bridge=47,join=31,leaf=70,proved=3))
        self.assertEqual(len(self.work['steps']),49)
        self.assertEqual(self.src.count('--@ '),46)
        for m in re.finditer(r'--@ (\S+) (\S+)',self.src):
            n='ground'+''.join(p.title() for p in m[2].split('.'))
            self.assertEqual(self.tasks[n]['step'],m[1])
            self.assertEqual(self.tasks[n]['kind'],'bridge')
        bodies=q.submissions(self.tasks)
        self.assertTrue(all(self.tasks[n]['kind']=='leaf' for n in bodies))

    def test_coverage(self):
        coverage=q.routes(self.work,self.report)
        self.assertEqual(len(coverage['stepsByFact']),54)
        self.assertEqual(len(coverage['open']),189)
        self.assertEqual(len(coverage['combinations']),7)
        self.assertEqual(len(coverage['bRequirements']),30)
        self.assertEqual(len(coverage['tickets']),1190)
        self.assertEqual(set(coverage['open']),set(self.report['post_composition']['obligations']))
        with self.assertRaisesRegex(ValueError,'duplicate'):
            q.with_register(self.src,dict(tickets=coverage['tickets']*2))

    def test_removed_route(self):
        lost=copy.deepcopy(self.work)
        for k,row in lost['steps'].items():
            if k.startswith('C4') and 'host.execution' in row['facts']:
                row['facts'].remove('host.execution')
        with self.assertRaisesRegex(ValueError,'missing handoff'):
            q.routes(lost,self.report)

    def test_missing_obligation(self):
        lost=copy.deepcopy(self.report)
        lost['post_composition']['obligations'].popitem()
        with self.assertRaisesRegex(ValueError,'disagree'):
            q.routes(self.work,lost)

    def test_relabelled_scope(self):
        changed=copy.deepcopy(self.report)
        changed['post_composition']['obligations']['program-selection/extent']['scope']='tests only'
        a=q.routes(self.work,self.report)
        b=q.routes(self.work,changed)
        with self.assertRaisesRegex(ValueError,'scopes'):
            q.compare(a,b,'register')


if __name__=='__main__':
    unittest.main()
