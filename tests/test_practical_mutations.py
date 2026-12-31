"""Exercise the Step 7 measurement controls without compiling every variant in unit tests."""
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from verification.practical import checks as ch, isolated, mutations as m


class Measurement(unittest.TestCase):
    def setUp(self):
        self.jobs = tuple(m.panel())
        self.pass_rows = [[j.label,dict.fromkeys(ch.HISTORIES,j.status)] for j in self.jobs]

    def test_distinct_changes_and_anchors(self):
        all_changes = m.DEVELOPMENT + m.RESERVED
        self.assertEqual(len(set(c.name for c in all_changes)),len(all_changes))
        self.assertEqual(len(set((c.file,c.old) for c in all_changes)),len(all_changes))
        for c in all_changes:
            s = (ch.ROOT/'rust/src'/c.file).read_text()
            self.assertEqual(s.count(c.old),1,c.name)
            self.assertNotEqual(c.new,c.old)
        self.assertEqual(len(m.manifest()),64)
        self.assertNotEqual(ch.identify(self.jobs),ch.identify(self.jobs+tuple(m.additions())))

    def test_archived_source_inventory_is_not_used_for_fresh_measurements(self):
        archive = Path(m.__file__).with_suffix('.json')
        frozen = ch.load(archive)['manifest']
        # Even when the file digests match, a live run must fingerprint the
        # current transformation, while the published run keeps the original.
        live = ch.fingerprint([[vars(c), m.PUBLISHED[c.file]]
                               for c in m.DEVELOPMENT + m.RESERVED])
        self.assertNotEqual(live, frozen)
        self.assertEqual(m.manifest(archive), frozen)
        with tempfile.TemporaryDirectory() as d, patch.object(ch,'ROOT',Path(d)):
            root = ch.ROOT/'rust/src'
            root.mkdir(parents=True)
            for change in m.DEVELOPMENT + m.RESERVED:
                (root/change.file).write_text(change.name)
            copied = Path(d)/archive.name
            copied.write_bytes(archive.read_bytes())
            self.assertEqual(m.manifest(archive), frozen)
            self.assertNotEqual(m.manifest(copied), frozen)
            self.assertEqual(m.manifest(copied), m.manifest())
            with self.assertRaisesRegex(ValueError, 'changed campaign'):
                m.verify(copied)

    def test_scoring_requires_complete_results_or_a_witness(self):
        change=m.DEVELOPMENT[0]
        self.assertEqual(m.classify(change,self.jobs,self.pass_rows),'surviving')
        self.assertEqual(m.classify(m.DEVELOPMENT[-1],self.jobs,self.pass_rows),'equivalent')
        for bad in ([],self.pass_rows[1:],self.pass_rows[:-1],self.pass_rows*2):
            with self.assertRaises(ValueError):
                m.classify(change,self.jobs,bad)
        self.pass_rows[0][1]['warm']=dict(failure='row 1: wrong output')
        self.assertEqual(m.classify(change,self.jobs,self.pass_rows[:1]),'inconclusive')
        self.pass_rows[0][1]['cold']=dict(failure='row 1: wrong output')
        self.assertEqual(m.classify(change,self.jobs,self.pass_rows[:1]),'inconclusive')
        witness = "row 0: expected ('-10 7|2,3,4,1,5,7,8,9,',), got ['-14 7|2,3,4,1,5,7,8,9,']"
        self.pass_rows[0][1]=dict.fromkeys(ch.HISTORIES, dict(failure=witness))
        self.assertEqual(m.classify(change,self.jobs,self.pass_rows[:1]),'detected')
        self.pass_rows[0][1]['warm']=dict(failure=witness+' (different error)')
        self.assertEqual(m.classify(change,self.jobs,self.pass_rows[:1]),'inconclusive')
        self.assertEqual(m.classify(m.DEVELOPMENT[-1],self.jobs,self.pass_rows[:1]),'inconclusive')
        with self.assertRaisesRegex(ValueError,'extra'):
            m.classify(change,self.jobs,self.pass_rows)
        self.pass_rows[0][1]['cold']=dict(failure='TimeoutExpired',inconclusive=True)
        self.assertEqual(m.classify(change,self.jobs,self.pass_rows[:1]),'inconclusive')

    def test_timeout_is_not_a_detection(self):
        err = subprocess.TimeoutExpired('test',1)
        with patch.object(ch,'once',side_effect=err),patch.object(ch.shutil,'which',return_value='odin'):
            rows=ch.observe(self.jobs[0],Path('unused'))
        self.assertEqual(rows,dict.fromkeys(ch.HISTORIES,dict(failure='TimeoutExpired',inconclusive=True)))

    def test_only_isolated_copy_changes_and_is_restored_on_failure(self):
        with self.assertRaises(ValueError),isolated.replacing(ch.ROOT,'not-a-file','a','b'):
            self.fail('must reject worktree before reading')
        with tempfile.TemporaryDirectory() as d:
            cwd=Path(d)
            path=cwd/'rust/src/test.rs'
            path.parent.mkdir(parents=True)
            path.write_text('old old')
            with self.assertRaises(ValueError),isolated.replacing(cwd,'test.rs','old','new'):
                self.fail('ambiguous anchor')
            with self.assertRaises(ValueError),isolated.replacing(cwd,'../../test.rs','old','new'):
                self.fail('escaped temporary tree')
            with self.assertRaisesRegex(RuntimeError,'interrupt'):
                with isolated.replacing(cwd,'test.rs','old old','new'):
                    self.assertEqual(path.read_text(),'new')
                    raise RuntimeError('interrupt')
            self.assertEqual(path.read_text(),'old old')

    def test_compile_failure_is_separate_from_infrastructure(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            change=m.DEVELOPMENT[0]
            path = root/'rust/src'/change.file
            path.parent.mkdir(parents=True)
            path.write_text(change.old)
            for reason,expected in [('error: invalid\n --> src/'+change.file+':12:3','unbuildable'),
                                    ('error[E0308]: invalid\n --> src/'+change.file+':12:3','unbuildable'),
                                    ('warning: unused\n --> src/'+change.file+':12:3\nerror: unrelated','inconclusive'),
                                    ('error: missing dependency','inconclusive')]:
                err = subprocess.CalledProcessError(101,'cargo',stderr=reason)
                with patch.object(isolated,'compile_variant',side_effect=err):
                    result = m.run_one(root,change,self.jobs)
                self.assertEqual(result['result'],expected)
                self.assertEqual(path.read_text(),change.old)
        counts = m.totals({'one':{'result':'unbuildable'},'two':{'result':'inconclusive'}})
        self.assertEqual(counts,dict(unbuildable=1,inconclusive=1,detected=0,surviving=0,equivalent=0))

    def test_targeted_regression(self):
        for job in m.additions():
            result=ch.observe(job)
            self.assertEqual(result,dict.fromkeys(ch.HISTORIES,job.status),job.label)

    def test_report_requires_clean_controls_and_fresh_reserved_group(self):
        report = Path(m.__file__).with_suffix('.json')
        m.verify(report)
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/'evidence.json'
            for edit in ('control','reserved','retest','total','witness'):
                packet=ch.load(report)
                packet['manifest']=m.manifest()
                groups=packet['groups']
                if edit=='control':
                    packet['baseline'].pop()
                elif edit=='reserved':
                    del groups['reserved']
                elif edit=='retest':
                    groups['retest']['outcomes'].clear()
                elif edit=='total':
                    groups['initial']['totals']['detected']+=1
                else:
                    rows=groups['reserved']['outcomes']['extra-copy']['rows']
                    rows[-1][1]['warm']={'failure':'unrelated refusal'}
                ch.save(path,packet)
                with self.assertRaises(ValueError):
                    m.verify(path)
