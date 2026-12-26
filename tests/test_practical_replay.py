import copy
from contextlib import redirect_stdout
import io
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from verification.practical import checks as ch, differential, mutations, reduce as r, validate


class Reduction(unittest.TestCase):
    def test_reduces_only_when_failure_is_preserved(self):
        seen=[]
        def keep(value):
            seen.append(value)
            return 3 in value and 7 in value
        result,steps=r.minimize(tuple(range(12)),r.subsets,keep)
        self.assertEqual(result,(3,7))
        self.assertEqual(seen[-1],result)
        self.assertGreaterEqual(seen.count(result),2)
        for name,before,after in steps:
            self.assertEqual(name,'drop-seeds')
            self.assertGreater(before,after)

    def test_initial_and_final_controls(self):
        with self.assertRaisesRegex(ValueError,'did not reproduce'):
            r.minimize((2,),r.subsets,lambda s:False)
        first=iter([True,False])
        with self.assertRaisesRegex(ValueError,'inconsistent'):
            r.minimize((2,),r.subsets,lambda s:next(first))
        def more(s):
            yield 'unchanged',s
            yield 'larger',s+s
        result,steps=r.minimize('abc',more,lambda s:True)
        self.assertEqual((result,steps),('abc',[]))

    def test_scope_and_location_must_survive(self):
        original=differential.negative(0,'out-of-scope').source
        short,steps=r.minimize(original,r.scope_proposals,lambda s:bool(r.scoped_use(s)))
        self.assertEqual(r.scoped_use(original)[0],(51,17))
        site,fixed=r.scoped_use(short)
        self.assertEqual(site,(4,12))
        self.assertEqual(len(steps),4)
        for bad in [fixed,short.replace('source[0]','unknown[0]'),
                    short.replace('source :=','other :=')]:
            with self.assertRaisesRegex(ValueError,'scope pattern'):
                r.scoped_use(bad)
        prior=[(*site,r.BAD,'fn safety: unresolved type')]
        control=[(*site,None,'Undeclared name: source')]
        self.assertTrue(r.confirmed(prior,site,True))
        self.assertTrue(r.confirmed(control,site,False))
        for bad in [None,[],control+prior,[(3,12,None,'Undeclared name: source')],
                    [(4,11,r.BAD,'unresolved type')],[(4,12,r.BAD,'unrelated')]]:
            for old in [False,True]:
                self.assertFalse(r.confirmed(bad,site,old))
        with patch.object(r,'diagnoses',return_value=[('unexpected',)]):
            ok=r.scope_failure(short,'new','old')
            self.assertFalse(ok)

    def test_output_reduction_preserves_seed_route_and_value(self):
        rows=dict.fromkeys(ch.HISTORIES,dict(failure="row 3: expected ('5',), got ['3']"))
        passed=dict.fromkeys(ch.HISTORIES,'matched')
        with patch.object(ch,'observe',side_effect=[rows,passed]):
            got=r.value_failure((0,1,11),'new','wrong')
        self.assertEqual(got,[1,1,"('5',)","['3']"])
        with patch.object(ch,'observe',side_effect=[rows,rows]):
            got=r.value_failure((0,1,11),'new','wrong')
        self.assertIsNone(got)
        for change in ['matched',dict(failure='different'),dict(failure='timeout',inconclusive=True),
                       dict(failure="row 4: expected ('5',), got ['3']")]:
            self.assertIsNone(r.diff_signature(dict(rows,warm=change)))

    def test_stale_or_edited_report_never_executed(self):
        source=differential.negative(0,'out-of-scope').source
        short,steps=r.minimize(source,r.scope_proposals,lambda s:True)
        job=r.run_case((11,))
        chosen,pruned=r.minimize((0,1,11),r.subsets,lambda s:11 in s)
        record=dict(host=ch.modes.host(),version=1,generator=r.g.VERSION,mutations=mutations.manifest(),
                    histories=ch.HISTORIES,policy='normal',diagnostic=dict(seed=0,fault='out-of-scope',
                    original=ch.digest(source.encode()),source=short,steps=steps,site=(4,12),
                    profiles=['checked','release'],prior=r.BAD,fixed='Undeclared name: source',
                    command='build'),output=dict(seeds=[0,1,11],reduced=chosen,steps=pruned,
                    witness=[11,0,repr(job.case.lines[:1]),'different'],
                    command='run',profile='checked',change='first-index',signature=ch.identify((job,))))
        with tempfile.TemporaryDirectory() as d,patch.object(r,'scope_failure') as run:
            path=Path(d)/'case.json'
            ch.save(path,record)
            r.verify(path)
            for group,key,value in [('diagnostic','source',short+'\n'),('diagnostic','site',[5,12]),
                    ('diagnostic','command','check'),('diagnostic','steps',steps[:-1]),
                    ('output','witness',[11,1,'wrong','value']),('output','reduced',[0]),
                    ('output','profile','release')]:
                bad=copy.deepcopy(record)
                bad[group][key]=value
                ch.save(path,bad)
                with self.assertRaises(ValueError):
                    r.verify(path,execute=True)
            run.assert_not_called()


class Automation(unittest.TestCase):
    def test_published_reports_match_fresh_replay_receipt(self):
        report=validate.recorded(validate.HERE)
        self.assertEqual(set(report['files']),set(validate.SUITES)|{'generation','mutations','reduction'})
        wrong=copy.deepcopy(report)
        wrong['replayed']='0'*64
        with patch.object(validate,'reconcile',return_value=report),patch.object(ch,'load',return_value=wrong):
            with self.assertRaisesRegex(ValueError,'reconciled release'):
                validate.recorded(validate.HERE)

    def test_fresh_directory_required(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaises(FileExistsError):
                validate.run(Path(d),True,2)
            with self.assertRaisesRegex(ValueError,'workers'):
                validate.run(Path(d),False,0)

    def test_never_combine_hosts_or_executables(self):
        packets=[dict(host='darwin_arm64',compiler='a'*64),dict(host='darwin_arm64',compiler='b'*64)]
        for second in [packets[1],dict(host='linux_amd64',compiler='a'*64)]:
            with tempfile.TemporaryDirectory() as d,patch.object(ch,'verify'):
                root=Path(d)
                ch.save(root/'differential.json',packets[0])
                ch.save(root/'rewrites.json',second)
                with self.assertRaisesRegex(ValueError,'mixed'):
                    validate.reconcile(root,current=False)

    def test_fast_counts_are_separate(self):
        for key,module in validate.SUITES.items():
            fast=tuple(module.plan(True))
            full=tuple(module.plan(False))
            self.assertLess(len(fast),len(full),key)
            self.assertNotEqual(ch.identify(fast),ch.identify(full))
        cases=tuple(validate.supplementary())
        self.assertEqual(len(cases),9)
        self.assertEqual({c.profile for c in cases},set(ch.PROFILES)-{'debug'})


class ReportReduction(unittest.TestCase):
    def test_reconstruct_original_batches_and_options(self):
        from verification.practical import witness
        for suite,fast,label in [
                ('differential',True,'thor-0/run/checked/normal'),
                ('differential',False,'thor-16/transpile/unchecked/aggressive'),
                ('differential',False,'odin-0/odin/debug/native'),
                ('rewrites',False,'rewrite-rename+defer/run/no-assert/normal'),
                ('bounded',False,'read-joined-generic-defer-good-0/run/release/normal')]:
            with self.subTest(label=label):
                jobs,ids,width,make=witness.schedule(suite,fast,label)
                job=next(j for j in jobs if j.label==label)
                smaller=make(ids[-1:])
                self.assertEqual(smaller.case.lines,job.case.lines[-width:])
                self.assertEqual((smaller.command,smaller.flags,smaller.policy),
                                 (job.command,job.flags,job.policy))
                with self.assertRaisesRegex(ValueError,'subset'):
                    make(ids+ids[:1])
        with self.assertRaisesRegex(ValueError,'value observations'):
            witness.schedule('differential',True,'owner/vet/checked/normal')

    def test_report_to_isolated_witness_then_confirm_fix(self):
        from verification.practical import witness
        jobs=tuple(differential.plan(True))
        label='thor-0/run/checked/normal'
        last=next(j.case.lines[-1] for j in jobs if j.label==label)

        def observations(job,cc=None):
            if job.command!='run' or last not in job.case.lines:
                return dict.fromkeys(ch.HISTORIES,job.status)
            rows=list(job.case.lines)
            rows[rows.index(last)]='unexpected'
            try:
                ch.check_output('\n'.join(rows)+'\n',job.case.lines)
            except ValueError as err:
                return dict.fromkeys(ch.HISTORIES,dict(failure=str(err)))
            self.fail('wrong value missed')

        with tempfile.TemporaryDirectory() as d,patch.object(ch,'observe',side_effect=observations):
            report=Path(d)/'failure.json'
            receipt=Path(d)/'smaller.json'
            with redirect_stdout(io.StringIO()),self.assertRaisesRegex(ValueError,'failed cases'):
                ch.run(jobs,report,1)
            witness.shrink('differential',True,label,report,receipt)
            self.assertEqual(ch.load(receipt)['kept'],[11])
            witness.recheck(receipt,False)
            with self.assertRaisesRegex(ValueError,'persists'):
                witness.recheck(receipt,True)
            with patch.object(ch,'observe',return_value=dict.fromkeys(ch.HISTORIES,'matched')):
                witness.recheck(receipt,True)
                with self.assertRaisesRegex(ValueError,'different mismatch'):
                    witness.recheck(receipt,False)
            packet=ch.load(receipt)
            packet['flags']=['-disable-assert']
            ch.save(receipt,packet)
            with self.assertRaisesRegex(ValueError,'different job'):
                witness.recheck(receipt,True)
            packet=ch.load(report)
            packet['compiler']='0'*64
            ch.save(report,packet)
            with self.assertRaisesRegex(ValueError,'wrong failure'):
                witness.shrink('differential',True,label,report,Path(d)/'other.json')
            report.with_suffix('.jsonl').write_text('')
            with self.assertRaisesRegex(ValueError,'missing or unexpected job'):
                witness.shrink('differential',True,label,report,Path(d)/'truncated.json')
