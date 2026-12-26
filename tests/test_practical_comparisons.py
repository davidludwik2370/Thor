"""Step 4. Distinguish independent checks, execution, rejection and missing evidence."""
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as native
from verification.practical import checks as ch, differential as diff, programs as g, odin_reference as odin


class OracleTests(unittest.TestCase):
    def test_reference_has_no_ignored_thor_dependencies(self):
        programs = [g.generate(i) for i in range(96)]
        with patch.object(g, 'render_expr',side_effect=AssertionError), \
             patch.object(g,'source',side_effect=AssertionError), \
             patch.object(g,'outcomes',side_effect=AssertionError):
            src = odin.source(programs)
        for forbidden in ('#run',' ~:= ',' :> ',' or_else ','fn(','[-1]','__thor','through('):
            self.assertNotIn(forbidden,src)
        self.assertEqual(src.count('observe(produce_'),192)
        self.assertIn('record(t, ',src)
        bad = g.invalidate(programs[0],'wrong-type')
        with self.assertRaisesRegex(ValueError,'compile-only'):
            odin.source([bad])

    def test_effect_reordering_omission_duplication_and_wrong_result(self):
        ref,thor,_ = diff.cases((0,))
        self.assertEqual(ref.lines,thor.lines)
        for bad in ('16 7|5,6,7,8,12,10,9,','16 7|6,5,8,12,10,9,','16 7|6,5,7,7,8,12,10,9,',
                    '16 6|6,5,7,8,12,10,9,','17 7|6,5,7,8,12,10,9,'):
            with self.assertRaisesRegex(ValueError,'row 0'):
                ch.check_output(bad+'\n'+ref.lines[1]+'\n',ref.lines)
        with self.assertRaisesRegex(ValueError,'row 1'):
            ch.check_output(ref.lines[0]+'\n',ref.lines)
        with self.assertRaisesRegex(ValueError,'final newline'):
            ch.check_output('\n'.join(ref.lines),ref.lines)

    def test_invalid_programs_cannot_enter_any_execution_path(self):
        for fault in g.FAULTS:
            case = diff.negative(11,fault)
            for cmd in ('run','transpile','odin'):
                with self.assertRaisesRegex(ValueError,'incompatible'):
                    ch.Job(case,cmd,'checked','normal')
        with self.assertRaisesRegex(ValueError,'ambiguous case'):
            replace(case, lines=('unsafe',))

    def test_no_fallback_to_repaired_output(self):
        _,case,_ = diff.cases((1,))
        job = ch.Job(case,'transpile','checked','normal')
        calls = []
        def command(argv,**kw):
            calls.append(argv)
            if argv[1]=='transpile':
                p = kw['cwd']/'out/main.odin'
                p.parent.mkdir(exist_ok=True)
                p.write_text('emitted')
                return subprocess.CompletedProcess(argv,0,str(p)+'\n','')
            return subprocess.CompletedProcess(argv,1,'','reject')
        with patch.object(ch.subprocess,'run',side_effect=command),patch.object(ch.shutil,'which',return_value='odin'):
            observed = ch.observe(job)
        self.assertEqual([args[1] for args in calls], ['transpile','build']*2)
        self.assertIn('Odin rejected output',observed['cold']['failure'])
        for args in calls[1::2]:
            forbidden = [f for f in args[3:] if f!='-file' and not f.startswith(('-out:', '-collection:'))]
            self.assertEqual(forbidden,[])

    def test_known_unsafe_requires_a_real_trace(self):
        case = list(diff.controls())[-1]
        job = ch.Job(case,'vet','checked','normal')
        path = Path('source.thor').resolve()
        pos = dict(file=str(path),line=6)
        err = dict(type='warning',code='thor/lifetime',certainty='definite',pos=pos)
        trace = [dict(pos=dict(pos,line=5)),dict(pos=pos)]
        def check(trace,verdict='unsafe',exit=3):
            data = dict(memory_safety=dict(verdict=verdict,trace=trace),errors=[err])
            ch.diagnostic(subprocess.CompletedProcess([],exit,'',json.dumps(data)),job,path)
        check(trace)
        for altered in ([],trace[:1],trace[1:],trace[::-1]):
            with self.assertRaisesRegex(ValueError,'trace'):
                check(altered)
        with self.assertRaisesRegex(ValueError,'verdict'):
            check(trace,exit=0)
        with self.assertRaisesRegex(ValueError,'verdict'):
            check(trace,verdict='undetermined')

    def test_schedule_and_accounting(self):
        plan = list(diff.plan())
        self.assertEqual(len(plan),1170)
        records = {j.label:dict.fromkeys(ch.HISTORIES,j.status) for j in plan}
        summary = ch.summarize(plan,records)
        cells = summary['cells']
        for command in ('transpile','build','run'):
            self.assertEqual(cells[f'generated/{command}/unchecked/override/warm'],{'matched':192})
        self.assertEqual(cells['generated/odin/unchecked/native/cold'],{'matched':192})
        self.assertEqual(cells['vet-released/vet/release/normal/cold'],{'unsupported':1})
        self.assertEqual(cells['vet-released/vet/unchecked/normal/cold'],{'undetermined':1})
        self.assertEqual(cells['vet-released/vet/checked/normal/cold'],{'unsafe':1})
        with self.assertRaisesRegex(ValueError,'duplicate'):
            ch.identify([plan[0]]*2)
        row = records[plan[0].label]
        del row['warm']
        with self.assertRaisesRegex(ValueError,'history'):
            ch.summarize(plan,records)
        row['warm'] = 'unsupported'
        with self.assertRaisesRegex(ValueError,'inconsistent'):
            ch.summarize(plan,records)
        row['warm'] = {'failure':'missing file'}
        failed = ch.summarize(plan,records)
        self.assertEqual(failed['cells']['generated/odin/checked/native/warm']['failed'],32)

    def test_reconciliation_refuses_edited_records(self):
        j = next(diff.plan(True))
        with tempfile.TemporaryDirectory() as tmp, patch.object(ch,'observe',return_value=dict(cold='matched',warm='matched')):
            exe = Path(tmp)/'fixture'
            exe.write_bytes(b'identity')
            report = Path(tmp)/'result.json'
            log = report.with_suffix('.jsonl')
            ch.run([j],report,1,exe)
            ch.verify([j],report,log)
            log.write_text(log.read_text()*2)
            with self.assertRaisesRegex(ValueError,'raw record'):
                ch.verify([j],report,log)
            altered = replace(j,case=replace(j.case,source=j.case.source+'\n'))
            with self.assertRaisesRegex(ValueError,'stale'):
                ch.verify([altered],report)
            data = ch.load(report)
            data['record_digest']='unknown'
            ch.save(report,data)
            with self.assertRaisesRegex(ValueError,'digest'):
                ch.verify([j],report)


class NativeComparison(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def test_independent_odin_and_generated_output(self):
        for profile in ('checked','no-assert','unchecked'):
            reference,thor,_ = diff.cases((0,1,11))
            for case,command,policy in [(reference,'odin','native'),(thor,'transpile','normal')]:
                job = ch.Job(case,command,profile,policy)
                observations = ch.observe(job)
                self.assertEqual(observations,dict(cold='matched',warm='matched'),job.label)

    def test_unsafe_and_unknown_are_distinct(self):
        for case in diff.controls():
            for job in ch.jobs(case,['vet'],('checked','unchecked','release')):
                outcomes = ch.observe(job)
                self.assertEqual(outcomes,dict.fromkeys(ch.HISTORIES,job.status),job.label)

