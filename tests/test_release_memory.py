"""The release must exercise the real compiler and reject incomplete evidence."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import test_tiers as tiers
from verification.phase3 import test_pilot
from verification.practical import release_memory as release


class ReleaseMemory(unittest.TestCase):
    def test_regressions_cannot_drop_or_skip(self):
        required = release.load(release.REGRESSIONS)
        self.assertEqual(set(required['plans']), set(release.GROUPS))
        outcomes = dict.fromkeys(required['tests'], 'passed')
        self.assertEqual(release.regressions(outcomes), 136)
        for status in ('skipped', 'failed', 'not-run', None):
            changed = outcomes.copy()
            first = next(iter(changed))
            if status:
                changed[first] = status
            else:
                del changed[first]
            with self.assertRaisesRegex(ValueError, 'release regressions'):
                release.regressions(changed)

    def test_static_rows_require_actual_fault_evidence(self):
        plan = list(release.base.model.cases())
        fn = next(p for p in plan if p.fault and p.checked)
        proc = next(p for p in plan if p.fault and not p.checked)
        for p, verdict in [(fn,'refused'), (proc,'unsafe')]:
            row = dict(result=verdict, errors=[], trace=[])
            self.assertTrue(release.base.disagreement(p,row))
        detail = ['thor/fn-safety',release.base.fault_line(fn),'storage was released']
        rows = [dict(command=cmd, name=fn.name, expected='invalid', result='refused',
                     errors=[detail], trace=[], reason='', mismatch='') for cmd in ('transpile','vet')]
        def check(records):
            release.cross.check_production([fn],records,judge=release.base.disagreement)
        check(rows)
        for field in (dict(result='safe'), dict(errors=[]), dict(command='transpile'),
                      dict(errors=[['thor/fn-safety',0,'storage was released']]),
                      dict(expected='valid'), dict(trace=[4]), dict(reason='unknown')):
            with self.subTest(field=field), self.assertRaises(ValueError):
                check([rows[0],dict(rows[1],**field)])
        for changed in (rows[:1], rows[::-1], rows+[rows[1]]):
            with self.assertRaises(ValueError):
                check(changed)

    def test_native_coverage_cannot_move_between_profiles_or_families(self):
        modes = ['checked','no-assert','unchecked']
        baseline = {mode:480 for mode in modes+['staged']}
        baseline.update({'defer-'+mode:192 for mode in modes})
        self.assertEqual(release.native_counts('baseline',baseline),2496)
        with self.assertRaises(ValueError):
            release.native_counts('baseline',dict(baseline,checked=960,staged=0))
        rows = [['mixed','',False,mode,12] for mode in modes]
        rows += [['mixed','',True,mode,24] for mode in modes+['staged']]
        self.assertEqual(release.native_counts('held',rows),132)
        for changed in (rows[:-1], rows+[rows[-1]], rows[:-1]+[rows[3]],
                        rows[:-1]+[['growth','',True,'staged',24]],
                        rows[:-1]+[['mixed','',True,'staged',23]]):
            with self.assertRaises(ValueError):
                release.native_counts('held',changed)

    def test_release_checks_ordered_cache_history_and_plan_identity(self):
        entries = list(release.cache_history())
        self.assertEqual(len(entries),100)
        self.assertEqual([r[2] for r in entries[:5]],['accepted','accepted','refused','refused','accepted'])
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            data = path/'three.jsonl'
            data.write_text('{}\n'*2976)
            pin = release.load(release.REGRESSIONS)['plans']['three']
            header = f'programs 2640 {pin} compiler cc\n'
            (path/'three.log').write_text(header)
            samples = [[family,'',False,mode,12] for family in ('maps','keys','arena','budget')
                       for mode in ('checked','no-assert','unchecked')]
            packet = dict(group='three',compiler='cc',rows=release.digest(data.read_bytes()),
                          samples=samples,cache=entries)
            def inspect(**changes):
                (path/'three.json').write_text(json.dumps(dict(packet,**changes)))
                return release.check_group(path,'three','cc')
            result = inspect()
            self.assertEqual(result['native'],144)
            for bad in (dict(group='two'), dict(compiler='old'), dict(rows='other'),
                        dict(cache=entries[1:]), dict(cache=entries[::-1]), dict(samples=[])):
                with self.subTest(bad=list(bad)), self.assertRaises(ValueError):
                    inspect(**bad)
            (path/'three.log').write_text(header.replace(pin,'other'))
            with self.assertRaises(ValueError):
                inspect()
            (path/'three.log').write_text(header)
            data.write_text('{}\n'*2975)
            with self.assertRaises(ValueError):
                inspect(rows=release.digest(data.read_bytes()))

    def test_live_comparison_checks_results_across_compiler_revisions(self):
        data = release.load(release.correspondence.RECORD)
        compiler = data['toolchain']['compiler']
        summary = release.check_live(data,compiler)
        self.assertEqual((summary['requests'],summary['history'],summary['tracked']),(79,10,12))
        with self.assertRaisesRegex(ValueError, 'wrong live compiler'):
            release.check_live(data,'0'*64)
        for name in ('tracked','history','runs'):
            changed = copy.deepcopy(data)
            changed['toolchain']['compiler'] = '0'*64
            changed[name].popitem()
            with self.subTest(name=name), self.assertRaises(ValueError):
                release.check_live(changed,'0'*64)

    def test_all_release_groups_are_required_on_small_and_large_hosts(self):
        for workers in (1, 2, 8, 10):
            with self.subTest(workers=workers), tempfile.TemporaryDirectory() as temp:
                out = Path(temp)
                task = tiers.Run(tiers.arguments(['release','--jobs',str(workers)]),out)
                task.summary['compiler'] = 'cc'
                native = dict(outcomes=dict.fromkeys(release.load(release.REGRESSIONS)['tests'],'passed'))
                commands = []
                task.command = lambda *cmd: commands.append(cmd)
                with patch.object(release,'reconcile',return_value=dict(totals={},correspondence={})) as check:
                    task.memory_checks(native)
                check.assert_called_once_with(out/'memory-checks','cc')
                self.assertCountEqual([cmd[0] for cmd in commands],
                                      ['memory-checks/'+k for k in (*release.GROUPS,'correspondence')])
                for cmd in commands:
                    if cmd[0].endswith('/correspondence'):
                        self.assertIn('candidate', cmd)
                        self.assertEqual(cmd[-1],out/'memory-checks/correspondence.json')
                    else:
                        self.assertEqual(cmd[-3],cmd[0].split('/')[-1])
                        self.assertLessEqual(int(cmd[-1])*min(workers,3),workers)
                self.assertTrue((out/'memory-checks/summary.json').is_file())

    def test_failure_cannot_publish_a_complete_report(self):
        native = dict(outcomes=dict.fromkeys(release.load(release.REGRESSIONS)['tests'],'passed'))
        for which in ('baseline','held','correspondence','reconcile'):
            with self.subTest(which=which), tempfile.TemporaryDirectory() as temp:
                out = Path(temp)
                task = tiers.Run(tiers.arguments(['release']),out)
                task.summary['compiler'] = 'cc'
                def command(name,*args):
                    if name=='memory-checks/'+which:
                        raise ValueError('failed '+which)
                task.command = command
                with patch.object(release,'reconcile',side_effect=ValueError('failed reconcile')), \
                        self.assertRaisesRegex(ValueError,'failed '+which):
                    task.memory_checks(native)
                self.assertFalse((out/'memory-checks/summary.json').exists())
                self.assertNotIn('memory_checks',task.summary)

    def test_macos_reference_scheduling_preserves_arguments_and_failures(self):
        pilot = test_pilot.Pilot()
        pilot.directory = Path('.')
        for platform, argv, expected in [
            ('Darwin', ('odin','run','pkg','--','x'), ('odin','run','pkg','-thread-count:1','--','x')),
            ('Darwin', ('odin','build','pkg','-file'), ('odin','build','pkg','-file','-thread-count:1')),
            ('Darwin', ('odin','run','pkg','-thread-count:4'), None),
            ('Darwin', ('thor','run','pkg'), None),
            ('Linux', ('odin','run','pkg'), None),
        ]:
            with self.subTest(argv=argv), patch.object(test_pilot.platform,'system',return_value=platform), \
                    patch.object(test_pilot.subprocess,'run') as run:
                run.return_value.returncode = -11
                result = pilot.run_command(*argv)
                self.assertEqual(result.returncode,-11)
                self.assertEqual(run.call_count,1)
                self.assertEqual(run.call_args.args[0],expected or argv)
