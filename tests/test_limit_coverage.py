"""Incomplete paths, full restarts and reachability at the original vet limits."""
from collections import Counter
from copy import deepcopy
import json
import unittest

from tests import test_rust_compiler as base
from verification.practical import limit_replay as replay

Case = replay.Case


class LimitCompilerTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def vet(self, src, expected, *flags, mode='show'):
        self.source.write_text(src, newline='')
        result = self.invoke('rust','vet',flags=['-json-errors','--vet=lifetime,leak',
                                                 '--unverified='+mode,*flags])
        self.assertEqual(result.returncode,3 if expected=='unsafe' else 0,result.stderr[:1000])
        packet = json.loads(result.stderr)
        self.assertEqual(packet['error_count'],0)
        report = packet['memory_safety']
        self.assertEqual(report['verdict'],expected,report)
        self.assertEqual(bool(report['trace']),expected=='unsafe')
        return report,packet['errors']

    def test_immediate_successor_needs_a_jump_on_every_visit(self):
        for kind in ('if','switch'):
            src = Case(kind,2).source()
            variants=[src,src.replace('        delete(xs)','        // cleanup\n        delete(xs)')]
            for text in variants:
                for mode in ('show','summary','error'):
                    with self.subTest(kind=kind,mode=mode,comment='//' in text):
                        report,findings=self.vet(text,'safe',mode=mode)
                        self.assertEqual(findings,[])
                        self.assertEqual(report['undetermined_count'],0)
            for n in (3,4):
                text=Case(kind,n).source()
                report,_=self.vet(text,'unsafe')
                self.assertEqual(report['trace'][-1]['pos']['offset'],
                                 text.rindex('delete(xs)') if n==3 else text.index('delete(xs)'))

    def test_switch_break_can_reach_the_cleanup(self):
        src=Case('switch',2).source()
        for change in ('case 1: break','case 1:'):
            text=src.replace('case 1: continue',change)
            report,_=self.vet(text,'unsafe')
            self.assertEqual(report['trace'][-1]['pos']['offset'],text.index('delete(xs)'))
        for subject in ('2-i','i+1'):
            text=src.replace('switch i','switch '+subject)
            report,_=self.vet(text,'unsafe')
            self.assertEqual(report['trace'][-1]['pos']['offset'],text.rindex('delete(xs)'))

    def test_partial_proof_never_hides_a_warning(self):
        src=Case('switch',2).source()
        for fragment in ('_ = typeid_of(int)','n := 0; for i in 0..<9999 {n += i}; _ = n'):
            for before in (True,False):
                text=(src.replace('    for i','    '+fragment+'\n    for i') if before
                      else src.removesuffix('}\n')+'    '+fragment+'\n}\n')
                with self.subTest(fragment=fragment,before=before):
                    report,findings=self.vet(text,'undetermined')
                    positions=[e['pos']['offset'] for e in findings if e.get('code')=='thor/lifetime-unknown']
                    self.assertIn(text.index('delete(xs)'),positions)
                    self.assertGreater(report['undetermined_count'],0)
        report,findings=self.vet(src,'undetermined','-no-bounds-check')
        self.assertIn(src.index('delete(xs)'),[e['pos']['offset'] for e in findings])
        self.assertTrue(any('-no-bounds-check' in g['message'] for g in report['undetermined']))

    def test_unanimous_prefix_with_a_queued_sibling_keeps_the_warning(self):
        # The loop itself has one fallible allocation. Including earlier
        # allocations, four choices take 31 attempts and five require 63.
        for kind in ('if','switch'):
            for extra in (3,4):
                prefix=''.join(f'    a{i} := make([]int,1); defer delete(a{i})\n'
                               for i in range(extra))
                src=Case(kind,2).source().replace('    xs :=',prefix+'    xs :=')
                with self.subTest(kind=kind,extra=extra):
                    report,findings=self.vet(src,'safe' if extra==3 else 'undetermined')
                    limits=[e['maximum'] for e in report['undetermined'] if e.get('limit')=='executions']
                    self.assertEqual(limits,[] if extra==3 else [32])
                    sites=[e['pos']['offset'] for e in findings if e.get('code')=='thor/lifetime-unknown']
                    self.assertEqual(src.index('delete(xs)') in sites,extra==4)

    def test_unvisited_helper_and_unrelated_owner_are_not_covered(self):
        src=Case('switch',2).source()
        uncalled=src.replace('main ::','@(unused) other ::')+'\nmain :: proc() {}\n'
        _,findings=self.vet(uncalled,'safe')
        self.assertIn(uncalled.index('delete(xs)'),[e['pos']['offset'] for e in findings])
        leak=src.removesuffix('}\n')+'    spare:=make([]int,1); _ = spare\n}\n'
        report,findings=self.vet(leak,'safe')
        self.assertEqual(report['leaks'],{'definite':0,'unverified':1})
        self.assertEqual([e['code'] for e in findings],['thor/leak-unknown'])
        bad=src.removesuffix('}\n')+'    _ = xs[0]\n}\n'
        report,_=self.vet(bad,'unsafe')
        self.assertEqual(report['trace'][-1]['pos']['offset'],bad.index('xs[0]'))

    def test_depth_and_work_limits_survive_summary_mode(self):
        for kind,lo,hi,limits in [
            ('work',817,818,{'execution_steps':16384,'structural_steps':4096}),
            ('depth',18,19,{'execution_depth':80,'structural_depth':80})]:
            with self.subTest(kind=kind):
                self.vet(Case(kind,lo).source(),'safe')
                src=Case(kind,hi).source()
                report,_=self.vet(src,'undetermined')
                self.assertEqual({e['limit']:e['maximum'] for e in report['undetermined'] if 'limit' in e},limits)
                summary,_=self.vet(src,'undetermined',mode='summary')
                self.assertEqual(summary['undetermined'],[])
                self.assertEqual(summary['undetermined_count'],report['undetermined_count'])

    def test_cutoff_for_cleanup_is_separate_from_leaks(self):
        for n in (408,409):
            report,_=self.vet(Case('work',n).source(),'safe')
            self.assertEqual(report['cleanup_budget_stops'],int(n==409))
            self.assertEqual(report['leaks'],{'definite':0,'unverified':0})

    def test_pending_branch_fallback_and_witnesses(self):
        for n in (4,5):
            for kind in ('complete','trap'):
                report,_=self.vet(Case(kind,n).source(),'safe')
                self.assertEqual(report['undetermined_count'],0)
            for kind in ('late','opaque'):
                src=Case(kind,n).source()
                report,_=self.vet(src,'undetermined')
                self.assertEqual([e['maximum'] for e in report['undetermined'] if e.get('limit')=='executions'],
                                 [32] if n==5 else [])
                self.assertTrue(any(e['pos']['offset']==src.index('typeid_of') for e in report['undetermined']))
            src=Case('witness',n).source()
            report,_=self.vet(src,'unsafe')
            self.assertEqual(report['trace'][-1]['pos']['offset'],src.index('a0[0]'))
        report,_=self.vet(Case('candidate',2).source(),'undetermined')
        self.assertTrue(any('unproved' in e['message'] for e in report['undetermined']))

    def test_only_live_examples_execute_in_all_modes(self):
        for kind in ('switch','if'):
            src=Case(kind,2).source()
            src=src.replace('        delete(xs)','        panic("jump did not skip cleanup")')
            self.source.write_text(src,newline='')
            for flags in ([],['-disable-assert'],base.UNCHECKED):
                with self.subTest(kind=kind,flags=flags):
                    result=self.invoke('rust',flags=flags)
                    self.assertEqual(result.returncode,0,result.stderr[:900])


class LimitReplayTests(unittest.TestCase):
    def test_inventory_and_negative_controls(self):
        tests=replay.schedule()
        rows=list(map(replay.predict,tests))
        report=replay.audit(rows)
        self.assertEqual(report['counts'],dict(safe=32,unsafe=11,undetermined=33))
        self.assertEqual(report['programs'],76)
        self.assertEqual(report['commands'],152)
        self.assertEqual(len(report['refused']),28)
        self.assertEqual(report['events']['path'],919)
        self.assertEqual(report['events']['structural'],39)
        self.assertEqual(report['events']['limit'],35)
        for changed in (rows[1:],rows+rows[-1:],rows[::-1]):
            with self.assertRaises(ValueError):
                replay.audit(changed)

    def test_attempt_33_is_pending_and_never_runs(self):
        for n in (1,2,3,4,5,6,7):
            row=replay.predict(Case('complete',n))
            events=row['events']
            count=Counter(e[0] for e in events)
            full=2**(n+1)-1
            self.assertEqual(count['pending'],min(33,full))
            self.assertEqual(count['path'],min(32,full))
            self.assertEqual(count['end'],count['path'])
            self.assertEqual(count['structural'],int(n>=5))
            self.assertEqual(events[-1],['decision',True,False,n<5,n>=5])

    def test_rejects_changed_sites_counts_and_claims(self):
        t=Case('work',818)
        row=replay.predict(t)
        for field,value in [('source',''),('limits',[]),('events',row['events'][1:]),
                            ('cleanup',True),('trace',[0]),('verdict','safe')]:
            changed=deepcopy(row)
            changed[field]=value
            with self.assertRaises(ValueError):
                replay.validate(t,changed)
