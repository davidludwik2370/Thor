"""Stage 7. Mutations must fail even when both executions print the right answer."""
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import tempfile
import unittest

from tests import test_rust_compiler as native
from verification.practical import correspondence as compare
from verification.practical import correspondence_cases as cases
from verification.practical import correspondence_sites as sites


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = compare.recorded()
        cls.programs = cases.programs()
        cls.target = cls.data['toolchain']['target']

    def test_inventory_and_limits(self):
        self.assertEqual(len(compare.HANDOFFS),5)
        self.assertEqual(len(self.programs),63)
        self.assertEqual(len(self.data['runs']),79)
        self.assertEqual(len(self.data['tracked']),12)
        self.assertEqual(len(self.data['history']),10)
        self.assertTrue(self.data['boundary']['unobserved'])
        self.assertEqual(compare.summary(self.data)['vet'],
                         dict(safe=40,unsafe=1,undetermined=17,rejected=5))
        for name in ('order', 'order-control'):
            self.assertEqual(self.data['runs'][name]['observations']['vet']['result'], 'safe')
        previous = compare.load(compare.RECORD.with_name('disagreements-after.json'))['cases']
        self.assertEqual(len(previous),42)
        for name, old in previous.items():
            result = self.data['runs'][name]['observations']['vet']['result']
            self.assertEqual(result, 'rejected' if old['vet'][0]=='match' else old['vet'][0])

    def test_oracle_has_discriminating_twins(self):
        twins = list(cases.pairs(self.programs))
        self.assertEqual({p.parent for p in twins},compare.FOCUS-{'query-outer-spread'})
        equal = 0
        for twin in twins:
            base = self.programs[twin.parent]
            self.assertNotEqual(twin.identity(self.target), base.identity(self.target))
            self.assertNotEqual(twin.flags==base.flags, twin.source==base.source)
            equal += twin.output==base.output
        self.assertEqual(equal,5)
        self.assertEqual([p.name for p in cases.arms() if p.fault],
                         ['expired-a','expired-b','expired-ab'])

    def test_foreign_request_blocked_even_with_matching_output(self):
        p = self.programs['captured-call']
        other = self.programs['captured-run']
        self.assertEqual(other.output,p.output)
        labels = [other, replace(p,flags=('--comptime=required',)), replace(p,sibling='package main\n')]
        row = self.data['runs'][p.name]
        for wrong in labels:
            with self.subTest(case=wrong.name),self.assertRaisesRegex(ValueError,'wrong observation'):
                compare.join(wrong,row['commands'],row['observations'],self.target)
        with self.assertRaisesRegex(ValueError,'wrong observation'):
            compare.join(p,row['commands'],row['observations'],'other-host')

    def test_swapped_commands_and_deliveries(self):
        p = self.programs['choose']
        run = self.data['runs'][p.name]
        for field,value in [('delivery','1'*64),('command','run'),('request','2'*64)]:
            other = deepcopy(run['observations'])
            other['build'][field] = value
            with self.subTest(field=field),self.assertRaises(ValueError):
                compare.join(p,run['commands'],other,self.target)
        other = deepcopy(run['observations'])
        del other['vet']
        with self.assertRaisesRegex(ValueError,'incomplete'):
            compare.join(p,run['commands'],other,self.target)

    def test_no_relabeling_or_dropping_open_results(self):
        for field in ('boundary','runs','toolchain'):
            data = deepcopy(self.data)
            data[field].pop(next(iter(data[field])))
            with self.subTest(field=field),self.assertRaises((KeyError,ValueError)):
                compare.audit(data)
        for name,changed in [('stale','safe'), ('expired-b','accepted'), ('access','undetermined')]:
            data = deepcopy(self.data)
            data['runs'][name]['observations']['vet']['result'] = changed
            with self.subTest(case=name),self.assertRaises((KeyError,ValueError)):
                compare.audit(data)
        data = deepcopy(self.data)
        data['runs']['nested']['observations']['vet']['reasons'][-1][2] = 'different reason'
        with self.assertRaisesRegex(ValueError,'unreviewed'):
            compare.audit(data,compare.PIN)

    def test_incompatible_history(self):
        history = self.data['history']
        for phase in compare.PHASES:
            altered = dict(history)
            del altered[phase]
            with self.subTest(missing=phase),self.assertRaises(ValueError):
                compare.validate_history(altered,self.target)
        for key in ('request','delivery','certificate','cache'):
            altered = deepcopy(history)
            altered['restored'][key] = altered['changed'][key]
            with self.subTest(field=key), self.assertRaises(ValueError):
                compare.validate_history(altered,self.target)
        altered = deepcopy(history)
        altered['misplaced']['cache']['corrupt'] = 0
        with self.assertRaises(ValueError):
            compare.validate_history(altered,self.target)
        for field, value in [('command','vet'), ('delivery',''), ('certificate','')]:
            altered = deepcopy(history)
            for row in altered.values():
                row[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                compare.validate_history(altered,self.target)

    def test_allocation_control(self):
        for name in self.data['tracked']:
            rows = deepcopy(self.data['tracked'])
            rows[name]['outstanding'] = [] if name.endswith('omitted') else ['allocate_slice']
            with self.subTest(case=name),self.assertRaises(ValueError):
                compare.validate_tracking(rows,self.target)


class Compiler(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix='thor-stage-seven-')
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.cases = cases.programs()

    def saved(self,name):
        p = self.cases[name]
        project = compare.prepare(self.root,p)
        target = self.root/'out'
        cmd = [compare.thor_launcher(),'transpile',project,'--certificate','--source-maps',
               '--output-dir',target,'--cache-dir',self.root/'cache',*p.flags]
        result = compare.invoke(cmd,project)
        self.assertEqual(result.returncode,0,result.stderr)
        main,_,_ = compare.deliver(p,project,target,True)
        return p,project,main,compare.load(Path(str(main)+'.map.json')),main.read_bytes()

    def diagnostic(self,name):
        p = self.cases[name]
        project = compare.prepare(self.root,p)
        result = compare.invoke([compare.thor_launcher(),'vet',project,'--unverified',
                                 '--cache-dir',self.root/'cache','--diagnostic-format=json'],project)
        packet = json.loads(result.stderr)
        compare.review_report(p,'vet',project,result.returncode,packet)
        return p,project,packet

    def test_reader_trace_requires_the_binding_chain(self):
        p,project,packet = self.diagnostic('stale')
        for i in range(8):
            other = deepcopy(packet)
            events = other['memory_safety']['trace']
            events[i]['pos'] = events[(i+1)%8]['pos']
            with self.subTest(event=i),self.assertRaises(ValueError):
                compare.review_report(p,'vet',project,3,other)
        for change in ('message','target','flags','verdict'):
            other = deepcopy(packet)
            info = other['memory_safety']
            if change=='message':
                info['trace'][5]['message']='Release allocation 2.'
            else:
                info[change] = {'flags':['-disable-assert'],'target':'other','verdict':'safe'}[change]
            with self.subTest(change=change), self.assertRaises(ValueError):
                compare.review_report(p,'vet',project,3,other)
        with self.assertRaises(ValueError):
            compare.review_report(p,'vet',project,0,packet)

    def test_both_arms_have_specific_primary_cleanup_and_origin(self):
        p,project,packet = self.diagnostic('expired-a')
        other,_,q = self.diagnostic('expired-b')
        self.assertEqual(packet['errors'][0]['pos'],q['errors'][0]['pos'])
        for src,dst in ((p,q),(other,packet)):
            with self.assertRaisesRegex(ValueError,'wrong cleanup'):
                compare.review_report(src,'vet',project,1,dst)
        for field in ('file','column','end_column','line','end_line','offset','end_offset'):
            bad = deepcopy(packet)
            at = bad['errors'][0]['pos']
            at[field] = str(project/'other.thor') if field=='file' else at[field]+1
            with self.subTest(field=field),self.assertRaises(ValueError):
                compare.review_report(p,'vet',project,1,bad)

    def test_every_unresolved_operation_has_a_source(self):
        p,project,packet = self.diagnostic('nested')
        reasons = packet['memory_safety']['undetermined']
        self.assertGreater(len(reasons),1)
        for i in range(len(reasons)):
            for key in ('message','operation','pos'):
                other = deepcopy(packet)
                item = other['memory_safety']['undetermined'][i]
                if key == 'pos':
                    item[key]['end_column'] += 1
                else:
                    item[key] = ''
                with self.subTest(reason=i,key=key), self.assertRaises(ValueError):
                    compare.review_report(p,'vet',project,0,other)

    def test_branch_and_cleanup_mutations(self):
        p,project,main,meta,raw = self.saved('choose')
        for before,after in [(b'defer delete(b)',b'defer delete(a)'),
                             (b'view = b[1:]',b'view = a[1:]'),
                             (b'checked_callback(read)',b'checked_callback(first)'),
                             (b'continue',b'break'),(b'defer delete(keep)',b'delete(keep)'),
                             (b'choose(LEFT,first)',b'choose(true,first)')]:
            changed = raw.replace(before,after)
            with self.subTest(change=before),self.assertRaises(ValueError):
                sites.effects(p,meta,changed)
        changed = replace(p,flags=('-define:LEFT=false',))
        with self.assertRaisesRegex(ValueError,'configuration'):
            compare.deliver(changed,project,self.root/'out',True)

    def test_control_operands_and_subtree_ends_are_exact(self):
        p,_,_,_,raw = self.saved('choose')
        packet = compare.load(self.root/'out'/'thor-certificate.json')
        steps, = [f['steps'] for f in packet['files'] if f['file'].endswith('main.odin')]
        for i,step in enumerate(steps):
            for j in range(len(step['inputs'])):
                other = deepcopy(steps)
                other[i]['inputs'][j] = steps[(i+1)%len(steps)]['inputs'][0]
                with self.subTest(step=i,operand=j), self.assertRaisesRegex(ValueError,'operands'):
                    compare.certificate_sites(p,other,p.source.encode(),raw)
            if i+1 < len(steps):
                other = deepcopy(steps)
                other[i]['next'] = i+2 if step['next']==i+1 else i+1
                with self.subTest(step=i), self.assertRaisesRegex(ValueError,'subtree'):
                    compare.certificate_sites(p,other,p.source.encode(),raw)

    def test_nested_helper_origins_in_utf8(self):
        p,project,main,meta,raw = self.saved('shifted')
        for group in ('regions','expansions'):
            for idx,item in enumerate(meta[group]):
                if group=='regions' and item[2]!='expression-helper':
                    continue
                altered = deepcopy(meta)
                altered[group][idx][-2] -= 1
                with self.subTest(group=group,idx=idx), self.assertRaises(ValueError):
                    sites.effects(p,altered,raw)
        for old,new in [(b'index(-2)',b'index(-1)'),(b'checked=true',b'checked=false'),
                        (b',8,33,"main"',b',7,33,"main"')]:
            with self.subTest(value=old), self.assertRaises(ValueError):
                sites.effects(p,meta,raw.replace(old,new))
        altered = deepcopy(meta)
        altered['expansions'][0][1] -= 1
        with self.assertRaisesRegex(ValueError,'partial'):
            sites.effects(p,altered,raw)

    def test_copied_bytes_and_delivered_source_binding(self):
        p,project,main,meta,raw = self.saved('access')
        src = project/'main.thor'
        for key in ('generated','generated_sha256','sources','segments'):
            other = deepcopy(meta)
            if key=='segments':
                other[key][0][0]+=1
            else:
                other[key] = {'generated':str(main.parent/'other.odin'),
                              'generated_sha256':'0'*64,'sources':{str(src):p.source+' '}}[key]
            with self.subTest(field=key),self.assertRaises(ValueError):
                sites.mapped(other,src,main,src.read_bytes(),raw)
        changed = raw.replace(b'package main',b'package test')
        with self.assertRaisesRegex(ValueError,'copied source'):
            sites.mapped(dict(meta,generated_sha256=compare.digest(changed)),src,main,src.read_bytes(),changed)

    def test_returned_rows_have_separate_storage(self):
        p,_,_,meta,raw = self.saved('nested')
        for old,new in [(b'_1[1]=',b'_1[0]='),(b'allocate_slice(',b'allocate_dynamic('),
                        (b'defer pure.destroy(b)',b'defer pure.destroy(a)'),
                        (b')(3)\n',b')(4)\n')]:
            with self.subTest(change=old),self.assertRaises(ValueError):
                sites.effects(p,meta,raw.replace(old,new))

    def test_identical_stdout_cannot_substitute_a_specialization(self):
        p,project,main,meta,raw = self.saved('captured-run')
        for before,after in [(b')(5) when',b')(8) when'), (b'N == int(4)',b'N == int(1)'),
                             (b'N==4',b'N==7')]:
            with self.subTest(change=before),self.assertRaises(ValueError):
                sites.effects(p,meta,raw.replace(before,after))
        other = self.cases['captured-call']
        self.assertEqual(p.output,other.output)
        with self.assertRaises(ValueError):
            sites.effects(other,meta,raw)
        cert = compare.load(self.root/'out'/'thor-certificate.json')
        f, = cert['files']
        for change in ('omission','target','source'):
            steps = deepcopy(f['steps'])
            if change=='omission':
                steps.pop(2)
            else:
                steps[3][change] = steps[2][change]
            with self.subTest(field=change),self.assertRaises(ValueError):
                compare.certificate_sites(p,steps,p.source.encode(),raw)

    def test_wrong_column_with_equal_length(self):
        p,project,main,meta,raw = self.saved('named-zip')
        with self.assertRaises(ValueError):
            sites.effects(p,meta,raw.replace(b'x=p1,y=p0',b'x=p0,y=p1'))
        cert = self.root/'out'/'thor-certificate.json'
        packet = compare.load(cert)
        packet['files'] = [item for item in packet['files'] if item['file'].endswith('/main.odin')]
        cert.write_text(json.dumps(packet))
        with self.assertRaisesRegex(ValueError,'file set'):
            compare.deliver(p,project,self.root/'out',True)

    def test_run_profiles_and_cached_publication(self):
        # Recheck the deliveries here. The full live matrix has an explicit CLI.
        for key,p,commands in compare.plans():
            if key in ('choose','choose-right','guard/unchecked','order/no-assert','expired-a/unchecked'):
                with self.subTest(key=key):
                    compare.compare(p,commands)
        compare.history()
        tracked = {key:compare.track(p) for key,p in compare.tracked_cases()}
        compare.validate_tracking(tracked,compare.host())
