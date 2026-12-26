"""Step 9.2 onward. Keep runnable controls independent of the Lean build."""
import copy
from collections import Counter
import unittest

from tests import test_rust_compiler as native
from verification.practical import selected, cases9, checks, live9, closure, reserved9


class ProofInventory(unittest.TestCase):
    def test_closed_inventory_and_open_production(self):
        data = selected.recorded()
        counts = Counter(r['kind'] for r in data['claims'].values())
        self.assertEqual(counts, {'general':168,'instance':62})
        parts = Counter((r['part'],r['kind']) for r in data['claims'].values())
        self.assertEqual(set(parts), {(p,k) for p in range(1,11) for k in counts})
        own = selected.own.recorded()
        self.assertEqual(own['theorems'], {n:data['dependencies'][n] for n in
                         data['claims'] if data['claims'][n]['part']==1})
        handoff = checks.load(selected.phase.HERE/'production-inventory.json')
        self.assertFalse(handoff['proved'])
        self.assertEqual(len(handoff['open_proofs']),28)
        statement = data['statements']['Practical.Joint.compose']
        for concept in ('Ready','Prepared','InputMatch','Results'):
            self.assertIn('Practical.Joint.'+concept,statement)
        self.assertTrue(data['statements']['Practical.Joint.Checks.witness'].startswith(
                        'Practical.Joint.Results '))

    def test_reject_changed_statements_sources_or_opaque_dependencies(self):
        data = selected.recorded()
        name = 'Practical.Joint.compose'
        for section,key,substitute in (
            ('claims',name,None),
            ('dependencies',name,['sorryAx']),
            ('dependencies',name,None),
            ('statements',name,'True'),
            ('statements',name,data['statements']['Practical.Joint.projections']),
            ('claims',name,dict(data['claims'][name],links=['commands.valid'])),
            ('sources','JointEdit',data['sources']['JointCall']),
            ('foundation','sources','0'*64),
            ('plans','8',data['plans']['9']),
        ):
            changed = copy.deepcopy(data)
            if substitute is None:
                del changed[section][key]
            else:
                changed[section][key] = substitute
            with self.subTest(section=section,key=key),self.assertRaises(ValueError):
                selected.audit(changed,selected.PIN)

    def test_holdout_and_independent_comparisons(self):
        reports = checks.load(closure.RECORD)
        proofs = selected.recorded()
        base = checks.load(closure.HERE/'release.json')
        closure.review(reports,proofs,base)
        self.assertEqual(checks.fingerprint(reports),closure.PIN)
        self.assertEqual(sum(p['pairs'] for p in reports['comparisons'].values()),375)
        self.assertEqual(set(reports['reserved']['rows']),set(reserved9.expected()))
        for group in ('reserved','direct','comparisons','host','compiler','release','proofs'):
            bad = copy.deepcopy(reports)
            if group=='reserved':
                bad[group]['rows']['omit-low-bit']['altered'] = bad[group]['rows']['omit-low-bit']['clean']
            elif group=='direct':
                bad[group]['asset'].pop()
            elif group=='comparisons':
                bad[group]['4'] = bad[group]['3']
            else:
                bad[group] = 'substituted'
            with self.subTest(group=group),self.assertRaises(ValueError):
                closure.review(bad,proofs,base)
        for name in reserved9.expected():
            rows = copy.deepcopy(reports['reserved']['rows'])
            rows[name]['altered'].pop()
            with self.subTest(name=name),self.assertRaises(ValueError):
                reserved9.check(rows)

    def test_exact_signatures(self):
        names = ['Practical.A.t', 'Practical.A.u']
        text = '@Practical.A.t : ∀ (x : Nat),\n x = x\nPractical.A.u : True'
        signatures = selected.statements(names,text)
        self.assertEqual(signatures[names[0]],'∀ (x : Nat), x = x')
        for changed in (text.splitlines()[0],text.replace('A.u','A.t'),text+'\n'+text):
            with self.subTest(text=changed), self.assertRaises(ValueError):
                selected.statements(names,changed)

    def test_source_controls_are_discriminating(self):
        plan = tuple(cases9.order())
        cases = {j.case.name:j.case for j in plan}
        self.assertEqual(len(cases),8)
        original = cases.pop('operands')
        for case in cases.values():
            with self.subTest(name=case.name):
                self.assertNotEqual(original.source,case.source)
                with self.assertRaisesRegex(ValueError,'row'):
                    checks.check_output('\n'.join(case.lines)+'\n', original.lines)
        with self.assertRaises(ValueError):
            cases9.variant(original,'noop', [('history','history')], {})
        with self.assertRaises(ValueError):
            cases9.variant(original,'silent', [('10 *','11 *')], {0:original.lines[0]})


class CompilerCases(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)

    def replay(self, plan, extra=()):
        for job in plan:
            if job.profile not in ('checked','no-assert','unchecked') or job.policy!='normal':
                continue
            if job.command not in ('run','check','vet',*extra):
                continue
            with self.subTest(label=job.label):
                observations = checks.observe(job)
                self.assertEqual(observations,dict.fromkeys(checks.HISTORIES,job.status))

    def test_multiple_writes_short_circuit_and_early_exit(self):
        self.replay(cases9.order(),('transpile',))

    def test_defer_snapshots_and_owned_results(self):
        self.replay(cases9.cleanup())

    def test_staged_dependencies_and_reconstruction(self):
        self.replay(cases9.staging())

    def test_generic_callback_ownership(self):
        # The emitted import of thor:intrinsics needs the project collection.
        self.replay(cases9.callbacks(),('transpile',))

    def test_priority_location_and_query(self):
        self.replay(cases9.selection())

    def test_cache_results_and_errors(self):
        self.replay(cases9.cache())

    def test_recover_interrupted_and_changed_dependency(self):
        edits = live9.cache()
        self.assertEqual(len(edits),22)

    def test_same_input_path_with_changed_contents(self):
        visits = live9.asset()
        self.assertEqual(len(visits),48)


    def test_expressions_in_locals(self):
        self.replay(cases9.transformations())

    def test_delivery(self):
        self.replay(cases9.delivery())

    def test_delivery_status_and_repeat_apply(self):
        visits = live9.delivery()
        self.assertEqual(len(visits),13)

