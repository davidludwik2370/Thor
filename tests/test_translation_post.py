"""B13. A shared definition, an unused lemma and a proof of a different
decision must never count as the missing composition proof."""
from collections import Counter
from copy import deepcopy
import json
import subprocess
import sys
import unittest

from tools import check_vet_proof as audit, translation_gate as gate, translation_post as post
from tools.check_vet_source import kernel


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = gate.inventory()
        cls.data = cls.report['post_composition']

    def test_conservation(self):
        data, work = self.data, self.report['composition_work']
        self.assertEqual(data, post.inventory(self.report))
        self.assertEqual(post.DOC.read_text(), post.render(data))
        self.assertEqual(set(data['requirements']), {k for k,v in work['requirements'].items() if v['owner']})
        self.assertEqual(set(data['whole']), {'intent.behavior', 'dispatch.scalar'})
        self.assertEqual(len(data['combinations']), 7)
        self.assertEqual(len(data['requirements']), 30)
        self.assertEqual(Counter(row['path'] for row in data['requirements'].values()),
                         dict(project=19, helper=6, separate=3, scalar=1, gap=1))
        open_rows = {k+'/'+g for k,r in self.report['rules'].items()
                     for g,v in r['obligations'].items() if not v['model']}
        self.assertEqual(set(data['obligations']), open_rows)
        self.assertEqual(len(open_rows), self.report['counts']['open'])
        self.assertEqual(data['counts'], dict(project=48, helper=10, separate=4, gap=111, outside=16))
        for tag, row in data['obligations'].items():
            original = work['routes'][tag]
            self.assertEqual(row['inputs'], original['inputs'])
            self.assertEqual(row['other'], original['other'])
            self.assertEqual(row['path'] == 'outside', not original['steps'])
            steps = {step for k in row['inputs'] if k in data['requirements']
                     for step in data['requirements'][k]['next']}
            steps.update(step for k in row['other'] for step in post.OTHER[k].split())
            self.assertEqual(set(row['next']), steps)
            self.assertTrue(steps)
            self.assertIsNone(row.get('model'))

    def test_boundaries(self):
        rows = self.data['obligations']
        self.assertEqual(rows['basic-pmap/extent']['path'], 'helper')
        self.assertEqual(rows['basic-sort/extent']['path'], 'gap')
        self.assertEqual(rows['basic-map/extent']['path'], 'gap')
        self.assertEqual(rows['scope-owner/interaction']['path'], 'gap')
        self.assertEqual(self.data['requirements']['types.storage']['path'], 'separate')
        self.assertEqual(self.data['requirements']['workers.shared']['theorems'], [])
        self.assertEqual(rows['program-selection/interaction']['path'], 'outside')
        self.assertEqual(rows['index-sequence/representation']['path'], 'gap')
        self.assertIn('C1', rows['program-selection/extent']['next'])

    def test_rule_query(self):
        result = subprocess.check_output([sys.executable,'tools/check_semantics.py','--rule','index-sequence'],
                                         cwd=gate.ROOT)
        rule = json.loads(result)
        rows = self.data['obligations']
        self.assertEqual(rule['post_composition'],
                         {'index-sequence/'+g: rows['index-sequence/'+g]
                          for g in ('extent','interaction','representation')})

    def test_requirement_mutations(self):
        key = 'binding.names'
        path, names, steps, scope, gap = post.REVIEW[key]
        for i, value in enumerate((None, ('other',names,steps,scope,gap), ('gap',names,steps,scope,gap),
                (path,'',steps,scope,gap), (path,names+' '+names,steps,scope,gap),
                (path,'ThorParsedTotal.unknown',steps,scope,gap), (path,names,'C8',scope,gap),
                (path,names,'',scope,gap), (path,names,steps,'',gap), (path,names,steps,scope,'  '))):
            altered = post.REVIEW.copy()
            if value is None:
                del altered[key]
            else:
                altered[key] = value
            with self.subTest(case=i), self.assertRaises(ValueError):
                post.inventory(self.report, review=altered)
        for key in post.JOINS:
            altered = post.JOINS.copy()
            del altered[key]
            with self.subTest(missing=key), self.assertRaises(ValueError):
                post.inventory(self.report, joins=altered)
        for value in (('types.layout', 'gap'), ('a b','gap'),
                      ('types.layout types.storage types.storage','gap'), ('types.layout types.storage','')):
            with self.subTest(join=value), self.assertRaises(ValueError):
                post.inventory(self.report, joins={**post.JOINS, 'project / storage': value})

    def test_route_mutations(self):
        for value in ((), ('-',), ('-','-'), ('-','-','-','-'), ('/','-','-'),
                      ('binding.names','-','-'), ('imaginary','-','-')):
            with self.subTest(witness=value), self.assertRaises(ValueError):
                post.inventory(self.report, rules={**post.RULES, 'index-sequence':value})
        with self.assertRaises(ValueError):
            post.inventory(self.report, rules={**post.RULES, 'program-selection': ('-', '/')})
        work = deepcopy(self.report['composition_work'])
        work['routes']['index-sequence/extent']['inputs'].reverse()
        with self.assertRaises(ValueError):
            post.inventory({**self.report, 'composition_work':work})


def fake_rows():
    def entry(names):
        return dict(private=False, proofUses=sorted(names), dependencies={'Mock':sorted(names)})
    paths = {post.BRANCHES[p]: refs | {post.BRANCHES[p]} for p,refs in post.expected().items()}
    all_refs = {post.ROOT}.union(*paths.values())
    rows = {n: entry({n}) for n in all_refs}
    rows[post.ROOT] = entry(all_refs)
    rows.update({n:entry(refs) for n,refs in paths.items()})
    return rows


class Evidence(unittest.TestCase):
    def test_missing_edges_even_if_reached_elsewhere(self):
        rows = fake_rows()
        post.kernel(rows, {})
        for path, names in post.expected().items():
            for name in names:
                mutated = deepcopy(rows)
                mutated[post.BRANCHES[path]]['proofUses'].remove(name)
                wrong = post.BRANCHES['project' if path != 'project' else 'helper']
                if name not in mutated[wrong]['proofUses']:
                    mutated[wrong]['proofUses'].append(name)
                    mutated[wrong]['dependencies']['Mock'].append(name)
                with self.subTest(branch=path, theorem=name), self.assertRaisesRegex(ValueError,'missing proof'):
                    post.kernel(mutated, {})

    def test_frontend_depends_on_the_same_decisions(self):
        rows = fake_rows()
        with self.assertRaisesRegex(ValueError, 'missing or inconsistent'):
            post.kernel(rows, {}, frontend=True)

        entry = post.NATIVE
        names = set(rows) | set(post.FRONTEND).union(*post.FRONTEND.values())
        earlier = {n for n in names if not n.startswith(('ThorC1ScanBoundary.', 'ThorC1Leading.',
                                                        'ThorC1Comments.', 'ThorC1Position.'))}
        for name in names:
            refs = names if name == post.SCANNER else post.FRONTEND.get(name, set()) | {name}
            if name == entry:
                refs = earlier
            if name == 'ThorC1Driver.fromRequest':
                refs = {n for n in earlier if not n.startswith('ThorC15')}
            rows.setdefault(name, dict(private=False, proofUses=sorted(refs),
                                       dependencies={'Mock': sorted(refs)}))
        evidence = post.kernel(rows, {}, frontend=True)
        self.assertEqual(set(evidence['frontend']), post.FRONTEND.keys())
        for decision, required in post.FRONTEND.items():
            for name in required:
                changed = deepcopy(rows)
                changed[decision]['proofUses'].remove(name)
                with self.subTest(decision=decision, theorem=name), self.assertRaisesRegex(
                        ValueError, 'missing frontend proof'):
                    post.kernel(changed, {}, frontend=True)
        for branch in (post.SCANNER, entry, 'ThorC1Driver.fromRequest'):
            changed = deepcopy(rows)
            changed[branch]['proofUses'].remove(post.ROOT)
            with self.assertRaisesRegex(ValueError, 'disconnected frontend'):
                post.kernel(changed, {}, frontend=True)

    def test_root_and_branch_integrity(self):
        for name in [post.ROOT, *post.BRANCHES.values()]:
            for mutation in ('absent','duplicate','definition only','inconsistent'):
                rows = fake_rows()
                row = rows[name]
                if mutation == 'absent':
                    del rows[name]
                elif mutation == 'duplicate':
                    row['proofUses'].append(name)
                elif mutation == 'definition only':
                    del row['proofUses']
                else:
                    row['dependencies'].clear()
                with self.subTest(root=name, mutation=mutation), self.assertRaises(ValueError):
                    post.kernel(rows, {})
        rows = fake_rows()
        rows[post.ROOT]['proofUses'].remove(post.BRANCHES['scalar'])
        with self.assertRaisesRegex(ValueError,'disconnected'):
            post.kernel(rows, {})

    def test_new_path_requires_review(self):
        for name, paths, reason in (
                ('ThorParsedTotal.new', [post.ROOT], 'unassigned'),
                ('ThorParsedHeap.subview', [post.ROOT,post.BRANCHES['project']], 'newly connected')):
            rows = fake_rows()
            rows[name] = dict(private=False)
            for path in paths:
                rows[path]['proofUses'].append(name)
                rows[path]['dependencies']['Mock'].append(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, reason):
                post.kernel(rows, {})

    def test_old_claims_accounted_per_decision(self):
        rows = fake_rows()
        a,b,c = 'ThorParsedGraph.exact','ThorParsedLibrary.ordered','ThorParsedHeap.subview'
        rows[c] = dict(private=False)
        rules = dict(rule=dict(obligations=dict(
            ok=dict(model=True,claims=[a,c],composition=[b,a]), open=dict(model=False))))
        data = post.kernel(rows, rules)
        self.assertEqual(data['scoped'], {'rule/ok':dict(cited=sorted([a,b,c]),
                         references=dict(project=[a],helper=[b],scalar=[]))})
        self.assertIn(c, data['separate'])
        del rows[c]
        with self.assertRaisesRegex(ValueError, 'missing scoped theorem'):
            post.kernel(rows, rules)

    def test_lean_proof_only_closure(self):
        with kernel(()) as (lean,script):
            part = script.with_name('Part.lean')
            part.write_text('''namespace Part
theorem unused : True := trivial
theorem hidden : True := trivial
def viaDefinition : Subtype (fun _ : Nat => True) := ⟨0,hidden⟩
private theorem inner : True := trivial
theorem support : True := inner
theorem actual : True ∧ True := ⟨support,viaDefinition.property⟩
end Part
''')
            lean('-R',str(part.parent),'-o',str(part.with_suffix('.olean')),str(part))
            support = (gate.ROOT/'tools/translation_premises.lean').read_text()
            script.write_text('import Lean\nimport Part\n'+support+'''
run_cmd Lean.Elab.Command.liftTermElabM do
  ThorPremiseAudit.inspect [`Part] [`Part.actual,`Part.inner,`Part.support] [`Part.actual] [`Part.actual]
''')
            log = lean(str(script))
        index = {'Part.'+k:dict(file='proofs/Part.lean',private=k == 'inner')
                 for k in ('actual','inner','support')}
        rows = audit.read_premises(log, index, ['Part'])['theorem']
        names = post.named_proofs(rows)
        row = rows['Part.actual']
        self.assertNotIn('Part.inner', row['proofUses'])
        self.assertEqual({names[n] for n in row['proofUses']}, set(index))
        for bad in (None,'Part.inner','Part.actual'):
            rows['Part.inner']['kernelName'] = bad
            with self.subTest(identity=bad), self.assertRaises(ValueError):
                post.named_proofs(rows)
        self.assertIn('Part.hidden', row['dependencies']['Part'])
        self.assertNotIn('Part.unused', row['dependencies']['Part'])

    def test_private_edge_cannot_disappear(self):
        rows = fake_rows()
        name, raw = 'Part.inner', '_private.test.Part.0.Part.inner'
        rows[name] = dict(private=True, kernelName=raw)
        rows[post.ROOT]['proofUses'].append(raw)
        rows[post.ROOT]['dependencies']['Mock'].append(raw)
        with self.assertRaisesRegex(ValueError, 'unassigned'):
            post.kernel(rows, {})
        branch = rows[post.BRANCHES['project']]
        branch['proofUses'].append(raw)
        branch['dependencies']['Mock'].append(raw)
        result = post.kernel(rows, {})
        self.assertIn(name, result['decisions']['project'])
        self.assertNotIn(name, result['decisions']['helper'])
