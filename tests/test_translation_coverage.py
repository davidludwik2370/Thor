"""Failures here should require review even when every real project passes."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from tools import check_semantics as spec
from tools import translation_coverage as coverage


class Coverage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = spec.read()
        cls.review = coverage.load_review()
        cls.report = coverage.inventory(cls.rules, review=cls.review)

    def check(self, rows):
        tests = {test for row in self.rules for test in row['tests']}
        spec.check(rows, tests, (spec.ROOT/'README.md').read_text(encoding='utf8'))
        coverage.inventory(rows, review=self.review)

    def test_cross_reference(self):
        self.assertEqual(coverage.render(self.report), coverage.SUMMARY.read_text(encoding='utf8'))
        linked = set(spec.lean_names(self.rules)[1])
        self.assertEqual(linked, {n for n, item in self.report['theorems'].items() if item['obligations']})
        for name, entry in self.report['theorems'].items():
            self.assertNotEqual(bool(entry['obligations']), 'role' in entry, name)
            for ref in entry['obligations']:
                key, item = ref.split('/')
                self.assertIn(name, self.report['rules'][key]['obligations'][item]['claims'])
        self.assertTrue(all(row['sources'] for row in self.report['rules'].values()))

    def test_rule_drilldown(self):
        result = subprocess.run([sys.executable, 'tools/check_semantics.py', '--rule', 'index-sequence',
                                 '--json'], cwd=spec.ROOT, capture_output=True, text=True, check=True)
        report = json.loads(result.stdout)
        self.assertIn('Index', report['tags'])
        self.assertIn('rust/src/access.rs', report['sources'])
        self.assertTrue(report['branches'])
        goals = report['obligations']
        self.assertIn('ThorTranslation.narrow_checked', goals['narrow']['claims'])
        self.assertFalse(goals['narrow']['replay'])
        self.assertIn('ThorTranslation.composed_sim', goals['operands']['composition'])
        self.assertEqual(goals['operands']['replay']['mode'], 'odin')
        self.assertFalse(goals['interaction']['model'])
        self.assertNotIn('complete', report)

    def test_missing_coverage_cannot_be_inferred_from_tests(self):
        rows = [dict(tests=['example.test_case'], obligations={
            'partial': dict(model=None, claims=[], replay=None, composition=[])
        })]
        metrics = coverage.counts(rows)
        self.assertEqual(metrics['open'], metrics['obligations'])
        self.assertEqual(metrics['theorem'], 0)
        self.assertEqual(metrics['replay'], 0)

    def test_links_must_meet_on_same_obligation(self):
        def goal(mode, composition):
            return dict(claims=['proof'], replay=dict(mode=mode) if mode else None,
                        composition=['proof'] if composition else [])

        row = dict(obligations={'read': goal('odin', False), 'write': goal(None, True),
                                'source': goal('source', True), 'model': goal('source', False),
                                'gap': dict(claims=[])})
        self.assertEqual(coverage.connections([row]), dict(both=0, output_only=1,
                                                          composition_only=2, neither=1))
        row['obligations'].update(program=goal('program', True), link=goal('project', True))
        self.assertEqual(coverage.connections([row])['both'], 2)
        rows = self.report['rules'].values()
        self.assertEqual(sum(coverage.connections(rows).values()), coverage.counts(rows)['theorem'])

    def test_refining_a_gap_requires_review(self):
        rules = deepcopy(self.rules)
        rules[0]['open']['operand-order'] = 'Separate the order of operand evaluation.'
        with self.assertRaisesRegex(ValueError, 'obligation inventory'):
            self.check(rules)
        review = deepcopy(self.review)
        review['goals'][rules[0]['id']].append('operand-order')
        report = coverage.inventory(rules, review=review)
        self.assertIsNone(report['rules'][rules[0]['id']]['obligations']['operand-order']['model'])

    def test_dropped_or_overstated_goal(self):
        for mutation, message in [
            (lambda r: r['lean'].pop(), 'obligation inventory'),
            (lambda r: r['open'].pop('interaction'), 'missing extent or interaction'),
            (lambda r: r['lean'].append(deepcopy(r['lean'][0])), 'repeated obligation'),
            (lambda r: r['lean'][0].update(composition=['ThorSemantics.sim_bind']), 'composition'),
            (lambda r: r.update(complete=True), 'unknown field'),
            (lambda r: r['lean'][0].update(claims=['ThorMissing.unchecked']), 'absent from declaration'),
        ]:
            rows = deepcopy(self.rules)
            row = next(r for r in rows if r['id'] == 'index-sequence')
            mutation(row)
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                self.check(rows)

    def test_unclassified_or_double_counted_proof(self):
        review = deepcopy(self.review)
        review['supporting']['model-helper'].append('ThorTranslation.composed_sim')
        with self.assertRaisesRegex(ValueError, 'double-counted'):
            coverage.inventory(self.rules, review=review)
        review = deepcopy(self.review)
        review['supporting']['model-helper'].pop()
        with self.assertRaisesRegex(ValueError, 'unclassified named'):
            coverage.inventory(self.rules, review=review)

    def test_missing_dispatch_and_syntax(self):
        for mutate, reason in [
            (lambda d: d['syntax'].pop('Slice'), 'syntax tag drift'),
            (lambda d: d['syntax'].update(NewOperation=['program-odin']), 'syntax tag drift'),
            (lambda d: d['functions'].pop('membership_helper'), 'unclassified lower.rs function'),
            (lambda d: d['dispatch'].pop(), 'unclassified render_inner'),
            (lambda d: d['dispatch'][0].update(rules=['invented-rule']), 'invalid render_inner'),
            (lambda d: d['sources']['rust/src/access.rs'].update(group='unknown'), 'missing group'),
        ]:
            review = deepcopy(self.review)
            mutate(review)
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                coverage.inventory(self.rules, review=review)

    def test_source_drift(self):
        # A template change inside an existing arm need not add a function,
        # a syntax tag or a new file. It still invalidates the review.
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            (root/'rust/src').mkdir(parents=True)
            (root/'rust/build.rs').write_text('fn main() {}')
            source = root/'rust/src/lower.rs'
            source.write_bytes(b'fn lower() { emit("a"); }\n')
            pins = coverage.fingerprints(root)
            source.write_bytes(b'fn lower() { emit("a"); }\r\n')
            self.assertEqual(pins, coverage.fingerprints(root))
            source.write_text('fn lower() { emit("b"); }\n')
            (source.parent/'new.rs').write_text('fn new() {}')
            (root/'rust/build.rs').write_text('fn main() { generate() }')
            changed = coverage.changes(pins, coverage.fingerprints(root))
            self.assertEqual([s.split()[0] for s in changed],
                             ['rust/build.rs', 'rust/src/lower.rs', 'rust/src/new.rs'])
            source.unlink()
            self.assertIn('rust/src/lower.rs removed', coverage.changes(pins, coverage.fingerprints(root)))
        review = deepcopy(self.review)
        review['sources']['runtime/basic/basic.thor']['sha256'] = '0'*64
        with self.assertRaisesRegex(ValueError, 'runtime/basic/basic.thor'):
            coverage.inventory(self.rules, review=review)
