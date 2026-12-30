"""The independent oracle is fixed even when native pilot tests record a difference."""
import collections
import json
import subprocess
import unittest

from verification.practical import disagreements as audit


class ComparisonTests(unittest.TestCase):
    def test_first_run_keeps_the_gaps_visible(self):
        before = json.loads(audit.Path(audit.__file__).with_name('disagreements-before.json').read_text())
        cases = audit.catalog()
        self.assertEqual(len(cases), 42)
        self.assertEqual(set(before['cases']), {case.name for case in cases})
        for case in cases:
            self.assertTrue(case.rule and case.source)
            self.assertEqual(set(before['cases'][case.name]), {'build', 'vet'})
        counts = collections.Counter(r['build'][0] for r in before['cases'].values())
        self.assertEqual(counts, {'match': 13, 'unexpected refusal': 25,
                                  'unexpected acceptance': 1, 'unexpected execution': 2,
                                  'wrong output': 1})
        self.assertEqual(before['cases']['inline-field-address']['vet'][0], 'undetermined')

    def test_refusal_is_independent_of_pilot(self):
        yes = audit.Case('good', 'rule', 'test')
        no = audit.Case('bad', 'rule', 'test', error='result_type_of')
        for case, status, message, want in (
            (yes, 1, 'result_type_of failed', 'unexpected refusal'),
            (no, 0, '', 'unexpected acceptance'),
            (no, 1, 'result_type_of requires one argument', 'match'),
            (no, 1, 'unknown declaration', 'wrong diagnostic'),
            (yes, 1, 'panic: type query executed', 'unexpected execution'),
            (yes, -6, 'aborted', 'command failure'),
        ):
            response = subprocess.CompletedProcess([], status, '', json.dumps(
                {'errors': [{'msgs': [message]}] if status else []}))
            for job in ('build', 'vet'):
                observed, _ = audit.outcome(case, job, response)
                self.assertEqual(observed, want)

    def test_unknown_is_never_safe(self):
        case = audit.Case('good', 'rule', 'test')
        for verdict, want in [('undetermined', 'undetermined'), ('safe', 'safe'),
                              ('unsafe', 'unexpected verdict'), (None, 'unexpected verdict')]:
            report = json.dumps({'memory_safety': {'verdict': verdict}})
            response = subprocess.CompletedProcess([], 0, '', report)
            status, _ = audit.outcome(case, 'vet', response)
            self.assertEqual(status, want)
        for error in ('', 'unparsed', '{}'):
            status, _ = audit.outcome(case, 'build', subprocess.CompletedProcess([], 1, '', error))
            self.assertEqual(status, 'invalid report')

    def test_keyword_mentions_and_additional_errors_do_not_explain_rejection(self):
        case = next(c for c in audit.catalog() if c.error)
        error = dict(type='error', msgs=[case.error + '.'])
        wrong = dict(type='error', msgs=['undeclared name result_type_of'])
        for packet, expected in [
            (dict(errors=[error]), 'match'),
            (dict(errors=[error, wrong]), 'wrong diagnostic'),
            (dict(errors=[wrong]), 'wrong diagnostic'),
            (dict(errors=[dict(msgs=case.error)]), 'invalid report'),
            (dict(errors=[None]), 'invalid report'),
            ([], 'invalid report'),
        ]:
            response = subprocess.CompletedProcess([], 1, '', json.dumps(packet))
            self.assertEqual(audit.outcome(case, 'build', response)[0], expected)
        for packet in (dict(errors=[error]), dict(memory_safety=None)):
            response = subprocess.CompletedProcess([], 0, '', json.dumps(packet))
            self.assertEqual(audit.outcome(audit.Case('good', 'rule', 'test'), 'vet', response)[0],
                             'invalid report')
