from contextlib import redirect_stdout
from io import StringIO
from unittest import TestCase

from . import source_progress as progress


class SourceProgress(TestCase):
    def setUp(self):
        self.text = (progress.HERE / 'source-progress.md').read_text()
        self.table, self.history = self.text.split('## History')
        self.start = '| UTC | Active seconds | Earned | Total | Adjustment | Change |\n'

    def test_history_agrees(self):
        latest = list(progress.estimates(self.history))[-1]
        earned, total = progress.inventory(self.table)
        self.assertEqual(latest[2:4], (earned, total))
        self.assertEqual(len(progress.pending(self.table)), total - earned)
        output = StringIO()
        with redirect_stdout(output):
            progress.report(self.text)
        self.assertIn(f'{earned}/{total}', output.getvalue())

    def test_checkpoint_must_match_table(self):
        for history in (self.start, self.start + '| 2026-12-22 15:00 | 0 | 0 | 1 | 0 | first |'):
            with self.assertRaisesRegex(ValueError, 'Log a checkpoint'):
                progress.report(self.table + '## History' + history)

    def test_requires_unique_family_and_shared_rows(self):
        for change in ('+choice', 'requests'):
            with self.assertRaises(ValueError):
                progress.inventory(self.table.replace('| choice |', f'| {change} |'))
        for key in ('choice', '+composition', '+types'):
            without = '\n'.join(line for line in self.table.splitlines()
                                if not line.startswith(f'| {key} |'))
            with self.assertRaises(ValueError):
                progress.inventory(without)

    def test_credit_requires_a_definition(self):
        for evidence in ('NoSuchModule.foo', 'GeneralTree.NoSuchRule', 'GeneralCallable.stableQuery',
                         'GeneralTree.Tr', '../README.md', ''):
            with self.subTest(evidence=evidence), self.assertRaises(ValueError):
                progress.reference('test', evidence)

    def test_open_decisions_and_estimate(self):
        table = """
| Area | Local rule | Composition | Meaning |
| a | S | L | first |
| b | GeneralTree.Tree | M | second |
"""
        gaps = progress.pending(table)
        self.assertEqual(gaps, [('a', 'local', 'S'), ('a', 'composition', 'L'),
                                ('b', 'composition', 'M')])
        self.assertEqual(progress.plan_minutes(gaps), (105, 210))
        self.assertEqual(progress.plan_minutes([]), (0, 0))

    def test_scope_change_and_baseline_are_not_work(self):
        history = self.start + """
| 2026-12-22 15:00 | 3600 | 10 | 100 | 0 | initial |
| 2026-12-22 16:00 | 7200 | 35 | 115 | 15 | rescore |
| 2026-12-22 17:00 | 10800 | 40 | 110 | -5 | smaller |
| 2026-12-22 18:00 | 14400 | 50 | 110 | 0 | more |
"""
        samples = list(progress.estimates(history))
        self.assertEqual([s[-1] for s in samples[:3]], [None] * 3)
        self.assertAlmostEqual(samples[-1][-1], 60*3*3600/30)
        self.assertEqual(progress.pace_check(samples, history), (0, 0, 0))
        self.assertEqual(progress.recent_eta(samples, history), 6*3600)

    def test_forecast_after_three_intervals_and_reopening(self):
        history = self.start + """
| 2026-12-22 15:00 | 0 | 80 | 100 | 0 | initial |
| 2026-12-22 16:00 | 3600 | 82 | 100 | 0 | two |
| 2026-12-22 17:00 | 7200 | 84 | 100 | 0 | two |
| 2026-12-22 18:00 | 10800 | 86 | 100 | 0 | two |
| 2026-12-22 19:00 | 14400 | 88 | 110 | 4 | widened and reopened |
"""
        samples = list(progress.estimates(history))
        self.assertAlmostEqual(samples[-2][-1], 7*3600)
        self.assertEqual(progress.pace_check(samples, history), (1, 2, -2))
        self.assertAlmostEqual(samples[-1][-1], 22*3600/((4/4 + 2/3)/2))
        self.assertEqual(progress.recent_eta(samples, history), 22*3*3600/2)

    def test_stalls_do_not_reuse_stale_predictions(self):
        history = self.start + """
| 2026-12-22 15:00 | 3600 | 10 | 100 | 0 | first |
| 2026-12-22 16:00 | 7200 | 14 | 100 | 0 | four |
| 2026-12-22 17:00 | 10800 | 14 | 100 | 0 | same |
| 2026-12-22 18:00 | 14400 | 14 | 100 | 0 | same |
| 2026-12-22 19:00 | 18000 | 14 | 100 | 0 | same |
"""
        samples = list(progress.estimates(history))
        self.assertIsNotNone(samples[-2][-1])
        self.assertIsNone(samples[-1][-1])
        self.assertIsNone(progress.recent_eta(samples, history))

    def test_reject_bad_clock_or_count(self):
        history = self.start + """
| 2026-12-22 15:00 | 3600 | 10 | 100 | 0 | initial |
| 2026-12-22 16:00 | 7200 | 11 | 100 | 0 | next |
"""
        for before, after in [('7200', '3600'), ('3600', '-1'), ('16:00', '14:00'), ('11', '101')]:
            with self.assertRaises(ValueError):
                list(progress.estimates(history.replace(before, after)))
