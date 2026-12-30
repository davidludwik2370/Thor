"""Offline Stage 6 checks. The release gate separately rebuilds all the Lean proofs."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import unittest
from unittest.mock import patch

from verification.practical import verdict_proof as proof


class ProjectVerdicts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = proof.recorded()
        cls.sources = proof.read_sources()

    def test_boundary(self):
        data = self.data
        names, controls, guards = proof.declarations(self.sources)
        self.assertEqual(len(data['modules']), 27)
        self.assertEqual(len(names), 141)
        self.assertEqual(len(controls), 14)
        self.assertEqual(len(guards), 54)
        self.assertEqual(data['grid'], dict(paths=4096, joins=1024, rights=216, report=256))
        self.assertEqual({k: entry['classification'] for k, entry in data['handoffs'].items()}, {
            'program-selection/interaction': 'P6', 'phase-switch/interaction': 'P6',
            'attr-ignore/interaction': 'P6', 'vet-verdict/extent': 'D6',
            'vet-verdict/interaction': 'P6',
        })
        inventory = proof.load(proof.phase.HERE/'production-inventory.json')
        self.assertFalse(inventory['proved'])
        self.assertEqual(len(inventory['open_proofs']), 28)

    def test_kernel_dependencies_and_scope(self):
        for name in ('Selection.selected', 'Selection.provider', 'Startup.noMissing',
                     'Probe.both', 'Queue.meaning', 'Search.full', 'Search.sampled',
                     'Rights.permittedAt', 'Table.everyArm', 'Routes.noRestart',
                     'Composition.fromGraph', 'Composition.permits', 'Composition.safe',
                     'Alternative.keepFailure', 'Decision.agrees', 'Decision.allEntries',
                     'Reasons.positive', 'Report.consistent', 'Report.sound',
                     'Guarantee.project', 'Guarantee.prefixComplete', 'Guarantee.noFailed',
                     'Guarantee.feasible', 'Guarantee.certified', 'Separation.malformed', 'Separation.original',
                     'Advisory.observed', 'Advisory.outstanding', 'Advisory.separated',
                     'ProjectChecks.complete', 'PathChecks.noApproval', 'CallChecks.unbounded'):
            full = proof.PREFIX + name
            self.assertTrue(self.data['statements'][full])
            self.assertLessEqual(set(self.data['dependencies'][full]), proof.own.ALLOWED)
        for source in self.sources.values():
            self.assertNotIn('invariantIff', source)
            self.assertNotIn('Standard.Correct', source)
        for field, value in [('dependencies', ['sorryAx']), ('statements', 'True'),
                             ('claims', 'VtCallChecks')]:
            other = deepcopy(self.data)
            other[field][proof.PREFIX+'Guarantee.project'] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                proof.audit(other, proof.PIN)

    def test_handoffs_need_a_general_result_and_a_control(self):
        doc = proof.DOC.read_text()
        row = next(s for s in doc.splitlines() if s.startswith('| `vet-verdict/extent`'))
        names, controls, guards = proof.declarations(self.sources)
        for change in ('', row+'\n'+row, row.replace('D6', 'P6'),
                       row.replace('Search.full', 'Missing'),
                       row.replace('Search.full', 'Cases.domain'),
                       row.replace('Search.full', 'PathChecks.fault'),
                       row.replace('PathChecks.afterGap', 'Report.delivered')):
            self.assertNotEqual(change, row)
            with self.subTest(change=change), self.assertRaises(ValueError):
                proof.storage.routes(doc.replace(row, change), proof.inventory(), names,
                                     controls.union(guards), prefix=proof.PREFIX)

    def test_checked_sources(self):
        for mod, old, new in (
                ('VtSelection', 'dependencies s,key', '[],key'),
                ('VtStartup', 'early p a && late p a', 'early p a'),
                ('VtProbe', '.arm p 1 n', '.arm p 0 n'),
                ('VtProbe', '16384', '16385'),
                ('VtQueue', 'ts (some why)', 'ts none'),
                ('VtSearch', '(some missing)', 'none'),
                ('VtTable', '4096', '4097'),
                ('VtTable', 'row.states.all', 'row.states.any'),
                ('VtRights', 'pair.2.all', 'pair.2.any'),
                ('VtRoutes', 'choose (work here) ts', 'choose 0 ts'),
                ('VtComposition', 'inv e.after', 'True'),
                ('VtAlternative', 'check r.other then', 'true then'),
                ('VtSeparation', 'Corrections.replay s.file s.changes', 'true'),
                ('VtAdvisory', 'verdict r == .safe', 'true'),
                ('VtGuarantee', 'theorem project', 'axiom project'),
                ('VtMethodChecks', 'by decide +kernel', 'by sorry'),
                ('VtPathChecks', 'by decide +kernel', 'by native_decide'),
                ('VtPolicyChecks', '-- missedRelease', '-- no label'),
                ('VtGrid', '[:32]', '[:31]')):
            self.assertIn(old, self.sources[mod], mod)
            changed = self.sources.copy()
            changed[mod] = changed[mod].replace(old, new, 1)
            with (self.subTest(module=mod, change=old),
                  patch.object(proof, 'read_sources', return_value=changed),
                  self.assertRaises(ValueError)):
                proof.audit(self.data, proof.PIN)

    def test_ordered_grid(self):
        rows = list(proof.expected())
        self.assertEqual(len(set(rows)), 5592)
        paths = Counter(row.split()[6].split('-')[0] for row in rows if row.startswith('paths '))
        self.assertEqual(paths, dict(closed=102, pending=2061, alternative=57, failure=1876))
        reports = Counter(row.split()[4] for row in rows if row.startswith('report '))
        self.assertEqual(reports, dict(safe=18, failure=56, pending=182))
        self.assertEqual(sum(row.startswith('joins ') and row.endswith(' true') for row in rows), 20)
        for expected in ('paths 0 0 0 2 true alternative false',
                         'paths 3 5 0 4 false failure-1-2-5 true',
                         'paths 0 0 6 4 false failure-4 false',
                         'paths 5 3 3 4 true failure-1-3-5 false',
                         'joins 3 31 4 true', 'joins 0 30 7 false',
                         'rights 0 0 2 111110111', 'rights 2 0 0 111000000',
                         'rights 0 2 2 000000000', 'rights 0 2 6 111110111',
                         'report 2 5 0 pending 0 0 1', 'report 0 3 5 failure 3 3 1',
                         'report 0 1 2 safe 0 0 0'):
            self.assertIn(expected, rows)
            changed = rows.copy()
            changed[rows.index(expected)] = expected.rsplit(' ', 1)[0] + ' missing'
            with self.subTest(row=expected), self.assertRaisesRegex(ValueError, 'observation'):
                proof.compare(changed)
        for changed in ([], rows[:-1], rows+rows[:1], rows[::-1]):
            with self.assertRaises(ValueError):
                proof.compare(changed)

    def test_pins(self):
        for field in ('policy', 'functions', 'foundation', 'grid', 'guards', 'handoffs'):
            other = deepcopy(self.data)
            other[field] = None
            pin = proof.fingerprint(other)
            with self.subTest(field=field), self.assertRaises(ValueError):
                proof.audit(other, pin)
        with patch.object(proof.functions, 'recorded', side_effect=ValueError('stage 5 input')):
            with self.assertRaisesRegex(ValueError, 'stage 5 input'):
                proof.recorded()

    def test_release_replays_all_evidence(self):
        for field in ('claims', 'statements', 'dependencies', 'guards', 'handoffs', 'policy', 'grid'):
            other = deepcopy(self.data)
            del other[field]
            with (self.subTest(field=field), patch.object(proof, 'inspect', return_value=other) as replay,
                  patch.object(proof, 'recorded', return_value=self.data),
                  self.assertRaisesRegex(ValueError, 'replay changed')):
                proof.check_current(Path('.'), '')
            replay.assert_called_once()
