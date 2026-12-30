"""Stage 5 checked function evidence. The release gate also runs Lean."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import unittest
from unittest.mock import patch

from verification.practical import function_proof as proof


class FunctionProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = proof.recorded()
        cls.sources = proof.read_sources()

    def test_boundary(self):
        data = self.data
        self.assertEqual(len(data['modules']), 26)
        self.assertEqual(len(data['claims']), 118)
        self.assertEqual(sum(m.endswith('Checks') for m in data['claims'].values()), 13)
        self.assertEqual(len(data['guards']), 27)
        self.assertEqual(data['grid'], dict(index=2592, nested=512, exit=256, size=480))
        routes = data['handoffs']
        self.assertEqual(len(routes), 11)
        self.assertEqual(len({k.split('/')[0] for k in routes}), 9)
        self.assertEqual(Counter(v['classification'] for v in routes.values()), dict(P5=8, L5=3))
        self.assertEqual({k for k, v in routes.items() if v['classification'] == 'L5'},
                         {'eval-choice/extent', 'eval-trap/interaction', 'optional-panic/interaction'})
        inventory = proof.load(proof.phase.HERE/'production-inventory.json')
        self.assertFalse(inventory['proved'])
        self.assertEqual(len(inventory['open_proofs']), 28)

    def test_kernel_evidence(self):
        for name in ('Kernel.derive', 'Kernel.attempt', 'Kernel.ledger', 'Kernel.outcome',
                     'Coverage.whole', 'Coverage.normal', 'Coverage.noScratch', 'Coverage.refused',
                     'Coverage.finiteInputs', 'Entries.stale', 'Project.everyInput', 'Project.staged',
                     'Reader.universal', 'Cycles.closed', 'LoopChecks.cannotHide', 'Choices.complete',
                     'Segment.reached', 'Splice.alternatives', 'Splice.nilStops', 'Returning.after',
                     'Whole.checked', 'Whole.normal', 'SiteChecks.exactReceipts', 'Control.rebound',
                     'Policy.perFile', 'Emission.protectedAccess', 'Guards.excess', 'Guards.orPanic',
                     'Consensus.sameOutput', 'Teams.prefixSafe', 'Teams.finished', 'Launch.assignment'):
            full = proof.PREFIX + name
            self.assertTrue(self.data['statements'][full])
            self.assertLessEqual(set(self.data['dependencies'][full]), proof.own.ALLOWED)
        for field, value in [('dependencies', ['sorryAx']), ('statements', 'True'),
                             ('claims', 'FnJoinChecks')]:
            other = deepcopy(self.data)
            other[field][proof.PREFIX+'Coverage.whole'] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                proof.audit(other, proof.PIN)

    def test_handoffs_require_separate_general_proof_and_control(self):
        text = proof.DOC.read_text()
        row = next(s for s in text.splitlines() if s.startswith('| `fn-input/extent`'))
        names, controls, guards = proof.storage.declarations(self.sources, proof.PREFIX, 'FnGrid')
        for change in ('', row+'\n'+row, row.replace('P5', 'L5'),
                       row.replace('Whole.checked', 'Missing'),
                       row.replace('Whole.checked', 'SiteChecks.exactReceipts'),
                       row.replace('JoinChecks.conditionalRead', 'Whole.normal')):
            self.assertNotEqual(change, row)
            with self.subTest(change=change), self.assertRaises(ValueError):
                proof.storage.routes(text.replace(row, change), proof.inventory(), names,
                                     controls.union(guards), prefix=proof.PREFIX)

    def test_checked_sources(self):
        for mod, old, new in (
                ('FnKernel', 'r.gate q ds &&', ''),
                ('FnKernel', '| 0 => heads', '| 0 => fun _ _ => true'),
                ('FnCycles', '(fuel+1)', 'fuel'),
                ('FnCoverage', '!xs.isEmpty && xs.all', 'xs.any'),
                ('FnEntries', '&& Dispatch.shape head x f', ''),
                ('FnReader', '&& ds.isEmpty', ''),
                ('FnSplice', 'atCut q &&', ''),
                ('FnSplice', '&& !knownNil f.use', ''),
                ('FnConsensus', 'Scan.all', 'Scan.any'),
                ('FnTeams', '(e::es).all', '(e::es).any'),
                ('FnEmission', '|| xs.all', '|| xs.any'),
                ('FnWhole', 'theorem checked', 'axiom checked'),
                ('FnJoinChecks', 'by decide +kernel', 'by sorry'),
                ('FnTeamChecks', 'by decide +kernel', 'by native_decide'),
                ('FnProofChecks', '-- sampleOnly', '-- missing control'),
                ('FnGrid', '[:512]', '[:511]')):
            self.assertIn(old, self.sources[mod], mod)
            changed = self.sources.copy()
            changed[mod] = changed[mod].replace(old, new, 1)
            with (self.subTest(module=mod, change=old),
                  patch.object(proof, 'read_sources', return_value=changed),
                  self.assertRaises(ValueError)):
                proof.audit(self.data, proof.PIN)

    def test_inputs_are_pinned(self):
        for name in ('policy', 'calls', 'foundation', 'grid', 'guards'):
            altered = deepcopy(self.data)
            altered[name] = None
            # Even a freshly generated fingerprint cannot make stale inputs current.
            pin = proof.fingerprint(altered)
            with self.subTest(field=name), self.assertRaises(ValueError):
                proof.audit(altered, pin)
        with patch.object(proof.calls, 'recorded', side_effect=ValueError('stage 4 input')):
            with self.assertRaisesRegex(ValueError, 'stage 4 input'):
                proof.recorded()

    def test_independent_observations(self):
        rows = list(proof.expected())
        self.assertEqual(len(set(rows)), 3840)
        index = Counter(row.split()[-1] for row in rows if row.startswith('index '))
        self.assertEqual(index, dict(excluded=1660, trap=392, at0=270, at6=270))
        positive = Counter(row.split()[0] for row in rows if row.endswith(' true'))
        self.assertEqual(positive, dict(nested=51, exit=73))
        self.assertEqual(sum(row.endswith(' stop') for row in rows), 373)
        for known in ('index 0 0 -1 at6', 'index 1 0 -1 trap', 'index 0 1 4 excluded',
                      'index 0 5 4 trap', 'index 4 0 0 excluded', 'index 8 0 -4 at0',
                      'nested 24 true', 'nested 25 false', 'nested 27 true', 'nested 28 false',
                      'nested 88 false', 'nested 216 true', 'nested 32 true', 'nested 288 false',
                      'exit 26 true', 'exit 27 false', 'exit 64 true', 'exit 66 false',
                      'size 8 2 8 true stop', 'size 8 1 8 true 8', 'size 8 1 8 false stop',
                      'size 0 -1 0 true stop', 'size 0 9223372036854775808 0 true 0'):
            with self.subTest(row=known):
                self.assertIn(known, rows)
                altered = rows.copy()
                altered[rows.index(known)] = known.rsplit(' ', 1)[0] + ' missing'
                with self.assertRaisesRegex(ValueError, 'observation'):
                    proof.compare(altered)
        for missing in ([], rows[:-1], rows+rows[:1]):
            with self.assertRaisesRegex(ValueError, 'missing or extra'):
                proof.compare(missing)
        with self.assertRaisesRegex(ValueError, 'observation'):
            proof.compare([rows[1], rows[0], *rows[2:]])

    def test_release_replays_all_evidence(self):
        for field in ('claims', 'statements', 'dependencies', 'guards', 'handoffs', 'policy', 'grid'):
            other = deepcopy(self.data)
            del other[field]
            with (self.subTest(field=field), patch.object(proof, 'inspect', return_value=other) as replay,
                  patch.object(proof, 'recorded', return_value=self.data),
                  self.assertRaisesRegex(ValueError, 'replay changed')):
                proof.check_current(Path('.'), '')
            replay.assert_called_once()
