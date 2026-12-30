"""Negative controls for the scope of the definitions-first review."""
from copy import deepcopy
import unittest
import re
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check, definition_audit as audit, surface_audit


class SourceReview(unittest.TestCase):
    def test_split_lists_are_one_root_register(self):
        first = 'private def commandRoots : List Name := [``Production.Standard.Provision.exercised, ``Production.first]'
        tail = '\n@[noinline] private def commandInputs : List Name := {}\n  for k in [``Production.later] do'
        tail += '\n  let mut todo := commandRoots\n  let mut seen : NameSet := {}'
        name = ' ++\n    [``Production.second]'
        with self.assertRaisesRegex(ValueError, 'disconnected root register'):
            audit.roots(first + name + tail.replace(':= commandRoots', ':= []'))
        found = audit.roots(first + name + tail)
        self.assertEqual(found, {'Production.Standard.Provision.exercised',
                                 'Production.first', 'Production.second'})
        for invalid in (' -- ', ' ++ extra ++ ', ' ++ [] ++ '):
            with self.assertRaisesRegex(ValueError, 'malformed root register'):
                audit.roots(first + invalid + '[``Production.second]' + tail)

        more = '\n@[noinline] private def commandMore : List Name := [``Production.further]'
        both = tail.replace(':= commandRoots', ':= commandRoots ++ commandMore')
        self.assertEqual(audit.roots(first + name + more + both), found | {'Production.further'})
        for disconnected in (first + name + more + tail, first + name + both):
            with self.assertRaisesRegex(ValueError, 'disconnected root register'):
                audit.roots(disconnected)
        for malformed in (more + more, more + ' ++ extras', more.replace('[``Production.further]', '[]')):
            with self.assertRaisesRegex(ValueError, 'malformed root register'):
                audit.roots(first + name + malformed + both)

    def test_installed_package_inventory(self):
        root = surface_audit.HERE
        runtime = root.parents[1] / 'runtime'
        found = {file.parent.relative_to(runtime).as_posix()
                 for file in runtime.rglob('*')
                 if file.is_file() and file.suffix in ('.odin', '.thor') and
                 not file.stem.endswith('_test')}
        code = (root / 'P3PackageSyntax.lean').read_text(encoding='utf8')
        body = code.split('def installedPaths : List String := [', 1)[1].split(']', 1)[0]
        paths = re.findall(r'"([^"]+)"', body)
        self.assertCountEqual(paths, found)
        scope = (root / 'P3GeneralImportScope.lean').read_text(encoding='utf8')
        intrinsic = scope.split('projection "thor:intrinsics" "intrinsics" [', 1)[1].split(']', 1)[0]
        declared = []
        for file in (runtime / 'intrinsics').iterdir():
            if file.suffix in ('.odin', '.thor') and not file.stem.endswith('_test'):
                declared.extend(re.findall(r'^(\w+)\s*::', file.read_text(encoding='utf8'), re.M))
        self.assertCountEqual(re.findall(r'"([^"]+)"', intrinsic), declared)
        projected = scope.split('projection "thor:big" "big" [', 1)[1].split(']', 1)[0]
        symbols = re.findall(r'"([^"]+)"', projected)
        self.assertEqual(len(symbols), len(set(symbols)))
        exports = set()
        for file in (runtime / 'big').glob('*.odin'):
            if not file.stem.endswith('_test'):
                exports.update(re.findall(r'^(\w+)\s*::', file.read_text(encoding='utf8'), re.M))
        self.assertTrue({'Integer', 'Rational', 'try_set_fraction'} <= set(symbols))
        self.assertEqual(set(symbols) - exports, set())
        self.assertTrue({name.split('/', 1)[1] for name in re.findall(
            r'"(thor:big/\w+)"', (root / 'P3GeneralOperands.lean').read_text(encoding='utf8'))
        } <= set(symbols))

    def test_package_boundaries(self):
        packages, skipped = surface_audit.collect(surface_audit.HERE / 'fixtures')
        self.assertEqual([p[0] for p in packages['two files']], ['helper.thor', 'main.thor'])
        self.assertEqual([p[0] for p in packages['companion']], ['helper.odin', 'main.thor'])
        self.assertEqual(skipped['specialize'], 'nested package')
        self.assertEqual(skipped['graph'], 'separate test inputs')
        self.assertEqual(skipped['quad.thor'], 'standalone file')
        self.assertFalse(set(packages) & set(skipped))
        self.assertEqual(set(packages) | set(skipped),
                         {p.name for p in (surface_audit.HERE / 'fixtures').iterdir()})

    def test_suffixed_fixture(self):
        packages, _ = surface_audit.collect(surface_audit.HERE / 'fixtures')
        self.assertEqual([name for name, _ in packages['pick-spelling']],
                         ['count_test.thor', 'main_42.thor', 'name_arm32.thor'])
        with TemporaryDirectory() as work:
            root = Path(work)
            entry = root / 'alternatives'
            entry.mkdir()
            for name in ('main_first.thor', 'main_second.thor'):
                (entry / name).write_text('package main\n', encoding='utf-8')
            found = surface_audit.collect(root)
            self.assertEqual(found, ({}, {'alternatives': 'separate test inputs'}))

    def test_bundled_sources(self):
        root = surface_audit.HERE.parents[1] / 'examples'
        files, skipped = surface_audit.collect_examples(root)
        self.assertEqual({p.name for p in root.iterdir() if p.is_dir() and not p.name.startswith('.')},
                         set(files) | set(skipped))
        self.assertEqual(skipped['demo'], 'nested package')
        self.assertEqual(skipped['publish'], 'project configuration')
        self.assertEqual(files['pure_callbacks'], [('demo.thor',
            (root / 'pure_callbacks/demo.thor').read_bytes().decode('utf-8'))])
        self.assertEqual([p for p, _ in files['imports']], ['demo.thor', 'selected.thor'])

    def test_distinguish_cache_from_package(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            entry = root / 'program'
            generated = entry / '.thor-rust-build'
            generated.mkdir(parents=True)
            (generated / 'unrelated.odin').write_bytes(b'ignored')
            (entry / 'demo.thor').write_bytes(b'package main\\r\\n')
            result = surface_audit.collect_examples(root)
            self.assertEqual(result, ({'program': [('demo.thor', 'package main\\r\\n')]}, {}))
            dep = entry / 'dep'
            dep.mkdir()
            (dep / 'helper.thor').write_bytes(b'package dep')
            result = surface_audit.collect_examples(root)
            self.assertEqual(result, ({}, {'program': 'nested package'}))

    def test_expected_effects_are_separate(self):
        packages = {'empty': [('e.thor', 'empty')], 'other': [('o.thor', 'other')]}
        raw = surface_audit.request_lines(packages, {'empty': []})
        first, second = map(json.loads, raw.splitlines())
        self.assertEqual(first, [[['e.thor', 'empty']], []])
        self.assertEqual(second, [[['o.thor', 'other']], None])
        with self.assertRaises(ValueError):
            surface_audit.request_lines(packages, {'wrong': ['hi']})

    def test_contract_stops_keep_link_effect_and_missing_judgment_distinct(self):
        reasons = ('contract-link', 'contract-incomplete', 'contract-effect')
        samples = {name: [('main.thor', 'package main')] for name in reasons}
        rows = [json.dumps([i, 'uncovered/' + reason, 'open'])
                for i, reason in enumerate(reasons)]
        result = surface_audit.summarize_probes(samples, {}, rows)
        self.assertEqual(result['stops'], {reason: reason for reason in reasons})
        self.assertEqual(result['observation_counts'], {'open': 3})
        self.assertFalse(result['production_credit'])
        for reason in reasons:
            with self.assertRaises(ValueError):
                surface_audit.summarize({'x': []}, {}, ['uncovered/' + reason + '\t[1,["at"]]'])

    def test_source_hints_use_original_file_and_byte_offsets(self):
        body = 'π\r\n  some()\r\n'
        files = [('main.thor', 'different'), ('other.thor', body)]
        span = ['/p/other.thor', [6, 12]]
        for reason, kind in [('body-or-instance', 'after-prefix'), ('body-or-instance', 'body'),
                             ('signatures', 'signature'), ('import-scope', 'import'),
                             ('declaration-policy', 'attribute'),
                             ('package-declarations', 'declaration')]:
            row = [0, 'uncovered/' + reason, 'open', [[kind, span]]]
            report = surface_audit.summarize_probes({'p': files}, {}, [json.dumps(row)])
            self.assertEqual(report['source_hints']['p'], [
                dict(kind=kind, file='other.thor', offset=6, end_offset=12,
                     line=2, first_line='some()')])
            self.assertEqual(report['routes']['p'], 'uncovered')
            self.assertEqual(report['observation_counts'], {'open': 1})
            self.assertFalse(report['production_credit'])

    def test_wrong_hints_do_not_pass_the_inventory(self):
        files = [('main.thor', 'π()')]
        def check(reason, kind, span, data=files):
            hints = [[kind, span]]
            report = [0, reason, 'open' if reason.startswith('uncovered') else 'surface', hints]
            return surface_audit.summarize_probes({'p': data}, {}, [json.dumps(report)])
        bad = 'uncovered/body-or-instance'
        site = ['/p/main.thor', [0, 4]]
        for why, kind in [('surface', 'body'), (bad, 'import'), ('uncovered/formation', 'body'),
                          ('uncovered/declaration-policy', 'import'), ('uncovered/import-scope', 'attribute')]:
            with self.assertRaises(ValueError):
                check(why, kind, site)
        for span in [['/p/missing.thor', [0, 4]], ['/p/main.thor', [0, 1]],
                     ['/p/main.thor', [1, 4]], ['/p/main.thor', [0, 5]],
                     ['/p/main.thor', [-1, 4]], ['/p/main.thor', [2, 2]],
                     ['/p/main.thor', [True, 3]], None]:
            with self.assertRaises(ValueError):
                check(bad, 'body', span)
        with self.assertRaises(ValueError):
            check(bad, 'body', site, files + files)

    def test_prior_only_does_not_hide_a_general_reader_gap(self):
        rows = {'old': [('main.thor', 'α\nrun()')], 'other': []}
        hint = {'stop': 'uncovered/body-or-instance\t[2,["run"]]',
                'sites': [['body', ['/p/main.thor', [3, 8]]]]}
        report = surface_audit.summarize_probes(rows, {}, [
            json.dumps([0, 'prior', 'prior', hint]),
            json.dumps([1, 'uncovered/file-syntax', 'open'])])
        self.assertEqual(report['observation_counts'], {'prior': 1, 'open': 1})
        self.assertEqual(report['stops'], {'other': 'file-syntax'})
        self.assertEqual(report['source_hints'], {})
        prior = report['prior_only']
        self.assertEqual(prior['by_stop'], {'body-or-instance': 1})
        self.assertEqual(prior['blocked_declarations']['old']['missing'], ['run'])
        self.assertEqual(prior['source_hints']['old'][0]['line'], 2)
        self.assertEqual(prior['source_hints']['old'][0]['first_line'], 'run()')
        self.assertFalse(report['production_credit'])

    def test_prior_only_explanations_must_describe_a_general_reader_stop(self):
        files = {'x': [('main.thor', 'abc')]}
        for stop, sites in [('surface', []), ('prior', []), ('uncovered', []),
                            ('uncovered/rejected-query', []), ('uncovered/missing-dependency', []),
                            ('uncovered/unknown', []), ('uncovered/signatures', None),
                            ('uncovered/file-syntax', [['body', ['/p/main.thor', [0, 1]]]]),
                            ('uncovered/signatures', [['signature', ['/p/main.thor', [0, 4]]]])]:
            data = json.dumps([0, 'prior', 'prior', dict(stop=stop, sites=sites)])
            with self.subTest(stop=stop, sites=sites), self.assertRaises(ValueError):
                surface_audit.summarize_probes(files, {}, [data])
        good = dict(stop='uncovered/formation', sites=[])
        with self.assertRaises(ValueError):
            surface_audit.summarize_probes(files, {}, [json.dumps([0, 'surface', 'surface', good])])

    def test_first_missing_judgment(self):
        rows = {'a': [], 'b': []}
        report = surface_audit.summarize(rows, {}, ['uncovered/signatures', 'prior'])
        self.assertEqual(report['stops'], {'a': 'signatures'})
        self.assertEqual(report['counts'], {'uncovered': 1, 'prior': 1})
        issues = surface_audit.summarize(rows, {}, ['uncovered/import-scope', 'uncovered/file-syntax'])
        self.assertEqual(issues['by_stop'], {'import-scope': 1, 'file-syntax': 1})
        for invalid in ['agree/formation', 'prior/signatures', 'uncovered/unknown']:
            with self.assertRaises(ValueError):
                surface_audit.summarize(rows, {}, [invalid, 'surface'])

    def test_sibling_failures_are_hints_only(self):
        report = surface_audit.summarize({'one': [], 'two': [], 'three': []}, {}, [
            'uncovered/signatures\t[4,["visit","sum"]]',
            'uncovered/body-or-instance\t[3,["main"]]',
            'uncovered/body-or-instance'])
        self.assertEqual(report['counts'], {'uncovered': 3})
        self.assertEqual(report['blocked_declarations'], {
            'one': {'checked': 4, 'missing': ['visit', 'sum']},
            'two': {'checked': 3, 'missing': ['main']}})
        self.assertFalse(report['production_credit'])
        # No name is guessed for a later specialization that failed.
        for row in ('surface\t[1,["main"]]', 'prior\t[1,["main"]]',
                    'uncovered/import-scope\t[1,["main"]]',
                    'uncovered/signatures\t[0,["f"]]', 'uncovered/signatures\t[1,[]]',
                    'uncovered/signatures\t[2,[null]]', 'uncovered/signatures\tbad'):
            with self.subTest(row=row), self.assertRaises(ValueError):
                surface_audit.summarize({'a': []}, {}, [row])

    def test_negative_decision_is_an_open_execution(self):
        rows = {'missing': [], 'bad': []}
        report = surface_audit.summarize_probes(rows, {}, [
            '[0, "uncovered/missing-dependency", "open"]',
            '[1, "uncovered/rejected-query", "open"]'])
        self.assertEqual(report['counts'], {'uncovered': 2})
        self.assertEqual(report['observation_counts'], {'open': 2})
        self.assertEqual(report['stops'], {'missing': 'missing-dependency', 'bad': 'rejected-query'})
        with self.assertRaises(ValueError):
            surface_audit.summarize_probes({'x': []}, {}, [
                '[0, "uncovered/missing-dependency", "prior"]'])

    def test_reading_without_observation(self):
        names = ('a', 'b', 'c', 'd', 'e', 'f', 'g')
        inputs = dict.fromkeys(names, [])
        probes = [
            ('surface', 'surface'), ('surface', 'no-result'),
            ('prior', 'prior'), ('prior', 'no-adapter'), ('prior', 'no-result'),
            ('agree', 'both'), ('uncovered/signatures\t[2,["foo"]]', 'open'),
        ]
        responses = [json.dumps([i, route, status]) for i, (route, status) in enumerate(probes)]
        report = surface_audit.summarize_probes(inputs, {}, responses)
        self.assertEqual(report['counts'], {'surface': 2, 'prior': 3, 'agree': 1, 'uncovered': 1})
        self.assertEqual(report['observation_counts'], {
            'both': 1, 'prior': 1, 'surface': 1, 'no-result': 2, 'no-adapter': 1, 'open': 1})
        self.assertEqual(report['observations']['b'], 'no-result')
        self.assertEqual(report['blocked_declarations']['g']['missing'], ['foo'])
        self.assertFalse(report['production_credit'])

    def test_reject_promoted_and_misaligned_observations(self):
        for row in ([0, 'agree', 'prior'], [0, 'uncovered/signatures', 'both'],
                    [0, 'uncompared', 'surface'], [0, 'surface', 'no-adapter'],
                    [0, 'prior', 'surface'], [0, 'disagree', 'both'],
                    [0, 'prior', None], [False, 'surface', 'surface'],
                    [1, 'prior', 'prior'], [0, 'prior'], 'invalid'):
            with self.subTest(row=row), self.assertRaises(ValueError):
                surface_audit.summarize_probes({'x': []}, {}, [json.dumps(row)])
        first = json.dumps([0, 'surface', 'surface'])
        for answers in ([first], [first, first], [json.dumps([1, 'prior', 'prior']), first]):
            with self.subTest(answers=answers), self.assertRaises(ValueError):
                surface_audit.summarize_probes({'x': [], 'y': []}, {}, answers)

    def test_never_count_an_unsettled_overlap(self):
        states = ['agree', 'surface', 'prior', 'unprepared', 'uncompared', 'uncovered', 'probe-limit']
        rows = {str(i): [] for i in range(len(states))}
        result = surface_audit.summarize(rows, {}, states)
        self.assertEqual(result['counts'], {s: 1 for s in states})
        self.assertFalse(result['production_credit'])
        for answers in (states[:-1], states + ['agree'], ['disagree'] + states[1:]):
            with self.assertRaises(ValueError):
                surface_audit.summarize(rows, {}, answers)



class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = check.base.coverage()
        cls.manifest = json.loads(audit.REGISTER.read_bytes())
        cls.text = audit.REVIEW.read_text(encoding='utf8')
        cls.inspect = audit.INSPECTION.read_text(encoding='utf8')
        cls.report = audit.audit(cls.base)

    def test_boundary(self):
        self.assertFalse(self.report['production_credit'])
        counts = self.report['counts']
        self.assertEqual(counts, dict(rules=94, families=41, contexts=333, occurrences=743,
            grammar_forms=83, operators=31, projections=618, obligations=626, open=189,
            combinations=7, restrictions=29, reader=dict(partial=83, implementation=9, command=2)))
        self.assertEqual(set(self.report['commands']), {'build', 'run', 'vet'})
        self.assertEqual({k for k in self.report['open'] if not k.endswith(('/extent','/interaction'))},
                         {'index-sequence/representation'})
        self.assertIn('borrow', self.report['rules']['contract-read']['premise'])
        with self.assertRaisesRegex(ValueError, 'Incomplete production definitions'):
            check.require_complete()

    def test_coverage_both_directions(self):
        for key, gap in self.report['open'].items():
            rule, obligation = key.split('/')
            self.assertTrue(gap['contexts'])
            for context in gap['contexts']:
                links = self.report['contexts'][context]['projections']
                self.assertIn(key, links[rule]['obligations'])
                self.assertIn(context, self.report['rules'][rule]['contexts'])
            self.assertIsNone(self.report['rules'][rule]['obligations'][obligation]['model'])

    def test_roles_and_restrictions(self):
        cases = self.report['contexts']
        self.assertIn('**', cases['operator/power']['forms'])
        self.assertIn('prefix-**', cases['spelling/unpack']['forms'])
        self.assertNotIn('expr-power', cases['spelling/unpack']['projections'])
        self.assertIn('++', cases['operator/concat']['forms'])
        self.assertIn('Reject', cases['spelling/unsupported-step']['treatment'])
        self.assertIn('undefined', cases['role/undefined']['treatment'])
        self.assertIn('Missing evidence', cases['effect/unclassified']['treatment'])
        self.assertEqual(set(self.report['inherited']['Or_Return_Expr']), {'OrPanic','OrReturn'})

    def invalid(self, error, *, report=None, manifest=None, text=None, inspect=None):
        with self.assertRaisesRegex(ValueError, error):
            audit.assemble(report if report is not None else self.base,
                           manifest if manifest is not None else self.manifest,
                           text if text is not None else self.text,
                           inspect if inspect is not None else self.inspect)

    def test_semantic_review_preserves_each_rule_and_context(self):
        review = self.report['semantic_review']
        families = review['families']
        rules = self.report['rules']
        self.assertCountEqual([key for row in families.values() for key in row['rules']], rules.keys())
        self.assertEqual(families['analysis']['area'], 'command')
        self.assertEqual(families['delivery']['area'], 'implementation')
        self.assertEqual(families['containers']['area'], 'language')
        self.assertIn('Production.Standard.General.Gather.Captured.construct',
                      families['containers']['witnesses'])
        self.assertEqual(review['contexts'].keys(), self.report['contexts'].keys())
        for name, group in review['contexts'].items():
            keys = self.report['contexts'][name]['projections']
            self.assertCountEqual([key for rows in group.values() for key in rows], keys.keys())
            for family, rows in group.items():
                self.assertTrue(all(rules[k]['family'] == family for k in rows))
                self.assertIn(name, families[family]['contexts'])
        for family, row in families.items():
            self.assertCountEqual(row['contexts'], [k for k, v in review['contexts'].items() if family in v])
            self.assertTrue(row['question'] and row['boundary'])
        self.assertFalse(self.report['production_credit'])

    def test_semantic_review_independent_of_reader_progress(self):
        rules = deepcopy(self.report['rules'])
        for record in rules.values():
            record['witnesses'] = [name for name in record['witnesses']
                                   if '.Reference.Surface.' not in name]
            record['reader_limits'] = 'different replay result'
        self.assertFalse(audit.surface_links(rules)['cited'])
        review = audit.semantic_review(audit.SEMANTIC.read_text(encoding='utf8'), rules,
                                       self.report['contexts'], audit.roots(self.inspect))
        self.assertEqual(review, self.report['semantic_review'])

    def test_semantic_review_rejects_stale_or_unrelated_evidence(self):
        text = audit.SEMANTIC.read_text(encoding='utf8')
        line = next(s for s in text.splitlines() if s.startswith('| containers |'))
        reader = next(ref for ref in self.report['rules']['collection-build']['witnesses']
                      if '.Reference.Surface.' in ref).removeprefix('Production.Standard.General.')
        known = audit.roots(self.inspect)
        for error, change in (
                ('semantic families mismatch', text.replace(line, '')),
                ('duplicate semantic family', text + '\n' + line),
                ('incomplete semantic review', text.replace(line, line.rsplit('|', 2)[0] + '| |')),
                ('unknown semantic section', text.replace('## Language', '## Implementation')),
                ('wrong semantic section', text.replace('## Language', '## Command policy')),
                ('does not cite', text.replace('Gather.Captured.construct', 'Rename.reflected')),
                ('reader citation', text.replace('Gather.Captured.construct', reader)),
                ('unregistered witness', text.replace('Gather.Captured.construct', 'Gather.absent'))):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                audit.semantic_review(change, self.report['rules'], self.report['contexts'], known)

    def test_surface_links_are_an_index_only(self):
        rules = self.report['rules']
        links = self.report['surface_links']
        by_area = links['uncited_by_area']
        cited = links['cited']
        self.assertIn('attr-no-alloc', cited)
        rows = list(cited)
        for area, missing in by_area.items():
            for key in missing:
                self.assertEqual(rules[key]['reader'], area)
                rows.append(key)
        self.assertCountEqual(rows, rules.keys())
        members = []
        for family, group in links['families'].items():
            for status, keys in group.items():
                for key in keys:
                    self.assertEqual(family, rules[key]['family'])
                    self.assertEqual(key in cited, status == 'cited')
                    members.append(key)
        self.assertCountEqual(members, rows)
        self.assertIn('attr-no-alloc/extent', self.report['open'])
        self.assertFalse(self.report['production_credit'])

    def test_language_interactions_keep_the_whole_context(self):
        review = self.report['interaction_review']
        rules = self.report['rules']
        cited = self.report['surface_links']['cited']
        expected = {}
        for name, ctx in self.report['contexts'].items():
            keys = [k for k in ctx['projections'] if rules[k]['reader'] == 'partial']
            if len(keys) > 1:
                expected[name] = sorted(keys)
        self.assertEqual({k: v['language_rules'] for k, v in review['contexts'].items()}, expected)
        reverse = {}
        for name, keys in sorted(expected.items()):
            row = review['contexts'][name]
            missing = [k for k in keys if k not in cited]
            self.assertEqual(row['uncited'], missing)
            for key in missing:
                reverse.setdefault(key, []).append(name)
            for ref in row['common_citations']:
                for key in keys:
                    self.assertIn(ref, cited[key])
        self.assertEqual(reverse, review['by_uncited_rule'])
        self.assertEqual(sum(review['counts'].values()), len(expected))
        self.assertFalse(self.report['production_credit'])

    def test_pairwise_citations_do_not_imply_a_shared_citation(self):
        records = {k: dict(reader='partial') for k in 'abcd'}
        records['cmd'] = dict(reader='command')
        records['impl'] = dict(reader='implementation')
        contexts = {name: dict(projections=dict.fromkeys(keys)) for name, keys in (
            ('pair', ['a', 'b', 'cmd']), ('triple', ['b', 'a', 'c']),
            ('missing', ['d', 'b', 'a']), ('single', ['cmd', 'impl', 'a']))}
        cited = {'a': ['ab', 'ac'], 'b': ['bc', 'ab'], 'c': ['ac', 'bc']}
        result = audit.interaction_review(contexts, records, cited)
        self.assertEqual(result['counts'], dict(uncited=1, separate=1, shared=1))
        self.assertEqual(result['by_uncited_rule'], {'d': ['missing']})
        rows = result['contexts']
        self.assertNotIn('single', rows)
        self.assertEqual(rows['pair']['common_citations'], ['ab'])
        self.assertEqual(rows['triple']['common_citations'], [])
        self.assertEqual(rows['missing']['common_citations'], [])
        self.assertEqual(rows['missing']['language_rules'], ['a', 'b', 'd'])
        self.assertEqual(audit.interaction_review({}, {}, {})['contexts'], {})

    def test_surface_links_require_exact_namespace(self):
        stem = 'Production.Standard.General.Reference.Surface'
        rules = {'a': dict(family='x', reader='partial',
                           witnesses=[stem + '.Tests.first', stem + '.second']),
                 'b': dict(family='x', reader='partial',
                           witnesses=[stem + 'Other.Tests.first', 'Elsewhere.' + stem + '.second']),
                 'c': dict(family='y', reader='command', witnesses=[])}
        links = audit.surface_links(rules)
        self.assertEqual(links['cited'], {'a': rules['a']['witnesses']})
        self.assertEqual(links['families']['x'], {'cited': ['a'], 'uncited': ['b']})
        self.assertEqual(links['uncited_by_area'], {'partial': ['b'], 'command': ['c']})
        self.assertEqual(links['rows_by_area'], {
            'partial': dict(rows=2, cited=1, uncited=1),
            'command': dict(rows=1, cited=0, uncited=1),
        })

    def test_direct_citations_count_rows_even_when_an_area_is_fully_cited(self):
        stem = 'Production.Standard.General.Reference.Surface.'
        rules = {'a': dict(family='x', reader='partial', witnesses=[stem+'a', stem+'b']),
                 'b': dict(family='x', reader='implementation', witnesses=[stem+'a']),
                 'c': dict(family='x', reader='implementation', witnesses=[])}
        links = audit.surface_links(rules)
        self.assertEqual(links['rows_by_area'], {
            'partial': dict(rows=1, cited=1, uncited=0),
            'implementation': dict(rows=2, cited=1, uncited=1),
        })
        self.assertEqual(audit.surface_links({})['rows_by_area'], {})

    def test_witnesses(self):
        row = next(line for line in self.text.splitlines() if line.startswith('| fn-result |'))
        self.invalid('review mismatch', text=self.text.replace(row, ''))
        self.invalid('duplicate', text=self.text + row)
        self.invalid('unregistered witness', text=self.text.replace('Safety.fresh', 'Safety.hypothetical'))
        self.invalid('unregistered witness', inspect=self.inspect.replace('General.Safety.fresh,',
                     'General.Safety.freshOther,') + '\n-- ``Production.Standard.General.Safety.fresh,')

    def test_missing_and_conflicting_syntax(self):
        form = deepcopy(self.manifest)
        form['grammar']['forms']['NewNode'] = form['grammar']['forms']['Call']
        self.invalid('syntax mismatch', manifest=form)
        conflict = deepcopy(self.manifest)
        conflict['contracts']['syntax/unit']['forms'].append('Assignment')
        self.invalid('multiple syntax', manifest=conflict)
        lost = deepcopy(self.manifest)
        lost['grammar']['forms']['Assignment']['rules'].append('contract-take')
        self.invalid('lost rule', manifest=lost)
        unknown = deepcopy(self.manifest)
        unknown['sdk']['nodes']['Bad_Expr'] = ['Unspecified']
        self.invalid('unknown native projection', manifest=unknown)

    def test_shared_spellings(self):
        op = deepcopy(self.manifest)
        op['grammar']['operators']['**']['rules'] = ['program-odin']
        self.invalid('operators/', manifest=op)
        invalid = deepcopy(self.manifest)
        invalid['grammar']['punctuation']['undefined']['tokens'] = ['--']
        self.invalid('spellings of undefined', manifest=invalid)
        flag = deepcopy(self.manifest)
        flag['grammar']['flags']['ImplicitReturn'] = ['eval-order']
        self.invalid('flags/', manifest=flag)

    def test_missing_meaning_and_stale_rejection(self):
        for field in ('reject', 'rule'):
            changed = deepcopy(self.manifest)
            changed['judgments']['fn-callback'][field] = 'different'
            self.invalid('stale meaning', manifest=changed)
        changed = deepcopy(self.manifest)
        del changed['judgments']['eval-order']['open']['interaction']
        self.invalid('missing or stale interaction', manifest=changed)

    def test_removed_and_invented_credit(self):
        reduced = deepcopy(self.base)
        del reduced['post_composition']['obligations']['index-sequence/representation']
        self.invalid('open obligations', report=reduced)
        claim = deepcopy(self.base)
        claim['rules']['phase-switch']['obligations']['interaction']['claims'].append('Other.claim')
        self.invalid('claim without model', report=claim)
        scope = deepcopy(self.base)
        scope['post_composition']['obligations']['fn-result/interaction']['scope'] = 'easier case'
        self.invalid('stale scope', report=scope)
        lost = deepcopy(self.base)
        lost['extensions']['cases']['syntax/run']['projections']['phase-run']['obligations'].pop()
        self.invalid('projection obligations', report=lost)

    def test_lean_vocabulary(self):
        text = audit.ORIGIN.read_text(encoding='utf8')
        rules = self.base['rules']
        audit.vocabulary(text, rules)
        for changed in ('"expr-ternry"', '"expr-ternary", "expr-ternary"', '"unknown", "expr-ternary"'):
            with self.subTest(change=changed), self.assertRaisesRegex(ValueError, 'Lean rule IDs'):
                audit.vocabulary(text.replace('"expr-ternary"', changed) + '\n-- "expr-ternary"', rules)
        with self.assertRaisesRegex(ValueError, 'one ruleIds'):
            audit.vocabulary(text + text, rules)

    def test_source_dispatch_excludes_other_duties(self):
        text = audit.MIXED.read_text(encoding='utf8')
        rows = audit.definition_map.assign(self.base['rules'])
        audit.non_source_rules(text, rows)
        for before, after in (('"vet-edit",', ''), ('"phase-cache"', '"phase-run"'),
                              ('"emit-policy"', '"emit-policy","emit-policy"')):
            changed = text.replace(before, after)
            with self.subTest(before=before), self.assertRaisesRegex(ValueError, 'non-source rule IDs'):
                audit.non_source_rules(changed, rows)
        with self.assertRaisesRegex(ValueError, 'one outside'):
            audit.non_source_rules(text + text, rows)

    def test_relabelled_restriction(self):
        for key, new in (('effect/unclassified', 'foreign-or-native'),
                         ('syntax/external', 'library-contract'), ('boundary/bad', 'opaque')):
            with self.subTest(key=key):
                altered = deepcopy(self.base)
                altered['extensions']['cases'][key]['restriction'] = new
                self.invalid('unreviewed restriction at ' + key, report=altered)

    def test_missing_context_and_unjustified_exclusion(self):
        wrong = deepcopy(self.base)
        del wrong['extensions']['cases']['role/undefined']
        self.invalid('contexts mismatch', report=wrong)
        lost = deepcopy(self.base)
        lost['extensions']['cases']['syntax/selection']['restriction'] = 'unsupported'
        self.invalid('restrictions mismatch', report=lost)
        hidden = deepcopy(self.base)
        hidden['post_composition']['combinations']['worker / shared state']['inputs'] = ['external']
        self.invalid('unknown joint input', report=hidden)
