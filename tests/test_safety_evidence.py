"""Property checks for the source reader and controls for the evidence gate.

The release job repeats the record controls against actual compiler output.
"""
from collections import Counter
from copy import deepcopy
from dataclasses import replace
from itertools import product
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import test_tiers
from verification.practical import evidence as ev
from verification.practical import evidence_projects as project


CASES = {c.name: c for c in ev.schedule()}


def matching(rows, tag):
    return [row for row in rows if row[0] == tag]


def record(item):
    """Stand-in for the CLI when testing report ingestion in isolation."""
    f = item.model
    if item.route == 'rejected':
        code, message = ev.ERRORS[item.case.fault]
        trans = vet = [1, code, item.site, message]
        cert = None
    else:
        trans = [0]
        vet = [3,'unsafe',list(item.witness)] if item.witness else [0,'safe',[]]
        cert = dict(sha256=f.digest, version=1, code=None if f.main.lines else 'done',
                    decision=[True, bool(item.witness), item.route == 'paths', item.route == 'structural'],
                    function_bindings=f.bindings, checked_functions=f.checked)
    data = dict(name=item.case.name, source=f.digest, certificate=cert,
                transpile=trans, vet=vet, fn_events=item.body, vet_events=item.warm+item.project)
    return json.loads(ev.canonical(data))


class SourceProperties(unittest.TestCase):
    def test_both_arms_transfer_exactly_the_survivor(self):
        for swap, delay, flag in product(range(2), repeat=3):
            c = CASES[f'arms-{swap}{delay}{flag}']
            item = ev.Expected(c)
            owners = [(c.source.index(f'make([]int, {n})'), 0) for n in (2, 3)]
            exits = matching(item.warm, 'exit')[-2:]
            self.assertEqual(len(exits), 2)
            for exit, idx in zip(exits, (1-swap, swap)):
                self.assertEqual(exit[2], [(owners[idx],)])
                self.assertEqual(dict(exit[3]), {owners[idx]:1, owners[1-idx]:2})
            self.assertEqual(item.route, 'structural')
            # Independently check the actual caller as well as the two fn arms.
            full, witness = project.tree(item.model, independent=True)
            self.assertIsNone(witness)
            self.assertEqual({r[2] for r in matching(full, 'transfer')}, {swap ^ flag})
            self.assertEqual(len(matching(full,'path')), 7)

    def test_multi_result_slots_and_alias_forwarding(self):
        for swap, delay, index in product(range(2), repeat=3):
            c = CASES[f'forward-{swap}{delay}{index}']
            item = ev.Expected(c)
            site = c.source.index('pair()')
            self.assertEqual(matching(item.warm,'cleanup')[0][2], (site, 1-index))
            self.assertEqual(matching(item.warm,'exit')[-1][2], [((site,index),)])
            path = project.Path(item.model, (True, True), independent=True)
            end = path.execute()
            self.assertEqual(end, 'normal')
            self.assertEqual([r[2] for r in matching(path.events,'transfer')], [swap,1-swap,index^swap])
            self.assertEqual(path.dead, {0,1})

    def test_repeated_factory_rebases_allocations(self):
        for swap, second, checked in product(range(2), repeat=3):
            c = CASES[f'repeat-{swap}{second}{checked}']
            item = ev.Expected(c)
            path = project.Path(item.model, (True,)*4, independent=True)
            end = path.execute()
            self.assertEqual(end, 'normal')
            transfers = matching(path.events, 'transfer')
            self.assertEqual([t[2] for t in transfers[:4]], [swap,1-swap,2+swap,3-swap])
            self.assertEqual(matching(path.events,'index')[-1][2], 2+(swap^second))
            self.assertEqual(path.dead, set(range(4)))
            self.assertEqual(len(matching(path.events,'free')), 4)

    def test_path_enumeration_and_checked_bounds(self):
        for n, k, swap in product((1,3), range(2), range(2)):
            item = ev.Expected(CASES[f'paths-{n}{k}{swap}'])
            self.assertEqual(len(matching(item.project,'path')), 7)
            for a, b in product((False,True), repeat=2):
                path = project.Path(item.model, (a,b))
                end = path.execute()
                from_a = a and n == 3
                self.assertEqual(end, 'normal' if from_a or b else 'trap')
                self.assertEqual(matching(path.events,'index')[0][2], 0 if from_a else 1)
                order = [0,1] if not swap else [1,0]
                actual = [r[2] for r in matching(path.events,'free')]
                self.assertEqual(actual, [i for i in order if (a,b)[i]] if end == 'normal' else [])

    def test_same_signature_callbacks_keep_distinct_effects(self):
        for swap, reverse, dead in product(range(2), range(2), ('a','b','none')):
            c = CASES[f'effects-{swap}{reverse}-{dead}']
            item = ev.Expected(c)
            calls = matching(item.warm, 'call')
            self.assertEqual({r[2] for r in calls}, {c.source.index('fn'), c.source.index('fn', c.source.index('right ::'))})
            self.assertEqual([r[-1][1] for r in matching(item.warm, 'reuse')],
                             [[('input',0)], [('input',1)]])
            reads = matching(item.warm,'read')[-2:]
            args = ['a','b'][::(-1 if reverse else 1)]
            self.assertEqual([r[-1] for r in reads], [2 if a == dead else 1 for a in args])
            if dead != 'none':
                self.assertEqual(item.site, c.source.index('target('))
                self.assertEqual(item.route, 'rejected')
            else:
                self.assertEqual(item.route, 'paths')

    def test_table_updates_and_deferred_lookup(self):
        for slot, saved, through, late in product(range(2), repeat=4):
            item = ev.Expected(CASES[f'table-{slot}{saved}{through}{late}'])
            path = project.Path(item.model, (True,))
            end = path.execute()
            self.assertEqual(end, 'normal')
            calls = matching(path.events, 'use')
            self.assertEqual(len(calls), 1+through)
            self.assertEqual(len(matching(path.events, 'defer')), late)
            read, = matching(path.events,'index')
            self.assertEqual(read[2:], [0, 1, 2, slot if saved else 1-slot, False])
            fail = project.Path(item.model, (False,))
            end = fail.execute()
            self.assertEqual(end, 'trap')
            self.assertFalse(matching(fail.events, 'use'))

    def test_implicit_returns_run_scoped_cleanup_after_the_read(self):
        for a, b, choice in product(range(2), repeat=3):
            c = CASES[f'scoped-{a}{b}{choice}']
            item = ev.Expected(c)
            last = matching(item.warm, 'read')[-1]
            self.assertEqual(last[1], c.source.index('head(alias)'))
            self.assertEqual(last[2][0], c.source.index('make') if choice else c.source.rindex('make'))
            releases = matching(item.warm, 'cleanup')
            self.assertEqual([event[1] for event in releases],
                             [c.source.index('b ~'), c.source.index('a ~')])
            self.assertLess(item.warm.index(last), item.warm.index(releases[0]))
        c = CASES['scoped-110']
        with self.assertRaisesRegex(ValueError, 'writable alias'):
            ev.Expected(replace(c, source=c.source.replace('alias :>', 'alias :=')))

    def test_equal_length_edits_must_refresh_which_input_is_read(self):
        series = [ev.Expected(CASES[f'edit-{i}']) for i in range(4)]
        self.assertEqual([item.route for item in series], ['paths','rejected','rejected','paths'])
        for old, new in zip(series, series[1:]):
            before, after = old.case.source, new.case.source
            self.assertEqual(len(before), len(after))
            self.assertEqual(sum(a != b for a,b in zip(before,after)), 1)
            self.assertEqual(old.model.checked, new.model.checked)
            self.assertNotEqual(old.model.digest, new.model.digest)
        # Even with a current source digest, the old use path must fail.
        bad = record(series[1])
        bad['vet_events'][1:] = series[0].warm[1:]
        with self.assertRaisesRegex(ValueError, 'vet_events'):
            series[1].check(bad)

    def test_generic_call_order_and_original_bindings(self):
        for first, second in product(('int','u8'), repeat=2):
            c = CASES[f'types-{first}-{second}']
            item = ev.Expected(c)
            self.assertEqual([r[2]['T'] for r in matching(item.warm, 'reuse')], [first,second,first])
            uses = item.model.bindings[1]['uses']
            self.assertEqual([d for _,d in uses], [c.source.index('read ::'), c.source.index('a: []'),
                c.source.index('read ::'), c.source.index('b: []'), c.source.index('read ::'), c.source.index('a: []')])

    def test_unrecognized_or_omitted_operations_cannot_disappear(self):
        c = CASES['pair-000']
        for old, new in (('delete(two)', 'forget(two)'), ('delete(two)', 'delete(one)'),
                         ('return a, b', 'return a, a'), ('a := make', 'pair := make')):
            self.assertIn(old, c.source)
            bad = replace(c, source=c.source.replace(old, new))
            with self.subTest(new=new), self.assertRaises(ValueError):
                ev.Expected(bad)


class EvidenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.items = {k: ev.Expected(c) for k,c in CASES.items()}
        cls.rows = [record(item) for item in cls.items.values()]

    def test_release_census_and_changes_to_real_observation_shape(self):
        result = ev.audit(self.rows)
        self.assertEqual(result['routes'], dict(paths=59, structural=19, unsafe=4, rejected=18))
        self.assertEqual(result['programs'], 100)
        self.assertEqual(len(result['refused']), 26)
        self.assertEqual(result['path_endings'], dict(fork=149,normal=95,trap=103,violation=4,gap=19))

    def test_missing_repeated_or_swapped_rows_never_count(self):
        for rows in (self.rows[:-1], self.rows+[self.rows[0]],
                     self.rows[1:]+self.rows[:1], [self.rows[0]]*len(self.rows)):
            with self.assertRaises(ValueError):
                ev.audit(rows)

    def test_preserving_counts_is_insufficient_for_every_kind_of_event(self):
        tags = Counter()
        for item, row in zip(self.items.values(), self.rows):
            for stream in ('fn_events','vet_events'):
                for i, event in enumerate(row[stream]):
                    key = stream, event[0]
                    if tags[key]:
                        continue
                    tags[key] += 1
                    bad = deepcopy(row)
                    bad[stream][i][1] = None
                    with self.subTest(key=key), self.assertRaises(ValueError):
                        item.check(bad)
        self.assertTrue({('fn_events', k) for k in ('consume','reuse','read','cleanup','exit')} <= set(tags))
        self.assertTrue({('vet_events', k) for k in ('path','transfer','free','index','struct-call','end')} <= set(tags))

    def test_bool_is_neither_a_lifetime_code_nor_an_offset(self):
        item = self.items['join-00']
        for field in ('decision', 'offset', 'life'):
            bad = record(item)
            if field == 'decision':
                bad['certificate']['decision'][0] = 1
            elif field == 'offset':
                bad['certificate']['checked_functions'][0]['start'] = True
            else:
                matching(bad['fn_events'],'read')[0][-1] = True
            with self.subTest(field=field), self.assertRaises(ValueError):
                item.check(bad)

    def test_full_and_partial_attempts_are_not_interchangeable(self):
        item = self.items['arms-000']
        for bad in ('warm', 'cold', 'combined'):
            row = record(item)
            if bad == 'warm':
                row['fn_events'] = item.warm
            elif bad == 'cold':
                row['vet_events'] = item.body+item.project
            else:
                row['vet_events'] = item.warm+item.project[:4]+[['end','normal']]
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                item.check(row)

    def test_rejection_requires_exact_cause_location_and_no_project_verdict(self):
        for item in self.items.values():
            if item.route != 'rejected':
                continue
            for change in ('code','site','accepted','proof'):
                row = record(item)
                if change == 'code':
                    row['vet'][1] = 'some-error'
                elif change == 'site':
                    row['transpile'][2] += 1
                elif change == 'accepted':
                    row['vet'] = [0,'safe',[]]
                else:
                    row['certificate'] = {}
                with self.subTest(name=item.case.name, change=change), self.assertRaises(ValueError):
                    item.check(row)

    def test_replay_rebuilds_the_report_and_pins_the_inputs(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            binary = root/'compiler'
            binary.write_bytes(b'current')
            manifest = ev.identity(binary)
            ev.save(root/'inputs.json', manifest)
            observations = root/'observations.jsonl'
            observations.write_text(''.join(ev.canonical(row)+'\n' for row in self.rows))
            from tests.test_branch_coverage import synthetic_branches
            from verification.practical import branch_replay, alias_replay, compose_replay, dispatch_replay, limit_replay
            branches = root/'branches.jsonl'
            branches.write_text(''.join(ev.canonical(row)+'\n' for row in synthetic_branches()))
            aliases = root/'aliases.jsonl'
            rows = list(map(alias_replay.predict, alias_replay.schedule()))
            aliases.write_text(''.join(ev.canonical(row)+'\n' for row in rows))
            dispatch = root/'dispatch.jsonl'
            calls = list(map(dispatch_replay.predict, dispatch_replay.schedule()))
            dispatch.write_text(''.join(ev.canonical(row)+'\n' for row in calls))
            compose = root/'compose.jsonl'
            chains = list(map(compose_replay.predict, compose_replay.schedule()))
            compose.write_text(''.join(ev.canonical(row)+'\n' for row in chains))
            limits = root/'limits.jsonl'
            searches = list(map(limit_replay.predict, limit_replay.schedule()))
            limits.write_text(''.join(ev.canonical(row)+'\n' for row in searches))
            summary = dict(ev.audit(self.rows), limits=limit_replay.audit(searches),
                           compose=compose_replay.audit(chains), branches=branch_replay.audit(synthetic_branches()),
                           aliases=alias_replay.audit(rows), dispatch=dispatch_replay.audit(calls))
            ev.save(root/'summary.json', summary)
            checked = ev.check(root, binary)
            self.assertEqual(summary, checked)
            contents = limits.read_bytes()
            limits.write_bytes(b'')
            with self.assertRaises(ValueError):
                ev.check(root, binary)
            limits.write_bytes(contents)
            prior = compose.read_bytes()
            compose.write_bytes(b'')
            with self.assertRaises(ValueError):
                ev.check(root, binary)
            compose.write_bytes(prior)
            original = dispatch.read_bytes()
            dispatch.write_bytes(b'')
            with self.assertRaises(ValueError):
                ev.check(root, binary)
            dispatch.write_bytes(original)
            recorded = aliases.read_bytes()
            aliases.write_bytes(b'')
            with self.assertRaises(ValueError):
                ev.check(root, binary)
            aliases.write_bytes(recorded)
            original = branches.read_bytes()
            branches.write_bytes(b'')
            with self.assertRaises(ValueError):
                ev.check(root, binary)
            branches.write_bytes(original)
            binary.write_bytes(b'stale')
            with self.assertRaisesRegex(ValueError,'compiler or checker'):
                ev.check(root, binary)
            binary.write_bytes(b'current')
            ev.save(root/'summary.json', dict(summary, programs=0))
            with self.assertRaisesRegex(ValueError,'report totals'):
                ev.check(root, binary)
            observations.write_text('{"vet":0,"vet":1}\n')
            with self.assertRaisesRegex(ValueError,'duplicate JSON'):
                ev.check(root, binary)

    def test_probe_anchors_must_be_unique_before_any_insertion(self):
        with ev.evidence_probes.isolated.workspace() as root:
            lib = root/'rust/src/lib.rs'
            before = lib.read_bytes()
            source = root/'rust/src/fnsafety.rs'
            anchor = ev.evidence_probes.HOOKS['fnsafety'][0][0]
            with source.open('a') as file:
                file.write(anchor)
            with self.assertRaisesRegex(ValueError,'review fnsafety'):
                ev.evidence_probes.instrument(root)
            self.assertEqual(lib.read_bytes(), before)

    def test_observer_and_opt_in_must_preserve_regular_outputs(self):
        case = CASES['join-01']
        # Isolate the live comparisons. No payload below is itself a proof.
        emission = ([0], 'odin bytes', None, [])
        plain = ([0, 'safe', []], {'errors': []}, None, [])
        certificate = (*plain[:2], {'proof': 1}, [])
        results = [emission, plain, certificate, emission, certificate]
        for index, field, replacement, reason in (
            (2, 0, [3, 'unsafe', []], 'opt-in changed vet'),
            (2, 1, {'errors':['extra']}, 'opt-in changed vet'),
            (3, 1, 'different bytes', 'observer changed transpile'),
            (4, 1, {'errors':['extra']}, 'observer changed vet'),
            (4, 2, {'proof':2}, 'observer changed vet'),
        ):
            changed = list(results)
            changed[index] = list(changed[index])
            changed[index][field] = replacement
            with self.subTest(index=index, field=field), tempfile.TemporaryDirectory() as tmp, \
                    patch.object(ev, 'invoke', side_effect=changed), self.assertRaisesRegex(ValueError, reason):
                ev.capture(case, 'compiler', 'observer', Path(tmp))

    def test_equal_length_edits_run_in_one_cache_and_preserve_mtime(self):
        seen = []
        def invoke(binary, folder, source, command, **options):
            stat = source.stat()
            if command == 'transpile':
                seen.append((binary, source, stat.st_size, stat.st_mtime_ns))
                return [0], 'output', None, []
            proof = {'proof': 1} if options.get('certificate') else None
            return [0,'safe',[]], {}, proof, []
        with tempfile.TemporaryDirectory() as tmp, patch.object(ev, 'invoke', side_effect=invoke):
            for i in range(4):
                ev.capture(CASES[f'edit-{i}'], 'compiler', 'observer', Path(tmp))
        self.assertEqual(len(seen), 8)
        self.assertEqual(len(set(seen)), 2)

    def test_release_runner_compares_the_compiler_and_replays_before_publishing(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            task = test_tiers.Run(test_tiers.arguments(['release']), root)
            task.summary['compiler'] = 'current'
            folder = root/'coverage'/'safety-evidence'
            folder.mkdir(parents=True)
            with patch.object(task,'command') as command, patch.object(task,'log'), \
                    patch.object(ev,'check',return_value={'routes':{},'refused':[],
                                 'branches':{'programs':342, 'refused':[]},
                                 'dispatch':{'programs':360, 'refused':[]},
                                 'limits':{'programs':76, 'refused':[]},
                                 'compose':{'programs':576, 'refused':[]},
                                 'aliases':{'programs':594, 'refused':[]}}) as check:
                ev.save(folder/'inputs.json', dict(compiler='old'))
                with self.assertRaisesRegex(ValueError,'wrong release compiler'):
                    task.safety_evidence()
                self.assertNotIn('safety_evidence',task.summary)
                ev.save(folder/'inputs.json', dict(compiler='current'))
                task.safety_evidence()
                self.assertEqual(command.call_args.args[-3:], ('verification.practical.evidence','run',folder))
                self.assertEqual(check.call_count, 2)
                self.assertIn('safety_evidence',task.summary)
