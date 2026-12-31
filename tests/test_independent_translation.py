"""Reader diagnostics, paired type witnesses, and release evidence for Stage 4."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import unittest
from unittest.mock import patch

from tests import test_translation_resolution as resolution
from tools import test_tiers, translation_gate as gate, translation_pair as pair
from tools.translation_dispatch import closed, unify
from tools.translation_flow import canon, literal_table
from tools.translation_identity import primitive, shape
from tools.translation_sites import Outside
from verification.practical import independent as check, validate
from verification.practical.independent_cases import AREAS, CASES

PANEL = {case.name: case for case in CASES}


class Model(unittest.TestCase):
    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_extent_and_short_circuit_reductions(self):
        with check.verifier.kernel(check.verifier.PROJECT_MODELS) as (lean, _):
            lean('tests/translation_read_paths.lean')


class Reader(unittest.TestCase):
    setUpClass = classmethod(resolution.Resolution.setUpClass.__func__)
    setUp = resolution.Resolution.setUp
    units = resolution.Resolution.units
    unit = resolution.Resolution.unit

    def side(self, raw):
        unit = self.unit(raw)
        side = pair.Side(unit.work, 'arm64')
        unit.uses(side.contextual)
        return unit, side

    def test_extent_is_a_natural_and_is_local_to_one_instance(self):
        cell = shape('variable', 'T')
        matrix = shape('sized', 'R', shape('sized', 'C', cell))
        self.assertFalse(closed(matrix))
        with self.assertRaisesRegex(Outside, 'closed type'):
            matrix.layout(8)
        for rows, columns, element in ((2, 3, 'int'), (1, 1, 'bool'), (0, 7, 'uint')):
            with self.subTest(rows=rows, cols=columns):
                ty = primitive(element, 8)
                actual = shape('fixed', rows, shape('fixed', columns, ty))
                env = {}
                unify(matrix, actual, env)
                self.assertEqual(env, {'R': shape('ordinal', rows), 'C': shape('ordinal', columns), 'T': ty})
                instance = matrix.subst(env)
                self.assertEqual(instance, actual)
                self.assertTrue(closed(instance))
                self.assertEqual(instance.layout(8), (rows*columns*ty.layout(8)[0], ty.layout(8)[1]))
        for bad in (shape('ordinal', -1), primitive('int', 8), shape('fixed', 2, cell)):
            with self.subTest(bad=bad), self.assertRaisesRegex(Outside, 'natural array length'):
                matrix.subst({'R': bad})

    def test_contradictory_or_unknown_lengths_do_not_specialize(self):
        cell = shape('variable', 'T')
        arg = shape('sized', 'N', cell)
        env = {}
        unify(arg, shape('fixed', 2, primitive('int', 8)), env)
        original = dict(env)
        for candidate, reason in (
            (shape('fixed', 3, primitive('int', 8)), 'inconsistent generic array length'),
            (shape('fixed', 2, primitive('bool', 8)), 'inconsistent generic substitution'),
            (shape('header', 'slice', 2, primitive('int', 8)), 'fixed array argument'),
            (shape('sized', 'M', cell), 'fixed array argument'),
        ):
            with self.subTest(candidate=candidate), self.assertRaisesRegex(Outside, reason):
                unify(arg, candidate, env)
            self.assertEqual(env, original)
        square = shape('sized', 'N', arg)
        rectangle = shape('fixed', 2, shape('fixed', 3, primitive('int', 8)))
        with self.assertRaisesRegex(Outside, 'inconsistent generic array length'):
            unify(square, rectangle, {})

    def test_generic_instances_bind_shape_and_result_together(self):
        for case, expectations in (('shared-length', [(2, 'int')]), ('distinct-instances', [(2, 'int'), (3, 'bool')])):
            unit, side = self.side(PANEL[case].sources()['main.thor'])
            calls = [side.calls.dispatch(unit, i).selected()[0] for i, k in enumerate(unit.kinds) if k == 'Call']
            self.assertEqual(len(calls), len(expectations))
            for call, (n, name) in zip(calls, expectations, strict=True):
                elem = primitive(name, 8)
                array = shape('fixed', n, elem)
                self.assertEqual([p.ty for p in call.params], [array] * (2 if case == 'shared-length' else 1))
                self.assertEqual(list(call.results.fields()), [('', array if case == 'shared-length' else elem)])
        src = PANEL['shared-length'].sources()['main.thor']
        for bad in ('[3]int{3,4,5}', '[2]bool{true,false}', '[]int{3,4}'):
            unit, side = self.side(src.replace('[2]int{3,4}', bad))
            call = next(i for i, k in enumerate(unit.kinds) if k == 'Call')
            with self.subTest(bad=bad), self.assertRaises(Outside):
                side.calls.dispatch(unit, call).selected()

    def test_nested_read_witness_includes_each_typed_index(self):
        unit, side = self.side(PANEL['nested-field'].sources()['main.thor'])
        indices = list(side.indices(unit))
        self.assertEqual(len(indices), 2)
        self.assertEqual(sorted(base.args[0] for base, _, _ in indices), [1, 2])
        for base, bound, result in indices:
            self.assertEqual(bound, primitive('int', 8))
            self.assertEqual(base.args[1], result)
        for change in ('false', '"zero"'):
            src = PANEL['nested-field'].sources()['main.thor'].replace('1,0', '1,'+change)
            with self.subTest(bound=change), self.assertRaisesRegex(Outside, 'checked integer'):
                unit, side = self.side(src)
                list(side.indices(unit))

    def test_unrelated_loads_still_collect_and_path_reads_keep_their_modes(self):
        sources = {
            'literal-call': ('', 'a := [1,2]; if len(a) > a[0] {return}', set()),
            'enum-keys': ('Key :: enum {A,B}', 'a: [Key]int; n:=a[Key.A]; m:=a[.B]; _=n+m', set()),
            'nested': ('', 'a:=[1][1][1]int{{{2}}}; i:=0; if a[i][i][i]>1 do return', {'nested-read'}),
            'projected': ('Box :: struct { xs:[2]int }', 'b:=Box{{1,2}}; i:=-1; if b.xs[i]<2 do return', {'read-field'}),
            'view': ('', 'a:=[1,2]; s:=a[:]; i:=-1; if s[i]>0 do return', {'indexed-guard'}),
            'receiver': ('read :: proc(a:[2]int, i:int) -> int {return a[i]}', 'a := [1,2]; _=read(a,1)', {'read-path'}),
            'signed': ('', 'a:=[1,2]; i:=1; if a[-i]>0 && 2==a[-1] do return', {'short-circuit'}),
            'range': ('', 'a:=[1,2]; for _,i in a {if a[i] > 0 {return}}', {'iteration','indexed-guard'}),
            'alias': ('Row :: [3]int\nhead :: proc(xs: [$N]$T) -> T {return xs[0]}', 'a:=Row{1,2,3}; _=head(a)', {'symbolic-length'}),
            'combined': (PANEL['shared-length'].declarations,
                         PANEL['shared-length'].body.replace('_ = x[0]', 'i := -1\nif x[i] > 0 do return'),
                         {'symbolic-length', 'indexed-guard', 'read-path'}),
            'repeat': ('', 'a:=[1,2]; i:=1; if a[i] == a[i] do return', {'indexed-guard'}),
            'multi': ('first :: proc(xs: [$N][$M]$T) -> T {return xs[0][0]}', 'a:=[1][2]int{{1,2}}; _=first(a)', {'symbolic-length'}),
        }
        for key, (decl, body, features) in sources.items():
            with self.subTest(key=key):
                path = self.root/key
                path.mkdir()
                (path/'main.thor').write_text(f'package main\n{decl}\nmain :: proc() {{\n{body}\n}}\n')
                bundle = check.project.collect(check.COMPILER, path, check.verifier.Unit)
                actual = bundle.plans['main.thor'].families
                self.assertTrue(features.issubset(actual))
                if not features:
                    self.assertNotIn('read-path', actual)

    def test_projection_reads_stored_index_once_and_checks_capture_identity(self):
        call = ['__access_4_10', '(', '&', '(', 'a', ')', ',', '&', '(', 'i', ')', ',',
                'type_of', '(', '__sequence', '.', 'element', '(', 'a', ')', ')', ')']
        def table(bound):
            return {call[0]: ('path-helper', ['__access_4_bound_0', ':=', *bound, ';'])}
        for bound, actual in ((['(', '__capture_1', '^', ')', '-', '1'], ['i', '-', '1']),
                              (['pick', '(', ')'], ['pick', '(', ')']),
                              (['-', '1'], ['-', '1'])):
            helpers = table(bound)
            path = pair.path_operands(call, helpers)
            self.assertEqual(path, ['a', '[', *actual, ']'])
            self.assertFalse(helpers)
        for bad in (['(', '__capture_2', ')'], ['(', '__capture_0', '^'], ['unknown'],
                    ['1', ';', 'second_bound_0', ':=', '1']):
            with self.subTest(bound=bad), self.assertRaises(Outside):
                pair.path_operands(call, table(bad))
        wrong = call.copy()
        wrong[-4] = 'other'
        with self.assertRaises(Outside):
            pair.path_operands(wrong, table(['0']))

    def test_runtime_skipped_reads_order_negative_indices_and_generic_extent(self):
        from verification.practical import composition_run
        src = """package main
import "core:fmt"
trace: int
pick :: proc(i:int) -> int {
    trace = 10*trace + i
    return i-1
}
extent :: proc(a: [$N]$T) -> int {return N}
last :: proc(a: [$N]$T, b: [N]T) -> [N]T {return b}
main :: proc() {
    a := [2]int{1,2}
    b := [2]int{3,4}
    g := [2][2]int{a,b}
    x := last(a,b)
    score := 0
    i := 2
    if i<len(a) && a[pick(1)]>0 {score+=100}
    if i>=len(a) || a[pick(2)]>0 {score+=1}
    if g[pick(1)][pick(2)] == 2 && x[-1] == 4 {score+=2}
    for j:=0; j<len(a) && a[j]>0; j+=1 {score+=a[j]}
    n := extent(a)
    flags := [3]bool{true,false,true}
    m := extent(flags)
    fmt.println(trace,score,n,m)
}
"""
        for profile in ('checked', 'no-assert', 'unchecked'):
            with self.subTest(profile=profile):
                composition_run.run_one(src, profile, ['12 6 2 3'], None, check.COMPILER)

    def test_complete_inert_initializers(self):
        for good, inputs in (
            (True, ('[?]int{1,2}', '[2]Point{{1,2},{3,4}}', 'Box(int){v=1}',
                    'Pair(int, bool){1,true}', 'Row{a=-2,b=1.5}', '[]string{"},", "{"}')),
            (False, ('Box(int,){1}', '[?][?]int{{1}}', 'T{1,x=2}', 'T{a=f()}',
                     'T{1} + T{2}', 'Box(){1}', 'T{1+2}', 'T{1, a}', 'T{..xs}', 'T{a=}', 'T{1};f()')),
        ):
            for src in inputs:
                with self.subTest(src=src):
                    tokens = [t.text for t in canon(src)]
                    if tokens[-1:] == [';']:
                        tokens.pop()
                    self.assertEqual(literal_table(tokens), good)

    def test_inferred_extent_and_discarded_iterator(self):
        src = PANEL['inferred-count'].sources()['main.thor']
        unit, side = self.side(src.replace('x, i', 'x, _').replace('x + i', 'x'))
        layout = list(side.initializers(unit))
        self.assertEqual(layout, [shape('fixed', 3, primitive('int', 8))])
        bindings = list(side.iterations(unit))
        self.assertEqual([b[0] for b in bindings], [(0, ('x',)), (1, ('_',))])
        self.assertEqual([b[1] for b in bindings], [primitive('int', 8)] * 2)

    def test_keyed_initializer_cannot_use_written_count(self):
        unit, side = self.side('package main\nmain :: proc(){ a := [?]int{3=7}; _ = a }\n')
        with self.assertRaisesRegex(Outside, 'positional'):
            list(side.initializers(unit))

    def test_map_key_then_value_alias_and_reversed_types(self):
        for key, value in (('string', 'int'), ('int', 'string'), ('bool', 'u16')):
            with self.subTest(key=key):
                src = ('package main\nKey :: ' + key + '\nmain :: proc(){\n'
                       'm := make(map[Key]' + value + ')\ndefer delete(m)\n'
                       'for k,v in m { _ = k; _ = v }\n}\n')
                unit, side = self.side(src)
                types = [ty.subst({}) for _, ty in side.iterations(unit)]
                self.assertEqual(types, [primitive(key, 8), primitive(value, 8)])

    def test_selected_provider_is_public_unique_and_file_local(self):
        case = PANEL['local-selection'].sources()
        units = self.units(case)
        uses = units['main.thor'].uses()
        providers = {u.resolve() for u in uses}
        self.assertIn('ops::take', providers)
        self.assertIn('ops::keep', providers)
        for change in ('private', 'missing', 'second-file'):
            with self.subTest(change=change):
                files = dict(case)
                target = 'main.thor'
                if change == 'private':
                    files['ops/left.thor'] = files['ops/left.thor'].replace('take ::', '@(private) take ::')
                elif change == 'missing':
                    files['ops/left.thor'] = files['ops/left.thor'].replace('take ::', 'other ::')
                else:
                    target = 'sibling.thor'
                    files[target] = 'package main\ntest :: proc(){ _ = take(1) }\n'
                units = self.units(files)
                with self.assertRaises(Outside):
                    units[target].uses()

    def test_clock_calls_preserve_opaque_types_even_when_discarded(self):
        src = PANEL['clock'].sources()['main.thor']
        unit, side = self.side(src)
        types = list(side.call_sites(unit))
        self.assertEqual(types, [shape('external', 'core:time::Time'),
                                 shape('external', 'core:time::Duration'), primitive('f64', 8)])
        for bad, diagnostic in [('since(1)', 'expects Time'), ('duration_seconds(start)', 'expects Duration')]:
            with self.subTest(bad=bad):
                unit, side = self.side(src.replace('secs := duration_seconds(elapsed)', 'secs := ' + bad))
                with self.assertRaisesRegex(Outside, diagnostic):
                    list(side.call_sites(unit))

    def test_unsupported_counter_or_impure_literal_does_not_gain_an_inert_plan(self):
        from tools import translation_project, verify_translation
        for body in ('for i := 0; i < 4; i += n { _ = i }', 'x :> Row{n=f()}\n_ = x.n'):
            self.source.write_text('package main\nRow :: struct { n:int }\nf :: proc()->int{return 3}\n'
                                   'main :: proc(){ n := 1; _ = n; ' + body + ' }\n')
            with self.assertRaises(Outside):
                translation_project.collect(check.COMPILER, self.app, verify_translation.Unit)

    def test_generic_helpers_must_use_the_same_sdk_fields(self):
        from tools.translation_sites import PREFIX
        source = PANEL['square'].sources()['main.thor']
        with_fmt = source.replace('package main\n', 'package main\nimport "core:fmt"\n').replace('_ = y', 'fmt.println(y)')
        variants = []
        for program, validator in ((source, '<generic-core-library>'), (with_fmt, '<generic-library>')):
            self.source.write_text(program)
            unit = check.project.collect(check.COMPILER, self.app, check.verifier.Unit)
            raw = '// π\n' + unit.pairs[self.source.name][-1]
            helpers = [w for w in canon(raw, True) if w.text.endswith('library>')]
            self.assertEqual([w.text for w in helpers], [validator, '<struct-mul-library>'])
            mul = helpers[-1]
            data = raw.encode()
            variants.append((data[:mul.start], data[mul.start:mul.end], data[mul.end:], PREFIX.search(raw).group().encode()))
        for i, (head, _, tail, prefix) in enumerate(variants):
            _, other, _, old_prefix = variants[1-i]
            mixed = head + other.replace(old_prefix, prefix) + tail
            with self.assertRaisesRegex(Outside, 'multiplication support'):
                canon(mixed.decode(), True)


def sample(case, mode):
    """Synthetic receipts exercise only audit logic. The release command runs Lean."""
    row = dict(scope='project' if mode == 'linked' else 'certificate', hits=0, checks=1,
               status='unsupported' if case.outside else 'verified', detail=case.outside)
    if case.outside:
        return row
    inputs = check.digest_files(case)
    row.update(theorem=check.MODES[mode], boundary='trusted-implementations', interfaces='b'*64,
               files={k: dict(source=v, target='c'*64, ledger='d'*64, families=case.families.split(),
                              roles=case.roles.split()) for k, v in inputs.items()},
               resolution=dict(status='checked', external=case.external.split(),
                               files={k: dict(calls=1, initializers=1, iteration_binders=1, indices=1) for k in inputs}),
               bindings={key: dict(package=key.partition('::')[0], status='trusted', contract='test')
                         for key in case.external.split()})
    if mode == 'saved':
        row['certificate'] = dict(steps=1, profile='checked', schema='thor-control-v1', sha256='e'*64)
    return row


def packet():
    rows = [dict(name=c.name, areas=c.areas.split(), rules=c.rules.split(), inputs=check.digest_files(c),
                 compiler_check='accepted',
                 replays={m: sample(c, m) for m in check.MODES},
                 rejected={label: dict(change=gate.fingerprint([a, b]), claim='¬ ThorLink.Linked',
                                       original='c'*64, modified='b'*64) for label, a, b in c.changes})
            for c in CASES]
    return dict(schema=1, compiler='local', plan=gate.fingerprint([vars(c) for c in CASES]),
                inventory=check.inventory(), cases=rows, coverage=check.coverage(rows))


class Evidence(unittest.TestCase):
    def test_joint_counts_require_one_successful_fixture(self):
        data = packet()
        totals = check.audit(data, 'local')
        self.assertEqual(totals, dict(verified=26, unsupported=2, rejected=30, rules=13,
                                      total_rules=94, rule_pairs=29, area_pairs=21))
        coverage = data['coverage']
        self.assertEqual(set(coverage['areas']), set(AREAS))
        self.assertEqual(coverage['rules']['index-sequence'], dict(
            exercised=['computed-guard', 'short-circuit', 'loop-test', 'nested-field', 'switch-index', 'offset-flag'],
            unsupported=['sum-index']))
        self.assertEqual(coverage['rules']['vet-verdict'], dict(exercised=[], unsupported=[]))
        self.assertNotIn('fn-tail + names-import', coverage['rule_pairs'])
        self.assertEqual(coverage['area_pairs']['aggregate + interface'], ['combined'])

    def test_missing_read_witness_fails_even_if_both_paths_agree(self):
        for name in ('computed-guard', 'loop-test', 'nested-field', 'offset-flag', 'switch-index', 'short-circuit'):
            case = PANEL[name]
            for field in ('indices', 'families', 'roles'):
                rows = {mode: sample(case, mode) for mode in check.MODES}
                for row in rows.values():
                    if field == 'indices':
                        row['resolution']['files']['main.thor'].pop(field)
                    else:
                        row['files']['main.thor'][field] = []
                with self.subTest(name=name, field=field), self.assertRaises(ValueError):
                    check.check_case(case, rows)

    def test_missing_duplicates_unsupported_or_stale_results_fail(self):
        original = packet()
        for label in ('missing', 'duplicate', 'wrong-compiler', 'stale', 'labels', 'coverage',
                      'missing-control', 'token-neutral', 'change-control', 'outside-verified',
                      'unrelated-stop', 'outside-timeout', 'new-limit', 'no-proof',
                      'source-rejected', 'unchecked', 'invalid-interface'):
            with self.subTest(label=label):
                data = deepcopy(original)
                rows = data['cases']
                if label == 'missing':
                    rows.pop()
                if label == 'duplicate':
                    rows[-1] = rows[0]
                if label == 'wrong-compiler':
                    data['compiler'] = 'old'
                if label == 'stale':
                    data['inventory'].pop('names-import')
                if label == 'labels':
                    rows[0]['rules'].append('vet-verdict')
                if label == 'coverage':
                    data['coverage']['area_pairs'].clear()
                if label == 'missing-control':
                    rows[0]['rejected'].clear()
                if label == 'token-neutral':
                    rows[0]['rejected']['swap-fields']['modified'] = 'c'*64
                if label == 'change-control':
                    rows[0]['rejected']['swap-fields']['change'] = 'x'
                if label == 'outside-verified':
                    rows[-1]['replays']['saved']['theorem'] = 'ThorLink.project'
                if label == 'unrelated-stop':
                    rows[-1]['replays']['linked']['detail'] = 'out of time'
                if label == 'outside-timeout':
                    rows[-1]['replays']['saved']['status'] = 'timeout'
                if label == 'new-limit':
                    rows[0]['replays']['linked']['status'] = 'unsupported'
                if label == 'no-proof':
                    rows[0]['replays']['saved']['checks'] = 0
                if label == 'source-rejected':
                    rows[-1]['compiler_check'] = dict(exit=1)
                if label == 'unchecked':
                    del rows[0]['compiler_check']
                if label == 'invalid-interface':
                    for row in rows[0]['replays'].values():
                        row['interfaces'] = 'missing'
                with self.assertRaises(ValueError):
                    check.audit(data, 'local')

    def test_failed_source_checks_stop_before_replay_and_keep_diagnostic(self):
        from contextlib import nullcontext
        from subprocess import CompletedProcess
        with TemporaryDirectory() as td:
            path = Path(td)/'partial.json'
            error = CompletedProcess([], 1, '', 'invalid field')
            with patch.object(check.platform, 'system', return_value='Darwin'), \
                    patch.object(check.verifier, 'kernel', return_value=nullcontext((None, None))), \
                    patch.object(check.subprocess, 'run', return_value=error) as run, \
                    patch.object(check.matrix, 'one') as one:
                with self.assertRaisesRegex(ValueError, 'input no longer checks'):
                    check.run(path)
            self.assertEqual(run.call_args.args[0][:2], [check.COMPILER, 'check'])
            self.assertEqual(run.call_args.args[0][3:], ['-thread-count:1'])
            one.assert_not_called()
            row = gate.load(path)['cases'][0]
            self.assertEqual(row['compiler_check']['stderr'], 'invalid field')
            self.assertEqual(row['replays'], {})
            with self.assertRaisesRegex(ValueError, 'already exists'):
                check.run(path)
            self.assertEqual(gate.load(path)['cases'], [row])

    def test_saved_must_agree_and_both_need_evidence(self):
        case = PANEL['combined']
        for which in (('saved',), tuple(check.MODES)):
            for change in ('source', 'families', 'roles', 'layout', 'binder', 'dispatch',
                           'clock', 'provider', 'proof', 'external', 'certificate'):
                with self.subTest(change=change, modes=which):
                    rows = {m: sample(case, m) for m in check.MODES}
                    for mode in which:
                        row = rows[mode]
                        file = row['files']['main.thor']
                        counts = row['resolution']['files']['main.thor']
                        if change == 'source':
                            file['source'] = '0'*64
                        if change in ('families', 'roles'):
                            for f in row['files'].values():
                                f[change] = []
                        if change == 'layout':
                            counts['initializers'] = 0
                        if change == 'binder':
                            counts['iteration_binders'] = 0
                        if change == 'dispatch':
                            for c in row['resolution']['files'].values():
                                c['calls'] = 0
                        if change == 'clock':
                            row['bindings'].clear()
                        if change == 'provider':
                            row['bindings']['core:fmt::println']['package'] = 'other'
                        if change == 'proof':
                            row['theorem'] = 'ThorLink.project'
                        if change == 'external':
                            row['resolution']['external'] = []
                        if change == 'certificate' and mode == 'saved':
                            row['certificate']['steps'] = 0
                    with self.assertRaises(ValueError):
                        check.check_case(case, rows)
        for field in ('ledger', 'target'):
            rows = {m: sample(case, m) for m in check.MODES}
            rows['saved']['files']['main.thor'][field] = '0'*64
            with self.assertRaisesRegex(ValueError, 'saved files'):
                check.check_case(case, rows)

    def test_release_reads_the_fixed_report(self):
        with TemporaryDirectory() as td:
            root = Path(td)
            (root/'coverage').mkdir()
            job = test_tiers.Run(test_tiers.arguments(['release']), root)
            job.summary['compiler'] = 'local'
            path = root/'coverage'/'independent.json'
            data = packet()
            gate.save(path, data)
            with patch.object(job, 'command') as command, patch.object(job, 'log'):
                job.independent_checks()
                self.assertEqual(command.call_args.args[-3:], ('verification.practical.independent','run',path))
                self.assertEqual(job.summary.pop('independent')['rejected'], 30)
                data['cases'].pop()
                gate.save(path, data)
                with self.assertRaises(ValueError):
                    job.independent_checks()
                self.assertNotIn('independent', job.summary)

    def test_archived_transition_is_exact_and_never_changes_the_live_plan(self):
        source = validate.HERE/'generation.json'
        archive = gate.load(source)
        old = deepcopy(archive)
        historical = validate.archived_generation(archive, gate.digest(source.read_bytes()))
        self.assertEqual(archive, old)
        self.assertEqual(historical['failures'], [])
        with self.assertRaisesRegex(ValueError, 'different seed schedule'):
            validate.campaign.summarize(archive)
        with self.assertRaisesRegex(ValueError, 'unreviewed archived'):
            validate.archived_generation(archive, 'wrong')
        for key in ('runner', 'groups', 'configuration', 'version', 'generator'):
            with self.subTest(key=key):
                altered = deepcopy(archive)
                altered['plan'][key] = None
                with self.assertRaisesRegex(ValueError, 'unreviewed archived'):
                    validate.archived_generation(altered, validate.ARCHIVE)
