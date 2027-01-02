"""Reader diagnostics, paired type witnesses, and release evidence for Stage 4."""
from collections import Counter
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import unittest
from unittest.mock import patch

from tests import test_translation_resolution as resolution
from tools import test_tiers, translation_gate as gate, translation_pair as pair
from tools.translation_certificate import Stream
from tools.translation_dispatch import Argument, Parameter, Signature, closed, unify
from tools.translation_flow import Reader as FlowReader, canon, literal_table
from tools.translation_identity import LengthExpr, fields, primitive, shape
from tools.translation_sites import Mismatch, Outside
from verification.practical import independent as check, validate
from verification.practical.independent_cases import AREAS
from verification.practical.indexing_cases import CASES, CORE, EXTRA, SURVEY, fixture, index_sites

PANEL = {case.name: case for case in CASES}
HISTORICAL = {fixture(key): row['families'] for key, row in SURVEY.items() if row['status'] == 'verified'}


class Model(unittest.TestCase):
    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_extent_and_short_circuit_reductions(self):
        with check.verifier.kernel(check.verifier.PROJECT_MODELS) as (lean, script):
            lean('tests/translation_read_paths.lean')
            # A typed initializer cannot use the #run size until the
            # closed phase expression has been checked. Prove that the
            # re-read still measures it on both paths.
            case = PANEL['symbol-folded-read']
            initialized = replace(case, body=case.body.replace('r : Row', 'r := Row{11,19}'),
                                  families=case.families+' aggregate-literal')
            with TemporaryDirectory() as tmp:
                app = Path(tmp).resolve()/'app'
                app.mkdir()
                (app/'main.thor').write_text(initialized.sources()['main.thor'])
                session = check.matrix.Replay((lean, script))
                rows = {mode: check.observation(check.matrix.one(
                    session, check.COMPILER, app, 'normal', certificates=mode == 'saved'))
                    for mode in check.MODES}
                check.check_case(initialized, rows)
                # Probe the exact library pin separately from the visible
                # source-level subtraction and type predicate.
                raw = check.project.collect(check.COMPILER, app, check.verifier.Unit).pairs['main.thor'][-1]
                terms = [w.text for w in canon(raw, True)]
                self.assertEqual(terms.count('<struct-sub-library>'), 1)
                for before, after in (('return ((a) - (b))', 'return ((a) + (b))'),
                                      ('type_has_shared_fields', 'type_has_field'),
                                      ('#panic(Site)', '#panic("changed")')):
                    self.assertIn(before, raw)
                    changed = raw.replace(before, after)
                    with self.subTest(change=before), self.assertRaisesRegex(Outside, 'subtraction'):
                        canon(changed, True)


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

    def test_source_locations_do_not_borrow_target_or_invalid_offsets(self):
        from tools.translation_project import located
        raw = '🌊x'
        self.assertEqual(located('a.thor', raw, Outside('source byte 4, unsupported')),
                         'a.thor(1:2) unsupported')
        for reason in ('target byte 4, failed', 'source byte 1, continuation', 'source byte 8, past',
                       'expected byte 2', 'unknown name: source byte 0, x'):
            with self.subTest(reason=reason):
                self.assertEqual(located('a.thor', raw, Outside(reason)), 'a.thor '+reason)

    def test_mismatch_requires_an_unambiguous_source_group(self):
        from tools.program_accounting import Word, ledger, TokenMismatch
        from tools.translation_flow import Plan
        from tools.translation_project import mismatch_site
        # Identical locals in different procedures must never be confused.
        tokens = ['v', ':', '[', 'N', '+', '1', ']', 'int', ';']
        group = 'statement '+'\t'.join(tokens)+'\n'
        src = 'ACCOUNT source kept '+group
        dst = 'ACCOUNT target kept '+group
        words = [Word(tok, i, i+1) for i, tok in enumerate(tokens*2)]
        altered = [*words[:5], Word('2', 5, 6), *words[6:9]]
        with self.assertRaises(TokenMismatch) as mismatch:
            ledger(dst, 'target', altered)
        nodes = [{'kind':'ArrayType', 'roles':{'len':[3, 6]}}]
        info = (None, '', {'nodes':nodes}, '')
        plan = Plan('', words[:9], altered, set())
        self.assertEqual(mismatch_site(plan, src+dst, info, mismatch.exception), ('array length', [3, 6]))
        repeated = replace(plan, source=words)
        self.assertIsNone(mismatch_site(repeated, src+src+dst, info, mismatch.exception))

    def test_invalid_generic_read_reports_chosen_call_and_its_definition(self):
        files = {'a.thor': 'package main\nmain :: proc(){a: [2]int; b: [2]Pair; '
                           '_ = pick(a,1); _ = pick(b,1)}\n',
                 'z.thor': 'package main\nPair :: struct {a,b:int}\n'
                           'pick :: proc(a: [$N]$T,i:int)->T{return a[i]}\n'}
        before, after = self.units(files), self.units(files)
        with self.assertRaises(Outside) as error:
            pair.judgment(before['a.thor'].work, after['a.thor'].work, 'arm64',
                          families={'z.thor': ['symbolic-length', 'instance-read', 'read-path']})
        detail = str(error.exception)
        self.assertIn('scalar generic read instance', detail)
        for path, line, expr in [('a.thor',2,'pick(b'), ('z.thor',3,'a[i]')]:
            col = files[path].splitlines()[line-1].index(expr)+1
            self.assertIn(f'{path}({line}:{col})', detail)

    def test_extent_expressions_use_only_resolved_length_bindings(self):
        n, m = LengthExpr('lookup', 'N'), LengthExpr('lookup', 'M')
        one = LengthExpr('number', 1)
        elem = primitive('int', 8)
        expr = LengthExpr('mul', LengthExpr('add', n, one), m)
        ty = shape('computed', expr, elem)
        for env in ({}, {'N': shape('ordinal', 2)}, {'M': shape('ordinal', 0)}):
            partial = ty.subst(env)
            self.assertFalse(closed(partial))
            with self.assertRaisesRegex(Outside, 'closed type'):
                partial.layout(8)
        for bad in (shape('ordinal', -1), shape('ordinal', 1 << 63), elem, shape('fixed', 3, elem)):
            with self.subTest(bad=bad), self.assertRaisesRegex(Outside, 'natural array length'):
                ty.subst({'N': bad, 'M': shape('ordinal', 0)})
        for a in (0, 1, 2, 17):
            for b in (0, 2, 5):
                env = {'N': shape('ordinal', a), 'M': shape('ordinal', b), 'other': elem}
                actual = ty.subst(env)
                self.assertEqual(actual, shape('fixed', (a+1)*b, elem))
                self.assertEqual(actual.layout(8), ((a+1)*b*8, 8))
        for op in (LengthExpr('sub', n, one), LengthExpr('neg', one),
                   LengthExpr('add', n, LengthExpr('number', 1 << 63))):
            with self.subTest(op=op), self.assertRaisesRegex(Outside, 'natural array length'):
                shape('computed', op, elem).subst({'N': shape('ordinal', 0)})
        for invalid in (-1, 1 << 63, 1 << 60):
            with self.assertRaises(Outside):
                shape('fixed', invalid, elem).layout(8)

    def test_dependent_length_cannot_infer_itself(self):
        t = shape('variable', 'T')
        ref = LengthExpr('lookup', 'N')
        dep = shape('computed', ref, t)
        supplier = shape('sized', 'N', t)
        result = fields([('', shape('computed', LengthExpr('add', ref, LengthExpr('number', 1)), t))])
        def sig(*params):
            return Signature('test', tuple(Parameter(k, p, None, False) for k, p in params), result)
        def arg(n, label=None):
            return Argument(label, shape('fixed', n, primitive('int', 8)))
        with self.assertRaisesRegex(Outside, 'unresolved generic'):
            sig(('ref', dep)).specialize([arg(2)])
        signature = sig(('input', supplier), ('ref', dep))
        # A named reference can arrive before the actual that binds N.
        for n in (2, 3, 0, 2):
            (actual, route), _ = signature.specialize([arg(n, 'ref'), arg(n, 'input')])
            self.assertEqual(route, ((1,), (0,)))
            self.assertEqual(list(actual.results.fields())[0][1].args[0], n+1)
        (_, route), _ = signature.specialize([arg(2), arg(3)])
        self.assertIsNone(route)

    def test_array_length_constants_respect_scope_and_grouping(self):
        def read(decl, expr):
            text = f'package main\nN :: 9\nmain :: proc(){{{decl}; a: [{expr}]int; _ = a}}\n'
            unit, side = self.side(text)
            (_, _, ty), = side.array_lengths(unit)
            return ty.subst({}).args[0]
        for expr, expected in (('N+1', 3), ('K+2*3', 8), ('(K+2)*3', 12),
                               ('1_0-K-1', 7), ('10-(K-1)', 9), ('-K+ +2', 0)):
            with self.subTest(expr=expr):
                actual = read('N :: 2; K :: N', expr)
                self.assertEqual(actual, expected)
        # Multiplication by zero does not turn a runtime binding into a constant.
        for decl in ('N := 2', 'N :> 2'):
            with self.subTest(decl=decl), self.assertRaisesRegex(Outside, 'constant'):
                read(decl, '0*N')

    def test_extent_instances_include_the_result_and_every_local(self):
        for case in (c for c in CASES if c.lengths):
            with self.subTest(name=case.name):
                raw = case.sources()['main.thor']
                # The paired reader reconstructs phase calls from the
                # emitted type witness, with the folded value checked in Lean.
                sizes = None
                if 'phase' in case.families.split():
                    raw = raw.replace('#run ', '').replace('#runtime ', '')
                    sizes = {'.::Count': 2}
                left, right = self.unit(raw), self.unit(raw)
                records, _, goals = pair.judgment(left.work, right.work, 'arm64', sizes=sizes,
                                                  families={left.path: case.families.split()})
                self.assertEqual(records[left.path]['extent_instances'], [list(v) for v in case.lengths])
                self.assertTrue(any('ThorDispatch.Instance.env' in g for g in goals))

        # Read the caller first. Neither the order of files nor an unrelated
        # package constant may determine a generic local's length.
        files = {'a.thor': 'package main\nN :: 9\nmain :: proc(){a: [2]int; _ = count(a)}\n',
                 'z.thor': 'package main\ncount :: proc(a: [$N]$T) -> int {b: [N+1]T; return len(b)}\n'}
        a, b = self.units(files), self.units(files)
        records, _, _ = pair.judgment(a['a.thor'].work, b['a.thor'].work, 'arm64',
                                       families={'z.thor': ['computed-length', 'symbolic-length']})
        self.assertEqual(records['a.thor']['extent_instances'], [[2,3]])

    def test_specialized_read_binds_each_site_and_each_call(self):
        for case in (c for c in CASES if c.reads and 'phase' not in c.families):
            raw = case.sources()['main.thor']
            a, b = self.unit(raw), self.unit(raw)
            with self.subTest(case=case.name):
                report, _, goals = pair.judgment(a.work, b.work, 'arm64',
                                                  families={a.path: case.families.split()})
                self.assertEqual(report[a.path]['read_instances'],
                                 [[list(x) for x in call] for call in case.reads])
                self.assertTrue(any('ThorDispatch.Instance.env' in g and '.variable' in g for g in goals))

        # A caller can precede the generic declaration and a package constant
        # can have the same spelling as the callee's extent binder.
        files = {'a.thor': 'package main\nN :: 9\nmain :: proc(){a: [2]int; b: [3]bool; '
                           '_ = pick(a,1); _ = pick(b,-1)}\n',
                 'z.thor': 'package main\npick :: proc(a: [$N]$T,i:int)->T{return a[i]}\n'}
        a, b = self.units(files), self.units(files)
        report, _, _ = pair.judgment(a['a.thor'].work, b['a.thor'].work, 'arm64',
                                     families={'z.thor': ['instance-read','read-path','symbolic-length']})
        self.assertEqual(report['a.thor']['read_instances'], [[[2,'int']], [[3,'bool']]])
        self.assertNotIn('read_instances', report['z.thor'])

    def test_generic_read_requires_the_actual_receiver_and_a_closed_scalar_call(self):
        case = PANEL['symbol-columns']
        raw = case.sources()['main.thor'].replace('[3]int{2,4,6}', '[2]int{2,4}')
        for before, after in (('b[M-1]', 'a[M-1]'), ('b[M-1]', 'b[N-1]'),
                              ('pick(a,b)', 'pick(b,a)')):
            with self.subTest(change=after):
                a, b = self.unit(raw), self.unit(raw.replace(before, after))
                with self.assertRaises(Mismatch):
                    pair.judgment(a.work, b.work, 'arm64', families={a.path: case.families.split()})
        for source, why in ((PANEL['symbol-record'].sources()['main.thor'], 'scalar generic read'),
                            (raw.split('main ::')[0]+'main :: proc() {}\n', 'selected instance')):
            a, b = self.unit(source), self.unit(source)
            with self.subTest(why=why), self.assertRaisesRegex(Outside, why):
                pair.judgment(a.work, b.work, 'arm64', families={a.path: case.families.split()})

    def test_computed_constant_chains_and_cycles(self):
        def resolve(decl):
            unit, side = self.side(f'package main\n{decl}\nmain :: proc(){{a: [Size]int}}\n')
            (_, _, ty), = side.array_lengths(unit)
            return ty.subst({}).args[0]
        for defs, size in (('Base :: 1; Width :: (Base+1)*3; Size :: Width-2', 4),
                           ('Base :: 1; Width :: Base+1; Size :: Width', 2),
                           ('Base :: -1; Size :: Base+3', 2),
                           ('Base :: 2; Size :: (Base-2)*5', 0)):
            with self.subTest(defs=defs):
                self.assertEqual(resolve(defs), size)
        for defs in ('Base :: Size; Size :: Base+1', 'Size :: 1+Size',
                     'Base :: 1; Size :: Base-3', 'Base := 2; Size :: Base+1',
                     'Base :: 2; Size :: Base/2', 'Base :: 2; Size :: Base*9223372036854775807'):
            with self.subTest(defs=defs), self.assertRaises(Outside):
                resolve(defs)

    def test_unchecked_phase_values_never_supply_an_initializer_layout(self):
        raw = PANEL['symbol-folded-read'].sources()['main.thor'].replace('r : Row', 'r := Row{1,2}')
        unit, side = self.side(raw)
        with self.assertRaisesRegex(Outside, 'checked #run'):
            list(side.initializers(unit))
        # This is the projected expression, still requiring the exact
        # package binding. A same-spelled symbol elsewhere is insufficient.
        projected = raw.replace('#run ', '').replace('#runtime ', '')
        for sizes in (None, {'elsewhere::Count': 2}, {'.::Count': -1},
                      {'.::Count': True}, {'.::Count': 1 << 63}):
            a, b = self.unit(projected), self.unit(projected)
            with self.subTest(sizes=sizes), self.assertRaises(Outside):
                pair.judgment(a.work, b.work, 'arm64', sizes=sizes,
                              families={a.path: ['aggregate-literal', 'symbolic-length', 'instance-read']})

    def test_extent_helper_reads_both_arms(self):
        args = '__access_1_4 ( a , i , type_of ( __sequence . element ( a ) ) )'.split()
        inner = '( __capture_1 )'
        body = ('__access_1_bound_0 := ( __struct_generic_sub ( Len , '+inner+
                ' , "site" ) when guard else Len - '+inner+' ) ;')
        def decode(raw):
            return pair.path_operands(args, {args[0]: ('path-helper', raw.split())})
        self.assertEqual(decode(body), ['a', '[', 'Len', '-', 'i', ']'])
        for before, after in (('else Len', 'else M'), ('Len -', 'Len +'), ('guard else', 'guard'),
                              (' , '+inner, ' , 1'), ('"site" ) when', '"site" ) else'),
                              ('- '+inner, '- ( __capture_0 )')):
            with self.subTest(after=after), self.assertRaises(Outside):
                decode(body.replace(before, after))

    def test_extent_mismatches_fail_even_if_a_sample_length_coincides(self):
        for name, before, after in (
            ('extent-expression', 'N+1', '1+N'), ('extent-expression', 'N+1', '3'),
            ('extent-expression', 'b: [N+1]', 'b: [N+2]'),
            ('extent-instances', '(N+1)*2-1', 'N+1*2-1'),
            ('extent-constant', 'N :: 2', 'N :: 3'), ('extent-literal', '1+2', '3'),
            ('extent-two-binders', 'M+2*N', 'N+2*M'), ('extent-body', 'N-2', '0'),
        ):
            case = PANEL[name]
            src = case.sources()['main.thor']
            self.assertIn(before, src)
            a, b = self.unit(src), self.unit(src.replace(before, after))
            with self.subTest(name=name, after=after), self.assertRaises(Mismatch):
                pair.judgment(a.work, b.work, 'arm64', families={a.path: case.families.split()})

    def test_no_layout_for_invalid_lengths_including_generic_locals(self):
        case = PANEL['extent-body']
        for expr in ('N-3', '-N', 'N*9223372036854775807', 'N*1152921504606846976',
                     'N/2', 'true', 'a', 'T', 'len(a)'):
            raw = case.sources()['main.thor'].replace('N-2', expr)
            a, b = self.unit(raw), self.unit(raw)
            with self.subTest(expr=expr), self.assertRaises(Outside):
                pair.judgment(a.work, b.work, 'arm64', families={a.path: case.families.split()})

    def test_native_extents_are_specialized_per_call(self):
        from verification.practical import composition_run
        src = '''package main
import "core:fmt"
grow :: proc(a: [$N]$T) -> [N+1]T {b: [N+1]T; return b}
twice :: proc(a: [$N]$T) -> int {b: [(N+1)*2-1]T; return len(b)}
join :: proc(a: [$N]$T, b: [$M]T) -> [M+2*N]T {c: [M+2*N]T; return c}
main :: proc() {
    zero: [0]int
    a := [2]int{1,2}
    b := [3]int{3,4,5}
    flags := [3]bool{true,false,true}
    x := grow(a)
    y := grow(flags)
    fmt.println(len(grow(zero)), len(x), len(y), len(grow(x)))
    fmt.println(size_of(x), size_of(y), twice(a), twice(flags), twice(zero))
    fmt.println(len(join(a,b)), len(join(b,a)), len(join(zero,b)))
}
'''
        for profile in ('checked', 'no-assert', 'unchecked'):
            with self.subTest(profile=profile):
                composition_run.run_one(src, profile, ['1 3 4 4', '24 4 5 7 1', '7 8 3'], None, check.COMPILER)

    def test_bad_lengths_require_rejection_at_the_original_site(self):
        import subprocess
        from verification.practical import composition_run
        args = 'a := [2]int{1,2}\nv := [3]int{1,2,3}\n_ = grow(a,v)'
        for decl, body, message, line, column in (
            ('grow :: proc(a: [$N]$T, v: [N]T) -> int {return len(v)}', args,
             "of type '[3]int' to '[2]int'", 6, 16),
            ('grow :: proc(a: [$N]$T) -> int {b: [N-3]T; return len(b)}',
             'a := [2]int{1,2}\n_ = grow(a)', 'Invalid negative array count', 2, 37),
            ('grow :: proc(a: [$N]$T, v: [N+1]T) -> [N+1]T {b: [N+1]T; return b}', args,
             "'N' is not an expression", 2, 29),
            ('', 'n := 2\na: [n+1]int\n_ = a', 'Array count must be a constant integer', 5, 9),
            ('', 'a: [1-2]int\n_ = a', 'Invalid negative array count', 4, 9),
        ):
            src = 'package main\n' + decl + '\nmain :: proc() {\n    ' + body.replace('\n','\n    ') + '\n}\n'
            site = dict(message=message, line=line, column=column, code=None)
            # Use build for all three modes. The check command has no -o flag.
            for profile in composition_run.PROFILES:
                with self.subTest(message=message, profile=profile), TemporaryDirectory() as tmp:
                    root = Path(tmp).resolve()
                    source, exe = root/'main.thor', root/('observe'+composition_run.EXE_SUFFIX)
                    source.write_text(src)
                    result = subprocess.run(
                        [check.COMPILER, 'build', source, '-json-errors', '-thread-count:1',
                         *composition_run.FLAGS[profile], '-out:'+str(exe)],
                        cwd=root, capture_output=True, text=True, timeout=180)
                    self.assertEqual(result.returncode, 1, result.stderr[:500])
                    composition_run.check_diagnostic(result, source, site)
                    self.assertFalse(exe.exists())
            a, b = self.unit(src), self.unit(src)
            with self.subTest(message=message), self.assertRaises(Outside):
                pair.judgment(a.work, b.work, 'arm64', families={a.path: ['computed-length']})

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
            'dynamic': ('', 'a: [dynamic]int; b: [dynamic; 8]int; _ = a; _ = b', set()),
            'digit-separator': ('', 'a: [1_0+2]int; _ = a', {'computed-length'}),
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

    def test_nested_projection_uses_runtime_row_for_each_capture_mode(self):
        def call(label, capture, base):
            return [label, '(', *capture, ',', 'type_of', '(', '__sequence', '.', 'element',
                    '(', *base, ')', ')', ')']

        def helper(name):
            return 'path-helper', ['__access_7_bound_0', ':=', name, '(', ')', ';']

        for by_ref in (False, True):
            capture = ['&', '(', 'a', ')'] if by_ref else ['a']
            row = call('__access_7_12_query', capture, ['a'])
            outer = call('__access_7_18', capture, row)
            helpers = {'__access_7_12_query': helper('never'),
                       '__access_7_12': helper('unused' if by_ref else 'first'),
                       '__access_7_18': helper('last')}
            if by_ref:
                helpers['__address_7_12'] = helper('first')
            incomplete = helpers.copy()
            del incomplete['__address_7_12' if by_ref else '__access_7_12']
            with self.subTest(by_ref=by_ref), self.assertRaises(Outside):
                pair.path_operands(outer, incomplete)
            actual = pair.path_operands(outer, helpers)
            self.assertEqual(actual, ['a', '[', 'first', '(', ')', ']', '[', 'last', '(', ')', ']'])
            self.assertFalse(helpers)

    def test_indexed_exit_needs_the_exact_return_span(self):
        for dst, operand in ((False, 'a[first()][last()]'), (True, 'get(a, type_of(a))')):
            code = 'return '+operand
            words = canon(code+';', dst)
            parts = [dict(role='value-read', tokens=[0, len(words)])]
            stream = Stream(words, parts, dst)
            node = dict(kind='Return', start=0, end=len(code), lists={'values': [1]})
            actual = stream.site(node, 'test')
            self.assertEqual(actual, (False, '(.mk .indexedReturn 0 1)'))
            for edit in (dict(end=len(code)-1), dict(end=len(code)+1), dict(start=7),
                         dict(implicit_return=True), dict(lists={'values': []})):
                with self.subTest(dst=dst, edit=edit), self.assertRaisesRegex(Mismatch, 'indexed return'):
                    stream.site(dict(node, **edit), 'test')
            statement = '_ = '+operand
            other = canon(statement+';', dst)
            discarded = Stream(other, [dict(role='value-read', tokens=[0, len(other)])], dst)
            with self.assertRaisesRegex(Mismatch, 'indexed return'):
                discarded.site(dict(node, end=len(statement)), 'test')

    def test_store_recovery_checks_each_capture_and_preserves_grouping(self):
        slots = [('a', True), ('i', True), ('j', False)]
        i = ['(', '__capture_1', '^', ')']
        j = ['(', '__capture_2', ')']
        for code, result in (
            (i + ['+'] + j, 'i + j'),
            (i + ['+'] + i, 'i + i'),
            (['-', '('] + i + ['+'] + j + [')', '*', '2'], '- ( i + j ) * 2'),
            (['1', '+'] + i + ['*', '2', '-', '1'], '1 + i * 2 - 1'),
            (['K', '-'] + i + ['.', 'n'], 'K - i . n'),
            (['pick', '('] + j + ['-', '1', ')', '+', 'zero', '(', ')'], 'pick ( j - 1 ) + zero ( )'),
        ):
            with self.subTest(result=result):
                actual = pair.stored_index(code, slots, {'K'})
                self.assertEqual(actual, result.split())
        for bad in ([], i + ['+'], i + ['+', 'j'], i + ['+', '__capture_2'],
                    i + ['+', '(', '__capture_2', '^', ')'], i + ['+', '(', '__capture_1', ')'],
                    i + ['+', '(', '__capture_3', ')'], i + ['+', '(', '__capture_01', '^', ')'],
                    i + j, i + ['*', '*', '1'], ['(', *i, '+', *j], ['K'], [';'], ['pick', '(', '1', ',', '2', ')']):
            with self.subTest(bad=bad), self.assertRaises(Outside):
                pair.stored_index(bad, slots)

    def test_subscript_binding_power_and_constant_scope(self):
        def read(expr, decl='i,j := 1,0', package=''):
            u, side = self.side('package main\n' + package + 'main :: proc(){a := [1,2,3]; ' +
                                decl + '; if a[' + expr + '] == 2 do return}\n')
            index = min((i for i, k in enumerate(u.kinds) if k == 'Index'), key=lambda i: u.ns[i]['start'])
            side.calls.infer(u, index)
            return side, u, u.role(index, 'index')

        for expr, decl, outer, answer in (
            ('K-2', 'K :: 1', '', -1), ('K', 'K :: 2', 'K :: 1\n', 2),
            ('K', 'K := 1', 'K :: 1\n', None), ('K', 'K :> 1', '', None),
            ('K*0', 'K := 1', '', None), ('-(K+1)', 'K :: 1', '', -2),
            ('1+2*3', 'K :: 1', '', 7), ('(1+2)*3', 'K :: 1', '', 9),
            ('2-2-1', 'K :: 1', '', -1), ('2-(2-1)', 'K :: 1', '', 1),
        ):
            with self.subTest(expr=expr, decl=decl):
                _, value = FlowReader.index_term(*read(expr, decl, outer), set())
                self.assertEqual(value, answer)

        # Corrupt only the parser's operator. The right subtree would
        # need explicit grouping at the new binding power.
        side, unit, bound = read('i+j*2')
        unit.ns[bound]['op'] = '*'
        with self.assertRaisesRegex(Mismatch, 'precedence'):
            FlowReader.index_term(side, unit, bound, set())
        for expr in ('i/2', 'i%2', 'a[i]'):
            with self.subTest(expr=expr), self.assertRaises(Outside):
                FlowReader.index_term(*read(expr), set())
        with self.assertRaisesRegex(Outside, 'checked integer'):
            read('i', 'i: uint = 1')

    def test_typed_bounds_compare_trees_and_bindings(self):
        def compare(before, after, initial='i,j := 1,0', target=None):
            def unit(decl, text):
                return self.unit('package main\nmain :: proc() {a := [1,2,3]; ' + decl +
                                 '; if ' + text + ' == 2 do return}\n')
            first = unit(initial, before)
            second = unit(target or initial, after)
            return pair.judgment(first.work, second.work, 'arm64',
                                 families={first.path: {'read-path', 'index-arithmetic'}})

        for x in ('i+j*2', '(i+j)*2', 'i+i', 'i-(j-1)', '-(i-j)', '1+i', '(i)', 'i+ -j'):
            with self.subTest(x=x):
                data = compare('a['+x+']', 'a['+x+']')
                self.assertEqual(data[0]['main.thor']['indices'], 1)
        for before, after in (('i+j', 'i-j'), ('i+j', 'j+i'), ('i+i', 'i+j'),
                              ('i*2-1', 'i*(2-1)'), ('(i+j)*2', 'i+j*2'),
                              ('i-(j-1)', 'i-j-1'), ('-i+j', '-(i+j)'), ('i-i', '0')):
            with self.subTest(before=before, after=after), self.assertRaises(Mismatch):
                compare('a['+before+']', 'a['+after+']')

        # The destination legitimately drops negative constant references.
        # All of them must still resolve to the same declarations and values.
        for init, expr in (('K :: -1', 'K'), ('K :: 1', '-K'), ('K :: 1', 'K-2'),
                           ('K :: 1', 'K-K-1'), ('K :: 1; L :: 2', 'K-L')):
            with self.subTest(init=init, expr=expr):
                data = compare('a['+expr+']', '(a)[2]', init)
                self.assertEqual(data[0]['main.thor']['indices'], 1)
        for src, dst, expr, value in (
            ('K :: 1', 'K :: 2', 'K-2', '2'), ('K :: -1', 'K := -1', 'K', '2'),
            ('K :: 1', 'K :: 1', 'K-2', '0'), ('K := -1', 'K := -1', 'K', '2'),
            ('K :: 1', 'K :: 1', 'K', '1'), ('K :: -4', 'K :: -4', 'K', '2'),
        ):
            with self.subTest(src=src, dst=dst, expr=expr, value=value), self.assertRaises(Mismatch):
                compare('a['+expr+']', '(a)['+value+']', src, dst)

    def test_address_and_section_projection_requires_exact_witnesses(self):
        # The ledger checks generated helper bodies. The paired reader must
        # also reconstruct the correct place and distinguish omitted bounds.
        address = ('( __address_4_10 ( & ( a ) , & ( i ) , ^ type_of ( __sequence . element '
                   '( a ) ) ) ) ^')
        section = '__access_4_10 ( & ( a ) , & ( i ) , type_of ( __default_value ( ( a ) [ : 0 ] ) ) )'
        lo = '__access_4_bound_0 := ( __capture_1 ^ ) ;'
        hi = '__access_4_bound_1 := - 1 ;'

        def decode(text, body):
            key = '__address_4_10' if '__address' in text else '__access_4_10'
            table = {key: ('path-helper', body.split())}
            result = pair.path_operands(text.split(), table)
            self.assertFalse(table)
            return result

        for call, body, expected in ((address, lo, 'a [ i ]'), (section, lo, 'a [ i : ]'),
                                     (section, hi, 'a [ : - 1 ]'), (section, lo+' '+hi, 'a [ i : - 1 ]')):
            recovered = decode(call, body)
            self.assertEqual(recovered, expected.split())
        for call, body in ((address[:-2], lo), (address.replace('^ type_of', 'type_of'), lo),
                           (address.replace('& ( a )', 'a'), lo), (address.replace('( a ) )', '( b ) )'), lo),
                           (section.replace(': 0', ': 1'), lo), (section.replace('( a ) [', '( b ) ['), hi),
                           (section, ''), (section, hi+' '+lo), (section, lo+' '+lo),
                           (section, hi.replace('_1', '_2')), (section, lo.replace('capture_1', 'capture_3'))):
            with self.subTest(call=call, body=body), self.assertRaises(Outside):
                decode(call, body)

    def test_nested_folds_use_the_inner_length_and_preserve_enclosing_syntax(self):
        def compare(lhs, rhs):
            prefix = 'package main\nmain :: proc() { a := [1,2,3]; keys := [1,0]; i := 0; _ = '
            first = self.unit(prefix+lhs+' }\n')
            second = self.unit(prefix+rhs+' }\n')
            flags = {'read-path', 'nested-bound'}
            if ':' in lhs:
                flags.add('indexed-slice')
            return pair.judgment(first.work, second.work, 'arm64', families={first.path: flags})

        for outer in ('a[{}+i]', 'a[{}+i:]'):
            before = outer.format('keys[-1]')
            after = outer.format('(keys)[1]')
            result = compare(before, after)
            self.assertEqual(result[0]['main.thor']['indices'], 1 if ':' in outer else 2)
            for changed in (after.replace('[1]', '[2]'), after.replace('+i', '-i'),
                            after.replace('+i', '+(i)'), after.replace('(keys)', '(a)'),
                            outer.format('(keys)[0]')):
                with self.subTest(before=before, changed=changed), self.assertRaises(Mismatch):
                    compare(before, changed)

    def test_range_store_keeps_native_index_and_local_of_same_name_uses_helper(self):
        for with_local in (False, True):
            path = self.root/str(with_local)
            path.mkdir()
            local = 'i := -1\na[i] += 1\n' if with_local else ''
            (path/'main.thor').write_text('package main\nmain :: proc() {\na := [1,2,3]\n'
                                          'for i in 0..<3 { a[i] = i }\n'+local+'}\n')
            bundle = check.project.collect(check.COMPILER, path, check.verifier.Unit)
            actual = bundle.plans['main.thor'].families
            self.assertIn('iteration', actual)
            self.assertEqual('indexed-write' in actual, with_local)

    def test_combined_operation_witnesses(self):
        def compare(case, changed=None):
            raw = case.sources()['main.thor']
            source = self.unit(raw)
            target = self.unit(raw if changed is None else raw.replace(*changed))
            return pair.judgment(source.work, target.work, 'arm64',
                                 families={source.path: set(case.families.split())})[0][source.path]
        for case in (c for c in CASES if c.name.startswith('mix-')):
            with self.subTest(name=case.name):
                data = compare(case)
                if 'indexed-slice' in case.families:
                    self.assertEqual(data['sections'], 1)
                if 'indexed-write' in case.families:
                    self.assertEqual(data['indexed_stores'], 1)

        for name, before, after in (
            ('compound', '+=', '-='), ('place', '= 9', '= 8'), ('overlap', '7,8', '8,7'),
            ('read-write', '+=', '='), ('swap', '= a[j],a[i]', '= a[i],a[j]'),
            ('closed-nested', 'keys[-1]', 'keys[-2]'), ('nested-span', 'i+j', 'i-j'),
            ('nested-place', '+=', '-='), ('grid-store', '[i][j]', '[j][i]'), ('nested', '[i+j]', '[i-j]'),
            ('start', 'i+j:', ':i+j'), ('end', ':i+j', '0:i+j'), ('negative-span', '-2:-1', '-2:-2'),
            ('slice-entry', 'j+1', 'j-1'), ('slice-entry', '[-1]', '[-2]'),
            ('endpoint-calls', 'last()+1', 'last()-1'),
        ):
            with self.subTest(name=name, before=before), self.assertRaises(Mismatch):
                compare(PANEL['mix-'+name], (before, after))

    def test_nested_reads_and_slice_call_schedules(self):
        for expr, expected in (
                ('a[first():last()][first()]', ['first()', 'last()', '[:]', 'first()', '[]']),
                ('a[a[first()]+last()]', ['first()', '[]', 'last()', '[]']),
                ('a[:last()]', ['last()', '[:]']), ('a[first():]', ['first()', '[:]'])):
            raw = PANEL['mix-endpoint-calls'].sources()['main.thor'].replace('a[first():last()+1]', expr)
            unit, _ = self.side(raw)
            actual = pair.index_schedule(unit)
            with self.subTest(expr=expr):
                self.assertEqual(actual, expected)

    def test_index_schedules_follow_argument_completion_and_guard_edges(self):
        for case in (case for case in CASES if case.schedule):
            with self.subTest(case=case.name):
                unit, _ = self.side(case.sources()['main.thor'])
                actual = pair.index_schedule(unit)
                self.assertEqual(actual, list(case.schedule))
        # The two programs have the same names, calls, argument values and
        # types. Moving the right operand to a different gate still matters.
        for name, before, after in (
            ('order-guard', ' || ', ' && '),
            ('order-guard', ') && ', ') || '),
            ('order-loop', ' && ', ' || '),
            ('order-early-return', 'if a[first()] == 1 do return', '_ = a[first()]'),
        ):
            case = PANEL[name]
            src = case.sources()['main.thor']
            a, b = self.unit(src), self.unit(src.replace(before, after))
            with self.subTest(name=name, after=after), self.assertRaisesRegex(Mismatch, 'order or guard'):
                pair.judgment(a.work, b.work, 'arm64', families={a.path: case.families.split()})

    def test_only_resolved_type_witnesses_skip_bound_calls(self):
        declarations = 'visit :: proc()->int{return 1}\n'
        for builtin in ('size_of', 'type_of', 'align_of'):
            for local in (False, True):
                shadow = f'{builtin} :: proc(x:int)->int{{return x}}\n' if local else ''
                unit, _ = self.side('package main\n'+shadow+declarations+
                                    'main::proc(){a := [1,2]; _ = '+builtin+'(a[visit()]); _ = a[visit()]}\n')
                actual = pair.index_schedule(unit)
                with self.subTest(builtin=builtin, local=local):
                    self.assertEqual(actual, ['visit()', '[]'] * (2 if local else 1))

    def test_scalar_subscripts_runtime_grid(self):
        from verification.practical import composition_run
        # Generate only in-range accesses. The oracle uses explicit arithmetic,
        # independent of the parser, helper projection and proof model.
        table = [11, 17, 23, 31, 41, 43, 47, 59, 61, 67, 73, 79, 83]
        expressions = [
            ('i+j', lambda i,j: i+j), ('i+i', lambda i,j: i+i),
            ('i-j', lambda i,j: i-j), ('i*2-1', lambda i,j: i*2-1),
            ('1+i', lambda i,j: 1+i), ('(i)', lambda i,j: i),
            ('i+j*2', lambda i,j: i+j*2), ('(i+j)*2', lambda i,j: (i+j)*2),
            ('-(i+j)', lambda i,j: -(i+j)), ('i-(j-1)', lambda i,j: i-(j-1)),
            ('-i+j', lambda i,j: -i+j), ('+i* -j', lambda i,j: i*(-j)),
            ('K+i', lambda i,j: 1+i), ('i+pick(j)', lambda i,j: i+j),
            ('K-2', lambda i,j: -1), ('p.n+j', lambda i,j: i+j),
        ]
        source = """package main
import "core:fmt"
Cell :: struct {n:int}
pick :: proc(x:int) -> int {return x}
main :: proc() {
    a := [11,17,23,31,41,43,47,59,61,67,73,79,83]
    K :: 1
    for i in -2..<3 {
        p := Cell{i}
        for j in -2..<3 {
            fmt.println(""" + ', '.join('a['+expr+']' for expr,_ in expressions) + """)
        }
    }
    m := 9223372036854775807
    fmt.println(a[m*2+1])
}
"""
        expected = []
        for i in range(-2, 3):
            for j in range(-2, 3):
                indices = [value(i,j) for _,value in expressions]
                expected.append(' '.join(str(table[k]) for k in indices))
        # Wrapping signed native-int arithmetic yields -1.
        expected.append('83')
        for profile in ('checked', 'no-assert', 'unchecked'):
            with self.subTest(profile=profile):
                composition_run.run_one(source, profile, expected, None, check.COMPILER)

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
            (True, ('[?]int{1,2}', '[2]Point{{1,2},{3,4}}', 'Box(int){v=1}', '[1+2]int{1,2,3}',
                    '[N+1][(K-1)*2]int{}', '[N+ -1]int{}',
                    'Pair(int, bool){1,true}', 'Row{a=-2,b=1.5}', '[]string{"},", "{"}')),
            (False, ('Box(int,){1}', '[?][?]int{{1}}', 'T{1,x=2}', 'T{a=f()}', '[N+]int{}',
                     '[N 1]int{}', '[(N+1]int{}', '[N/2]int{}', '[f()]int{}', '[$N]int{}',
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
        types = [ty for _, ty in side.call_sites(unit)]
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
                               files={k: dict(calls=1, initializers=1, iteration_binders=1, indices=1,
                                              sections=1, indexed_stores=1,
                                              extents=max(map(len, case.lengths), default=1),
                                              index_schedule=list(case.schedule),
                                              read_instances=[[list(site) for site in call] for call in case.reads],
                                              extent_instances=[list(xs) for xs in case.lengths]) for k in inputs}),
               bindings={key: dict(package=key.partition('::')[0], status='trusted', contract='test')
                         for key in case.external.split()})
    if mode == 'saved':
        row['certificate'] = dict(steps=1, profile='checked', schema='thor-control-v1', sha256='e'*64)
    main = row['resolution']['files']['main.thor']
    main.update(index_sites(case))
    main['calls'] = max(1, sum(event.endswith('()') for event in case.schedule))
    families = row['files']['main.thor']['families']
    families.extend(f for f in HISTORICAL.get(case.name, []) if f not in families)
    return row


def packet():
    rows = [dict(name=c.name, areas=c.areas.split(), rules=c.rules.split(), inputs=check.digest_files(c),
                 compiler_check='accepted',
                 replays={m: sample(c, m) for m in check.MODES},
                 rejected={label: dict(change=gate.fingerprint([a, b]), claim='¬ ThorLink.Linked',
                                       original='c'*64, modified=gate.fingerprint([c.name, label]))
                           for label, a, b in c.changes})
            for c in CASES]
    return dict(schema=2, compiler='local', local_sites=check.local_sites(),
                plan=gate.fingerprint([vars(c) for c in CASES]),
                inventory=check.inventory(), cases=rows, coverage=check.coverage(rows))


class Evidence(unittest.TestCase):
    def test_joint_counts_require_one_successful_fixture(self):
        data = packet()
        totals = check.audit(data, 'local')
        self.assertEqual(totals, dict(verified=129, unsupported=4, rejected=184, rules=17,
                                      total_rules=94, rule_pairs=40, area_pairs=21,
                                      survey_verified=61, survey_total=64, local_pairs=44))
        coverage = data['coverage']
        self.assertEqual(set(coverage['areas']), set(AREAS))
        self.assertEqual(coverage['rules']['index-sequence'], dict(
            exercised=['computed-guard', 'short-circuit', 'loop-test', 'nested-field', 'switch-index', 'offset-flag',
                       'sum-index', 'index-product', 'index-group', 'index-repeat', 'index-constant',
                       'index-mixed', 'index-call-arg', 'index-discard', 'index-fold', 'index-named-fold',
                       'order-pair', 'order-repeat', 'order-argument', 'order-guard', 'order-trap',
                       'order-early-return', 'order-loop', 'order-value-base', 'order-mixed-base',
                       'mix-compound', 'mix-negative-store', 'mix-place', 'mix-read-write', 'mix-swap',
                       'mix-overlap', 'mix-grid-store', 'mix-nested', 'mix-slice-entry',
                       'mix-closed-nested', 'mix-nested-place', 'mix-nested-span',
                       'generic-body-read', 'symbol-last', 'symbol-offset', 'symbol-from-end', 'symbol-columns',
                       'symbol-elements', 'symbol-constant', 'symbol-type-expression', 'symbol-folded-read']
                      + [fixture(name) for name in (
                          '-1', '1+1', 'i', '-i', 'i+1', 'i-1', '-i+1', '(i)', '1+i', 'i+0+1', 'i+i', 'i-j',
                          'i*2', 'i+(j-1)', 'i+j*2', 'a[i]', 'pick()', 'pick()+i', 'i+pick()', 'pick()+pick()',
                          'pick(i)', 'read i', 'read i+j', 'discard i', 'write i', 'compound i+j', 'lazy i',
                          'lazy i+j', 'nested i', 'nested i+j', 'slice guard i', 'slice guard i+j', 'immutable index',
                          'immutable pair', 'field', 'body N-1', 'alias', 'comparison switch i', 'comparison switch i+j')],
            unsupported=['symbol-record', 'audit-switch-i', 'audit-switch-i+j', 'audit-unsigned']))
        self.assertEqual(coverage['rules']['names-scope']['unsupported'], ['symbol-record'])
        self.assertEqual(coverage['rules']['vet-verdict'], dict(exercised=[], unsupported=[]))
        self.assertNotIn('fn-tail + names-import', coverage['rule_pairs'])
        self.assertEqual(coverage['area_pairs']['aggregate + interface'], ['combined'])

    def test_survey_retains_the_before_counts_and_unique_programs(self):
        data = packet()
        survey = data['coverage']['survey']
        self.assertEqual(len({tuple(sorted(c.sources().items())) for c in CASES}), 133)
        self.assertEqual((len(CORE), len(EXTRA), sum(len(c.changes) for c in CORE)), (79, 54, 118))
        # Compare the reviewed 4.6 report's source and edit identities. A
        # replacement at constant fixture or mutation count is still a change.
        previous = {r['name']: [r['inputs'], {k: v['change'] for k,v in r['rejected'].items()}]
                    for r in data['cases'][:len(CORE)]}
        self.assertEqual(gate.fingerprint(previous),
                         'c72266cb071388bf7d8c43ae8d6fb5397e2726e1a43ea1de9045df5db59c2900')
        self.assertEqual(set(survey), set(SURVEY))
        self.assertEqual(Counter((r['before'], r['now']) for r in survey.values()), {
            ('verified', 'verified'): 21, ('mismatch', 'verified'): 2,
            ('unsupported', 'verified'): 38, ('unsupported', 'unsupported'): 3,
        })
        self.assertEqual({k for k,v in survey.items() if v['before'] == 'mismatch'},
                         {'constant subscript', 'compound i'})
        self.assertEqual({k for k,v in survey.items() if v['now'] == 'unsupported'},
                         {'switch i', 'switch i+j', 'unsigned'})
        self.assertEqual(sum(v['rejected'] for v in survey.values()), 87)
        for key, record in survey.items():
            case = PANEL[record['fixture']]
            with self.subTest(key=key):
                self.assertEqual(case.sources(), {'main.thor': SURVEY[key]['source']})
                self.assertEqual(bool(case.changes), record['now'] == 'verified')
                self.assertEqual(len({label for label, _, _ in case.changes}), len(case.changes))
                self.assertEqual(len({(a,b) for _,a,b in case.changes}), len(case.changes))

    def test_no_missing_or_reassigned_survey_evidence(self):
        original = packet()
        for change in ('missing', 'before', 'mapping', 'status', 'edit', 'reassign', 'duplicate', 'family', 'input'):
            data = deepcopy(original)
            survey = data['coverage']['survey']
            slot = survey['compound i']
            case = next(c for c in data['cases'] if c['name'] == fixture('compound i+j'))
            if change == 'missing':
                del survey['switch i']
            elif change == 'before':
                slot['before'] = 'verified'
            elif change == 'mapping':
                slot['fixture'] = fixture('compound i+j')
            elif change == 'status':
                survey['unsigned']['now'] = 'verified'
            elif change == 'edit':
                case['rejected'].clear()
            elif change == 'reassign':
                case['rejected']['lose-update'] = case['rejected']['wrong-operation']
            elif change == 'duplicate':
                case['rejected']['lose-update']['modified'] = case['rejected']['wrong-operation']['modified']
            elif change == 'family':
                old = next(c for c in data['cases'] if c['name'] == fixture('result N'))
                for route in old['replays'].values():
                    route['files']['main.thor']['families'].remove('aggregate-literal')
            else:
                case['inputs'] = check.digest_files(PANEL[slot['fixture']])
            with self.subTest(change=change), self.assertRaises(ValueError):
                check.audit(data, 'local')

    def test_local_reader_requires_both_literal_forms_and_both_nested_sites(self):
        data = packet()
        sites = data['local_sites']
        self.assertEqual(Counter(r['form'] for r in sites), {'inferred': 14, 'explicit': 14})
        self.assertEqual(len({r['source'] for r in sites}), 28)
        self.assertEqual(Counter(rule for r in sites for rule in r['rules']),
                         {'expr-array': 14, 'index-sequence': 28, 'index-view': 2})
        for change in ('missing', 'duplicate', 'inner', 'slice', 'source', 'stale'):
            bad = deepcopy(data)
            local = bad['local_sites']
            if change == 'missing':
                del bad['local_sites']
            elif change == 'duplicate':
                local[1] = local[0]
            elif change == 'inner':
                next(r for r in local if r['name'] == 'a[i]')['rules'].pop()
            elif change == 'slice':
                next(r for r in local if r['name'] == 'slice i+j')['rules'][-1] = 'index-sequence'
            elif change == 'source':
                local[0]['source'] = local[1]['source']
            else:
                bad['schema'] = 1
            with self.subTest(change=change), self.assertRaises(ValueError):
                check.audit(bad, 'local')

    def test_only_the_reviewed_first_stop_is_allowed_on_each_route(self):
        for case in (c for c in CASES if c.outside):
            for mode in check.MODES:
                rows = {m: sample(case, m) for m in check.MODES}
                detail = case.outside
                for prefix in ('/tmp/example (copy)/', 'unresolved paired analysis: '):
                    rows[mode]['detail'] = prefix + detail
                    check.check_case(case, rows)
                for why in (detail.replace('main.thor(', 'other.thor('), detail.replace(':', ':0', 1),
                            '/tmp/other.thor(1:2) earlier error /tmp/' + detail,
                            detail.split(' ', 1)[-1], detail + ' later', 'earlier error: ' + detail):
                    rows[mode]['detail'] = why
                    with self.subTest(case=case.name, mode=mode, reason=why), self.assertRaises(ValueError):
                        check.check_case(case, rows)
                rows[mode].update(detail=detail, certificate={'steps': 1})
                with self.assertRaises(ValueError):
                    check.check_case(case, rows)

    def test_local_sites_must_be_extracted_and_proved_before_reporting(self):
        from unittest.mock import Mock

        source = SURVEY['a[i]']['source']
        rules = ['expr-array', 'index-sequence', 'index-sequence']
        plan = [('a[i]', 'inferred', source, rules)]
        with TemporaryDirectory() as tmp, patch.object(check, 'sites', return_value=plan), \
                patch.object(check.verifier, 'extract') as extract:
            session = Mock(script=Path(tmp)/'Replay.lean')
            unit = extract.return_value
            unit.raw = source
            group = [Mock(rule=rule) for rule in rules]
            unit.read.return_value = group[:-1]
            with self.assertRaisesRegex(ValueError, 'changed local sites'):
                check.local_sites(session)
            session.assert_not_called()
            unit.read.return_value = group
            unit.raw = source.replace('a[a[i]]', 'a[i]')
            with self.assertRaisesRegex(ValueError, 'changed local sites'):
                check.local_sites(session)
            session.assert_not_called()
            unit.raw = source
            session.side_effect = RuntimeError('kernel rejected')
            with patch.object(check.verifier, 'replay_script', return_value='proof') as make_script:
                with self.assertRaisesRegex(RuntimeError, 'kernel rejected'):
                    check.local_sites(session)
                make_script.assert_called_once_with(group)
                session.assert_called_once_with(str(session.script))

    def test_missing_read_witness_fails_even_if_both_paths_agree(self):
        for name in (c.name for c in CASES if 'read-path' in c.families.split()):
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

    def test_partial_or_duplicated_sites_cannot_pass_by_agreement(self):
        for name, count, expected in (
            (fixture('a[i]'), 'indices', 2), (fixture('nested i+j'), 'indices', 2),
            ('mix-read-write', 'indices', 2), ('mix-swap', 'indices', 4),
            ('mix-swap', 'indexed_stores', 1), ('mix-nested-span', 'sections', 1),
            ('mix-closed-nested', 'indices', 3), ('order-guard', 'indices', 3),
            (fixture('pick()+pick()'), 'calls', 2),
        ):
            case = PANEL[name]
            for value in (expected - 1, True, float(expected), expected + 1):
                # Non-index calls can also occur in the project.
                if count == 'calls' and value > expected:
                    continue
                rows = {mode: sample(case, mode) for mode in check.MODES}
                for row in rows.values():
                    row['resolution']['files']['main.thor'][count] = value
                with self.subTest(name=name, count=count, value=value), self.assertRaises(ValueError):
                    check.check_case(case, rows)

    def test_replay_evidence_requires_real_counts(self):
        case = PANEL[fixture('body N-1')]
        for field in ('checks', 'hits', 'steps', 'calls'):
            for value in (-1, True, 1.0):
                rows = {mode: sample(case, mode) for mode in check.MODES}
                row = rows['saved']
                if field == 'steps':
                    row['certificate'][field] = value
                elif field == 'calls':
                    for route in rows.values():
                        route['resolution']['files']['main.thor'][field] = value
                else:
                    row[field] = value
                with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                    check.check_case(case, rows)

    def test_agreement_does_not_replace_section_or_destination_evidence(self):
        for name, count in (('mix-slice-entry', 'sections'), ('mix-overlap', 'indexed_stores')):
            case = PANEL[name]
            for value in (0, -1, None, True, '1'):
                rows = {mode: sample(case, mode) for mode in check.MODES}
                for row in rows.values():
                    row['resolution']['files']['main.thor'][count] = value
                with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                    check.check_case(case, rows)

    def test_agreeing_schedules_can_still_be_wrong(self):
        for name, change in (
            ('order-argument', 'reverse'), ('order-guard', 'eager'), ('order-trap', 'move-check'),
            ('order-repeat', 'drop'), ('order-pair', 'duplicate'), ('order-loop', 'missing'),
            ('order-value-base', 'move-check'),
        ):
            case = PANEL[name]
            for mode in ('linked', 'saved', 'both'):
                rows = {m: sample(case, m) for m in check.MODES}
                for m in check.MODES if mode == 'both' else (mode,):
                    file = rows[m]['resolution']['files']['main.thor']
                    order = file['index_schedule']
                    if change == 'reverse':
                        order[0], order[1] = order[1], order[0]
                    elif change == 'eager':
                        order[2] = order[2].replace('||.right/', '')
                    elif change == 'move-check':
                        order[1], order[2] = order[2], order[1]
                    elif change == 'drop':
                        order.pop(0)
                    elif change == 'duplicate':
                        order.insert(0, order[0])
                    else:
                        del file['index_schedule']
                with self.subTest(name=name, mode=mode), self.assertRaisesRegex(ValueError, 'schedule'):
                    check.check_case(case, rows)

    def test_generic_read_evidence_checks_every_selected_type_and_length(self):
        for case in (PANEL['symbol-columns'], PANEL['symbol-elements'], PANEL['symbol-folded-read']):
            for change in ('omit', 'drop-call', 'length', 'element', 'type', 'extra-site'):
                for which in ('linked', 'saved', 'both'):
                    rows = {mode: sample(case, mode) for mode in check.MODES}
                    for mode in check.MODES if which == 'both' else (which,):
                        f = rows[mode]['resolution']['files']['main.thor']
                        values = f['read_instances']
                        if change == 'omit':
                            del f['read_instances']
                        elif change == 'drop-call':
                            values.pop()
                        elif change == 'length':
                            values[0][0][0] += 1
                        elif change == 'element':
                            values[0][0][1] = 'bool'
                        elif change == 'type':
                            values[0][0][0] = float(values[0][0][0])
                        else:
                            values[0].append(values[0][0])
                    with self.subTest(case=case.name, change=change, path=which), self.assertRaisesRegex(
                            ValueError, 'specialized read'):
                        check.check_case(case, rows)

    def test_extent_evidence_needs_every_call_and_local_on_both_paths(self):
        for name in (c.name for c in CASES if c.lengths):
            case = PANEL[name]
            for mode in ('linked', 'saved', 'both'):
                for change in ('missing', 'drop-call', 'drop-site', 'wrong', 'wrong-type',
                               'undercount', 'bool-count', 'float-count'):
                    with self.subTest(name=name, mode=mode, change=change):
                        rows = {m: sample(case, m) for m in check.MODES}
                        for m in check.MODES if mode == 'both' else (mode,):
                            counts = rows[m]['resolution']['files']['main.thor']
                            values = counts['extent_instances']
                            if change == 'missing':
                                del counts['extent_instances']
                            elif change == 'drop-call':
                                values.pop()
                            elif change == 'drop-site':
                                values[0].pop()
                            elif change == 'wrong':
                                values[-1][-1] += 1
                            elif change == 'wrong-type':
                                values[0][0] = float(values[0][0])
                            elif change == 'undercount':
                                counts['extents'] -= 1
                            elif change == 'bool-count':
                                counts['extents'] = True
                            else:
                                counts['extents'] = float(counts['extents'])
                        with self.assertRaises(ValueError):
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
                stop = next(row for row in rows if row['name'] == 'symbol-record')
                if label == 'outside-verified':
                    stop['replays']['saved']['theorem'] = 'ThorLink.project'
                if label == 'unrelated-stop':
                    stop['replays']['linked']['detail'] = 'out of time'
                if label == 'outside-timeout':
                    stop['replays']['saved']['status'] = 'timeout'
                if label == 'new-limit':
                    rows[0]['replays']['linked']['status'] = 'unsupported'
                if label == 'no-proof':
                    rows[0]['replays']['saved']['checks'] = 0
                if label == 'source-rejected':
                    stop['compiler_check'] = dict(exit=1)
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
                    patch.object(check, 'local_sites', return_value=[]), \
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
                self.assertEqual(job.summary.pop('independent')['rejected'], 184)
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
