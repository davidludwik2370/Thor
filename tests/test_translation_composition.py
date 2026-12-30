"""Closed program, package and mutation gates for the project proof."""

from dataclasses import replace
import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest

from tests import test_rust_compiler as base
from tools import verify_translation as verify
from tools.translation_flow import HEADER
from tools.translation_project import collect
from tools.translation_sites import Outside, Mismatch

FIX = Path(__file__).parent / 'fixtures/composition'
MODES = ('normal', 'required', 'aggressive', 'override')
CASES = {
    'iterations': '59',
    'fields': '-96 10 68 18',
    'pow': '3\n4\n81 0\n-9 256 -8 16',
    'powfold': '8 8 256 1 512',
    'nested_text': 'éé-éé-éé- aabbbaabbb 123\nabbabb\n<><>',
    'generic_access': '3 [3, 2] 5',
    'metadata': 'num 5 describe(value = num) 12\nnum + 2 7 describe(num + 2) 13\n 3 describe() 14\nx 5 describe(num, expression = "x") 15',
    'representation': '24 16 11 8 2',
    'generic_pack': '3 2',
    'generic_query': '4',
    'comparators': '2 0 0',
    'type_filter': '1 2',
    'recursive': '',
    'promoted': '10 8',
    'packed': '5 6',
    'ranks': '1 3 2 1',
    'enumerated': '10 20 30\n10 A\n20 B\n30 C',
    'offset': '8 8',
    'control': '1\n2\n3\n4\n6\n5\n9',
    'loop': '132 352',
    'types': '8 7 10 true',
    'dependent': '5',
    'move': '3',
    'cleared': '3',
    'temp': 'item 4',
    'owners': '3\n7',
    'ownedrun': '8',
    'nested': '16',
    'policy': '16 16 36 16 16',
    'freshrows': '9 8',
    'left': '23',
    'default_callbacks': 'ascending: [2, 5, 7]\ndescending: [7, 5, 2]\nfractions: [-0.5, 1.25, 3]\nyoungest: Grace',
    'slice_access': """Read-only views share storage; they do not freeze other aliases.
Readers accept views; writers require writable arguments.
3 3
Clones and value-only comprehensions create independent storage.
Inline value copies remain independent; nested slices stay views.
Multiple results preserve each view; statuses are scalar values.
slice access demo passed""",
    'string-repetition': 'aaa aaab aaaaaaaaaaaaz hi!hi! ---',
    'pure_callbacks': 'compile time: 49\nruntime square: 64\nruntime triple: 24',
    'implicit_returns': '20 24 28',
    'project': '16',
    'linked': '14\n14\n16',
    'callback': '4',
    'implicit': '3',
    'tail_switch': '1',
    'phase': '14 10 12',
    'comptime_modes': '49 49 49 49 9 16',
}


def fixture(key):
    if key in (
        'comptime_modes',
        'implicit_returns',
        'pure_callbacks',
        'string-repetition',
        'slice_access',
        'default_callbacks',
    ):
        return base.ROOT / 'examples' / key
    if (FIX / key).is_dir():
        return FIX / key
    return FIX.parent / 'translation' / (key + '.thor')


# Change a token in the actual generated stream and keep the original
# source-led plan. Never regenerate the plan from a corrupted target.
MUTATIONS = {
    'metadata': [
        ('"num + 2"', '"num"'),
        ('"describe()"', '"describe(3)"'),
        ('""', '"3"'),
        ('12', '13'),
        ('Source_Code_Location', 'Location'),
        ('caller_expression', 'caller_location'),
        ('"num"', '"value = num"'),
        ('"x"', '""'),
    ],
    'iterations': [
        ('i16', 'u16'),
        ('u8', 'i8'),
        ('..<', '..='),
        ('**', ''),
        ('continue', 'break'),
        ('break', 'continue'),
        ('defer', ''),
        ('__loop_bound_180', '__loop_bound_118'),
        ('4', '3'),
    ],
    'fields': [
        ('+', '-'),
        ('*', '+'),
        ('-', '*'),
        ('!=', '=='),
        ('__struct_rhs_238', 'a'),
        ('^', ''),
        ('&', ''),
        ('__struct_math_119_122', 'other'),
    ],
    'pow': [
        ('power', 'multiply'),
        ('true', 'false'),
        ('?', ':'),
        ('4', 'n'),
        ('^', ''),
        ('-', '+'),
        ('i8', 'i16'),
    ],
    'powfold': [
        ('512', '64'),
        ('8', '6'),
        ('1', '0'),
        ('+', '*'),
        ('bool', 'int'),
        ('==', '!='),
        ('when', 'if'),
    ],
    'nested_text': [
        ('__repeat_41_49', '__repeat_75_82'),
        ('"é"', '"e"'),
        ('+', '-'),
        ('0', '1'),
        ('"empty"', '""'),
        ('<local-repeat>', '<constant-repeat>'),
        ('<count>', '<base>'),
    ],
    'generic_access': [
        ('left', 'right'),
        ('T', 'int'),
        ('=', ':='),
        ('..', ''),
        ('rodata', ''),
        ('a', 'b'),
        ('0', '1'),
    ],
    'representation': [('packed', 'raw_union'), ('align', 'packed'), ('16', '8'), ('2', '3'), ('i64', 'u64')],
    'generic_pack': [
        ('__Callback_1', '__Result'),
        ('nil', 'calculate'),
        ('cast', ''),
        ('**', ''),
        ('right', 'left'),
        ('1', '0'),
    ],
    'generic_query': [
        ('__Callback_1', '__Arg_0'),
        ('nil', 'up'),
        ('cast', ''),
        ('type_proc_return_type', 'type_of'),
        ('0', '1'),
    ],
    'comparators': [
        ('<', '>'),
        ('>', '<'),
        ('__default_82e3714679459b86', '__default_bf39c6a37d50adb5'),
        ('higher', 'lower'),
        ('before', 'after'),
    ],
    'type_filter': [
        ('==', '!='),
        ('||', '&&'),
        ('&&', '||'),
        ('f32', 'f64'),
        ('distinct', ''),
        ('other', 'numeric'),
    ],
    'recursive': [('T', 'U'), ('^', ''), ('int', 'f64'), ('Node', 'Other'), ('value', 'next')],
    'promoted': [
        ('using', ''),
        ('<using-stmt>', ''),
        ('m', 'n'),
        ('Alias', 'int'),
        ('8', '2'),
    ],
    'packed': [
        ('type_proc_return_type', 'type_proc_parameter_type'),
        ('sum', 'total'),
        ('**', ''),
        ('1', '0'),
        ('3', '4'),
        ('compress_values', 'other'),
    ],
    'ranks': [
        ('200', '127'),
        ('native', 'short'),
        ('i8', 'i16'),
        ('u8', 'u16'),
        ('generic', 'some_other_proc'),
    ],
    'enumerated': [('i16', 'u16'), ('-', ''), ('10', '20'), ('C', 'B'), ('Alias', 'int')],
    'offset': [
        ('normalize', 'identity'),
        ('checked', 'unchecked'),
        ('len', 'cap'),
        ('element', 'other'),
        ('^', ''),
        ('true', 'false'),
        ('i', 'v'),
    ],
    'default_callbacks': [
        ('<', '>'),
        ('less', 'other'),
        ('sort_by', 'sort'),
        ('E', 'T'),
        ('age', 'name'),
        ('copy', 'delete'),
    ],
    'slice_access': [
        ('rodata', 'other'),
        ('append_one', 'append_many'),
        ('first', 'second'),
        ('succeeded', 'failed'),
        ('type_proc_return_type', 'wrong_result'),
        ('clone', 'copy'),
        ('finish_slice', 'finish_dynamic'),
        ('Source_Code_Location', 'missing'),
    ],
    'string-repetition': [
        ('<local-repeat>', '<constant-repeat>'),
        ('128', '127'),
        ('"abc"', '"abcd"'),
        ('"é😀"', '"é"'),
        ('<count>', '<base>'),
    ],
    'pure_callbacks': [
        ('49', '50'),
        ('__struct_generic_mul', '__struct_generic_add'),
        ('*', '+'),
        ('checked_callback', 'unchecked_callback'),
        ('<struct-mul-library>', ''),
        ('callback', 'another'),
        ('promote', 'clone'),
        ('||', '&&'),
    ],
    'implicit_returns': [
        ('24', '20'),
        ('transmute', 'cast'),
        ('checked_callback', 'unvalidated'),
        ('==', '!='),
        ('promote', 'clone'),
        ('__pure_validate', 'unchecked'),
        ('<generic-library>', ''),
    ],
    'control': [('&&', '||'), ('>=', '>'), ('defer', ''), ('low', 'high'), ('calculate', 'cleanup')],
    'loop': [('continue', 'break'), ('outer', 'other'), ('1000', '9'), ('return', '')],
    'types': [('Number', 'bool'), ('T', 'int'), ('3', '5'), ('even', 'odd'), ('flip', 'up')],
    'dependent': [('__arg_0', '__arg_1'), ('type_proc_return_type', 'type_of'), ('__Result', 'int')],
    'cleared': [('nil', 'b'), ('cleanup', 'drop')],
    'move': [('nil', 'a'), ('delete', 'read'), ('append', 'drop')],
    'owners': [('promote', 'clone'), ('cleanup', ''), ('scratch_destroy', 'scratch_init')],
    'ownedrun': [('8', '7'), ('allocate_slice', 'borrow'), ('defer', '')],
    'temp': [('destroy', 'init'), ('buffer_destroy', ''), ('capture', 'borrow')],
    'nested': [('16', '4')],
    'policy': [('16','15'),('held','sq'),('type_proc_return_type','type_of')],
    'freshrows': [('allocate_slice','borrow'),('8','9'),('delete','free')],
    'left': [('23', '24'), ('*', '+'), ('4', '3')],
    'implicit': [('return', '')],
    'callback': [('checked_callback', ''), ('op', 'inc')],
    'tail_switch': [('10', '11'), ('<', '<=')],
    'phase': [('14', '15'), ('40', '41')],
    'linked': [('14', '15'), ('type_proc_return_type', 'type_of')],
    'project': [('"__thor_project:project/arith"', '"__thor_project:project/other"')],
}


def corrupt(plan, before, after):
    xs = list(plan.target)
    i = next(i for i, w in enumerate(xs) if w.text == before)
    xs[i : i + 1] = [replace(xs[i], text=after)] if after else []
    return replace(plan, target=xs)


def bare_visits(plan, count):
    """Drop one visit's identity wrapper, retaining the surrounding type query."""
    tokens = [w.text for w in plan.target]
    starts = [i for i in range(len(tokens))
              if tokens[i:i+4] == ['__default_value', '(', '(', 'type_of']]
    if len(starts) != count:
        raise ValueError(f'expected {count} visit witnesses, got {len(starts)}')
    for i in starts:
        end = next(j + 3 for j in range(i + 4, len(tokens))
                   if tokens[j:j+4] == [')', '{', '}', ')'])
        yield replace(plan, target=plan.target[:i] + plan.target[i+2:end] + plan.target[end+1:])


class Composition(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def project(self, key, **options):
        return collect(base.RUST, fixture(key), verify.Unit, cache=self.root / 'cache', **options)

    def test_observations(self):
        for key, expected in CASES.items():
            p = fixture(key)
            self.app = p if p.is_dir() else p.parent
            self.source = p
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(case=key, flags=flags):
                    result = self.invoke('rust', flags=flags, directory=p.is_dir())
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.strip(), expected)

    def test_skip(self):
        raw = (FIX / 'control/main.thor').read_text()
        for text, expected in (
            (raw.replace('return true', 'return false'), '1\n0'),
            (raw.replace('return 7', 'return 3'), '1\n2\n3\n4\n0'),
        ):
            self.source.write_text(text)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                run = self.invoke('rust', flags=flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), expected)

    def test_boundaries(self):
        for raw in [
            'package main\nmain :: proc(){ a:=make([]int,2); defer delete(a); a[0]=int(1) }',
            # A positive literal divisor is covered. A variable or a
            # compound dividend still needs its own operation proof.
            'package main\nmain :: proc(){ a:=1; b:=2; a= a%b }',
            'package main\nmain :: proc(){ a:=1; a= (a+1)%2 }',
            'package main\nimport "vendor:raylib"\nmain :: proc(){}',
            (FIX / 'ownedrun/main.thor').read_text().replace('#run values', 'values'),
        ]:
            self.source.write_text(raw)
            with self.assertRaises(Outside):
                collect(base.RUST, self.app, verify.Unit)
        self.source.write_text('package main\nmain :: proc(){}')
        (self.app / 'extra.odin').write_text('package main\n')
        with self.assertRaisesRegex(Outside, 'native Odin'):
            collect(base.RUST, self.app, verify.Unit)

    def test_candidate_inventory(self):
        out = self.root / 'candidate'
        out.mkdir()
        (out / 'main.odin').write_text('package main')
        with self.assertRaisesRegex(Mismatch, 'file set'):
            self.project('project', candidate=out)
        with self.assertRaisesRegex(Mismatch, 'complete candidate'):
            self.project('project', candidate=out / 'main.odin')

    def test_generic_support_pin(self):
        p = self.project('implicit_returns')
        odin = next(iter(p.pairs.values()))[-1]
        from tools.translation_flow import canon
        from tools.translation_sites import PREFIX

        prefix = PREFIX.search(odin).group()
        start = odin.index('else when Result && ' + prefix + 'meta.type_is_fixed_capacity_dynamic_array(T){')
        marker = 'else when ' + prefix + 'meta.type_is_dynamic_array(T){'
        end = odin.index(marker, start)
        arm = odin[start:end]
        self.assertIn('true,false,false,Depth+1,Site,4)', arm)
        for replacement in [
            marker, arm * 2 + marker, marker + arm,
            arm.replace('Site,4)', 'Site,3)') + marker,
            arm.replace('true,false,false', 'false,false,false') + marker,
        ]:
            modified = odin.replace(arm + marker, replacement, 1)
            self.assertNotEqual(odin, modified)
            with self.assertRaisesRegex(Mismatch, 'validator'):
                canon(modified, True)

        for text, change in [
            ('pure_validate_mode::proc', 'pure_validate_mode::altered'),
            ('pure_validate::proc', 'pure_validate::altered'),
        ]:
            modified = odin.replace(text, change, 1)
            self.assertNotEqual(odin, modified)
            with self.assertRaisesRegex(Mismatch, 'validator'):
                canon(modified, True)

    def test_repetition_chunks(self):
        from tools.translation_flow import canon

        project = self.project('string-repetition')
        raw = next(iter(project.pairs.values()))[-1]
        for token, wrong in [
            ('>>127', '>>126'),
            ('<<127', '<<126'),
            ('_result_127', '_result_128'),
            ('_count>=0', '_count>0'),
            ('16777216', '16777217'),
            ('[:0]', '[:]'),
            ('_chunk_1+', '_chunk_0+'),
            ('type_is_integer', 'type_is_numeric'),
            ('_wide&', '_wide|'),
            ('u128(1)', 'u128(0)'),
        ]:
            changed = raw.replace(token, wrong, 1)
            self.assertNotEqual(changed, raw, token)
            with self.subTest(token=token), self.assertRaisesRegex(Mismatch, 'repetition'):
                canon(changed, True)
        helpers = [
            x for x in project.plans['main.thor'].target if x.text in ('<local-repeat>', '<constant-repeat>')
        ]
        self.assertEqual(len(helpers), 8)
        # Retain operands so a valid helper for the wrong literal cannot agree.
        wrong = raw.replace(':: ("abc") + ""', ':: ("xyz") + ""')
        self.assertNotEqual(raw, wrong)
        self.assertNotEqual([w.text for w in canon(raw, True)], [w.text for w in canon(wrong, True)])

    def test_dormant_support(self):
        from tools.translation_flow import canon

        p = self.project('pure_callbacks')
        raw = next(iter(p.pairs.values()))[-1]
        from tools.translation_sites import PREFIX
        prefix = PREFIX.search(raw).group()
        start = raw.index(prefix+'struct_generic_mul::')
        end = raw.index('\n}\n', start) + 2
        helper = raw[start:end]
        operand = 'return ((a) * (b))'
        qualified = prefix+'builtin.rawptr'
        self.assertEqual(helper.count(operand), 2)
        self.assertEqual(helper.count(qualified), 1)
        for change in (
            helper.replace(qualified, 'rawptr'),
            helper.replace(qualified, 'other.rawptr'),
            helper.replace(qualified, prefix+'builtin.'+qualified),
            helper.replace(operand, 'return ((a) + (b))', 1),
            helper.replace(operand, 'return ((b) * (a))'),
            helper.replace('a[i],b[i]', 'b[i],b[i]'),
        ):
            self.assertNotEqual(change, helper)
            with self.assertRaisesRegex(Outside, 'multiplication support'):
                canon(raw[:start] + change + raw[end:], True)

    def test_cache(self):
        text = (FIX / 'nested/main.thor').read_text()

        def build(raw, cache):
            self.source.write_text(raw)
            result = collect(base.RUST, self.app, verify.Unit, cache=self.root / cache)
            return [t.text for t in result.plans['main.thor'].target]

        original = build(text, 'warm')
        again = build(text, 'warm')
        self.assertEqual(original, again)
        modified = text.replace('x*x', 'x+2')
        edited = build(modified, 'warm')
        cold = build(modified, 'cold')
        self.assertEqual(edited, cold)
        self.assertIn('16', original)
        self.assertNotIn('16', edited)
        self.assertIn('6', edited)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_kernel_projects(self):
        from tools.translation_pair import replay as check_names

        with verify.kernel(verify.PROJECT_MODELS) as (lean, script):
            lean(str(FIX / 'model.lean'))
            lean(str(FIX / 'nesting.lean'))
            witnessed = set()
            for key in CASES:
                modes = (
                    MODES
                    if key
                    in (
                        'phase',
                        'policy',
                        'comptime_modes',
                        'implicit_returns',
                        'pure_callbacks',
                        'string-repetition',
                        'slice_access',
                        'default_callbacks',
                        'packed',
                    )
                    else ('normal',)
                )
                for mode in modes:
                    with self.subTest(case=key, mode=mode):
                        project = self.project(key, mode=mode)
                        project.replay(lean, script)
                        resolution = check_names(base.RUST, project, lean, script)
                        self.assertEqual(resolution['status'], 'checked', resolution)
                        if key in ('cleared', 'move', 'owners'):
                            self.assertTrue(project.buffers)
                        if key in ('loop', 'phase', 'callback'):
                            self.assertFalse(project.buffers)
                        for name, plan in project.plans.items():
                            witnessed.update(plan.families)
                            groups = project.evidence[name]['accounting']
                            for side in ('source', 'target'):
                                self.assertEqual(groups[side][-1]['tokens'][1], len(getattr(plan, side)))
                        if mode != 'normal':
                            continue
                        # A parser rejection, timeout or failing proof cannot pass.
                        # The kernel must establish the actual negative propositions.
                        checks = []
                        for i, (before, after) in enumerate(MUTATIONS.get(key, ())):
                            path = 'main.thor' if 'main.thor' in project.plans else next(iter(project.plans))
                            plan = corrupt(project.plans[path], before, after)
                            bad = replace(project, plans={**project.plans, path: plan})
                            checks.append(f'namespace N{i}\n' + bad.code(negative=True) + f'end N{i}\n')
                        if key == 'slice_access':
                            for j, plan in enumerate(bare_visits(project.plans['demo.thor'], 4)):
                                bad = replace(project, plans={**project.plans, 'demo.thor': plan})
                                checks.append(f'namespace Bare{j}\n' + bad.code(negative=True) + f'end Bare{j}\n')
                        if key == 'fields':
                            # Change only a RHS projection inside the generated
                            # helper, leaving both declared field names intact.
                            plan = project.plans['main.thor']
                            target = list(plan.target)
                            at = next(i for i,w in enumerate(target) if w.text=='second'
                                      and target[i-1].text=='.')
                            target[at] = replace(target[at], text='first')
                            changed = replace(project, plans={'main.thor': replace(plan, target=target)})
                            checks.append('namespace WrongField\n' + changed.code(negative=True)
                                          + 'end WrongField\n')
                        if key == 'project':
                            for i, plans in enumerate(
                                [
                                    {k: p for k, p in project.plans.items() if not k.startswith('arith/')},
                                    dict(project.plans, duplicate=project.plans['extra.thor']),
                                    {k: p for k, p in project.plans.items() if k != 'main.thor'},
                                ]
                            ):
                                bad = replace(project, plans=plans)
                                checks.append(f'namespace P{i}\n' + bad.code(negative=True) + f'end P{i}\n')
                        if key == 'linked':
                            # The caller needs its sibling's exact source formula.
                            # Its own folded number cannot stand in for that dependency.
                            lost = {k: p for k, p in project.plans.items() if k != 'z_double.thor'}
                            checks.append(replace(project, plans=lost).code(negative=True))
                        if key == 'phase':
                            checks.append(replace(project, mode='override').code(negative=True))
                        if checks:
                            script.write_text(HEADER + ''.join(checks))
                            lean(str(script))

            self.assertTrue(
                {
                    'range',
                    'fields',
                    'power',
                    'typed-loop',
                    'unpack',
                    'callback',
                    'reconstruction',
                    'phase',
                    'choice',
                    'ownership',
                    'scoped',
                    'temporary',
                    'switch',
                    'resolution',
                    'dependent',
                    'promotion',
                }
                <= witnessed
            )
            # Arithmetic outside the portable subset must not be certified
            # merely because the current target happens to be 64-bit.
            self.source.write_text(
                'package main\nimport "core:fmt"\nsq :: fn(n:int) -> int { n*n }\n'
                'main :: proc() { x := #run sq(46341); fmt.println(x) }\n'
            )
            large = collect(base.RUST, self.source, verify.Unit)
            with self.assertRaisesRegex(Outside, 'closed evaluation'):
                large.replay(lean, script)

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_generated_compositions(self):
        """Independent arithmetic oracle for both operand orders and both return forms."""
        from tools.translation_pair import replay as check_names

        equations = [
            ('n+3', lambda n: n + 3),
            ('4+n', lambda n: 4 + n),
            ('n*5', lambda n: n * 5),
            ('6*n', lambda n: 6 * n),
        ]
        with verify.kernel(verify.PROJECT_MODELS) as (lean, script):
            for outer, ((body, evaluate), mode) in enumerate(zip(equations, MODES)):
                with self.subTest(outer=body, mode=mode):
                    declarations = ['package main', 'import "core:fmt"']
                    entries, expected = [], []
                    for i, (expr, inner) in enumerate(equations):
                        ret = 'return ' if i % 2 else ''
                        declarations.append(f'compute{i} :: fn(n:int) -> int {{ {ret}{expr} }}')
                        entries.append(f'v{i} := #run compute{outer}(compute{i}({71 + i}))')
                        entries.append(f'fmt.println(v{i})')
                        expected.append(str(evaluate(inner(71 + i))))
                    self.source.write_text('\n'.join([*declarations, 'main :: proc() {', *entries, '}', '']))
                    project = collect(base.RUST, self.app, verify.Unit, mode=mode, cache=self.root / 'cache')
                    project.replay(lean, script)
                    resolution = check_names(base.RUST, project, lean, script)
                    self.assertEqual(resolution['status'], 'checked', resolution)
                    self.assertEqual(resolution['files']['main.thor']['calls'], 8)
                    plan = project.plans['main.thor']
                    checks = []
                    for index, value in enumerate(expected):
                        wrong = corrupt(plan, value, str(int(value) + 1))
                        invalid = replace(project, plans={'main.thor': wrong})
                        checks.append(
                            f'namespace Bad{index}\n' + invalid.code(negative=True) + f'end Bad{index}\n'
                        )
                    script.write_text(HEADER + ''.join(checks))
                    lean(str(script))
                    for flags in ([], ['-disable-assert'], base.UNCHECKED):
                        result = self.invoke('rust', flags=[f'--comptime={mode}', *flags], directory=True)
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(result.stdout.splitlines(), expected)

    def test_command(self):
        env = dict(os.environ, THOR_ROOT=str(base.ROOT))

        def run(*args):
            result = subprocess.run(
                [str(base.RUST), 'verify-translation', '--json', *args],
                cwd=self.app,
                env=env,
                capture_output=True,
                text=True,
                timeout=240,
            )
            return result.returncode, json.loads(result.stdout)

        self.source.write_text('package main\nimport "core:fmt"\nmain :: proc(){fmt.println(3%2)}')
        code, info = run()
        self.assertEqual((code, info['status']), (2, 'unsupported'))
        self.assertRegex(info['detail'], r'main.thor\(3:\d+\)')
        if not shutil.which('lean'):
            self.skipTest('Lean required')
        self.source.write_text('package main\nimport "core:fmt"\nmain :: proc(){fmt.println(3)}')
        code, info = run('.')
        self.assertEqual((code, info['status']), (0, 'verified'), info)
        self.assertEqual(info['theorem'], 'ThorLink.project')
        target = self.root / 'other.odin'
        target.write_text(self.source.read_text().replace('println(3)', 'println(4)'))
        code, info = run('--odin', str(target))
        self.assertEqual((code, info['status']), (1, 'mismatch'), info)
        self.assertIn('target byte', info['detail'])

    def test_replay_lifetime(self):
        from tools.translation_matrix import Replay

        script = self.root / 'declaration.lean'
        seen = []

        def check(file):
            data = Path(file).read_bytes()
            seen.append(data)
            if data == b'bad':
                raise RuntimeError('rejected proof')
            return 'OK'

        replay = Replay((check, script), limit=8)
        for data in (b'src', b'src', b'new', b'src'):
            script.write_bytes(data)
            result = replay.check(script)
            self.assertEqual(result, 'OK')
        self.assertEqual(seen, [b'src', b'new', b'src'])
        self.assertEqual(replay.hits, 1)
        script.write_bytes(b'bad')
        for _ in range(2):
            with self.assertRaisesRegex(RuntimeError, 'rejected proof'):
                replay.check(script)
        self.assertEqual(seen[-2:], [b'bad', b'bad'])
        another = Replay((check, script))
        script.write_bytes(b'src')
        another.check(script)
        self.assertEqual(another.hits, 0)
        with self.assertRaisesRegex(ValueError, 'dependencies differ'):
            replay.kernel(('ThorLink',))

    def test_diamond_native(self):
        self.app = fixture('diamond')
        self.source = self.app / 'main.thor'
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            actual = self.invoke('rust', flags=flags, directory=True)
            self.assertEqual(actual.returncode, 0, actual.stderr)
            self.assertEqual(actual.stdout.strip(), '4 6')

    @unittest.skipUnless(shutil.which('lean'), 'Lean required')
    def test_diamond(self):
        from tools.translation_matrix import Replay, one
        from tools.translation_pair import replay as check_names

        project = self.project('diamond')
        shared = 'common/package.odin'
        self.assertEqual(
            set(project.plans), {shared, 'main.thor', 'first/package.thor', 'second/package.thor'}
        )
        out = self.root / 'modified'
        for key, data in project.pairs.items():
            path = (out / key).with_suffix('.odin')
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(data[-1].encode())
        with (out / shared).open('a') as dst:
            dst.write('// native member changed')
        with self.assertRaisesRegex(Mismatch, 'changed native Odin'):
            self.project('diamond', candidate=out)
        with verify.kernel(verify.PROJECT_MODELS) as engine:
            lean, file = engine
            project.replay(lean, file)
            names = check_names(base.RUST, project, lean, file)
            self.assertEqual(names['status'], 'checked', names)
            branch = 'first/package.thor'
            altered = corrupt(
                project.plans[branch], '"__thor_project:diamond/common"', '"__thor_project:diamond/second"'
            )
            variants = [
                {k: p for k, p in project.plans.items() if k != shared},
                {**project.plans, branch: altered},
                dict(reversed(project.plans.items())),
                dict(project.plans, duplicate=project.plans[shared]),
            ]
            file.write_text(
                HEADER
                + ''.join(
                    f'namespace Invalid{i}\n'
                    + replace(project, plans=plans).code(negative=True)
                    + f'end Invalid{i}\n'
                    for i, plans in enumerate(variants)
                )
            )
            lean(str(file))
            session = Replay(engine)
            app = self.root / 'testgraph'
            shutil.copytree(fixture('diamond'), app)
            before = one(session, base.RUST, app, 'normal')
            repeated = one(session, base.RUST, app, 'normal')
            self.assertEqual(before['status'], 'verified', before.get('detail'))
            self.assertEqual(repeated['checks'], 0)
            self.assertGreater(repeated['hits'], 0)
            member = app / shared
            member.write_text(member.read_text().replace('x + 1', 'x + 2'))
            after = one(session, base.RUST, app, 'normal')
            self.assertEqual(after['status'], 'verified')
            self.assertGreater(after['checks'], 0)
            self.assertNotEqual(before['files'][shared]['odin_sha256'], after['files'][shared]['odin_sha256'])
            mode = one(session, base.RUST, app, 'required')
            self.assertEqual(mode['status'], 'verified')
            self.assertGreater(mode['checks'], 0)
