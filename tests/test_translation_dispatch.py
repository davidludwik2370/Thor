"""Source-to-native replay for the multi-file call resolution fragment."""
from contextlib import ExitStack
import copy
import json
from pathlib import Path
import subprocess
import unittest

from tests import test_translation_frames as frames, test_translation_frontend as front
from tests import test_rust_compiler as base
from tools.check_vet_source import kernel


def seq(values):
    return '[' + ','.join(values) + ']'


def location(value):
    return f'({value[0]},{value[1]})'


def selected(plan):
    proc, bindings, arguments = plan
    subst = seq(f'("{k}","{v}")' for k, v in bindings)
    actuals = seq(seq(location(a) for a in group) for group in arguments)
    return f'⟨{location(proc)},{subst},{actuals}⟩'


def observation(row):
    pos, symbol, plans, ty = row
    ref = 'none' if symbol is None else 'some ' + location(symbol)
    return f'⟨{location(pos)},{ref},{seq(map(selected, plans))},"{ty}"⟩'


def report(runs):
    return seq(seq(map(observation, calls)) for calls in runs)


FLAGS = [[], [('ALT', True)], [('ALT', False)], [('ALT', False), ('ALT', True)]]

LOCAL = '''package main
@(private="file")
helper :: proc(x: int) -> int { return x+1 }
local :: proc(n: int) { _ = helper(n) }
'''
PUBLIC = '''package main
when #config(ALT, false) {
    helper :: proc(x: $T) -> T { return x }
} else {
    helper :: proc(x: int) -> int { return x+2 }
}
'''
CALLER = '''package main
use_helper :: proc(n: int) { _ = helper(n) }
main :: proc() {}
'''


class Dispatch(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        frames.Frames.setUpClass.__func__(cls)
        cls.resources = ExitStack()
        cls.addClassCleanup(cls.resources.close)
        cls.proof = None

    @classmethod
    def prove(cls, checks):
        # Reuse only the imported modules. Each case is rechecked in a
        # fresh Lean process, and the class owns the disposable directory.
        if cls.proof is None:
            cls.proof = cls.resources.enter_context(kernel(front.modules('ThorFrontRead')))
        run, path = cls.proof
        path.write_text('\n'.join(checks)+'\n')
        run(str(path))

    def native(self, files, flags):
        packets = []
        for i, (name, text) in enumerate(files):
            path = self.app/name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(text.encode())
            raw = subprocess.check_output([self.parser, path], timeout=30)
            packet = self.root/f'{i}.json'
            packet.write_bytes(raw)
            packets.append((str(path), str(packet)))
        configs = [[f'-define:{k}={str(v).lower()}' for k, v in cfg] for cfg in flags]
        request = self.root/'request.json'
        request.write_text(json.dumps([configs, packets]))
        output = subprocess.check_output([self.observer, '--dispatch', request], timeout=30)
        runs = json.loads(output)
        self.assertEqual(len(runs), len(flags))
        for cold, warm in runs:
            self.assertEqual(cold, warm)
        return [pair[0] for pair in runs]

    def replay(self, cases):
        checks = ['import ThorFrontRead', 'open ThorFrontRead ThorFrontDispatch ThorFrontFiles',
                  'set_option maxRecDepth 9000', 'set_option maxHeartbeats 8000000']
        for i, (files, flags, runs, mutations) in enumerate(cases):
            data = seq(f'("{Path(path).parent.name or "main"}",{list(text.encode())})'
                       for path, text in files)
            configs = seq(seq(f'("{k}",{str(v).lower()})' for k, v in cfg) for cfg in flags)
            checks += [f'def data{i} : List File := {data}',
                       f'def flags{i} : List Flags := {configs}',
                       f'def obs{i} : List (List Observation) := {report(runs)}',
                       f'example : accepts data{i} flags{i} obs{i} = true := by decide +kernel']
            for change in mutations:
                altered = copy.deepcopy(runs)
                change(altered)
                self.assertNotEqual(altered, runs)
                checks.append(f'#guard !accepts data{i} flags{i} {report(altered)}')
        self.prove(checks)

    def test_file_order(self):
        files = [('private.thor', LOCAL), ('shared.thor', PUBLIC), ('main.thor', CALLER)]
        cases = []
        for order in (files, files[::-1], files[1:]+files[:1]):
            runs = self.native(order, FLAGS)
            private = order.index(files[0])
            shared = order.index(files[1])
            for enabled, calls in zip([False, True, False, True], runs):
                self.assertEqual(len(calls), 2)
                for (file, _), target, plans, result in calls:
                    expected = private if file == private else shared
                    self.assertEqual(target[0], expected)
                    self.assertEqual(len(plans), 1)
                    self.assertEqual(plans[0][0][0], expected)
                    self.assertEqual(plans[0][1], [['T', 'int']] if enabled and file != private else [])
                    self.assertEqual(result, 'int')
            cases.append((order, FLAGS, runs, [
                lambda rs: rs.reverse(),
                lambda rs: rs[0][0][1].__setitem__(0, 99),
                lambda rs: rs[0][0][2][0][0].__setitem__(1, 0),
                lambda rs: rs[0].pop()]))
        hidden = [files[0], files[2]]
        runs = self.native(hidden, [[]])
        self.assertEqual(runs[0][-1][1:], [None, [], '?'])
        cases.append((hidden, [[]], runs, []))
        self.replay(cases)

    def test_declaration_overrides_private_file_default(self):
        cases = []
        for attr, visible in [('', False), ('@(private="file")', False),
                              ('@(private)', True), ('@(private="package")', True)]:
            code = ('#+private file\npackage main\n' + attr +
                    ' helper :: proc(x: int) -> int { return x+1 }\n'
                    'local :: proc(n: int) { _ = helper(n) }\n')
            files = [('other.thor', code), ('main.thor', CALLER)]
            runs = self.native(files, [[]])
            local, sibling = runs[0]
            self.assertEqual(local[3], 'int')
            if visible:
                self.assertEqual(sibling[1], local[1])
                self.assertEqual(sibling[2][0][:2], local[2][0][:2])
                self.assertEqual(sibling[2][0][2], [[[1, CALLER.index('n) }')]]])
                self.assertEqual(sibling[3], 'int')
            else:
                self.assertEqual(sibling[1:], [None, [], '?'])
            cases.append((files, [[]], runs, []))
        self.replay(cases)

    def test_override_at_runtime_and_during_evaluation(self):
        sibling = self.app/'a.thor'
        self.source.write_text('package main\nimport "core:fmt"\n'
                               'main :: proc(){ fmt.println(helper(1), #run helper(1)) }\n')
        for attr in ['@(private)', '@(private="package")', '@(private="file")', '']:
            sibling.write_text('#+private file\npackage main\n' + attr +
                               ' helper :: proc(i: int) -> int { return i+1 }\n')
            if attr in ('', '@(private="file")'):
                result = self.invoke('rust', 'check', directory=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Procedure 'helper' is private to its file", result.stderr)
                continue
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                result = self.invoke('rust', flags=flags, directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), '2 2')

    def test_private_member_is_named_only_in_the_group_file(self):
        sibling = self.app/'a.thor'
        original = """package main
import "core:fmt"
main :: proc() { fmt.println(choose(1), #run choose(1)) }
"""
        for header, privacy, export in [('#+private file\n', '', '@(private) '),
                                         ('', '@(private="file") ', '')]:
            sibling.write_text(f"""{header}package main
{privacy}member :: proc(i: int) -> int {{ return i+1 }}
{export}choose :: proc{{member}}
""")
            self.source.write_text(original)
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                result = self.invoke('rust', flags=flags, directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), '2 2')
            self.source.write_text(original.replace('#run choose', '#run member'))
            result = self.invoke('rust', 'check', directory=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Procedure 'member' is private to its file", result.stderr)

    def test_package_override_stays_hidden_from_external_callers(self):
        dep = self.app/'lib'
        dep.mkdir()
        (dep/'a.thor').write_text('#+private file\npackage lib\n'
                                  '@(private) helper :: proc(x: int) -> int { return x+1 }\n')
        self.source.write_text('package main\nimport "lib"\nmain :: proc(){ _ = #run lib.helper(1) }\n')
        result = self.invoke('rust', 'check', directory=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Procedure 'helper' is private to its package", result.stderr)

    def test_conditional_mutability_markers_follow_file_scope(self):
        local = self.app/'a.thor'
        branch = """package main
when #config(ALT,false) {
    @(private="file") values :> [2]int{2,3}
} else {
    @(private="file") values := [2]int{1,2}
}
first :: proc() -> int {return values[0]}
"""
        local.write_text(branch)
        self.source.write_text("""package main
import "core:fmt"
values := [2]int{0,1}
main :: proc(){ values[0] = 4; fmt.println(first(), values[0]) }
""")
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            for alt, expected in [('true', '2 4'), ('false', '1 4')]:
                result = self.invoke('rust', flags=[*flags, '-define:ALT='+alt], directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), expected)
        local.write_text(branch.replace('return values', 'values[0]=7; return values'))
        result = self.invoke('rust', 'check', flags=['-define:ALT=true'], directory=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('immutable storage', result.stderr)
        result = self.invoke('rust', flags=['-define:ALT=false'], directory=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), '7 4')

    def test_qualified(self):
        files = [('main.thor', '''package main
import "lib"
caller :: proc(n: int, f: f64) {
    _ = lib.pick(n)
    _ = lib.pick(f)
}
main :: proc() {}
'''), ('lib/a.thor', '''package lib
@(private="file") pick :: proc(x: int) -> int { return x }
'''), ('lib/b.thor', '''package lib
@(private="file") narrow :: proc(x: int) -> int { return x }
other :: proc(x: $T) -> T { return x }
pick :: proc{other,narrow}
''')]
        runs = self.native(files, [[]])
        for row in runs[0]:
            self.assertEqual(row[1][0], 2)
            self.assertEqual(row[2][0][0][0], 2)
        self.assertEqual([row[3] for row in runs[0]], ['int', 'f64'])
        self.replay([(files, [[]], runs, [lambda rs: rs[0][0][1].__setitem__(0, 1)])])

    def test_substitution(self):
        files = [('defs.thor', '''package main
same :: proc(a: $T, b: T) -> T { return a }
unbox :: proc(xs: []$Element) -> Element { return xs[0] }
deref :: proc(p: ^$X) -> X { return p^ }
pair :: proc(left: $Z, right: $A) -> A { return right }
'''), ('main.thor', '''package main
caller :: proc(i: int, f: f64, xs: [][]int, p: ^f64) {
    _ = same(i,i)
    _ = same(i,f)
    _ = same(f,1)
    _ = unbox(xs)
    _ = deref(p)
    _ = pair(right=f,left=i)
}
main :: proc() {}
''')]
        runs = self.native(files, [[]])
        self.assertEqual([c[3] for c in runs[0]], ['int', '?', 'f64', '[]int', 'f64', 'f64'])
        self.assertEqual(runs[0][1][2], [])
        self.assertEqual(runs[0][-1][2][0][1], [['A', 'f64'], ['Z', 'int']])
        self.replay([(files, [[]], runs, [
            lambda rs: rs[0][-1][2][0][2].reverse(),
            lambda rs: rs[0][-1][2][0][1][0].__setitem__(1, 'int'),
            lambda rs: rs[0][3].__setitem__(3, 'int'),
            lambda rs: rs[0][1].__setitem__(2, rs[0][0][2])])])

    def test_local_result_drives_next_overload(self):
        files = [('main.thor', """package main
probe :: proc(n: int, f: f64) {
    first := convert(n, f)
    second := identity(first)
    _ = choose(second)
}
main :: proc() {}
"""), ('other.thor', """package main
when #config(ALT, false) {
    convert :: proc(n: int, f: $T) -> T { return f }
} else {
    convert :: proc(n: $U, f: f64) -> U { return n }
}
identity :: proc(x: $V) -> V { return x }
left :: proc(x: int) -> bool { return true }
right :: proc(x: f64) -> int { return 1 }
choose :: proc{right,left}
""")]
        runs = self.native(files, FLAGS)
        for calls, alt in zip(runs, [False, True, False, True]):
            ty = 'f64' if alt else 'int'
            self.assertEqual([row[3] for row in calls], [ty, ty, 'int' if alt else 'bool'])
            self.assertEqual(calls[1][2][0][1], [['V', ty]])
        self.replay([(files, FLAGS, runs, [
            lambda rs: rs[0].__setitem__(2, rs[1][2]),
            lambda rs: rs[1].__setitem__(1, rs[0][1])])])

    def test_configured_generic_chain_in_fn_and_run(self):
        (self.app/'a.thor').write_text("""package main
when #config(ALT,false) {
    convert :: proc(n: int, f: $T) -> T { return f }
} else {
    convert :: proc(n: $U, f: f64) -> U { return n }
}
identity :: proc(x: $V) -> V { return x }
left :: proc(x: int) -> int { return x+1 }
right :: proc(x: f64) -> int { return int(x)+10 }
choose :: proc{right,left}
""")
        self.source.write_text("""package main
import "core:fmt"
probe :: fn(n:int, f:f64) -> int {
    first := convert(n, f)
    second := identity(first)
    return choose(second)
}
main :: proc(){fmt.println(probe(1,2), #run probe(1,2))}
""")
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            for alt, expected in [('false', '2 2'), ('true', '12 12'), ('false', '2 2')]:
                result = self.invoke('rust', flags=[*flags, '-define:ALT='+alt], directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), expected)

    def test_unresolved_initializer_cannot_certify_an_empty_body(self):
        source = """package main
left :: proc(x: int) -> bool { return true }
right :: proc(x: int) -> int { return 1 }
choose :: proc{right,left}
probe :: proc(n: int) { result := choose(n) }
"""
        checks = ['import ThorFrontRead', 'open ThorFrontRead', 'set_option maxRecDepth 9000',
                  'set_option maxHeartbeats 8000000']
        for i, expr in enumerate(['choose(n)', 'missing(n)', 'left(later)']):
            raw = list(source.replace('choose(n)', expr).encode())
            checks += [f'def src{i} : List File := [("main",{raw})]',
                       f'example : replay src{i} [[]] = none := by decide +kernel']
        self.prove(checks)

    def test_ranking(self):
        text = '''package main
fallback :: proc(x: $T) -> T { return x }
number :: proc(x: int) -> int { return x }
second :: proc(x: int) -> bool { return true }
pick :: proc{fallback,number}
both :: proc{second,number}
caller :: proc(n: int, f: f64) {
    _ = pick(n)
    _ = pick(f)
    _ = pick(7)
    _ = both(n)
    _ = both(f)
}
main :: proc() {}
'''
        cases = []
        for code in (text, text.replace('fallback,number', 'number,fallback')):
            files = [('main.thor', code)]
            runs = self.native(files, [[]])
            self.assertEqual([len(c[2]) for c in runs[0]], [1, 1, 1, 2, 0])
            self.assertEqual([c[3] for c in runs[0]], ['int', 'f64', 'int', '?', '?'])
            cases.append((files, [[]], runs, [
                lambda rs: rs[0][3][2].pop(),
                lambda rs: rs[0][3][2].reverse(),
                lambda rs: rs[0][0].__setitem__(2, rs[0][1][2])]))
        self.replay(cases)

    def test_nested_conditions(self):
        files = [('branch.thor', '''package main
when !#config(ALT, false) {
    when #config(SPECIAL, true) {
        step :: proc(x: int) -> int { return x }
    } else {
        step :: proc(x: f64) -> f64 { return x }
    }
} else {
    step :: proc(x: $X) -> X { return x }
}
'''), ('main.thor', '''package main
probe :: proc(n: int, f: f64) {
    _ = step(n)
    _ = step(f)
}
main :: proc() {}
''')]
        flags = [[], [('SPECIAL', False)], [('ALT', True)], [('SPECIAL', True), ('ALT', False)]]
        runs = self.native(files, flags)
        self.assertEqual([[c[3] for c in calls] for calls in runs],
                         [['int', '?'], ['?', 'f64'], ['int', 'f64'], ['int', '?']])
        self.replay([(files, flags, runs, [lambda rs: rs.__setitem__(0, rs[2])])])

    def test_private_runtime_and_run_agree(self):
        private = self.app/'a.thor'
        shared = self.app/'b.thor'
        private.write_text(LOCAL.replace('local :: proc(n: int) { _ = helper(n) }',
                                         'local :: proc() -> int { return helper(1) }'))
        shared.write_text('package main\nhelper :: proc(x: int) -> int { return x+2 }\n')
        self.source.write_text('''package main
import "core:fmt"
main :: proc() { fmt.println(local(), helper(1), #run helper(1)) }
''')
        for flags in ([], ['-disable-assert'], base.UNCHECKED, []):
            run = self.invoke('rust', flags=flags, directory=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout.strip(), '2 3 3')
        # Reuse the same cache after removing the only visible alternative.
        shared.unlink()
        result = self.invoke('rust', 'check', directory=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Procedure 'helper' is private to its file", result.stderr)
        self.assertIn('#run helper(1)', result.stderr)
        shared.write_text('package main\nhelper :: proc(x: int) -> int { return x+4 }\n')
        run = self.invoke('rust', directory=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.strip(), '2 5 5')

    def test_private_file_tag_and_selected_imports(self):
        dep = self.app/'lib'
        dep.mkdir()
        (dep/'a.thor').write_text('#+private file\npackage lib\nhelper :: proc(x: int) -> int { return x+1 }\n')
        (dep/'b.thor').write_text('package lib\nhelper :: proc(x: int) -> int { return x+3 }\n')
        (self.app/'a.thor').write_text('package main\n@(private="file") helper :: proc(x: int) -> int { return x+2 }\n')
        self.source.write_text('''package main
import "core:fmt"
import "lib" / helper
main :: proc() { fmt.println(#run lib.helper(1), #run helper(1)) }
''')
        result = self.invoke('rust', directory=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), '4 4')
        (dep/'b.thor').unlink()
        self.source.write_text(self.source.read_text().replace(' / helper', '').replace(', #run helper(1)', ''))
        result = self.invoke('rust', 'check', directory=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('private to its file', result.stderr)

    def test_shape_combinations(self):
        # Each group has a concrete overload, a shaped binder and a
        # catch-all. Vary element and constructor separately.
        cases = []
        for shape, other in [('[]', '^'), ('^', '[]'), ('[dynamic]', '[]'), ('[][]', '[]')]:
            defs = f'''package main
exact :: proc(x: {shape}int) -> int {{ return 1 }}
inner :: proc(x: {shape}$T) -> T {{ return x{("^" if shape == "^" else "[0]" * shape.count("["))} }}
fallback :: proc(x: $U) -> U {{ return x }}
pick :: proc{{fallback,inner,exact}}
'''
            driver = f'''package main
probe :: proc(a: {shape}int, b: {shape}f64, c: {other}i32, d: bool) {{
    _ = pick(a)
    _ = pick(b)
    _ = pick(c)
    _ = pick(d)
}}
main :: proc() {{}}
'''
            files = [('defs.thor', defs), ('main.thor', driver)]
            runs = self.native(files, [[]])
            self.assertEqual([row[3] for row in runs[0]], ['int', 'f64', other+'i32', 'bool'])
            self.assertEqual([row[2][0][1] for row in runs[0]],
                             [[], [['T', 'f64']], [['U', other+'i32']], [['U', 'bool']]])
            cases.append((files, [[]], runs, []))
        self.replay(cases)
