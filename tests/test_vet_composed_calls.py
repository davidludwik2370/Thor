"""Whole-project checks for the combined lowering fixtures and smaller variants."""
import json
import subprocess
import unittest

from tests import test_practical_memory_lowering as fixtures, test_rust_compiler as native
from tests import test_project_memory_verdict as project


def reviewed_assignment_order():
    version = subprocess.check_output(['odin', 'version'], text=True).strip()
    if version.endswith(' version dev-2026-10:8169255b9+3c6fe188d+c4ce84ed9'):
        return True
    build, _, revision = version.rpartition(':')
    pins = {'dev-2026-10': '8169255b97b85d6a08691d99764f51fb01f92b5a',
            'dev-2026-12': '0cb00f88951f916d16aa08739f4550b7a975e555'}
    return (' version ' in build and len(revision) >= 9
            and pins.get(build.rsplit(' version ', 1)[-1], '').startswith(revision))


class ComposedCalls(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    check = project.ProjectMemoryVerdictTests.check

    def report(self, code, verdict="safe", *extra):
        self.source.write_text(code)
        run = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified', '-json-errors',
                                         '--comptime=required', *extra])
        self.assertEqual(run.returncode, 3 if verdict == 'unsafe' else 0, run.stderr)
        data = json.loads(run.stderr)
        self.assertEqual(data['memory_safety']['verdict'], verdict, data)
        return data

    def test_constant_table_at_checked_calls(self):
        self.report(fixtures.BORROW)
        d = "TABLE :: []int{7,8}\nALIAS :: TABLE\nread :: fn(data: []int) -> int { data[0] }"
        for name in ('TABLE', 'ALIAS'):
            self.check(f'_=read({name})', 'safe', declarations=d)
        self.check('xs:=make([]int,1); TABLE :> xs[:]; delete(xs); _=read(TABLE)',
                   'unsafe', declarations=d)
        self.check('_=read(TABLE); delete(TABLE)', 'undetermined', declarations=d)
        self.check('_=read(TABLE); xs:=make([]int,1); delete(xs); _=read(xs)',
                   'undetermined', declarations=d)

    def test_named_owner_after_defer(self):
        self.report(fixtures.NAMED)
        decl = 'build :: fn(n:int)->(xs:[]int){xs=make([]int,n);return}'
        for mode in ('#runtime ', '#run ', ''):
            with self.subTest(mode=mode):
                self.check(f'x:={mode}build(2);defer delete(x);_=x[0]', 'safe',
                           declarations=decl, flags=['--comptime=required'])

    def test_caller_must_keep_ownership_live(self):
        for s, owner in [(fixtures.NAMED, 'a'), (fixtures.NAMED, 'c'),
                         (fixtures.GROW, 'b'), (fixtures.BORROW, 'a')]:
            with self.subTest(owner=owner, fixture=s.splitlines()[2]):
                code = s.replace(f'defer delete({owner})', f'delete({owner})')
                packet = self.report(code, 'undetermined')
                self.assertTrue(any(e['certainty'] == 'definite' and e['code'] == 'thor/lifetime'
                                    for e in packet['errors']), packet)

    def test_scratch_relocation_requires_checked_proof(self):
        for opts in ((), ('-no-bounds-check',), ()):
            packet = self.report(fixtures.GROW, 'undetermined' if opts else 'safe', *opts)
            warnings = [e for e in packet['errors'] if e['code'] == 'thor/lifetime-unknown']
            self.assertEqual([e['pos']['line'] for e in warnings], [13] if opts else [])

    def test_ordinary_call_retains_relocation_obligation(self):
        program = """package main
make_list :: proc() -> [dynamic]int {
    xs: [dynamic]int
    append(&xs, 1)
    reserve(&xs, 65)
    return xs
}
main :: proc() {
    xs := make_list()
    defer delete(xs)
}
"""
        d = self.report(program, 'undetermined')
        self.assertTrue(any('capacity change' in e['msgs'][0] for e in d['errors']), d)

    def test_parallel_integer_slots(self):
        start = 'xs:=make([dynamic]int,2,2);defer delete(xs);xs[0],xs[1]=3,7;'
        for swap in ('xs[0],xs[1]=xs[1],xs[0]', 'xs[-1],xs[0]=xs[0],xs[1]',
                     'ys:=xs[1:];ys[0],xs[0]=xs[0],xs[1]'):
            for n, verdict in ((3, 'unsafe'), (7, 'safe')):
                with self.subTest(swap=swap, n=n):
                    self.check(start + swap + f'; if xs[1]=={n} {{delete(xs)}}', verdict)
        self.check(start + 'ys:=xs[:];ys[0],xs[0]=xs[1],xs[0]', 'undetermined')
        self.check(start + 'reserve(&xs,30);append(&xs,1);xs[1],xs[2]=xs[2],xs[1]', 'safe')

    def test_parallel_mixed_effects_stay_unresolved(self):
        self.check('xs:=make([dynamic]int,2,2); defer delete(xs); xs[0],xs[1]=f(),5',
                   'undetermined', declarations='f :: proc() -> int {return 3}')

    def test_clone_is_a_snapshot_of_the_selected_view(self):
        d = 'import "core:slice"'
        for n, verdict in [(3, 'safe'), (7, 'unsafe')]:
            self.check('xs:=make([]int,2); xs[0],xs[1]=3,7; ys:=slice.clone(xs[1:]); '
                       'xs[1]=3; delete(xs); defer delete(ys); '
                       f'if ys[0]=={n} {{delete(ys)}}', verdict, declarations=d)

    def test_swap_and_late_reads(self):
        self.report(fixtures.SWAP)
        self.report(fixtures.SWAP.replace('x, y := xs[1:], saved', 'x, y, z := xs[1:], saved, original[:]')
                    .replace('x, y = y, x', 'x, y, z = y, z, x'))
        self.report(fixtures.SWAP.replace('slice.clone(xs[:])', 'slice.clone(xs[1:])')
                    .replace('original[1:]', 'original[:]'))
        stale = fixtures.SWAP.replace('saved := original[1:]', 'saved := xs[1:]')
        packet = self.report(stale, 'unsafe')
        self.assertTrue(any('capacity change' in e['msgs'][0] for e in packet['errors']), packet)
        for cleanup in ('delete(original)', 'defer delete(original)'):
            with self.subTest(cleanup=cleanup):
                code = fixtures.SWAP.replace('defer delete(original)', '')
                code = code.replace('fmt.println(xs[:], saved)', cleanup)
                self.report(code, 'unsafe')

    def test_bounds_trap_and_stale_sibling_follow_reviewed_order(self):
        start = 'xs:=make([]int,2);defer delete(xs);other:=make([]int,1);delete(other);'
        reviewed = reviewed_assignment_order()
        for pair, verdict in [('xs[4],other[0]', 'safe'), ('other[0],xs[4]', 'unsafe')]:
            with self.subTest(pair=pair):
                self.check(start + 'xs[0],xs[1]=' + pair, verdict if reviewed else 'undetermined')
        self.check(start + 'xs[0],xs[1]=other[0],xs[0]', 'unsafe')

    def test_deferred_read_tracks_the_last_binding(self):
        # Exhaust the slot choices independently of the implementation.
        # Growth can move xs, but it cannot affect the cloned allocation.
        for grow in (False, True):
            for xy in ('x', 'y'):
                for first in (0, 1):
                    for second in (0, 1):
                        for swaps in (0, 1, 2):
                            origins = [first, second]
                            values = ['xs[:]', 'copy[:]']
                            read = int(xy == 'y') ^ (swaps % 2)
                            verdict = 'unsafe' if grow and origins[read] == 0 else 'safe'
                            code = f"""package main
import "core:fmt"
import "core:slice"
main :: proc() {{
    xs:=make([dynamic]int,2,2)
    defer delete(xs)
    xs[0],xs[1]=7,11
    copy:=slice.clone(xs[:])
    defer delete(copy)
    x,y:={values[first]},{values[second]}
    defer fmt.println({xy})
    {'reserve(&xs,64)' if grow else ''}
    {'x,y=y,x; ' * swaps}
}}
"""
                            with self.subTest(grow=grow, xy=xy, origins=origins, swaps=swaps):
                                self.report(code, verdict)

    def test_clone_requires_the_real_library_and_supported_layout(self):
        for header, name in [('import "core:slice" / clone', 'clone'),
                             ('import seq "core:slice"', 'seq.clone')]:
            self.check('xs:=make([]int,2); ys:=' + name +
                       '(xs); defer delete(ys); delete(xs); _=ys[0]', 'safe', declarations=header)
        self.check('xs:=make([]int,2); ys:=clone(xs); delete(xs); _=ys[0]', 'unsafe',
                   declarations='clone :: proc(xs: []int) -> []int { return xs }')
        d = 'import "core:slice"'
        self.check('xs:=make([]int,2); delete(xs); ys:=slice.clone(xs); _=ys[0]',
                   'unsafe', declarations=d)
        self.check('xs:=make([][]int,1); a:=make([]int,2); xs[0]=a; '
                   'ys:=slice.clone(xs); delete(a); _=ys[0][0]', 'unsafe', declarations=d)
        self.check('xs:=make([]int,2); ys:=slice.clone(xs, context.allocator); '
                   'delete(xs); defer delete(ys); _=ys[0]', 'safe', declarations=d)
