"""Allocator selection, value copies, and checked stops in whole-project vet."""
from itertools import product
import json
import unittest

from tests import test_project_memory_verdict as project, test_rust_compiler as native
from tests.test_vet_composed_calls import reviewed_assignment_order

SLICE = 'import "core:slice"'
POOL = 'import pool "core:mem/virtual"'
ARENA = 'a: pool.Arena; pool.arena_init_growing(&a) or_panic; '
DESTROY = 'pool.arena_destroy(&a); '
SELECT = 'context.allocator = pool.arena_allocator(&a); '


class AllocatorCopies(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    check = project.ProjectMemoryVerdictTests.check

    def test_explicit_current_allocator(self):
        for arg in ('xs, context.allocator', 'xs, allocator=context.allocator',
                    'a=xs, allocator=context.allocator', 'xs[1:], context.allocator'):
            start = f'xs:=make([]int,2); ys:=slice.clone({arg}); delete(xs); '
            with self.subTest(arg=arg):
                self.check(start + 'defer delete(ys); _=ys[0]', 'safe', declarations=SLICE)
                self.check(start + 'delete(ys); _=ys[0]', 'unsafe', declarations=SLICE)

    def test_unrecognized_allocator_is_not_the_default(self):
        for arg in ('context.temp_allocator', 'allocator=context.temp_allocator'):
            self.check(f'xs:=make([]int,2); ys:=slice.clone(xs,{arg}); delete(xs); _=ys[0]',
                       'undetermined', declarations=SLICE)

    def test_current_allocator_and_failure_continuations(self):
        for suffix in ('', ' or_panic', ' or_else panic("allocation")'):
            for arg in ('context.allocator', 'allocator=context.allocator'):
                with self.subTest(check=suffix, arg=arg):
                    body = (f'xs:=make([]int,2,{arg}){suffix}; '
                            f'ys:=slice.clone(xs,{arg}){suffix}; delete(xs); ')
                    self.check(body + 'defer delete(ys); _=ys[0]', 'safe', declarations=SLICE)
                    self.check(body + 'delete(ys); _=ys[0]', 'unsafe', declarations=SLICE)
        self.check('x:=make([]int,2); y:=slice.clone(allocator=context.allocator,a=x); '
                   'delete(x); defer delete(y); _=y[0]', 'safe', declarations=SLICE)
        self.check('x:=make([]int,2); y:=slice.clone(x[:0], context.allocator); '
                   'delete(x); delete(y)', 'safe', declarations=SLICE)
        self.check('x:=make([]int,2,context.temp_allocator); _=x[0]', 'undetermined')

    def test_arena_clone_lifetime(self):
        for context, args in [('', ', pool.arena_allocator(&a)'),
                              ('', ', allocator=pool.arena_allocator(&a)'),
                              (SELECT, ''), (SELECT, ', context.allocator')]:
            base = ('xs:=make([]int,2); defer delete(xs); ' + ARENA + context +
                    'ys:=slice.clone(xs' + args + '); ')
            for cleanup, verdict in [('defer ' + DESTROY, 'safe'), (DESTROY, 'unsafe'),
                                     ('pool.arena_free_all(&a); ', 'unsafe')]:
                with self.subTest(context=context, args=args, cleanup=cleanup):
                    self.check(base + cleanup + '_=ys[0]', verdict, declarations=SLICE+'\n'+POOL)

    def test_distinct_generations_and_owners(self):
        d = SLICE+'\n'+POOL
        header = ARENA+'defer '+DESTROY
        original = header+'xs:=make([]int,2,pool.arena_allocator(&a)) or_panic; '
        self.check(original + 'ys:=slice.clone(xs); defer delete(ys); pool.arena_free_all(&a); _=ys[0]',
                   'safe', declarations=d)
        self.check(original + 'pool.arena_free_all(&a); ys:=slice.clone(xs); _=ys[0]',
                   'unsafe', declarations=d)
        prefix = (header+'x:=make([]int,2); defer delete(x); '
                  'ys:=slice.clone(x,pool.arena_allocator(&a)) or_panic; '
                  'pool.arena_free_all(&a); zs:=slice.clone(x,pool.arena_allocator(&a)); ')
        self.check(prefix + '_=zs[0]', 'safe', declarations=d)
        self.check(prefix + '_=ys[0]', 'unsafe', declarations=d)
        self.check(header + 'xs:=make([]int,2); defer delete(xs); '
                   'ys:=slice.clone(xs,pool.arena_allocator(&a)); delete(ys)',
                   'undetermined', declarations=d)

    def test_slice_headers_share_rows_not_slots(self):
        prefix = ('rows:=make([][]int,2) or_panic; a:=make([]int,3) or_panic; '
                  'b:=make([]int,3) or_panic; rows[0]=a; rows[1]=a[1:]; '
                  'other:=slice.clone(rows[1:]) or_panic; defer delete(other); ')
        for dest, free, verdict in [('rows[1]', 'a', 'unsafe'), ('rows[1]', 'b', 'safe'),
                                    ('other[0]', 'a', 'safe'), ('other[0]', 'b', 'unsafe')]:
            with self.subTest(dest=dest, free=free):
                other = 'a' if free == 'b' else 'b'
                self.check(prefix + f'{dest}=b; delete(rows); delete({free}); defer delete({other}); '
                           '_=other[0][0]', verdict, declarations=SLICE)
        for n, verdict in [(7, 'unsafe'), (0, 'safe')]:
            self.check(prefix + 'defer delete(a); defer delete(b); delete(rows); a[1]=7; '
                       f'if other[0][0]=={n} {{ delete(a) }}', verdict, declarations=SLICE)

    def test_independent_allocator_matrix(self):
        # The observed row depends only on the chosen outer table and the
        # shared child. Resetting the unselected table alone is harmless.
        for inner, original, clone, reset, use_copy in product((False, True), repeat=5):
            def allocate(name, call, arena):
                args = ',pool.arena_allocator(&a)' if arena else ''
                cleanup = '' if arena else f'defer delete({name}); '
                return f'{name}:={call}{args}) or_panic; {cleanup}'

            code = (ARENA + 'defer ' + DESTROY
                    + allocate('row', 'make([]int,2', inner)
                    + allocate('rows', 'make([][]int,1', original)
                    + 'rows[0]=row; '
                    + allocate('ys', 'slice.clone(rows', clone)
                    + ('pool.arena_free_all(&a); ' if reset else '')
                    + ('_=ys[0][0]' if use_copy else '_=rows[0][0]'))
            stale = reset and (inner or (clone if use_copy else original))
            with self.subTest(inner=inner, original=original, clone=clone,
                              reset=reset, use_copy=use_copy):
                self.check(code, 'unsafe' if stale else 'safe', declarations=SLICE+'\n'+POOL)

    def test_overlapping_header_copies_and_zero_slots(self):
        start = ('rows:=make([][]int,3) or_panic; defer delete(rows); '
                 'a:=make([]int,2) or_panic; b:=make([]int,1) or_panic; rows[0]=a;rows[1]=b; ')
        for index, verdict in [(1, 'safe'), (2, 'unsafe')]:
            self.check(start + f'copy(rows[1:],rows[:2]);delete(b);defer delete(a);_ = rows[{index}][0]',
                       verdict)
        self.check(start+'copy(rows[0:1],rows[2:]);delete(a);defer delete(b);_=rows[0][0]', 'safe')
        self.check(start+'copy(rows[:2],rows[1:]);delete(b);defer delete(a);_=rows[0][0]', 'unsafe')

    def test_pointer_slots_copy_pointers_not_pointees(self):
        for ty, decl, read in [('int', SLICE, 'ys[0]^'),
                               ('Node', SLICE+'\nNode :: struct { n: int }', 'ys[0].n')]:
            prefix = (f'p:=new({ty}) or_panic; xs:=make([]^{ty},1) or_panic; xs[0]=p; '
                      'ys:=slice.clone(xs); defer delete(ys); xs[0]=nil; delete(xs); ')
            with self.subTest(ty=ty):
                self.check(prefix + 'defer free(p); _='+read, 'safe', declarations=decl)
                self.check(prefix + 'free(p); _='+read, 'unsafe', declarations=decl)

    def test_copied_record_fields_have_independent_slots(self):
        decl = SLICE+'\nRow :: struct { data: []int, ptr: ^int }'
        prefix = ('row:=make([]int,2) or_panic; p:=new(int) or_panic; '
                  'xs:=make([]Row,1) or_panic; xs[0]=Row{row,p}; '
                  'ys:=slice.clone(xs) or_panic; defer delete(ys); '
                  'xs[0].data=nil; xs[0].ptr=nil; delete(xs); ')
        for cleanup, read, verdict in [
                ('defer delete(row); defer free(p)', 'ys[0].data[0]', 'safe'),
                ('delete(row); defer free(p)', 'ys[0].data[0]', 'unsafe'),
                ('defer delete(row); defer free(p)', 'ys[0].ptr^', 'safe'),
                ('defer delete(row); free(p)', 'ys[0].ptr^', 'unsafe')]:
            with self.subTest(cleanup=cleanup, read=read):
                self.check(prefix+cleanup+'; _='+read, verdict, declarations=decl)

    def test_copy_dynamic_rows_keeps_original_generation(self):
        prefix = (ARENA + 'defer ' + DESTROY + SELECT +
                  'rows:=make([][dynamic]int,1) or_panic; append(&rows[0],1); '
                  'ys:=slice.clone(rows); ')
        for suffix, verdict in [('_=ys[0][0]', 'safe'),
                                ('append(&rows[0],2); _=ys[0][0]', 'undetermined'),
                                ('pool.arena_free_all(&a); _=ys[0][0]', 'unsafe')]:
            with self.subTest(suffix=suffix):
                self.check(prefix + suffix, verdict, declarations=SLICE+'\n'+POOL)

    def test_plain_elements_and_borrowed_literals(self):
        for ty, x in [('u8', '3'), ('i16', '5'), ('string', '"a"')]:
            self.check(f'xs:=make([]{ty},1); xs[0]={x}; ys:=slice.clone(xs); '
                       'defer delete(ys); delete(xs); _=ys[0]', 'safe', declarations=SLICE)

    def test_native_header_semantics(self):
        # Compare distinct outer slots with the shared child values in
        # actual generated code. Only valid, positive inputs run natively.
        code = """package main
import "core:slice"
import pool "core:mem/virtual"
Row :: struct {data: []int, ptr: ^int}
main :: proc() {
    a: pool.Arena
    pool.arena_init_growing(&a) or_panic
    defer pool.arena_destroy(&a)
    row := make([]int, 3) or_panic
    defer delete(row)
    ptr := new(int) or_panic
    defer free(ptr)
    src := make([]Row, 1) or_panic
    src[0] = Row{row, ptr}
    dst := slice.clone(src, pool.arena_allocator(&a)) or_panic
    src[0].ptr = nil
    src[0].data = nil
    delete(src)
    rows := make([][]int, 2) or_panic
    rows[1] = row[1:]
    ys := slice.clone(rows[1:], allocator=context.allocator) or_panic
    defer delete(ys)
    delete(rows)
    row[1] = 51
    ptr^ = 37
    if dst[0].ptr^ != 37 || dst[0].data[1] != 51 || ys[0][0] != 51 {
        panic("wrong header copy")
    }
}
"""
        self.source.write_text(code)
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', flags=['--track-allocations=basic', *flags])
                self.assertEqual(run.returncode, 0, run.stderr[:1200])
                self.assertEqual(run.stderr, '')


class OrderedStops(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    prefix = 'xs:=make([]int,2); defer delete(xs); other:=make([]int,1); delete(other); '
    helper = 'bad::proc()->int { x:=make([]int,1); delete(x); return x[0] }'

    def packet(self, body, verdict, declarations='', flags=()):
        self.source.write_text(f'package main\n{declarations}\nmain::proc(){{\n{self.prefix}{body}\n}}\n')
        run = self.invoke('rust', 'vet', ['--vet=lifetime,leak', '--unverified', '-json-errors', *flags])
        self.assertEqual(run.returncode, 3 if verdict == 'unsafe' else 0, run.stderr)
        data = json.loads(run.stderr)
        self.assertEqual(data['memory_safety']['verdict'], verdict, data)
        self.assertNotIn('_proof_sites', run.stderr)
        return [e['msgs'][0] for e in data['errors'] if e['code'] == 'thor/lifetime']

    def test_mask_only_skipped_reads(self):
        for code in ('_=xs[4];_=other[0]', 'a:=xs[4]; b:=other[0]; xs[0],xs[1]=a,b',
                     '_=xs[4]==0 && other[0]==0', '_=xs[4]==0 || other[0]==0'):
            with self.subTest(body=code):
                messages = self.packet(code, 'safe')
                self.assertTrue(any('extent' in m for m in messages), messages)
                self.assertFalse(any('after its lifetime' in m for m in messages), messages)
        for body in ('_=other[0];_=xs[4]', '_=other[0]==0 && xs[4]==0',
                     'if len(xs)==0 { _=xs[4] }; _=other[0]'):
            messages = self.packet(body, 'unsafe')
            self.assertTrue(any('after its lifetime' in m for m in messages), messages)

    def test_no_suppression_by_unrelated_or_partial_proofs(self):
        cases = [('_=xs[4];_=bad()', 'safe', self.helper, ()),
                 ('_=xs[4];_=other[0]', 'undetermined', '', ('-no-bounds-check',)),
                 ('xs[0],xs[1]=xs[4],bad()', 'undetermined', self.helper, ()),
                 ('xs[0],xs[1]=bad(),xs[4]', 'undetermined', self.helper, ())]
        for body, verdict, declarations, opts in cases:
            with self.subTest(body=body):
                m = self.packet(body, verdict, declarations, opts)
                self.assertTrue(any('after its lifetime' in x for x in m), m)

    def test_reviewed_slots(self):
        reviewed = reviewed_assignment_order()
        for body, expected in [
                ('xs[0],xs[1]=xs[4],other[0]', 'safe'),
                ('xs[0],xs[1]=other[0],xs[4]', 'unsafe'),
                ('xs[4],xs[1]=other[0],xs[1]', 'safe'),
                ('xs[0],xs[4]=other[0],xs[1]', 'safe')]:
            with self.subTest(body=body):
                m = self.packet(body, expected if reviewed else 'undetermined')
                self.assertTrue(any('extent' in x for x in m), m)
                self.assertEqual(any('after its lifetime' in x for x in m), not reviewed or expected=='unsafe')

    def test_pending_store_does_not_make_skipped_reads_reachable(self):
        # The stale destination is pending. A trap during evaluation can
        # prevent the store, and on a reviewed backend it skips later reads.
        for dest in ('other[0],xs[1]', 'xs[1],other[0]'):
            for later in ('xs[0]', 'other[0]'):
                with self.subTest(destination=dest, later=later):
                    self.packet(f'{dest}=xs[4],{later}', 'undetermined')
            self.packet(f'{dest}=xs[0],xs[1]', 'unsafe')
            self.packet(f'{dest}=other[0],xs[4]',
                        'unsafe' if reviewed_assignment_order() else 'undetermined')

    def test_native_assignment_order(self):
        # In-bounds marker calls make every operand observable, including
        # optimized builds. No invalid memory access is run.
        self.source.write_text("""package main
import "core:fmt"
index :: proc(i: int) -> int { fmt.print(i); return i }
main :: proc() {
    a:=[4]int{3, 5, 7, 9}
    a[index(0)],a[index(1)]=a[index(2)],a[index(3)]
    if a[0]!=7 || a[1]!=9 {panic("slot order")}
}
""")
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', flags=flags)
                self.assertEqual(run.returncode, 0, run.stderr[:900])
                self.assertEqual(run.stdout, '0123')
