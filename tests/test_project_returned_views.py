"""Checked entry proofs for proc results that borrow an argument. Negative cases are vetted only."""
import json
import unittest
from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base

TAIL = 'tail :: proc(xs: []int) -> []int { return xs[1:] }\n'
WINDOW = '''part :: proc(xs: []int, lo, hi: int) -> []int {
    v := xs[lo:hi]
    return v
}
'''
PICK = '''pick :: proc(a,b: []int, first: bool) -> []int {
    if first { return a }
    return b
}
'''
GROW = 'a: [dynamic]int; defer delete(a); append(&a, 1); append(&a, 2); '
FIXED = 'a: [5]int; b: [8]int; '
INDEX_HELPERS = """window :: proc(xs: []int, log: ^int) -> []int {
    log^ = log^ * 10 + 1
    return xs[1:]
}
position :: proc(log: ^int) -> int {
    log^ = log^ * 10 + 2
    return -1
}
"""
INDEX_BODY = """items := [2, 4, 6]
    order := 0
    item := window(items[:], &order)[position(&order)]
"""


class ReturnedViewTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check

    def not_verified(self, body, declarations=TAIL):
        self.source.write_text(f'package main\n{declarations}\nmain :: proc() {{\n{body}\n}}\n')
        run = self.invoke('rust','vet',['--unverified','-json-errors'])
        self.assertIn(run.returncode,(0,3),run.stderr)
        report=json.loads(run.stderr)['memory_safety']
        self.assertIn(report['verdict'],('unsafe','undetermined'), report)
        return report

    def test_stack_view_and_forwarding(self):
        helpers = TAIL+WINDOW+'''forward :: proc(q: []int,n:int) -> []int {
            h := part(q, n, len(q))
            return tail(h)
        }'''
        self.check('backing: [4]int; view := tail(backing[:]); view[0] = 8','safe',declarations=TAIL)
        for start in ('0','1','2'):
            with self.subTest(start=start):
                self.check(FIXED+f'v := forward(a[:],{start}); sub := v[0:1]; alias := sub; alias[0] += 2; _ = len(alias); _=v[0]', 'safe', declarations=helpers)

    def test_views_of_more_than_one_argument_and_named_order(self):
        for body in ('if first {return a}; return b','return first ? a[:] : b'):
            helpers = 'pick :: proc(a,b:[]int,first:bool)->[]int {'+body+'}'
            call='v:=pick(first=false,b=b[:],a=a[:]); alias:=v; alias[0]=6; for x in v { _=x }; '
            self.check(FIXED+call, 'safe', declarations=helpers)
            both=GROW+'b:[3]int; '
            for owner in ('a','b'):
                # Choose either formal as the dynamic source. A cache hit must rebind at the call site.
                args=('a[:],b[:]' if owner=='a' else 'b[:],a[:]')
                with self.subTest(body=body,owner=owner):
                    self.not_verified(both+'v:=pick('+args+',true); append(&a,3); _=v[0]',helpers)

    def test_growth_at_last_use_and_loop_back_edges(self):
        for body in (
            'v:=tail(a[:]); v[0]=7; append(&a,3)',
            '{v:=tail(a[:]); _=v[0]}; append(&a,3)',
            'for i in 0..<2 { v:=tail(a[:]); _=v[0]; append(&a,i) }',
        ):
            with self.subTest(body=body): self.check(GROW+body,'safe',declarations=TAIL)
        for body in (
            'v:=tail(a[:]); append(&a,3); _=v[0]',
            'v:=tail(a[:]); alias:=v; append(&a,3); _=alias[0]',
            'v:=tail(a[:]); for i in 0..<2 { _=v[0]; append(&a,i) }',
            'v:=tail(a[:]); for x in v { append(&a,x) }',
            'v:=tail(a[:]); if len(a)>0 { append(&a,7) }; v[0]=0',
        ):
            with self.subTest(body=body): self.not_verified(GROW+body)

    def test_growth_diagnostic_points_to_the_mutation(self):
        report = self.not_verified(GROW+'v:=tail(a[:]); append(&a,3); _=v[0]')
        self.assertEqual(report['verdict'], 'undetermined')
        self.assertTrue(any(reason['operation'] == 'append(&a,3)' and
                            "returned slice 'v'" in reason['message']
                            for reason in report['undetermined']), report)

    def test_release_trace(self):
        report=self.check('a:=make([]int,4); v:=tail(a); alias:=v[:]; delete(a); _=alias[0]',
                          'unsafe',declarations=TAIL)
        self.assertIn('release',report['trace'][-1]['message'].lower())

    def test_only_an_argument_view_can_be_forwarded(self):
        helpers=TAIL+'wrap :: proc(xs: []int)->[]int { return tail(xs) }'
        for old,new in [
            ('return xs[1:]','delete(xs); return xs[1:]'),
            ('return xs[1:]','return make([]int,4)'),
            ('return tail(xs)','x:=tail(xs); delete(x); return x'),
        ]:
            with self.subTest(new=new):
                # A fresh heap result is safe in itself, but here the caller deletes
                # a partial view/stack borrow. It must never get a blanket slice proof.
                self.not_verified(FIXED+'v:=wrap(a[:]); delete(v); _=v[0]',helpers.replace(old,new))
        self.not_verified(FIXED+'v:=wrap(a[:]); v[0]=2',helpers.replace('return tail(xs)','delete(xs); return tail(xs)'))
        self.check(FIXED+'v:=wrap(a[:]); v[0]=2','undetermined',declarations=helpers,flags=['-no-bounds-check'])

    def test_only_result_roots_are_locked(self):
        first='first :: proc(keep, other: []int) -> []int { return keep[1:] }'
        self.check(GROW+'b:[4]int; v:=first(b[:],a[:]); append(&a,3); v[0]=6','safe',declarations=first)
        self.not_verified(GROW+'b:[4]int; v:=first(a[:],b[:]); append(&a,3); v[0]=6', first)

    def test_direct_consumers_and_type_aliases(self):
        helpers = """Rows :: []i32
        Other :: Rows
        middle :: proc(input: Other) -> Rows { return input[1:len(input)-1] }
        project :: middle"""
        self.check('backing: [5]i32; part :> project(backing[:]); _=part[0]; '
                   '_=len(project(backing[:])); _=project(backing[:])[1]',
                   'safe', declarations=helpers)

    def test_temporary_view_with_computed_index(self):
        for local in (True, False):
            decl, prefix = ('', INDEX_HELPERS) if local else (INDEX_HELPERS, '')
            for flags in ([], ['-disable-assert']):
                with self.subTest(local=local, flags=flags):
                    self.check(prefix + INDEX_BODY + '_ = item', 'safe',
                               declarations=decl, flags=flags)
        self.check(INDEX_HELPERS + INDEX_BODY + '_ = item', 'undetermined',
                   flags=['-no-bounds-check'])

    def test_forwarded_borrow_and_cached_index_recheck_actuals(self):
        helpers = INDEX_HELPERS + """choose :: proc(counter: ^int, xs: []int) -> int {
            link := counter
            if len(xs) > 1 { return position(link) }
            return 0
        }
        """
        setup = 'items: [5]int; n := 0; p := &n; '
        access = '_ = window(log=p, xs=items[:])[choose(xs=items[:], counter={}) + 0]; '
        for local in (True, False):
            with self.subTest(local=local):
                decl, prefix = ('', helpers) if local else (helpers, '')
                first = prefix + setup + access.format('p')
                self.check(first + access.format('&n'), 'safe', declarations=decl)
                self.not_verified(first + access.format('nil'), decl)

    def test_local_index_summaries_follow_declarations(self):
        # Two disjoint blocks can bind the same name to different procedures.
        # Reusing the first summary by spelling would miss a deferred release.
        block = """{
            position :: proc(xs: []int) -> int { return len(xs) - 1 }
            a := make([]int, 4)
            item := tail(a)[position(a)]
            _ = item
            delete(a)
        }
        """
        self.check(block + block, 'safe', declarations=TAIL)
        second = block.replace('delete(a)', '').replace('return len(xs)', 'defer delete(xs); return len(xs)')
        self.not_verified(block + second, TAIL)

    def test_index_effects_cannot_invalidate_a_temporary_view(self):
        # Returning a number does not by itself prove that a helper preserves
        # the receiver. In particular, deferred work runs before the read.
        for effect in ('delete(xs)', 'defer delete(xs)', 'if len(xs) > 0 { delete(xs) }'):
            helpers = TAIL + 'offset :: proc(xs: []int) -> int { ' + effect + '; return 0 }'
            with self.subTest(effect=effect):
                report = self.not_verified('a:=make([]int,3); _=tail(a)[offset(a)]', helpers)
                if report['verdict'] == 'undetermined':
                    self.assertTrue(any(item['operation'] == 'offset(a)' and
                                        'index' in item['message'] for item in report['undetermined']), report)
        grow = 'offset :: proc(xs: ^[dynamic]int) -> int { append(xs, 3); return 0 }'
        self.not_verified(GROW + '_=tail(a[:])[offset(&a)]', TAIL + grow)
        self.not_verified(INDEX_HELPERS.replace('return xs[1:]', 'delete(xs); return xs[1:]')
                          + INDEX_BODY + '_ = item', '')

    def test_computed_index_runs_once_after_the_receiver(self):
        self.source.write_text('package main\nimport "core:fmt"\nmain :: proc() {\n'
                               + INDEX_HELPERS + INDEX_BODY + 'fmt.println(item, order)\n}\n')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.split(), ['6', '12'])

    def test_bound_origin_matrix(self):
        # Rebinding a cached summary at a new call must preserve exactly the
        # possible origins, including forwarded aliases and named arguments.
        setup = GROW + 'b:[dynamic]int; defer delete(b); append(&b,4); '
        for expr, roots in [('a', {'a'}), ('b', {'b'}), ('first ? a : b', {'a','b'})]:
            helpers = f'pick :: proc(a,b: []int, first: bool) -> []int {{ return {expr} }}'
            for target in ('a', 'b'):
                for after in (False, True):
                    with self.subTest(expr=expr, target=target, after=after):
                        ops = ['_=child[0]', f'append(&{target},2)']
                        if not after:
                            ops.reverse()
                        body = setup+'v:=pick(b=b[:], first=len(b)>0, a=a[:]); child:=v[:]; '+'; '.join(ops)
                        if target in roots and not after:
                            self.not_verified(body, helpers)
                        else:
                            self.check(body, 'safe', declarations=helpers)

    def test_defer_and_argument_effects(self):
        helpers = TAIL+'read :: proc(xs: []int) -> int { return xs[0] }'
        for head in ('read :: proc', 'read :: fn'):
            with self.subTest(head=head):
                self.check(FIXED+'v:=tail(a[:]); _=read(v)', 'safe',
                           declarations=helpers.replace('read :: proc', head))
        self.not_verified(GROW+'v:=tail(a[:]); defer { _=v[0] }; append(&a,3)', helpers)
        self.not_verified(FIXED+'v:=tail(a[:]); _=v[0]', TAIL.replace(
            'return xs[1:]', 'defer delete(xs); return xs[1:]'))
        take = 'pick :: proc(a,ignored: []int) -> []int {return a}'
        # Even an argument ignored by the callee must be evaluated. Reading a
        # released element inside a forwarding helper is a concrete invalid access.
        self.check('a:=make([]int,2); b:=make([]int,2); delete(b); '
                   'v:=pick(a,observe(b)); _=v[0]; delete(a)', 'unsafe',
                   declarations=take+'\nobserve :: proc(xs: []int) -> []int { _=xs[0]; return xs }')

    def test_native_write_reaches_original_owner(self):
        self.source.write_text('package main\nimport "core:fmt"\n'+TAIL+PICK+"""
        main :: proc() {
            left: [4]int
            right: [4]int
            selected := pick(b=right[:], first=false, a=left[:])
            rest := tail(selected)
            rest[0] = 31
            fmt.println(left[1], right[1], len(rest))
        }""")
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.split(), ['0', '31', '3'])

    def test_project_import_with_inline_record_elements(self):
        helpers = """package samples
        Pair :: struct { x, y: i32 }
        trim :: proc(items: []Pair) -> []Pair { return items[1:] }
        """
        self.check('a: [3]samples.Pair; chosen := samples.trim(a[:]); _=chosen[0].y',
                   'safe', declarations='import "samples"',
                   files={'samples/items.thor': helpers})
        # An identically named record containing references cannot acquire an
        # inline-data proof by crossing a package boundary.
        self.check('a: [3]samples.Pair; chosen := samples.trim(a[:]); _=chosen[0].y^',
                   'undetermined', declarations='import "samples"',
                   files={'samples/items.thor': helpers.replace('x, y: i32', 'x: i32, y: ^i32')})

    def test_origin_limit_fails_closed(self):
        for count in (64, 65):
            params = ','.join(f'p{i}' for i in range(count))
            args = ','.join(['fixed[:]'] * (count-1) + ['a[:]'])
            pick = f'last :: proc({params}: []int) -> []int {{ return p{count-1} }}'
            start = GROW + f'fixed:[2]int; v:=last({args}); '
            with self.subTest(formals=count):
                if count == 64:
                    self.check(start+'_=v[0]', 'safe', declarations=pick)
                self.not_verified(start+'append(&a,3); _=v[0]', pick)
