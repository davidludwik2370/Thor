"""Entry-point proofs for record identity, shallow release and cyclic links."""
import unittest

from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base


NODE = 'Node :: struct { next: ^Node, value: int }'
FACTORY = NODE + '\nfresh :: proc() -> ^Node { return new(Node) or_panic }'
PAIR = 'a := fresh(); b := fresh(); a.next = b; b.next = a; '
NO_LEAKS = {'definite': 0, 'unverified': 0}


class CyclicNodeTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check
    reviewed_sdk = verdict.ProjectMemoryVerdictTests.reviewed_sdk

    def test_typed_locals_and_distinct_layouts_can_point_back_to_themselves(self):
        self.check('a,b: Node; a.next=&b; b.next=&a; a.next.next.value=42; '
                   'if b.next != &a { _ = b.next.next.next.next.value }; _ = b.next.value',
                   'safe', declarations=NODE)
        types = 'Vertex :: struct { arc: ^Arc, active: bool }\nArc :: struct { dest: ^Vertex }\nAlias :: Vertex\nV :: Alias'
        self.check('v: V; e: Arc; v.arc=&e; e.dest=&v; v.arc.dest.active=true; _=e.dest.arc.dest.active',
                   'safe', declarations=types)

    def test_all_alias_and_release_pairs_in_small_rings(self):
        # The allocation site is identical for every vertex. Reachability in a
        # ring cannot tell us whether the saved address is the released node.
        for size in (1, 2, 3):
            names = [f'p{i}' for i in range(size)]
            init = [f'{p} := fresh()' for p in names]
            init += [f'{p}.next = {names[(i + 1) % size]}' for i, p in enumerate(names)]
            for released in range(size):
                for target in range(size):
                    with self.subTest(size=size, released=released, target=target):
                        # Follow at least one complete cycle to acquire the alias.
                        read = names[0] + '.next' * (size + target)
                        statements = [*init, f'saved := {read}', f'free({names[released]})', '_ = saved^.value']
                        statements += [f'free({p})' for i, p in enumerate(names) if i != released]
                        result = self.check('; '.join(statements), 'unsafe' if released == target else 'safe',
                                            declarations=FACTORY)
                        if released == target:
                            self.assertIn('lifetime ended', result['trace'][-1]['message'])
                        else:
                            self.assertEqual(result['leaks'], NO_LEAKS)

    def test_rewiring_preserves_old_alias_and_reports_exact_access(self):
        types = FACTORY + '\nobserve :: proc(p: ^Node) -> int { return p.value }'
        body = PAIR + '\nold := a.next\na.next = b.next\nfree(b)\n_ = observe(old)\nfree(a)'
        r = self.check(body, 'unsafe', declarations=types)
        lines = self.source.read_text().splitlines()
        self.assertEqual(lines[r['trace'][-1]['pos']['line'] - 1], types.splitlines()[-1])
        releases = [s for s in r['trace'] if s['message'].startswith('Free record')]
        self.assertEqual([lines[s['pos']['line'] - 1] for s in releases], ['free(b)'])
        self.check(PAIR + 'a.next=b.next; free(b); _=a.next.value; free(a)', 'safe', declarations=types)
        self.check(PAIR + 'free(a.next); b.value=1; free(a)', 'unsafe', declarations=types)

    def test_bounded_cycle_walk_and_nonterminating_walk(self):
        ring = 'a,b,c: Node; a.next=&b; b.next=&c; c.next=&a; cursor:=a.next; '
        self.check(ring + 'for cursor != &a { cursor.value=7; cursor=cursor.next }; _=cursor.value',
                   'safe', declarations=NODE)
        r = self.check(ring + 'for cursor != nil { cursor=cursor.next }', 'undetermined', declarations=NODE)
        self.assertTrue(any('budget' in reason['message'] for reason in r['undetermined']), r)
        self.check(PAIR + 'free(b); cursor:=a.next; for cursor != nil { cursor=cursor.next }; free(a)',
                   'unsafe', declarations=FACTORY)

    def test_scope_exit_and_deferred_or_scoped_free(self):
        self.check('p: Node; { q: Node; p.next=&q; q.next=&p }; _=p.next.value', 'unsafe', declarations=NODE)
        for decl, cleanup in [('q := fresh()', 'defer free(q); '), ('q ~:= fresh()', '')]:
            for access, expected in [('p.next=nil; _=p.value', 'safe'), ('_=p.next.value', 'unsafe')]:
                with self.subTest(declaration=decl, expected=expected):
                    self.check('p: Node; { ' + decl + '; ' + cleanup + 'q.next=&p; p.next=q }; ' + access,
                               expected, declarations=FACTORY)

    def test_releases_keep_allocation_and_allocator_identity(self):
        self.check(PAIR + 'free(b.next); free(a); free(b)', 'unsafe', declarations=FACTORY)
        self.check('v: Node; v.next=&v; free(v.next)', 'unsafe', declarations=NODE)
        # Same allocation site can yield another live object; linking into it
        # doesn't settle the first object's cleanup obligation.
        r = self.check('a:=new(Node) or_panic; b:=new(Node) or_panic; a.next=b; b.next=a; free(a)',
                       'safe', declarations=NODE)
        self.assertGreater(sum(r['leaks'].values()), 0, r)

    def test_individual_free_and_destruction_of_arena_nodes(self):
        self.reviewed_sdk()
        types = 'import pool "core:mem/virtual"\n' + NODE
        arena = 'arena: pool.Arena; pool.arena_init_growing(&arena) or_panic; context.allocator=pool.arena_allocator(&arena); '
        self.check(arena + 'v:=new(Node) or_panic; v.next=v; alias:=v.next; pool.arena_destroy(&arena); _=alias.value',
                   'unsafe', declarations=types)
        self.check(arena + 'v:=new(Node) or_panic; v.next=v; free(v)', 'undetermined', declarations=types)

    def test_nullable_entry_address_reuse_and_unchecked_builds(self):
        self.check('p:=new(Node); if p==nil { return }; p.next=p; _=p.next.value; free(p)',
                   'safe', declarations=NODE)
        self.check('p:=new(Node); p.next=p; free(p)', 'undetermined', declarations=NODE)
        self.check('p:=fresh(); free(p); q:=fresh(); if p==q { q.value=2 }; free(q)',
                   'undetermined', declarations=FACTORY)
        self.check('a: Node; a.next=&a; _=a.next.value', 'undetermined', declarations=NODE, flags=['-no-bounds-check'])

    def test_conditions_control_which_node_is_released(self):
        choose = FACTORY + """
release_one :: proc(p: ^Node, first: bool) {
    if first { free(p); return }
    free(p.next)
}"""
        for first in ('true', 'false'):
            for target in ('a', 'b'):
                released = 'a' if first == 'true' else 'b'
                survivor = 'b' if first == 'true' else 'a'
                with self.subTest(first=first, target=target):
                    body = PAIR + f'saved:={target}.next.next; release_one(a, {first}); _=saved.value; free({survivor})'
                    self.check(body, 'unsafe' if target == released else 'safe', declarations=choose)

    def test_shadowed_free_and_order_sensitive_stores(self):
        # The project-defined procedure updates a link. Giving it the builtin
        # release effect would choose the wrong verdict on the following access.
        custom = NODE + '\nfree :: proc(p: ^Node) { p.next=nil }'
        self.check('v:Node; v.next=&v; free(&v); _=v.value', 'safe', declarations=custom)
        self.check('v:Node; v.next=&v; free(&v); _=v.next.value', 'unsafe', declarations=custom)
        custom = FACTORY + '\nmutate :: proc(p: ^Node) -> ^Node { free(p.next); return p }'
        self.check(PAIR + 'a.next.next=mutate(a)', 'undetermined', declarations=custom)

    def test_native_circular_traversal_and_shallow_release(self):
        self.source.write_text('''package main
import "core:fmt"
''' + FACTORY + '''
main :: proc() {
    a := fresh(); b := fresh(); a.next=b; b.next=a
    a.value=2; b.value=3; cursor:=a.next
    for cursor != a { cursor.value=9; cursor=cursor.next }
    sum := b.value + cursor.value
    free(b)
    fmt.println(sum, a.value)
    free(a)
}
''')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                run = self.invoke('rust', 'run', flags)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout.strip(), '11 2')
