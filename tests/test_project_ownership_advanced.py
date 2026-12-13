"""Composed ownership obligations, including stale shallow aliases."""
import unittest
from tests import test_project_contract_composition as base

BUNDLE = """package main
Inner :: struct { data: []int }
Bundle :: struct { inner: Inner, part: []int }
@(contract={.read(xs), .return_owned(result.inner.data), .return_view(result.part, xs)})
split :: proc(xs: []int) -> (result: Bundle) {
    return Bundle{inner=Inner{data=make([]int,2)}, part=xs[1:]}
}
main :: proc(){
    a:=make([]int,3)
    b:=split(a)
    alias:=b
    defer delete(alias.inner.data)
    _=b.part[0]
    delete(a)
    _=b.inner.data[0]
}
"""


GENERIC = """package main
Holder :: struct($T:typeid) { value:T }
Item :: struct { numbers: []int }
@(contract={.consume(b.value.numbers)})
dispose :: proc(b: Holder(Item)) { delete(b.value.numbers) }
@(contract={.read(b.value), .return_view(b.value)})
tail :: proc(b: Holder([]$T)) -> []T { return b.value[1:] }
main :: proc(){
    a:=Holder(Item){value=Item{numbers=make([]int,3)}}
    x:=Holder([]int){value=a.value.numbers}
    y:=Holder([]u8){value=make([]u8,4)}
    v:=tail(x)
    u:=tail(y)
    _=v[0]
    dispose(a)
    _=u[0]
    delete(y.value)
}
"""


CURSOR = """package main
Cursor :: struct { remaining: []int }
@(contract={.read(c.remaining), .return_view(rest.remaining, c.remaining)})
advance :: proc(c: Cursor) -> (rest: Cursor) {
    return Cursor{remaining=c.remaining[1:]}
}
@(contract={.read(c.remaining)})
count_a :: proc(c:Cursor) -> int {
    if len(c.remaining)==0 {return 0}
    return 1+count_b(advance(c))
}
@(contract={.read(c.remaining)})
count_b :: proc(c:Cursor) -> int {
    if len(c.remaining)==0 {return 0}
    return 1+count_a(advance(c))
}
main :: proc(){
    a:=make([]int,100)
    c:=advance(Cursor{remaining=a[:]})
    _=count_a(c)
    for i in 0..<10 { c=advance(c) }
    _=c.remaining[0]
    delete(a)
}
"""


GRAPH = """package main
import "thor:shared"
Inner :: struct { values: []int }
Pair :: struct { a: Inner, b: []int }
main :: proc() {
    xs:=make([]int,4)
    xs[0]=7
    src:=Pair{a=Inner{values=xs},b=xs}
    root:=shared.create_copy(&src)
    parent:=shared.create_child(root)
    shared.release(root)
    guard:=shared.try_read(parent)
    owner:=shared.child(guard)
    shared.release(guard)
    shared.release(parent)
    wr:=shared.try_write(owner)
    first:=shared.snapshot(wr)
    xs[0]=11
    shared.replace_copy(wr,&src)
    delete(xs)
    shared.release(wr)
    weak:=shared.downgrade(owner)
    r:=shared.try_read(owner)
    shared.release(owner)
    second:=shared.snapshot(r)
    shared.release(r)
    shared.release(weak)
    _=first.a.values[0]
    _=second.b[0]
    shared.free_snapshot(first)
    shared.free_snapshot(second)
}
"""

COPY = """package main
import "thor:shared"
main :: proc() {
    xs:=make([]int,4)
    xs[0]=9
    owner:=shared.create_copy(&xs)
    delete(xs)
    r:=shared.try_read(owner)
    shared.release(owner)
    saved:=shared.copy_slice(r)
    shared.release(r)
    _=saved[0]
    delete(saved)
}
"""


ROUTE = """package main
Inputs :: struct { a,b:[]int }
Part :: struct { data:[]int }
Reply :: struct { part:Part, fresh:[]int }
@(contract={.read(x.a),.read(x.b),.return_view(r.part.data,x.a,x.b),.return_owned(r.fresh)})
Reader :: proc(x:Inputs, left:bool)->(r:Reply)
@(contract={.read(p.a),.read(p.b),.return_view(result.part.data,p.a,p.b),.return_owned(result.fresh)})
pick :: proc(p:Inputs,left:bool)->(result:Reply) {
    if left { return Reply{part=Part{data=p.a[:]},fresh=make([]int,1)} }
    return Reply{part=Part{data=p.b[:]},fresh=make([]int,2)}
}
@(contract={.read(p.a),.read(p.b),.return_view(result.part.data,p.a,p.b),.return_owned(result.fresh)})
via :: proc(p:Inputs,cb:Reader)->(result:Reply) { return cb(p,true) }
main :: proc(){
    pair:=Inputs{a=make([]int,2),b=make([]int,2)}
    x:=via(pair,pick)
    _=x.part.data[0]
    delete(pair.a)
    delete(pair.b)
    delete(x.fresh)
}
"""


class Advanced(unittest.TestCase):
    setUpClass = classmethod(base.Composition.setUpClass.__func__)
    setUp = base.Composition.setUp
    invoke = base.Composition.invoke
    verify = base.Composition.verify
    execute = base.Composition.execute
    clean = base.Composition.clean

    def reject(self, src, *changes):
        for a, b in changes:
            with self.subTest(before=a, after=b):
                self.assertIn(a, src)
                self.verify(src.replace(a, b), 'contract:')

    def test_result_paths(self):
        self.execute(BUNDLE)
        self.clean(BUNDLE)
        self.verify(BUNDLE.replace('inner=Inner{', 'inner={'), command='run')
        moved = (BUNDLE
            .replace('.read(xs)', '.take(xs)')
            .replace('data=make([]int,2)', 'data=xs')
            .replace('part=xs[1:]', 'part=xs[:]'))
        self.verify(moved, 'contract:')
        self.verify(BUNDLE.replace('return Bundle', 'v:=make([]int,2); defer delete(v); return Bundle')
                    .replace('data=make([]int,2)', 'data=v'), 'contract:')
        self.reject(BUNDLE,
            ('result.inner.data', 'result.inner.x'),
            ('.return_owned(result.inner.data)', '.return_view(result.inner.data,xs)'),
            ('.return_view(result.part, xs)', '.return_owned(result.part)'),
            ('.return_owned(result.inner.data), ', ''),
            ('part=xs[1:]', 'part=make([]int,2)'),
            ('defer delete(alias.inner.data)', ''),
            ('_=b.inner.data[0]', '_=alias.part[0]'),
            ('_=b.inner.data[0]', 'delete(b.inner.data)'),
            ('delete(a)', 'delete(b.part)'))

    def test_generic_fields_are_specialized_independently(self):
        self.execute(GENERIC)
        self.clean(GENERIC)
        self.reject(GENERIC,
            ('_=u[0]', '_=v[0]'),
            ('_=u[0]', 'delete(x.value)'),
            ('delete(y.value)', 'delete(u)'),
            ('return b.value[1:]', 'delete(b.value); return b.value'),
            ('b.value.numbers)', 'b.value)'))
        for t in ['u8', 'f64', 'int']:
            src = (base.GRID
                .replace('dispose :: proc(g: Grid)', 'dispose :: proc(rows: [][]$T)')
                .replace('.consume(g.rows)', '.consume(rows)')
                .replace('in g.rows', 'in rows')
                .replace('delete(g.rows)', 'delete(rows)')
                .replace('dispose(g)', 'dispose(g.rows)')
                .replace('[]int', '[]'+t))
            self.verify(src, command='run')
            self.verify(src.replace('delete(row)', '_=row'), 'contract:')

    def test_cursor_and_mutual_induction(self):
        self.execute(CURSOR)
        self.clean(CURSOR)
        self.reject(CURSOR,
            ('return 1+count_a', 'c.remaining[0]=1; return 1+count_a'),
            ('return 1+count_b', 'delete(c.remaining); return 1+count_b'),
            ('return 1+count_b', 'return 1+count_b(Cursor{remaining=make([]int,1)})'),
            ('c=advance(c)', 'c=Cursor{remaining=make([]int,1)}'),
            ('c=advance(c)', 'delete(a); c=advance(c)'),
            ('_=c.remaining[0]', 'delete(a); _=c.remaining[0]'))
        code = base.RECURSION.replace('drop(xs,n-1)', 'step(xs,n-1)').replace(
            'main ::', '@(contract={.consume(xs)})\nstep :: proc(xs:[]int,n:int) { drop(xs,n) }\nmain ::')
        self.verify(code, command='run')
        self.reject(code, ('drop(xs,n)', 'drop(xs,n); delete(xs)'),
                         ('drop(xs,n)', 'if n==2 {return}; drop(xs,n)'),
                         ('step(xs,n-1)', 'step(xs[1:],n-1)'))

    def test_shared_graph_and_nested_tickets(self):
        self.clean(GRAPH)
        checked = (GRAPH
            .replace('_=first.a.values[0]',
                          'if first.a.values[0]!=7 || second.a.values[0]!=11 {panic("snapshot lifetime")}')
            .replace('_=second.b[0]',
                          'first.a.values[0]=21; if first.b[0]!=21 || second.b[0]!=11 { panic("alias topology") }'))
        self.execute(checked)
        self.clean(checked)
        self.clean(COPY)
        checked_copy = COPY.replace('_=saved[0]', 'if saved[0]!=9 {panic("independent slice")}')
        self.execute(checked_copy)
        self.clean(checked_copy)
        for src in (COPY, GRAPH):
            text = (src
                .replace('main ::', '@(contract={.read(a)})\nread :: proc(a:[]int) { _=len(a) }\nmain ::')
                .replace('xs[0]=', 'read(xs); xs[0]='))
            self.verify(text, command='run')
            if src == GRAPH:
                self.reject(text,
                    ('root:=', 'delete(xs); root:='),
                    ('shared.free_snapshot(first)', ''),
                    ('shared.free_snapshot(second)', '_=first.b[0]; shared.free_snapshot(second)'),
                    ('shared.free_snapshot(second)', 'delete(second.b); shared.free_snapshot(second)'),
                    ('shared.free_snapshot(first)', 'alias:=first; shared.free_snapshot(first); shared.free_snapshot(alias)'),
                    ('shared.release(parent)', ''),
                    ('owner:=shared.child(guard)', 'shared.release(guard); owner:=shared.child(guard)'),
                    ('shared.replace_copy(wr,&src)', 'delete(xs); shared.replace_copy(wr,&src)'))
                self.verify(text.replace('shared.free_snapshot(second)', 'defer shared.free_snapshot(second)'), command='run')
            else:
                self.reject(text, ('delete(saved)', ''), ('delete(saved)', 'delete(saved); _=saved[0]'))

    def test_snapshot_predicates_check_both_operands_and_cleanup(self):
        import json
        for check in (
            'if first.a.values[0]!=7 || second.b[0]!=11 { _=first.b[0] }',
            'if first.a.values[0]!=7 { panic("snapshot") }',
            'ok:=first.a.values[0]==7 && (second.b[0]==11 || second.a.values[0]==11); if !ok {panic("snapshot")}',
        ):
            with self.subTest(check=check):
                self.clean(GRAPH.replace('_=first.a.values[0]', check))

        # Move one free ahead of the comparison, with no double free or
        # later read. Only the evaluated operand can expose the mistake.
        for op, left in [('||', '==0'), ('&&', '!=0')]:
            condition = f'if first.b[0]{left} {op} alias.a.values[0]!=11 {{panic("snapshot")}}'
            source = GRAPH.replace('_=first.a.values[0]', 'alias:=second; '+condition)
            self.clean(source)
            for name in ('first', 'second'):
                with self.subTest(op=op, released=name):
                    release = f'shared.free_snapshot({name})'
                    stale = (source.replace(release, '').replace('_=second.b[0]', '')
                             .replace(condition, release+'; '+condition))
                    self.source.write_text(stale)
                    run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
                    verdict = json.loads(run.stderr)['memory_safety']
                    self.assertIn(verdict['verdict'], ('undetermined', 'unsafe'), verdict)
                    if verdict['verdict'] == 'undetermined':
                        self.assertTrue(any('snapshot is no longer live' in item['message']
                                            for item in verdict['undetermined']), verdict)
            self.source.write_text(source.replace('shared.free_snapshot(first)', ''))
            run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
            leaks = json.loads(run.stderr)['memory_safety']['leaks']
            self.assertGreater(leaks['unverified'] + leaks['definite'], 0, leaks)

    def test_snapshot_panic_must_resolve_to_the_builtin(self):
        import json
        source = GRAPH.replace('_=first.a.values[0]', 'if first.a.values[0]==7 {panic("test")}')
        shadow = 'panic :: proc(msg: string) { lost:=make([]int,1); _=lost[0] }\n'
        self.source.write_text(source.replace('main ::', shadow+'main ::'))
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
        report = json.loads(run.stderr)['memory_safety']
        self.assertGreater(report['leaks']['unverified'] + report['leaks']['definite'], 0, report)

    def test_callbacks_with_multiple_origins_and_returned_fields(self):
        self.execute(ROUTE)
        self.clean(ROUTE)
        self.reject(ROUTE,
            ('r.part.data,x.a,x.b', 'r.part.data,x.a'),
            ('r.part.data,x.a,x.b', 'r.part.data,x.b'),
            ('r.fresh', 'r.part.wrong'),
            ('delete(x.fresh)', 'delete(x.part.data)'),
            ('delete(pair.a)', 'delete(pair.a); _=x.part.data[0]'),
            ('delete(pair.b)', 'delete(pair.b); _=x.part.data[0]'),
            ('delete(x.fresh)', ''),
            ('via(pair,pick)', 'via(pair,nil)'))
        tighter = (ROUTE
            .replace('p.a,p.b),.return_owned(result.fresh)', 'p.a),.return_owned(result.fresh)', 1)
            .replace('data=p.b[:]', 'data=p.a[:]'))
        self.verify(tighter, command='run')

    def test_callback_tuple(self):
        text = (base.MULTI
            .replace('main ::',
                          '@(contract={.read(xs), .return_view(part,xs), .return_owned(data)})\n'
                          'Reader :: proc(xs:[]int)->(part:[]int,data:[]int,size:int)\n'
                          'via :: proc(x:[]int,cb:Reader) -> (first:[]int,other:[]int,n:int) { return cb(x) }\n'
                          'main ::')
            .replace('split(a)', 'via(a,split)'))
        self.verify(text, command='run')
        self.clean(text)
        self.reject(text, ('delete(fresh)', ''), ('delete(a)', 'delete(a); _=view[0]'),
                         ('delete(fresh)', 'delete(view)'), ('via(a,split)', 'via(a,nil)'))

    def test_each_typed_local_callback_assignment_is_checked(self):
        code = (base.CALLBACK
            .replace('main ::', 'first :: proc(xs:[]int)->[]int {return xs[:1]}\nmain ::')
            .replace('b:=invoke(a,get)', 'f:Reader=get; if len(a)>0 {f=first}; b:=invoke(a,f)'))
        self.execute(code)
        self.clean(code)
        self.reject(code, ('f=first', 'f=nil'), ('f:Reader=get', 'f:Reader=nil'),
                    ('return xs[:1]', 'xs[0]=2; return xs[:1]'),
                    ('return xs[:1]', 'return make([]int,2)'),
                    ('return tail(xs)', 'delete(xs); return xs'),
                    ('delete(a)', 'delete(a); _=b[0]'))
        self.verify(code.replace('b:=invoke(a,f)', 'b:=f(a)'), command='run')

    def test_move_into_result_and_no_double_forwarding(self):
        src = (BUNDLE
            .replace('.read(xs)', '.take(xs), .read(ys)')
            .replace('part, xs', 'part, ys')
            .replace('xs: []int', 'xs,ys: []int')
            .replace('data=make([]int,2)', 'data=xs')
            .replace('part=xs[1:]', 'part=ys[1:]')
            .replace('b:=split(a)', 'owner:=make([]int,2); b:=split(owner,a)'))
        self.execute(src)
        self.clean(src)
        self.reject(src, ('_=b.part[0]', '_=owner[0]'), ('data=xs', 'data=xs[1:]'),
                    ('split(owner,a)', 'split(a,a)'), ('part=ys[1:]', 'part=xs[1:]'))

    def test_graph_cycle_and_guard_outliving_parent(self):
        # Runtime graph copying supports cycles beyond the static record proof.
        self.execute("""package main
import "thor:shared"
Node :: struct { data:int, next:^Node }
main :: proc(){
    original:=Node{data=42}
    original.next=&original
    a:=shared.create_copy(&original)
    parent:=shared.create_child(a)
    weak:=shared.downgrade(a)
    shared.release(a)
    reader:=shared.try_read(parent)
    shared.release(parent)
    retained:=shared.child(reader)
    shared.release(reader)
    original.data=3
    guard:=shared.try_read(retained)
    shared.release(retained)
    expired:=shared.upgrade(weak)
    if shared.valid(expired) {panic("resurrection")}
    shared.release(expired)
    shared.release(weak)
    saved:=shared.snapshot(guard)
    shared.release(guard)
    if saved.data!=42 || saved.next!=saved {panic("cycle lost")}
    shared.free_snapshot(saved)
}
""")

    def test_missing_snapshot_cleanup_keeps_evidence(self):
        import json
        for source, cleanup in [(GRAPH, 'shared.free_snapshot(second)'), (COPY, 'delete(saved)')]:
            self.source.write_text(source.replace(cleanup, ''))
            result = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
            report = json.loads(result.stderr)['memory_safety']
            self.assertGreater(report['leaks']['unverified'] + report['leaks']['definite'], 0, report)

    def test_nested_duplicate_owner(self):
        src = BUNDLE.replace('.read(xs), ', '').replace('.return_view(result.part, xs)', '.return_owned(result.part)')
        src = src.replace('xs: []int', '').replace('split(a)', 'split()')
        src = src.replace('return Bundle', 'fresh:=make([]int,2); return Bundle')
        src = src.replace('data=make([]int,2)', 'data=fresh').replace('part=xs[1:]', 'part=fresh')
        self.verify(src, 'same owner')

    def test_generic_container_through_an_alias(self):
        src = GENERIC.replace('dispose :: proc(b: Holder(Item))', 'dispose :: proc(b: Wrapped)')
        src = src.replace('@(contract={.consume', 'Wrapped :: Holder(Item)\n@(contract={.consume')
        self.verify(src, command='run')
        self.reject(src, ('_=u[0]', 'delete(a.value.numbers)'), ('_=u[0]', '_=v[0]'))
