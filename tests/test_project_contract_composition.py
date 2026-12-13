"""Cross-feature checks. Only known-good examples execute."""
import json
import sys
import unittest
from tests import test_project_ownership_flow as flow
from tests.test_project_ownership_transfers import program

RECORD = """package main
Part :: struct { scores: []int, n:int }
Person :: struct { a: Part, b: []int }
@(contract={.read(p.a.scores), .consume(p.b), .return_view(p.a.scores)})
get :: proc(p: Person) -> []int { delete(p.b); return p.a.scores[1:] }
main :: proc(){
    p := Person{a=Part{scores=make([]int,2),n=3}, b=make([]int,3)}
    alias:=p
    view:=get(p)
    _=view[0]
    _=alias.a.n
    p.b=make([]int,1)
    delete(p.b)
    delete(alias.a.scores)
}
"""

MULTI = """package main
@(contract={.read(xs), .return_view(part,xs), .return_owned(data)})
split :: proc(xs: []int) -> (part: []int, data: []int, size: int) {
    return xs[1:], make([]int,2), len(xs)
}
main :: proc() {
    a := make([]int, 3)
    view, fresh, n := split(a)
    _ = n + view[0]
    delete(a)
    delete(fresh)
}
"""

CALLBACK = """package main
@(contract={.read(xs), .return_view(xs)})
Reader :: proc(xs: []int) -> []int
@(contract={.read(input),.return_view(input)})
invoke :: proc(input: []int, cb: Reader) -> []int { return cb(input) }
@(contract={.read(xs),.return_view(xs)})
tail :: proc(xs: []$T) -> []T { return xs[1:] }
get :: proc(xs: []int) -> []int { return tail(xs) }
main :: proc(){
    a:=make([]int, 4)
    b:=invoke(a,get)
    _=b[0]
    delete(a)
}
"""


RECURSION = """package main
Table :: struct { items: []int }
@(contract={.read(t.items)})
total :: proc(t: Table) -> int {
    if len(t.items)==0 { return 0 }
    return t.items[0] + total(Table{items=t.items[1:]})
}
@(contract={.consume(xs)})
drop :: proc(xs: []int, n:int) {
    if n==0 { delete(xs); return }
    drop(xs,n-1)
}
main :: proc() {
    t:=Table{items=make([]int,80)}
    _=total(t)
    drop(t.items,80)
}
"""


GRID = """package main
Grid :: struct { rows: [][]int }
@(contract={.consume(g.rows)})
dispose :: proc(g: Grid) {
    for row in g.rows { delete(row) }
    delete(g.rows)
}
main :: proc(){
    g:=Grid{rows=make([][]int,3)}
    for i in 0..<len(g.rows) {g.rows[i]=make([]int,2)}
    dispose(g)
}
"""


DYNAMIC = """package main
@(contract={.read(xs)})
size :: proc(xs: []int) -> int { return len(xs) }
List :: struct { data:[dynamic]int }
main :: proc(){
    a:=List{data=make([dynamic]int,4)}
    b:=a.data[:]
    _=size(b)
    reserve(&a.data,100)
    resize(&a.data,6)
    clear(&a.data)
    append(&a.data,2)
    _=size(a.data[:])
    delete(a.data)
}
"""


LIBRARY = """package main
import s "core:slice"
import "thor:basic"
@(contract={.read(xs),.return_owned})
duplicate :: proc(xs: []$T) -> []T {
    result := s.clone(xs) or_panic
    s.reverse(result)
    return result
}
@(contract={.write(dst),.read(src)})
load :: proc(dst,src: []int) {
    s.fill(dst,1)
    copy(dst,src)
    s.sort(dst)
}
main :: proc(){
    a:=make([]int,4)
    b:=duplicate(a)
    load(a,b)
    _=s.equal(a,b)
    c:=basic.sorted(a)
    _=basic.sum(c)
    delete(c)
    delete(a)
    delete(b)
}
"""


SHARED = """package main
import "thor:shared"
main :: proc(){
    a:=shared.create(12)
    b:=shared.retain(a)
    w:=shared.downgrade(b)
    r:=shared.try_read(a)
    _=shared.get(r)
    shared.release(r)
    guard:=shared.try_write(b)
    shared.set(guard,44)
    shared.release(guard)
    c:=shared.upgrade(w)
    shared.release(a)
    shared.release(b)
    shared.release(c)
    shared.release(w)
}
"""


SHARED_STRESS = """package main
import "thor:shared"
main :: proc() {
    a:=shared.create(19)
    alias:=a
    w:=shared.downgrade(a)
    b:=shared.retain(a)
    c:=shared.upgrade(w)
    shared.release(a)
    if shared.valid(alias) || !shared.valid(c) { panic("reference count") }
    shared.release(alias)
    first:=shared.try_read(c)
    second:=shared.try_read(b)
    blocked:=shared.try_write(b)
    if shared.valid(blocked) || shared.get(first)!=19 || shared.get(second)!=19 { panic("readers") }
    shared.release(blocked)
    shared.release(first)
    denied:=shared.try_write(c)
    if shared.valid(denied) { panic("reader remained") }
    shared.release(second)
    writer:=shared.try_write(c)
    if !shared.valid(writer) { panic("writer") }
    other:=shared.try_write(b)
    reader:=shared.try_read(b)
    if shared.valid(other) || shared.valid(reader) { panic("exclusive") }
    shared.set(writer,22)
    shared.release(writer)
    final:=shared.try_read(b)
    shared.release(b)
    shared.release(c)
    expired:=shared.upgrade(w)
    if shared.valid(expired) || shared.get(final)!=22 { panic("pin or resurrection") }
    shared.release(w)
    shared.release(final)
    replacement:=shared.create(33)
    if shared.valid(first) || shared.valid(b) || shared.valid(w) || shared.valid(alias) { panic("stale ticket") }
    data: [512]shared.Handle(int, .Strong)
    for i in 0..<len(data) {
        data[i]=shared.create(i)
    }
    for x,i in data {
        guard:=shared.try_write(x)
        if shared.get(guard)!=i { panic("pool expansion") }
        shared.release(x)
        shared.set(guard,i+1)
        if shared.get(guard)!=i+1 { panic("pinned write") }
        shared.release(guard)
    }
    for i in 0..<10000 {
        x:=shared.retain(replacement)
        r:=shared.try_read(x)
        if !shared.valid(x) || shared.valid(first) || shared.get(r)!=33 { panic("reuse") }
        shared.release(r)
        shared.release(x)
    }
    shared.release(replacement)
    other_type:=shared.create(true)
    read_bool:=shared.try_read(other_type)
    if !shared.get(read_bool) { panic("generic") }
    shared.release(read_bool)
    shared.release(other_type)
}
"""


class Composition(unittest.TestCase):
    setUpClass = classmethod(flow.OwnershipFlow.setUpClass.__func__)
    setUp = flow.OwnershipFlow.setUp
    invoke = flow.OwnershipFlow.invoke
    verify = flow.OwnershipFlow.verify

    def clean(self, text):
        # These proofs use the runtime. Only reviewed SDK configurations
        # can discharge startup and reuse the proof for cleanup diagnostics.
        if sys.platform != 'win32':
            flow.OwnershipFlow.clean(self, text)

        # Windows has no reviewed startup profile. Exercise the same boundary
        # on reviewed hosts with an unsupported configuration. A proof gap in
        # the program itself produces a different reason and must still fail.
        self.source.write_text(text)
        flags = [] if sys.platform == 'win32' else ['-disable-assert']
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors', *flags])
        self.assertEqual(run.returncode, 0, run.stderr)
        result = json.loads(run.stderr)['memory_safety']
        self.assertEqual(result['verdict'], 'undetermined', result)
        self.assertEqual(result['leaks']['definite'], 0, result)
        self.assertEqual(result['cleanup_budget_stops'], 0, result)
        reasons = [event['message'] for event in result['undetermined']
                   if not event['message'].startswith('Unverified lifetime:')]
        self.assertEqual(reasons, [
            'Standard package initialization has no reviewed profile for this target or configuration.'
        ], result)

    def execute(self, text):
        for flags in ([], ['-disable-assert'], flow.builds.base.UNCHECKED):
            self.verify(text, command='run', flags=flags)

    def test_nested_partial_moves_and_sibling_replacement(self):
        self.execute(RECORD)
        self.clean(RECORD)
        for name in ('p','alias'):
            for action in ('delete({}.b)', '_={}.b[0]', '_=len({}.b)'):
                change=action.format(name)
                with self.subTest(change=change):
                    self.verify(RECORD.replace('_=view[0]', change), 'live owner')
        self.verify(RECORD.replace('delete(p.b)\n    delete','delete(alias.b)\n    delete'), 'live owner')
        self.verify(RECORD.replace('    delete(p.b)\n',''), 'contract:')
        self.verify(RECORD.replace('    delete(alias.a.scores)','    delete(view)'), 'whole owner')
        self.verify(RECORD.replace('    _=view[0]','    delete(alias.a.scores); _=view[0]'), 'live owner')
        self.verify(RECORD.replace('    alias:=p','    p.b=make([]int,1); alias:=p'), 'before replacing')
        self.verify(RECORD.replace('    alias:=p','    p.a.scores=make([]int,1); alias:=p'), 'before replacing')

    def test_field_contracts_must_match_and_cannot_hide_aliases(self):
        for clause in ('.read(p.missing)', '.consume(p.a.scores)', '.read(p.a)', '.read(p)', '.read(p.b)'):
            self.verify(RECORD.replace('.read(p.a.scores)',clause),'contract:')
        self.verify(RECORD.replace('.consume(p.b)', '.read(p.b)'), 'released')
        self.verify(RECORD.replace('return p.a.scores','p.a.scores[0]=1; return p.a.scores'),'written')
        text=RECORD.replace('    p :=','    xs:=make([]int,3)\n    p :=').replace('scores=make([]int,2)','scores=xs').replace('b=make([]int,3)','b=xs')
        self.verify(text,'alias')
        self.verify(RECORD.replace('get(p)','get(p=p)'),command='run')

    def test_each_result_has_an_independent_owner_or_borrow(self):
        self.execute(MULTI)
        self.clean(MULTI)
        for old,new in [
            ('.return_owned(data)', '.return_owned(part)'),
            ('.return_owned(data)', '.return_view(data,xs)'),
            ('.return_owned(data)', '.return_owned(missing)'),
            ('.return_view(part,xs)', '.return_view(xs)'),
            ('delete(a)','delete(view)'), ('delete(fresh)',''), ('delete(fresh)','delete(fresh); delete(fresh)'),
            ('delete(a)','delete(a); _=view[0]'), ('view, fresh, n','view, _, n'),
        ]:
            with self.subTest(replace=new):
                self.verify(MULTI.replace(old,new),'contract:')
        many=MULTI.replace('.return_view(part,xs)', '.return_owned(part)').replace('xs[1:]','make([]int,2)').replace('delete(a)','delete(a); delete(view)')
        self.verify(many,command='run')
        self.verify(many.replace('return make([]int,2), make([]int,2)', 'v:=make([]int,2); return v, v'),'same owner')

    def test_callback_generic_specializations_and_aliases(self):
        self.execute(CALLBACK)
        self.clean(CALLBACK)
        for ty in ('u8','u32','f64','bool'):
            self.verify(CALLBACK.replace('[]int', '[]'+ty),command='run')
        self.verify(CALLBACK.replace('b:=invoke(a,get)','alias :: get; b:=invoke(input=a,cb=alias)'),command='run')
        for old,new in [
            ('return tail(xs)','delete(xs); return make([]int,2)'),
            ('return tail(xs)','xs[0]=1;return tail(xs)'),
            ('return tail(xs)','return make([]int,2)'),
            ('return tail(xs)','return tail(xs); delete(xs)'),
            ('return cb(input)','delete(input);return cb(input)'),
            ('invoke(a,get)','invoke(a,nil)'),
            ('b:=invoke(a,get)','target:=get; b:=invoke(a,target)'),
            ('_=b[0]','delete(a); _=b[0]'),
            ('_=b[0]','delete(b)'),
            ('return xs[1:]','delete(xs); return xs[1:]'),
        ]:
            with self.subTest(replace=new):
                self.verify(CALLBACK.replace(old,new),'contract:')

    def test_callback_type_alone_checks_all_uses(self):
        code=CALLBACK.replace('@(contract={.read(input),.return_view(input)})','')
        self.verify(code,command='run')
        self.verify(code.replace('return tail(xs)','xs[0]=1;return xs'), 'Callback ownership')
        self.verify(code.replace('return tail(xs)','delete(xs); return make([]int,1)'), 'contract:')
        self.verify(code.replace('return cb(input)','delete(input);return cb(input)'),'contract:')

    def test_generic_support_is_conservative_for_owning_elements(self):
        lib='@(contract={.read(xs), .return_view(xs)})\ntail :: proc(xs:[]$T)->[]T { return xs[1:] }'
        self.verify(program(lib,'a:=make([][]int,3); b:=tail(a); _=b; delete(a)'), 'contract:')
        self.verify(program(lib,'a:=make([]int,3); b:=tail(a); delete(a); _=b[0]'), 'live owner')
        self.verify(program(lib,'a:=make([]int,3); b:=tail(a); _=b[0]; delete(a)'), command='run')

    def test_recursive_scalar_and_cleanup_contracts(self):
        self.execute(RECURSION)
        self.clean(RECURSION)
        for before, after in [
            ("if len", "t.items[0]=2; if len"),
            ("delete(xs); return", "return"),
            ("drop(xs,n-1)", "delete(xs); drop(xs,n-1)"),
            ("drop(xs,n-1)", "drop(xs,n-1); _=xs[0]"),
            ("drop(xs,n-1)", "drop(xs[1:],n-1)"),
            ("drop(t.items,80)", "drop(t.items,80); _=t.items[0]"),
            ("return t.items[0]", "delete(t.items); return t.items[0]"),
        ]:
            with self.subTest(after=after):
                self.verify(RECURSION.replace(before,after), "contract:")

    def test_nested_table_initialization_and_drain(self):
        self.execute(GRID)
        self.clean(GRID)
        for before, after in [
            ("g.rows[i]", "g.rows[0]"), ("0..<", "1..<"),
            ("delete(row)", "_=row[0]"), ("delete(row)", "delete(row); delete(row)"),
            ("dispose(g)", "a:=g; dispose(g); _=len(a.rows)"),
            ("dispose(g)", "a:=g; dispose(g); dispose(a)"),
        ]:
            with self.subTest(after=after):
                self.verify(GRID.replace(before,after), "contract:")

    def test_relocation_tracks_the_container_and_its_old_views(self):
        self.execute(DYNAMIC)
        self.clean(DYNAMIC)
        for program_text in (DYNAMIC, DYNAMIC.replace("a.data","a").replace("List{data=make([dynamic]int,4)}","make([dynamic]int,4)")):
            for op in ("reserve","resize","clear","append"):
                line=next(row for row in program_text.splitlines() if row.strip().startswith(op+'('))
                with self.subTest(op=op,line=line):
                    self.verify(program_text.replace(line,line+"; _=size(b)"),"live owner")
        self.verify(DYNAMIC.replace("b:=a.data[:]", "copy_of_a:=a; b:=copy_of_a.data[:]"),"copy a record")
        self.verify(DYNAMIC.replace("a:=List{data=make([dynamic]int,4)}", "xs:=make([dynamic]int,4); a:=List{data=xs}"),"fresh allocation")

    def test_library_effects_are_resolved_and_checked(self):
        self.execute(LIBRARY)
        self.clean(LIBRARY)
        self.verify(LIBRARY.replace(" or_panic",""),command="run")
        for before, after in [
            ("s.reverse(result)", "s.reverse(xs)"),
            (".write(dst)", ".read(dst)"),
            ("s.clone(xs)", "s.clone(xs,context.allocator)"),
            ("s.clone(xs) or_panic", "xs[:]"),
            ("delete(c)", "delete(c); _=basic.sum(c)"),
            ("delete(a)", "delete(a); s.sort(a)"),
            ("delete(a)", "delete(a); _=s.equal(b,a)"),
            ("delete(c)", "_=len(c)"),
            ("s.sort(dst)", "s.sort(src)"),
            ("copy(dst,src)", "copy(src,dst)"),
        ]:
            with self.subTest(after=after):
                self.verify(LIBRARY.replace(before,after), "contract:")
        self.verify(LIBRARY.replace("s.reverse(result)", "reverse(xs)").replace("main ::","reverse :: proc(xs: []int) { delete(xs) }\nmain ::"), "contract:")

    def test_shared_pool_reuse_and_exclusion_in_every_build(self):
        self.execute(SHARED_STRESS)
        self.execute(SHARED)
        self.clean(SHARED)
        self.clean(SHARED.replace("shared.release(w)", "defer shared.release(w)"))

    def test_ticket_aliases_and_failed_acquisition_obligations(self):
        src=SHARED.replace("main :: proc()", "@(contract={.read(xs)})\nread :: proc(xs: []int) { _=len(xs) }\nmain :: proc()").replace("    a:=", "    xs:=make([]int,2); read(xs); delete(xs)\n    a:=")
        self.verify(src, command="run")
        self.verify(src.replace("shared.release(r)", "copy_r:=r; shared.release(r); _=shared.get(copy_r)"),"already released")
        self.verify(src.replace("shared.release(r)", "defer shared.release(r); shared.release(r)"),"deferred")
        self.verify(src.replace("shared.release(guard)", ""), "shared.release")
        self.verify(src.replace("shared.release(w)", "shared.release(w); _=shared.valid(w)"), command="run")
        self.verify(src.replace("shared.release(w)", "shared.release(w); x:=shared.upgrade(w); shared.release(x)"), "already released")

    def test_composition_guide(self):
        import re
        manual = flow.builds.base.ROOT / 'docs/ownership-composition.md'
        programs = re.findall(r'^```thor\n(.*?)^```$', manual.read_text(), re.M | re.S)
        self.assertEqual(len(programs), 4)
        for src in programs:
            with self.subTest(src=src[:90]):
                self.verify(src,command='run')
                self.clean(src)

    def test_composed_contracts_are_erased(self):
        from pathlib import Path
        import re
        import itertools
        programs = (RECORD, MULTI, CALLBACK, RECURSION, GRID, DYNAMIC, LIBRARY)
        for text, eol in itertools.product(programs, ('\n', '\r\n')):
            with self.subTest(declaration=text.splitlines()[1], eol=eol):
                # Preserve byte positions used by generated or_panic helper names.
                plain = re.sub(r'^@\(contract=.*\)$', lambda m: ' ' * len(m[0]), text, flags=re.M)
                self.assertNotEqual(plain, text)
                emitted = []
                for source in (plain, text):
                    self.source.write_bytes(source.replace('\n', eol).encode())
                    run = self.invoke('rust', 'transpile')
                    self.assertEqual(run.returncode, 0, run.stderr)
                    # Ignore only padding on otherwise empty lines.
                    code = Path(run.stdout.strip()).read_bytes()
                    emitted.append(re.sub(rb'^ +(?=\r?$)', b'', code, flags=re.M))
                self.assertEqual(*emitted)
