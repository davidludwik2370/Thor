"""Ownership is checked on every normal path. Negative programs are never run."""
import itertools
import json
import unittest

from tests import test_project_build_contracts as builds
from tests.test_project_ownership_transfers import MAYBE, PUSH, program

CHOOSE = """
@(contract={.read(a), .read(b), .return_view(a, b)})
choose :: proc(a, b: []int, left: bool) -> []int {
    if left { return a }
    return b
}
"""
EDIT = """
@(contract={.exclusive(xs), .return_view(xs)})
edit :: proc(xs: []int) -> []int { xs[0] += 1; return xs[:] }
@(contract={.exclusive(xs)})
increment :: proc(xs: []int) { xs[0] += 1 }
"""
READ = """
@(contract={.read(xs)})
first :: proc(xs: []int) -> int { return xs[0] }
"""
FRESH = """
@(contract={.return_owned})
fresh :: proc() -> []int { return make([]int, 4) }
"""
LOOP = """
@(contract={.read(xs)})
scan :: proc(xs: []int) -> int {
    sum := 0
    for i:=0; i<len(xs); i+=1 {
        buf := fresh()
        defer delete(buf)
        if i==3 { continue }
        if i==8 { break }
        if xs[i]<0 { return -1 }
        buf[0] = xs[i]
        sum += buf[0]
    }
    return sum
}
"""
INIT = 'a:=make([]int,4); b:=make([]int,5); '
DONE = 'delete(a); delete(b)'


class OwnershipFlow(unittest.TestCase):
    setUpClass = classmethod(builds.BuildContracts.setUpClass.__func__)
    setUp = builds.BuildContracts.setUp
    invoke = builds.BuildContracts.invoke
    verify = builds.BuildContracts.verify

    def clean(self, text):
        self.source.write_text(text)
        run = self.invoke('rust', 'vet', ['--unverified', '-json-errors'])
        self.assertEqual(run.returncode, 0, run.stderr)
        result = json.loads(run.stderr)['memory_safety']
        self.assertEqual(result['verdict'], 'safe', result)
        self.assertEqual(result['leaks'], {'definite': 0, 'unverified': 0}, result)
        self.assertEqual(result['cleanup_budget_stops'], 0, result)

    def test_runtime_normal_break_continue_and_return(self):
        text = program(FRESH + LOOP + EDIT + CHOOSE, """
    a ~:= make([]int, 100000)
    b ~:= fresh()
    v := choose(a,b,true)
    w := edit(v)
    w[0] = 41
    increment(a)
    if scan(a) != 42 { panic("wrong total") }
    a[0] = -1
    if scan(a) != -1 { panic("wrong exit") }
""")
        for flags in ([], ['-disable-assert'], builds.base.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(text, command='run', flags=flags)
                self.verify(text.replace('continue', 'delete(buf); continue'), 'scope exit',
                            command='build', flags=flags)
                self.verify(text.replace('increment(a)', 'increment(a); _=w[0]'),
                            'exclusive', command='build', flags=flags, at='w[0]')
                self.verify(text, command='build', flags=flags)

    def test_trip_count_independence_and_nested_scopes(self):
        for count in (1, 100000, 1000000):
            self.clean(program(FRESH + LOOP, f'a:=make([]int,{count}); _=scan(a); delete(a)'))
        nested = """
    for i in 0..<50000 {
        a := fresh(); defer delete(a)
        for j in 0..<10000 {
            b ~:= fresh()
            if j == 0 { continue }
            if j == i { break }
            if j > i { return }
            a[0] += b[0]
        }
        _ = a[0]
    }
"""
        self.clean(program(FRESH, nested))
        for edge in ('break', 'continue', 'return'):
            self.verify(program(FRESH, nested.replace(edge, 'delete(b); '+edge)), 'scope exit')

    def test_short_circuit_borrows_only_on_the_live_edge(self):
        for op, guard, wrong in [('&&', '!ok', 'ok'), ('||', 'ok', '!ok')]:
            with self.subTest(op=op):
                body = f"""
    a:=make([]int,1)
    ok:=maybe(a, false)
    combined:={guard} {op} a[0]!=0
    if combined {{panic("unexpected value")}}
    if !ok {{delete(a)}}
"""
                source = program(MAYBE, body)
                self.verify(source, command='run')
                self.clean(source)
                self.verify(source.replace('combined:='+guard, 'combined:='+wrong), 'live owner', at='a[0]')
                # Neither compound predicate establishes that a is live.
                self.verify(source.replace('if !ok', 'if !combined'), 'contract:')

    def test_optional_exclusive_call_still_invalidates_a_view(self):
        helper = """
@(contract={.exclusive(xs)})
set_first :: proc(xs: []int) -> bool { xs[0]=1; return true }
"""
        for op in ('||', '&&'):
            body = f"""
    a := make([]int,1)
    view := a[:]
    _ = view[0]
    ok := a[0]==0 {op} set_first(a)
    _ = ok
    _ = a[0]
    delete(a)
"""
            with self.subTest(op=op):
                self.verify(program(helper, body.replace('_ = a[0]', '_ = view[0]')), 'exclusive')
                self.verify(program(helper, body), command='run')

    def test_every_finite_exit_must_clean_up(self):
        for edge, effect, deferred in itertools.product(
                ('continue', 'break', 'return'), ('', 'delete(a)', 'delete(a); delete(a)'), (True, False)):
            cleanup = 'defer delete(a)' if deferred else ''
            end = '' if deferred else 'delete(a)'
            body = f'''for i in 0..<20 {{
                a:=fresh()
                {cleanup}
                if i==7 {{ {effect}
                    {edge} }}
                {end}
            }}'''
            with self.subTest(edge=edge, effect=effect, deferred=deferred):
                valid = effect.count('delete') + int(deferred) == 1
                self.verify(program(FRESH, body), None if valid else 'contract:')

    def test_only_reached_defers_run_on_each_exit(self):
        helper = """
@(contract={.consume(xs)})
drop_it :: proc(xs: []int, early: bool) {
    if early { delete(xs); return }
    defer delete(xs)
}
"""
        body = 'a:=make([]int,1); drop_it(a,true); b:=make([]int,2); drop_it(b,false)'
        self.verify(program(helper, body), command='run')
        self.verify(program(helper.replace('delete(xs); return', 'return'), body), 'contract:')
        guarded = MAYBE.replace('if accept { delete(data) }\n    return accept',
                                'if !accept { return false }; defer delete(data); return true')
        self.verify(program(guarded, 'a:=make([]int,1); if !maybe(a,false) { delete(a) }'),
                    command='run')
        for edge in ('break', 'continue', 'return'):
            body = f"""for i in 0..<4 {{
                a:=fresh()
                if i==1 {{ delete(a); {edge} }}
                defer delete(a)
            }}"""
            with self.subTest(edge=edge):
                self.verify(program(FRESH, body), command='run')
                self.verify(program(FRESH, body.replace('delete(a); ', '')), 'contract:')

    def test_zero_iterations_and_later_iterations_are_distinct(self):
        for loop in ('for i in 0..<10', 'for i:=0; i<10; i+=1', 'for len(a)>0'):
            with self.subTest(loop=loop):
                self.verify(program(FRESH, 'a:=fresh(); '+loop+' { delete(a) }'), 'contract:')
                self.verify(program(FRESH, 'a:=fresh(); '+loop+' { delete(a); break }; delete(a)'),
                            'contract:')
        self.verify(program(FRESH, 'a:=fresh(); for {delete(a); break}'), command='run')
        self.verify(program(FRESH, 'a:=fresh(); for {delete(a); break}; _=a[0]'), 'live owner')
        self.verify(program(READ, 'a:=make([]int,4); for x in a { _=first(a); delete(a); _=x }'),
                    'contract:')

    def test_named_guard_renaming_and_reassignment(self):
        helper = MAYBE.replace('if accept { delete(data) }\n    return accept',
                               'if accept { delete(data); ok=true } else { ok=false }; return')
        body = 'a:=make([]int,2); ok:=maybe(a,true); saved:=ok; ok=false; if !saved {delete(a)}'
        self.verify(program(helper, body), command='run')
        self.verify(program(helper, body.replace('!saved', '!ok')), 'live owner')
        self.verify(program(helper, body.replace('ok=false', 'ok = !saved').replace('!saved {', '!ok {')),
                    'live owner')

    def test_conditional_transfers_inside_loops(self):
        body = """
    list := make([dynamic][]int, 0)
    defer delete(list)
    for i in 0..<10000 {
        a:=fresh()
        ok:=push(&list,a)
        if !ok { delete(a); continue }
        if i==3 {break}
    }
    for row in list {delete(row)}
"""
        self.clean(program(PUSH + FRESH, body))
        for replacement in ('if ok', 'if i == 7'):
            self.verify(program(PUSH + FRESH, body.replace('if !ok', replacement)), 'contract:')
        self.verify(program(PUSH + FRESH, body.replace('delete(a); continue', 'continue')), 'contract:')
        self.verify(program(PUSH + FRESH, body.replace('for row in list {delete(row)}', '')), 'contract:')
        # Returning on the first iteration sees an empty list. A later
        # return through the same site may leave owned rows in it.
        self.verify(program(PUSH + FRESH, body.replace('a:=fresh()', 'if i==1 {return}; a:=fresh()')),
                    'contract:')

    def test_replacement_and_deferred_binding(self):
        for body in [
            'a:=fresh(); defer delete(a); old:=a; a=fresh(); delete(old)',
            'a:=fresh(); defer delete(a); for i in 0..<16 { old:=a; a=fresh(); delete(old) }',
            'a:=fresh(); defer delete(a); if len(a)>1 {delete(a); a=fresh()}',
            'a:[]int; if len(fixed)>1 {a=fresh()} else {a=fresh()}; delete(a)',
        ]:
            with self.subTest(body=body):
                prefix = 'fixed ~:= fresh(); ' if 'fixed' in body else ''
                self.verify(program(FRESH, prefix+body), command='run')
        for body in [
            'a:=fresh(); defer delete(a); a=fresh()',
            'a:=fresh(); defer delete(a); old:=a; a=fresh(); delete(a); delete(old)',
            'a:=fresh(); defer delete(a); alias:=a; for i in 0..<10 {delete(a); a=fresh()}; _=alias[0]',
            'a:=fresh(); if len(a)>1 {a=fresh()}; delete(a)',
        ]:
            with self.subTest(body=body):
                self.verify(program(FRESH, body), 'contract:')

    def test_multiple_sources_alias_matrix(self):
        for which, through, use, after in itertools.product(
                ('a','b'), ('a, b','b, a','a, a','a[:], b[1:]'), ('v','alias'), (False,True)):
            text = INIT+f'v:=choose({through}, len(a)>0); alias:=v[:]; '
            release, read = f'delete({which}); ', f'_={use}[0]; '
            text += (release+read if after else read+release)
            text += 'delete(b)' if which=='a' else 'delete(a)'
            with self.subTest(source=text):
                stale = after and which in through
                self.verify(program(CHOOSE,text), 'live owner' if stale else None)

    def test_known_selector_narrows_only_the_chosen_source(self):
        for cond, name in [('true','b'), ('false','a')]:
            other = 'b' if name=='a' else 'a'
            body = INIT+f'v:=choose(a,b,{cond}); delete({name}); _=v[0]; delete({other})'
            self.verify(program(CHOOSE,body), command='run')
            self.verify(program(CHOOSE.replace('if left','if !left'),body),'live owner')
            self.verify(program(CHOOSE,body.replace(cond,'len(b)>0')),'live owner')

    def test_three_origins_and_wrappers(self):
        lib = CHOOSE + """
@(contract={.read(a), .read(b), .read(c), .return_view(c, b, a)})
pick :: proc(a,b,c: []int, n:int) -> []int {
    if n==0 { return c[1:] }
    return choose(b, a, n==1)
}
wrap :: proc(x,y,z: []int) -> []int { return pick(n=1,c=z,b=y,a=x) }
"""
        body = INIT+'c:=make([]int,5); v:=wrap(a,b,c); _=v[0]; delete(c); '+DONE
        self.clean(program(lib,body))
        for name in 'abc':
            self.verify(program(lib,body.replace('delete('+name+');', 'delete('+name+'); _=v[0];')
                                if name!='b' else body+'; _=v[0]'), 'live owner')
        for sources in ('a, b', 'a, b, c, a', 'a, b, n', 'a, b, other', ''):
            with self.subTest(sources=sources):
                self.verify(program(lib.replace('c, b, a)',sources+')'),body), 'contract:')

    def test_shared_return_and_loan_cannot_become_owner(self):
        helper = CHOOSE.replace('if left { return a }\n    return b',
                                'v:=a[:]; if !left {v=b[:]}; return v')
        body = INIT+'v:=choose(a,b,true); _=v[0]; '+DONE
        self.clean(program(helper,body))
        self.verify(program(helper,body.replace('_=v[0]', 'delete(v)')), 'whole owner')
        self.verify(program(helper,body+'; _=v[0]'), 'live owner')
        self.verify(program(helper.replace('v=b[:]', 'temp:=[2]int{}; v=temp[:]'),body), 'contract:')

    def test_exclusive_at_call_and_via_wrapper(self):
        lib = EDIT + """
@(contract={.exclusive(a), .read(b)})
mix :: proc(a,b:[]int) { a[0] = b[0] }
wrapped :: proc(a,b:[]int) { mix(a,b) }
"""
        for callee in ('mix','wrapped'):
            for alias in ('a', 'a[:]', 'other', 'other[1:]'):
                with self.subTest(callee=callee,alias=alias):
                    self.verify(program(lib,INIT+f'other:=a; {callee}(a,{alias}); '+DONE),'alias')
            self.verify(program(lib,INIT+callee+'(a,b); '+DONE))
        weaker = lib.replace('wrapped ::', '@(contract={.write(a),.read(b)})\nwrapped ::')
        self.verify(program(weaker), 'exclusive')
        self.verify(program(lib.replace('.exclusive(a)', '.write(a)'), INIT+'mix(a,a); '+DONE))
        self.verify(program(EDIT.replace('xs[0] += 1 }','delete(xs) }')), 'released')

    def test_last_use_conflicts_across_aliases_and_branches(self):
        for middle in ('_=a[0]', 'increment(a)', 'a[0]=7', '_=first(a)',
                       'if len(a)>0 { _=a[0] }', 'for i in 0..<3 { a[i]=i }'):
            start = INIT+'v:=edit(a); alias:=v[:]; '
            with self.subTest(middle=middle):
                self.verify(program(EDIT+READ,start+'_=alias[0]; '+middle+'; '+DONE))
                self.verify(program(EDIT+READ,start+middle+'; _=alias[0]; '+DONE),'exclusive',at='alias[0]')
        self.verify(program(EDIT,INIT+'v:=a[:]; increment(a); _=v[0]; '+DONE),'exclusive')
        self.verify(program(EDIT,INIT+'v:=a[:]; _=v[0]; increment(a); '+DONE))
        self.verify(program(EDIT,INIT+'v:=edit(a); _=b[0]; _=v[0]; '+DONE))
        self.verify(program(EDIT,INIT+'v:=edit(a); for i in 0..<2 { _=v[i]; a[i]=2 }; '+DONE),
                    'exclusive')
        self.verify(program(EDIT,INIT+'v:=edit(a); defer delete(a); _=v[0]; delete(b)'))

    def test_relocation_after_last_use(self):
        prefix = 'a:=make([dynamic]int,4); part:=choose(a[:], a[:], true); '
        self.clean(program(CHOOSE,prefix+'_=part[0]; append(&a,1); delete(a)'))
        self.verify(program(CHOOSE,prefix+'append(&a,1); _=part[0]; delete(a)'), 'growth')
        self.verify(program(CHOOSE,prefix+'for i in 0..<2 { _=part[i]; append(&a,i) }; delete(a)'),
                    'growth')
        self.verify(program(CHOOSE,prefix+'for x in a { append(&a,x) }; delete(a)'), 'contract:')

    def test_vet_apply_and_unchanged_fn_boundary(self):
        text = program(CHOOSE+EDIT,INIT+'v:=choose(a,b,len(a)>0); _=v[0]; increment(a); '+DONE)
        self.verify(text,command='vet',flags=['--apply'])
        self.verify(self.source.read_text(),command='run')
        self.verify(program(CHOOSE.replace(':: proc',':: fn')), 'ordinary package-level proc')

    def test_while_post_and_mixed_break_scopes(self):
        self.clean(program(FRESH, """
    a := fresh()
    defer delete(a)
    i := 0
    for i < 100000 {
        if i == 2 { i += 1; continue }
        a[0] += 1
        i += 1
    }
    for {
        if i == 2 {
            tmp ~:= fresh()
            tmp[0] = i
            break
        }
        break
    }
"""))
        self.verify(program(READ, """
    a:=make([]int,4)
    for i:=0; i<4; i+=first(a) { delete(a); continue }
"""), 'live owner')
        self.verify(program(READ, """
    a:=make([]int,4)
    for i:=0; i<4; i+=first(a) { _=first(a); break }
    delete(a)
"""), command='run')

    def test_all_exits_of_guarded_transfer_are_checked(self):
        helper = """
@(contract={.take(input) if accepted})
send :: proc(input:[]int, n:int) -> (accepted:bool) {
    for i in 0..<1000 {
        if i==n { delete(input); return true }
        if n<0 { return false }
    }
    return false
}
"""
        body = 'a:=make([]int,1); if !send(a,4) {delete(a)}'
        self.verify(program(helper, body), command='run')
        self.verify(program(helper.replace('return true', 'return false'), body), 'different ownership')
        self.verify(program(helper.replace('if n<0 {', 'if n<0 { delete(input);'),body), 'different ownership')
        self.verify(program(helper, body.replace('!send','send')), 'live owner')

    def test_breaks_merge_only_loans_shared_at_entry(self):
        helper = """
@(contract={.read(a), .read(b), .read(c), .return_view(a,b,c)})
choose :: proc(a,b,c: []int, n: int) -> []int {
    p:=a[:]
    for i in 0..<10 {
        if i==n { p=b[:]; break }
        if i>n { break }
        if i+1==n { p=c[:]; break }
    }
    return p
}
"""
        body = INIT+'c:=make([]int,2); v:=choose(a,b,c,2); _=v[0]; delete(c); '+DONE
        for lib in (helper, helper.replace('if i>n { break }', '')):
            self.verify(program(lib, body), command='run')
            self.verify(program(lib.replace('return_view(a,b,c)', 'return_view(a,b)'), body),
                        'contract:')
            for origin in 'abc':
                drop = f'delete({origin})'
                self.verify(program(lib, body.replace(drop, drop+'; _=v[0]')), 'live owner')

    def test_shared_result_effects_and_one_bad_origin(self):
        helper = CHOOSE + """
@(contract={.write(a), .write(b)})
update :: proc(a,b:[]int, left:bool) {
    selected:=choose(a,b,left)
    selected[0]=42
}
"""
        self.verify(program(helper,INIT+'update(a,b,true); '+DONE),command='run')
        for name in ('a','b'):
            self.verify(program(helper.replace(f'.write({name})',f'.read({name})')), 'written')
        self.verify(program(CHOOSE.replace('return b', 'tmp ~:= make([]int,1); return tmp')), 'cannot escape')
        self.verify(program(CHOOSE.replace('return b', 'tmp:=make([]int,1); defer delete(tmp); return tmp')),
                    'released')
        self.verify(program(CHOOSE.replace('return b', 'return make([]int,2)')), 'compatible ownership')
