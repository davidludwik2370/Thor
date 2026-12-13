"""Explicit ownership contracts apply to regular builds, independent of vet."""
import json
import unittest

from tests import test_rust_compiler as base

LIB = """package main
@(contract={.consume(values)})
release :: proc(values: []int) { delete(values) }
@(contract={.read(xs)})
total :: proc(xs: []int) -> int {
    n := 0
    for x in xs { n += x }
    return n
}
@(contract={.write(xs)})
increment :: proc(xs: []int) { xs[0] += 1 }
@(contract={.read(values), .return_view(values)})
suffix :: proc(values: []int) -> []int { return values[1:] }
@(contract={.return_owned})
new_data :: proc() -> []int { return make([]int, 4) }
"""


def program(body, helpers=''):
    return LIB + helpers + '\nmain :: proc() {\n' + body + '\n}\n'


class BuildContracts(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def verify(self, source, error=None, *, command='check', flags=(), directory=False, at=None):
        self.source.write_text(source)
        run = self.invoke('rust', command, [*flags, '-json-errors'], directory=directory)
        if error is None:
            self.assertEqual(run.returncode, 0, run.stderr)
            return run.stdout.strip()
        self.assertNotEqual(run.returncode, 0, run.stdout)
        entry = json.loads(run.stderr)['errors'][0]
        self.assertIn(error, entry['msgs'][0], entry)
        if at:
            self.assertEqual(entry['pos']['line'], source[:source.rindex(at)].count('\n') + 1, entry)
            self.assertEqual(entry['pos']['column'], len(source[:source.rindex(at)].split('\n')[-1]) + 1, entry)

    def test_build_release_and_cache_revalidation(self):
        good = program('    a := new_data()\n    increment(a)\n    release(a)')
        invalid_body = good.replace('.write(xs)', '.read(xs)')
        invalid_use = good.replace('release(a)', 'release(a)\n    _ = a[0]')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                self.verify(good, command='build', flags=flags)
                self.verify(invalid_use, 'live owner', command='build', flags=flags, at='a[0]')
                self.verify(invalid_body, 'written', command='build', flags=flags)
                self.verify(good, command='build', flags=flags)

    def test_named_bool_does_not_depend_on_an_unrelated_transfer(self):
        unrelated = """
@(contract={.take(other)})
discard :: proc(other: []int) { delete(other) }
"""
        for extra in ('', unrelated):
            for body in ('return len(xs) > 0', 'ok = len(xs) > 0; return'):
                with self.subTest(other_transfer=bool(extra), body=body):
                    source = f"""package main
@(contract={{.read(xs)}})
has_first :: proc(xs: []int) -> (ok: bool) {{ {body} }}
main :: proc() {{
    data := make([]int, 1)
    _ = has_first(data)
    delete(data)
}}
{extra}"""
                    self.verify(source, command='build')
                    self.verify(source, command='vet')
                    self.verify(source.replace(body, 'xs[0] = 1; ' + body), 'written')
                    stale = source.replace('    _ = has_first(data)\n    delete(data)',
                                           '    delete(data)\n    _ = has_first(data)')
                    self.verify(stale, 'live owner', at='data)')

    def test_scopes_named_arguments_stack_storage_and_copy(self):
        helpers = """
@(private, contract={
    .read(src),
    .return_owned,
})
dup :: proc(src: []int) -> []int {
    dst := make([]int, len(src))
    copy(dst, src)
    return dst
}
@(contract={.read(src), .write(dst)})
put :: proc(src, dst: []int) { dst[0] = src[0] }
"""
        source = program("""
    a := [3]int{1, 2, 3}
    b: [3]int
    c: []int = dup(a[:])
    defer release(c)
    d ~:= new_data()
    increment(c)
    put(dst=b[:], src=c)
    put(dst=d, src=[]int{7})
    if total(c) != 7 { panic("copy") }
    if total(b[:]) != 2 { panic("order") }
    if total(d) != 7 { panic("literal") }
""", helpers)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            self.verify(source, command='run', flags=flags)
        self.verify(source.replace('copy(dst, src)', 'copy(src, dst)'), 'written')

    def test_formal_names_comments_mixed_attributes_and_shadowing(self):
        source = program('a := new_data(); defer release(a); _ = total(a)',
                         '@(unused) xs :: 12\n@(unused) read :: 1\n')
        self.verify(source.replace('.read(xs)', '/* source */ .read( xs ),')
                    .replace('@(contract={.consume(values)})', '@(private, contract={.consume(values)})'))
        self.verify(source.replace('total(a)', 'total(xs=a)'))
        self.verify(program('a := new_data(); alias :: release; alias(a)'))
        self.verify(program('a := new_data(); alias :: release; alias(a); _ = a[0]'), 'live owner')

    def test_alias_and_view_matrix(self):
        for released in ('release(a)', 'release(alias)', 'delete(a)'):
            for access, stale in [('_ = alias[0]', 'alias[0]'), ('alias[0] = 2', 'alias[0]'),
                                  ('_ = total(alias)', 'alias)'), ('_ = view[0]', 'view[0]'),
                                  ('increment(view)', 'view)'), ('release(alias)', 'alias)'),
                                  ('delete(a)', 'a)')]:
                with self.subTest(release=released, access=access):
                    body = f'a := new_data(); alias := a; view := suffix(alias); {released}; {access}'
                    self.verify(program(body), 'invalidated all aliases', at=stale)
        # A read through an independent allocation is still valid.
        self.verify(program('a := new_data(); b := new_data(); release(a); _ = total(b); release(b)'))

    def test_borrowed_views_whole_headers_and_double_cleanup(self):
        for body, reason in [
            ('a:=new_data(); release(a[1:])', 'whole owner'),
            ('a:=new_data(); delete(suffix(a))', 'whole owner'),
            ('a:=new_data(); release(suffix(a))', 'whole owner'),
            ('a:=[2]int{1,2}; release(a[:])', 'whole owner'),
            ('release([]int{1, 2})', 'whole owner'),
            ('a~:=new_data(); release(a)', 'scope exit'),
            ('a:=new_data(); defer delete(a); release(a)', 'scope exit'),
            ('a:=new_data(); defer release(a); defer release(a)', 'scope exit'),
            ('a:=new_data(); _=total(a)', 'needs cleanup'),
            ('_ = new_data()', 'needs cleanup'),
            ('new_data()', 'needs cleanup'),
        ]:
            with self.subTest(body=body):
                self.verify(program(body), reason)
        self.verify(program('a:=new_data(); delete(suffix(a))').replace('return values[1:]', 'return values'),
                    'whole owner')

    def test_rebind_at_wrappers_and_stop_at_closed_boundary(self):
        helpers = """
give :: proc() -> []int { return new_data() }
forward :: proc(a: []int) -> []int { return suffix(a) }
dispose :: proc(a: []int) { release(a) }
again :: dispose
"""
        body = 'a := give(); b := forward(a); _ = total(b); again(a)'
        self.verify(program(body, helpers))
        self.verify(program(body + '; _ = total(b)', helpers), 'live owner', at='b)')
        self.verify(program('a := give(); _ = a', helpers), 'needs cleanup')
        self.verify(program('a := give(); again(a); delete(a)', helpers), 'live owner', at='a)')
        self.verify(program('for i in 0..<3 { independent(i) }',
                            'independent :: proc(n:int) { a:=new_data(); a[0]=n; release(a) }'))

    def test_distinct_owners_reordered_and_conflicting_actuals(self):
        helpers = """
@(contract={.consume(left), .read(right)})
mixed :: proc(left, right: []int) { _ = right[0]; release(left) }
"""
        body = 'a := new_data(); b := new_data(); mixed(right=a, left=b); release(a)'
        self.verify(program(body, helpers))
        self.verify(program(body.replace('release(a)', 'release(b)'), helpers), 'live owner', at='b)')
        for alias in ('a', 'a[:]', 'suffix(a)'):
            self.verify(program(f'a:=new_data(); mixed(a, {alias})', helpers), 'alias')

    def test_package_and_file_boundaries_are_rechecked_on_change(self):
        kit = self.app/'kit'
        kit.mkdir()
        path = kit/'p.thor'
        source = 'package kit\n@(contract={.consume(data)})\ndrop_it :: proc(data:[]int){delete(data)}'
        path.write_text(source)
        for imp, call in [('"kit"', 'kit.drop_it(a)'), ('"kit" / drop_it', 'drop_it(a)'),
                          ('"kit"', 'f :: kit.drop_it; f(a)')]:
            main = f'package main\nimport {imp}\nmain :: proc() {{ a:=make([]int, 4); {call} }}'
            self.verify(main, directory=True)
            self.verify(main.replace(' }', '; _=a[0] }'), 'live owner', directory=True, at='a[0]')
        path.write_text(source.replace('.consume(data)', '.read(data)'))
        self.verify(main, 'released', directory=True)
        path.unlink()
        (self.app/'p.thor').write_text(source.replace('package kit', 'package main'))
        self.verify('package main\nmain::proc(){a:=make([]int,3);drop_it(a);delete(a)}',
                    'live owner', directory=True, at='a)')

    def test_unsupported_and_inactive_uses(self):
        self.verify(program('a:=new_data(); f:=release; f(a)'), 'contract:')
        self.verify(program('a:=new_data(); when false { release(a) }; release(a)'))
        self.verify(program('a:=new_data(); when true { release(a) }; release(a)'), 'live owner', at='a)')
        self.verify(program('a:=new_data(); release(a)', 'unrelated :: proc(p:^int) {p^=1}'))
        self.verify(program('a:=new_data(); release(a)', 'caller :: proc(a:[]int) { release(a); _=a[0] }'),
                    'live owner')
        self.verify(program('').replace('return n', 'for x in xs { if x==0 {break} }; return n'))
        self.verify(program('').replace('return n', 'for x in xs { if x==0 {delete(xs); break} }; return n'),
                    'Cannot verify the body')

    def test_guarded_view_and_wrong_arm(self):
        helpers = """
@(contract={.read(a), .read(b), .return_view(a)})
rest :: proc(a,b:[]int) -> []int {
    if len(a)==0 { return a }
    return a[1:]
}
"""
        good = program('a:=new_data(); _=len(rest(a,a)); release(a)', helpers)
        self.verify(good)
        self.verify(good.replace('return a[1:]', 'return b[1:]'), 'Both returns')
        self.verify(good.replace('return a }', 'return b }'), 'Both returns')

    def test_no_silent_fallback_for_old_or_malformed_forms(self):
        for replacement, match in [
            ('vet_contract="read(xs)"', 'replaced by @(contract='),
            ('contract="read(xs)"', 'nonempty set'), ('contract', 'nonempty set'),
            ('contract={read(xs)}', 'begin with a dot'), ('contract={.read}', 'requires one'),
            ('contract={.read(xs[:])}', 'parameter name'), ('contract={.read(xs, xs)}', 'requires one'),
            ('contract={.return_owned()}', 'without parentheses'),
            ('contract={.read(xs)}, contract={.write(xs)}', 'only one contract'),
            ('contract={.write(xs), .unknown}', 'Unknown operation'),
        ]:
            with self.subTest(clause=replacement):
                self.verify(program('').replace('contract={.read(xs)}', replacement), match)
