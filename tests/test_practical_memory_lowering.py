"""Check the actual Odin helper groups independently of the Lean model.

Only positive fixtures are executed. Mutations are strings, never compiled.
"""
import json
import re
import unittest

from tests import test_rust_compiler as native
from tools.translation_gate import require

BORROW = """package main
import "core:fmt"
import "core:slice"
Reader :: fn([]int) -> int
first :: fn(x: []int) -> int { x[0] }
last :: fn(x: []int) -> int { x[len(x)-1] }
pass :: fn(xs: []$T, read: fn([]T) -> T) -> T { read(xs[:]) }
owned :: fn(xs: []int) -> []int {
    return slice.clone(xs[1:])
}
take :: fn(xs: []int, read: Reader, early: bool) -> int {
    keep := owned(xs)
    defer delete(keep)
    if early { return pass(keep, read) }
    return pass(keep[1:], read)
}
INPUT :: []int{3, 5, 7, 11}
main :: proc() {
    a := #run owned(INPUT)
    b := #run owned(INPUT)
    defer delete(a)
    defer delete(b)
    a[0] = 47
    fmt.println(a,b,#runtime take(INPUT,first,true),#runtime take(INPUT,last,false))
}
"""

NAMED = """package main
import "core:fmt"
changed :: fn(early: bool) -> (out: []int) {
    out = make([]int, 1)
    defer { out[0] = out[0]*10 + 7 }
    defer { out[0] = out[0]*10 + 5 }
    if early {
        out[0] = 2
        return
    }
    out[0] = 3
    return
}
main :: proc() {
    a := #runtime changed(true)
    b := #runtime changed(false)
    c := #run changed(true)
    d := #run changed(false)
    defer delete(a)
    defer delete(b)
    defer delete(c)
    defer delete(d)
    fmt.println(a,b,c,d)
}
"""

GROW = """package main
import "core:fmt"
import "core:slice"
select :: fn(xs: []$E, flip: bool) -> []E {
    if flip do return slice.clone(xs[1:])
    return slice.clone(xs[:2])
}
fill :: fn(data: []int, f: fn([]int, bool) -> []int, arm: bool) -> [dynamic]int {
    row := f(data, arm)
    defer delete(row)
    result: [dynamic]int
    append(&result, row[0])
    reserve(&result, 65)
    append(&result, row[1])
    return result
}
INPUT :: []int{29, 31, 37}
main :: proc() {
    a := #runtime fill(INPUT,select,true)
    b := #runtime fill(INPUT,select,false)
    c := #run fill(INPUT,select,true)
    d := #run fill(INPUT,select,false)
    defer delete(a)
    defer delete(b)
    defer delete(c)
    defer delete(d)
    fmt.println(a[:],b[:],c[:],d[:])
}
"""

SWAP = """package main
import "core:fmt"
import "core:slice"
main :: proc() {
    xs := make([dynamic]int, 2, 2)
    defer delete(xs)
    xs[0], xs[1] = 13, 17
    original := slice.clone(xs[:])
    defer delete(original)
    saved := original[1:]
    reserve(&xs, 30)
    append(&xs, 23)
    xs[1], xs[2] = xs[2], xs[1]
    x, y := xs[1:], saved
    defer fmt.println("leave", x, y)
    for i in 0..<2 {
        defer fmt.println("scope", i, x, y)
        x, y = y, x
        if i == 0 do continue
        break
    }
    fmt.println(xs[:], saved)
}
"""

def lines(text):
    return [s.strip() for s in text.splitlines() if s.strip()]


def normalize(raw):
    # One file, one hygiene namespace. Never merge different generated names.
    prefixes = set(re.findall(r'__thor_[a-f0-9]{12}_', raw))
    require(len(prefixes) == 1, 'missing or inconsistent generated namespace')
    code = raw.replace(prefixes.pop(), '@')
    # Validation libraries follow the user procedures. This check covers
    # their call sites and runtime effects, not the libraries themselves.
    return code.split('\n@(private="file")', 1)[0]


def staged(source, target, rows):
    """Recover the expected helpers from call locations and hand-calculated values."""
    calls = list(re.finditer(r'#run ([^\n]+)', source))
    require(len(calls) == len(rows), 'fixture inputs')
    helpers = {}
    caller = source[source.index('main :: proc() {'):].replace('#runtime ', '')
    for match, values in zip(calls, rows, strict=True):
        a, b = match.span()
        symbols = re.findall(rf'^(@run_value_[a-f0-9]{{12}}_{a}_{b}) :: proc ', target, re.M)
        require(len(symbols) == 1, 'wrong helper origin')
        name, = symbols
        temp = f'@materialized_{a}_1'
        alloc = 'dynamic(@Result,2,65,true)' if source == GROW else f'slice(@Result,{len(values)},true)'
        block = [name + ' :: proc "odin"($@Result: typeid) -> @Result {',
                 temp + ':=@pure.allocate_' + alloc]
        block.extend(f'{temp}[{i}]=@meta.type_elem_type(@Result)({v})' for i, v in enumerate(values))
        helpers[name] = block + ['return ' + temp, '}']
        ty = '@meta.type_proc_return_type(type_of(@meta.procedure_of(' + match[1] + ')),0)'
        caller = caller.replace(match[0], name + '(' + ty + ')', 1)
    expected = lines(caller)
    where = target.index(expected[0])
    # lower.rs emits same-scope declarations in BTreeMap name order. The
    # materialization hash varies with the hygiene prefix. Call sites must
    # still evaluate in source order and use the helper for their own span.
    declarations = [line for name in sorted(helpers) for line in helpers[name]]
    require(lines(target[where:]) == expected[:1] + declarations + expected[1:],
            'staged result, helper order or caller changed')


class StagedOrder(unittest.TestCase):
    def test_helper_sort_does_not_reorder_calls(self):
        source = 'main :: proc() {\n    a := #run f()\n    b := #run g()\n}'
        for hashes in [('0', 'f'), ('f', '0')]:
            blocks, calls = [], []
            for i, (func, digit) in enumerate(zip('fg', hashes, strict=True)):
                start = source.index('#run ' + func)
                name = f'@run_value_{digit * 12}_{start}_{start + 8}'
                temp = f'@materialized_{start}_1'
                blocks.append(f'{name} :: proc "odin"($@Result: typeid) -> @Result {{\n'
                              f'{temp}:=@pure.allocate_slice(@Result,1,true)\n'
                              f'{temp}[0]=@meta.type_elem_type(@Result)({i})\nreturn {temp}\n}}')
                calls.append(f'{name}(@meta.type_proc_return_type(type_of(@meta.procedure_of({func}())),0))')
            prefix = ['main :: proc() {', *sorted(blocks)]
            target = '\n'.join([*prefix, 'a := ' + calls[0], 'b := ' + calls[1], '}'])
            staged(source, target, [[0], [1]])
            swapped = '\n'.join([*prefix, 'a := ' + calls[1], 'b := ' + calls[0], '}'])
            with self.assertRaises(ValueError):
                staged(source, swapped, [[0], [1]])


def body(source, target, function):
    start = source.index('fn(', source.index(function + ' :: '))
    head = source[source.index(function + ' :: '):source.index('{', start)+1].replace('fn(', 'proc(')
    require(target.count(head) == 1, 'missing specialized signature ' + function)
    # Each controlled function has one outer scratch allocator. Promotion
    # (if present) runs inside the body with the saved caller allocator.
    scratch = '@pure_scratch_' + str(start)
    prologue = [
        scratch + ':@pure.Scratch',
        '@pure.scratch_init(&' + scratch + ')',
        'defer @pure.scratch_destroy(&' + scratch + ')',
        'context.allocator=@pure.scratch_allocator(&' + scratch + ')',
        'context.temp_allocator=context.allocator',
    ]
    rest = target.split(head, 1)[1]
    rest = re.split(r'^\w+ :: ', rest, maxsplit=1, flags=re.M)[0]
    rows = lines(rest)
    j = rows.index(prologue[0])
    require(rows[j:j+5] == prologue and rest.count('@pure.scratch_destroy(') == 1,
            'scratch lifetime changed')
    code = rows[j+5:]
    prefix = f'@pure_{start}_'
    if function in ('pass', 'select'):
        t = 'T' if function == 'pass' else 'E'
        require(any(s.startswith('when !(((' + t + '==int))) {#panic(') for s in rows[:j]),
                'missing specialization guard')
    if function in ('take', 'first', 'last'):
        return code
    require(rows[0] == prefix + 'allocator:=context.allocator', 'missing saved allocator')
    code = [s.replace(prefix, '%') for s in code]
    param, arguments, ty = {
        'owned': ('xs: []int', 'xs', '[]int'),
        'pass': ('xs: []$T, read: proc([]T) -> T', 'xs,read', 'T'),
        'changed': ('early: bool', 'early', '[]int'),
        'select': ('xs: []$E, flip: bool', 'xs,flip', '[]E'),
        'fill': ('data: []int, f: proc([]int, bool) -> []int, arm: bool', 'data,f,arm', '[dynamic]int'),
    }[function]
    result = 'out' if function == 'changed' else '%result_0'
    require(code[:2] == [
        '%body::proc(%slot_0:^$%slot_0_T,%procedure:string,%allocator:$%allocator_T,' +
        param + ')->(' + result + ':' + ty + '){',
        'defer{%slot_0^=@pure.promote(' + result + ',%allocator)}',
    ], 'wrong promotion source or timing')
    if code[-5].endswith('} }'):  # Single-line fn and its generated wrapper.
        code[-5:-4] = [code[-5][:-2], '}']
    require(code[-5:] == ['}', '%slot_0_value:' + ty,
                          '%body(&%slot_0_value,#procedure,%allocator,' + arguments + ')',
                          'return %slot_0_value', '}'], 'lost or duplicated call')
    return code[2:-5]


def assignment(expr):
    return '{%result_0=' + expr + ';return transmute(type_of(%result_0))%result_0}'


def clone(arg, name, line, column):
    return (f'slice.clone({arg}, loc=@source_runtime.Source_Code_Location' +
            f'{{"SOURCE", {line}, {column}, "{name}"}})')


def inspect(source, target):
    if source == SWAP:
        require(lines(target) == lines(source), 'Odin evaluation order changed')
        return
    def get(name):
        return body(source, target, name)

    if source == NAMED:
        require(get('changed') == [
            'out = @pure.checked_make([]int, 1)',
            'defer { out[0] = out[0]*10 + 7 }',
            'defer { out[0] = out[0]*10 + 5 }',
            'if early {', 'out[0] = 2', '{return transmute(type_of(out))out}', '}',
            'out[0] = 3', '{return transmute(type_of(out))out}',
        ], 'named-result cleanup changed')
        staged(source, target, [[257], [357]])
    elif source == GROW:
        require(get('select') == [
            'if flip  ' + assignment(clone('xs[1:]', 'select', 5, 23)),
            assignment(clone('xs[:2]', 'select', 6, 12)),
        ], 'generic ownership or arm changed')
        require(get('fill') == [
            'row := @pure.checked_callback(f)(data, arm)', 'defer delete(row)',
            'result: [dynamic]int', '@pure.checked_append(&result, row[0])',
            '@pure.checked_reserve(&result, 65)', '@pure.checked_append(&result, row[1])',
            assignment('result'),
        ], 'growth or ownership changed')
        staged(source, target, [[31, 37], [29, 31]])
    else:
        require(source == BORROW, 'unknown lowering fixture')
        pos = source.index('x[len(x)-1]')
        helper = f'@access_{pos}'
        name = f'{helper}_{pos+len("x[len(x)-1]")}'
        require(get('first') == ['return x[0] }'] and get('last') == [
            name + ' :: proc "odin"(@capture_0: $@Capture_0, $@Result: typeid) -> @Result {',
            helper + '_base := (@capture_0)',
            helper + '_bound_0 := len((@capture_0))-1',
            f'return ({helper}_base)[@sequence.normalize(len({helper}_base),{helper}_bound_0,' +
            '{"SOURCE",6,33,"last"},checked=true)]',
            '}', 'return ' + name + '(x, type_of(@sequence.element(x))) }',
        ], 'reader changed')
        require(get('pass') == [assignment('@pure.checked_callback(read)(xs[:])')],
                'callback signature or operand changed')
        require(get('owned') == [assignment(clone('xs[1:]', 'owned', 9, 12))], 'wrong copy')
        require(get('take') == ['keep := owned(xs)', 'defer delete(keep)',
                               'if early { return pass(keep, read) }',
                               'return pass(keep[1:], read)', '}'], 'early exit changed')
        staged(source, target, [[5, 7, 11], [5, 7, 11]])


class MemoryLowering(unittest.TestCase):
    setUpClass = classmethod(native.RustCompilerTests.setUpClass.__func__)
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke
    command_timeout = 180

    def check(self, source, output, mutations):
        self.source.write_bytes(source.encode())
        options = ['--comptime=required']
        emitted = self.invoke('rust', 'transpile', flags=options)
        self.assertEqual(emitted.returncode, 0, emitted.stderr[:800])
        path, = (self.root/'rust').rglob('main.odin')
        text = path.read_text()
        if source != SWAP:
            text = normalize(text)
            for value in (str(self.source), self.source.as_posix()):
                text = text.replace(json.dumps(value, ensure_ascii=False), '"SOURCE"')
        inspect(source, text)
        for original, wrong in mutations:
            with self.subTest(change=original, replacement=wrong):
                self.assertIn(original, text)
                altered = text.replace(original, wrong, 1)
                with self.assertRaises(ValueError):
                    inspect(source, altered)
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                ran = self.invoke('rust', flags=[*options, '--track-allocations=basic', *flags])
                self.assertEqual(ran.returncode, 0, ran.stderr[:800])
                self.assertEqual(ran.stderr[:800], '')
                self.assertEqual(ran.stdout, output)

    def test_borrow_and_dispatch(self):
        self.check(BORROW, '[47, 7, 11] [5, 7, 11] 5 11\n', [
            ('slice.clone(xs[1:]', 'slice.clone(xs[:]'),
            ('@pure.checked_callback(read)(xs[:])', 'read(xs[:])'),
            ('len((@capture_0))-1', 'len((@capture_0))'),
            ('checked=true', 'checked=false'),
            ('read: proc([]T)', 'read: proc([]int)'),
            ('defer delete(keep)', 'delete(keep)'),
            ('if early {', 'if !early {'),
            ('pass(keep[1:], read)', 'pass(keep, read)'),
            ('take(INPUT,last,false)', 'take(INPUT,first,false)'),
            ('a[0] = 47', 'b = a'),
            ('@pure.scratch_init', '@pure.scratch_destroy'),
            ('@pure.scratch_allocator', '@pure.scratch_init'),
        ])

    def test_named_return(self):
        a, b = ('defer { out[0] = out[0]*10 + ' + n + ' }' for n in ('7', '5'))
        self.check(NAMED, '[257] [357] [257] [357]\n', [
            ('@pure.checked_make', 'make'),
            ('defer{', '{'),
            ('@pure.promote(out,', '@pure.promote(stale,'),
            (a + '\n    ' + b, b + '\n    ' + a),
            ('out[0] = 2', 'out[0] = 3'),
            ('{return transmute(type_of(out))out}', ''),
            ('@meta.type_elem_type(@Result)(257)', '@meta.type_elem_type(@Result)(357)'),
            ('defer delete(c)', 'defer delete(d)'),
            ('defer @pure.scratch_destroy', '@pure.scratch_destroy'),
        ])

    def test_growth_and_specialization(self):
        self.check(GROW, '[31, 37] [29, 31] [31, 37] [29, 31]\n', [
            ('E==int', 'E==u16'),
            ('slice.clone(xs[:2]', 'slice.clone(xs[1:]'),
            ('@pure.checked_callback(f)(data, arm)', '@pure.checked_callback(f)(data, !arm)'),
            ('defer delete(row)', 'delete(row)'),
            ('@pure.checked_reserve(&result, 65)', ''),
            ('row[1]', 'row[0]'),
            ('@pure.checked_append(&result, row[0])', '@pure.checked_append(&result, row[0])\n' * 2),
            ('allocate_dynamic(@Result,2,65,true)', 'allocate_dynamic(@Result,2,2,true)'),
            ('[1]=@meta.type_elem_type', '[0]=@meta.type_elem_type'),
            ('@meta.type_elem_type(@Result)(37)', '@meta.type_elem_type(@Result)(29)'),
        ])

    def test_snapshot_after_growth(self):
        self.check(SWAP, 'scope 0 [17] [23, 17]\nscope 1 [23, 17] [17]\n'
                   '[13, 23, 17] [17]\nleave [23, 17] [17]\n', [
            ('saved := original[1:]', 'saved := xs[1:]'),
            ('xs[1], xs[2] = xs[2], xs[1]', 'xs[1] = xs[2]; xs[2] = xs[1]'),
            ('x, y = y, x', 'x = y; y = x'),
            ('if i == 0 do continue', 'if i == 0 do break'),
            ('defer fmt.println("scope"', 'fmt.println("scope"'),
        ])

    def test_bad_source_stops_before_lowering(self):
        # Same file and cache across changes. Diagnostics must refer to the
        # changed program. No executable is built from any of these variants.
        variants = (
            (BORROW, 'return slice.clone(xs[1:])', 'return xs[1:]',
             'cannot return borrowed storage', [8]),
            (BORROW, 'defer delete(keep)', 'delete(keep)',
             'storage was released', [14, 15]),
            (BORROW, 'defer delete(keep)', '',
             "named allocation 'keep'", [12]),
            (GROW, 'defer delete(row)', 'delete(row)', 'storage was released', [12, 14]),
            (GROW, 'return result', 'defer delete(result)\n    return result',
             'cannot return result', [16]),
            (NAMED, 'defer { out[0] = out[0]*10 + 5 }', 'defer delete(out)',
             'storage was released', [5]),
            (NAMED, 'defer { out[0] = out[0]*10 + 7 }', 'defer delete(out)',
             "cannot return result 'out'", [9, 12]),
        )
        for source, needle, replacement, reason, sites in variants:
            self.assertEqual(source.count(needle), 1)
            changed = source.replace(needle, replacement)
            self.source.write_bytes(changed.encode())
            for command in ('transpile', 'vet'):
                with self.subTest(needle=needle, change=replacement, command=command):
                    outcome = self.invoke('rust', command, flags=[
                        '--comptime=required', '--diagnostic-format=json'])
                    self.assertEqual(outcome.returncode, 1, outcome.stderr[:400])
                    report = json.loads(outcome.stderr)
                    self.assertIsNone(report.get('memory_safety'))
                    hits = {e['pos']['line'] for e in report['errors'] if e['type'] == 'error'
                            and reason in e['msgs'][0] and e['pos']['file'].endswith('main.thor')}
                    self.assertTrue(set(sites) <= hits, (sites, hits, outcome.stderr[:400]))
