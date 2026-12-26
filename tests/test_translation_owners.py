"""Stage 6. Exercise live storage and reject altered ownership lowerings."""
import os
import re
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as base
from tests import test_translation_input as inputs, test_translation_package as packages
from tools import translation_input as reader, verify_translation as driver
from tools.translation_sites import Mismatch, Outside


COPY = """package main
import "thor:pure"

duplicate :: fn(values: []int) -> []int { return pure.clone(values) }

main :: proc() {
    a ~:= make([]int, 5)
    a[2] = 6
    b := a[1:4]
    c := b[1:2]
    copied ~:= duplicate(c)
    c[0] = 7
    value := copied[0]
    _ = value
}
"""
PLAIN = """package main
main :: proc() {
    a ~:= make([]int, 3)
    a[1] = 2
    b := a[1:]
    b[0] = 3
    _ = a[1]
}
"""
FORMAT = """package main
import "core:fmt"
main :: proc() {
    n := 29
    fmt.println(f"{n}")
}
"""
FORWARD = COPY.replace("main ::", """wrap :: fn(arg: []int) -> []int {
    saved := duplicate(arg)
    return saved
}
main ::""").replace("copied ~:= duplicate", "copied~ :> wrap")
MODEL = """import ThorOwnerInput
open ThorLive ThorHandoff ThorLifetime
def events (ops : List Cmd) := (clean ops).map (fun s => s.log.reverse)
def view (n : Nat) := whole n 1
def src : List Cmd := [.make 0 4 [1,2,3],.later 0 4,.slice 1 0 1 3 true]
"""


class Owners(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    compare = base.RustCompilerTests.compare
    invoke = base.RustCompilerTests.invoke
    emit = inputs.Operands.emit

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(reader.EVALUATION_MODELS)
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def replay(self, source, *replacements):
        actual = self.emit(source)

        def check(odin):
            return reader.replay(source.encode(), odin.encode(), self.source,
                                 *self.engine, evaluation=True)

        report = check(actual)
        self.assertEqual(report['theorem'], 'ThorOwnerInput.checked')
        for old, new in replacements:
            with self.subTest(edit=old):
                edited = actual.replace(old, new, 1)
                self.assertNotEqual(actual, edited)
                with self.assertRaises(Mismatch):
                    check(edited)

    def model(self, code):
        lean, script = self.engine
        script.write_text(MODEL + code)
        lean(str(script))

    def test_copy(self):
        self.replay(COPY, ('pure.clone(values)', 'values'),
                    ('duplicate(c)', 'duplicate(b)'), ('a[1:4]', 'a[0:3]'),
                    ('c[0] = 7', 'copied[0] = 7'),
                    ('copied[0]', 'c[0]'))

    def test_promotion(self):
        self.replay(COPY, ('pure.promote(', 'pure.clone('),
                    ('_slot_0^=', '_slot_0='),
                    ('_slot_0_value,#procedure', '_result_0,#procedure'),
                    ('_allocator:=context.allocator', '_allocator:=context.temp_allocator'),
                    ('_scratch_46)', '_scratch_47)'),
                    ('scratch_destroy(', 'scratch_init('))

    def test_forward(self):
        self.replay(FORWARD, ('=saved;return', '=arg;return'),
                    ('duplicate(arg)', 'arg'), ('wrap(c)', 'duplicate(c)'),
                    ('cleanup(&copied,', 'cleanup(&a,'))
        self.model('def raw : List Nat := ' + str(list(FORWARD.encode())) + '''
#guard (ThorOwnerParse.read raw).bind (fun p => events (ThorOwnerParse.commands p)) ==
  some [.read 6,.released 1,.released 0]
''')

    def test_fresh_hints(self):
        # Alpha-renaming a private capture is fine. Reusing its identity
        # for another scope must fail even if every reference is changed.
        actual = self.emit(COPY)
        ids = re.findall(r'scope_allocator_([0-9]+)_value :=', actual)
        self.assertEqual(len(ids), 2)

        def replay(tag):
            target = actual.replace('scope_allocator_' + ids[1], 'scope_allocator_' + tag)
            return reader.replay(COPY.encode(), target.encode(), self.source,
                                 *self.engine, evaluation=True)

        result = replay('314159')
        self.assertEqual(result['production'], 'owners')
        with self.assertRaises(Mismatch):
            replay(ids[0])

    def test_repeated_result(self):
        source = """package main
import "core:mem"
import "thor:pure"

Pair :: struct { left, right: []int }
twice :: fn(n: int) -> Pair {
    a := make([]int, 1)
    a[0] = n
    return Pair{a, a}
}
main :: proc() {
    tracker: mem.Tracking_Allocator
    backing := context.allocator
    mem.tracking_allocator_init(&tracker, backing, backing)
    defer mem.tracking_allocator_destroy(&tracker)
    context.allocator = mem.tracking_allocator(&tracker)
    {
        pair := twice(7)
        defer pure.destroy(pair)
        if pair.left[0] != 7 || pair.right[0] != 7 { panic("missing contents") }
        pair.left[0] = 31
        if pair.right[0] != 7 { panic("unexpected alias") }
    }
    if tracker.current_memory_allocated != 0 { panic("leak") }
}
"""
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare(source, flags=flags, expected='')

    def test_scopes(self):
        self.replay(PLAIN, ('context.allocator;', 'context.temp_allocator;'),
                    ('; defer {', '; {'), ('cleanup(&a,', 'cleanup(&b,'),
                    ('b[0] = 3', 'b[1] = 3'))
        old = PLAIN.replace('a ~:=', 'a~ :=').replace('    _ = a[1]', '    _ = b[0]')
        self.replay(old, ('b := a[1:]', 'b := a[:]'))

    def test_explicit(self):
        raw = COPY.replace('a ~:= make([]int, 5)', 'a := make([]int, 5)\n    defer delete(a)')
        self.replay(raw, ('defer delete(a)', 'delete(a)'), ('defer delete(a)', ''))
        one = raw.replace('copied ~:=', 'copied :=').replace('_ = value', '_ = value\n    delete(copied)')
        self.replay(one, ('delete(copied)', 'delete(a)'))

    def test_format(self):
        self.replay(FORMAT, ('temporaries.capture(', 'temporaries.destroy('),
                    ('defer ', ''), ('temporaries.destroy(', 'temporaries.capture('),
                    ('entries:[1]', 'entries:[0]'), ('(&(n))', '(&(m))'),
                    ('buffer_owned_text', 'buffer_to_string'))

    def test_format_span_and_grammar(self):
        source = FORMAT.replace('n := 29', 'amount := 1234').replace('{n}', '{amount}')
        self.replay(source, ('(&(amount))', '(&(other))'), ('precision=-1', 'precision=1'))
        token = 'f"{amount}"'
        begin = source.index(token)
        checks = ['def raw : List Nat := ' + str(list(source.encode())),
                  '#guard match ThorOwnerParse.read raw with',
                  '  | some (.fmt q) => q.beginArg == %s && q.endArg == %s && q.after == %s' %
                  (begin, begin + len(token), begin + len(token) + 1),
                  '  | _ => false']
        for replacement in ('f "{amount}"', '"{amount}"', 'f"{other}"', 'f"{amount:04}"',
                            'f"{amount}{amount}"', 'f"{{amount}}"', 'f"{amount}", amount'):
            raw = list(source.replace(token, replacement).encode())
            checks.append(f'#guard (ThorOwnerParse.read {raw}).isNone')
        self.model('\n'.join(checks) + '\n')

    def test_package(self):
        package = packages.Packages.emit(self, PLAIN)
        result = package.replay(*self.engine, evaluation=True)
        self.assertEqual(result['theorem'], 'ThorOwnerInput.package_checked')
        self.assertEqual(result['dependencies']['__thor_runtime:scoped']['status'], 'trusted')
        package.output[self.source] = package.output[self.source].replace(b'cleanup(&a,', b'cleanup(&b,')
        with self.assertRaises(Mismatch):
            package.replay(*self.engine, evaluation=True)

    def test_outside(self):
        bad = [
            COPY.replace('return pure.clone(values)', 'return values[:]'),
            COPY.replace('duplicate(c)', 'missing(c)'),
            COPY.replace('a[1:4]', 'a[1:6]'),
            COPY.replace('a ~:=', 'a ~:>'),
            COPY.replace('a ~:=', 'a :='),
            COPY.replace('a ~:=', 'a :=', 1).replace('    c[0]', '    delete(a)\n    c[0]'),
            COPY.replace('b :=', 'a :='),
            COPY.replace('values: []int', 'pure: []int'),
            COPY.replace('pure.clone(values)', 'duplicate(values)'),
            COPY.replace('c[0] = 7', 'delete(c)'),
            COPY.replace('_ = value', 'delete(copied)'),
            FORWARD.replace('return saved', 'return arg'),
            PLAIN.replace('    _ = a[1]', '    _ = a[3]'),
            PLAIN.replace('a ~:=', '__thor_alloc ~:='),
            FORMAT.replace('{n}', '{other}'),
        ]
        # No target, even one emitted for a nearby valid source, can
        # supply a missing owner or make an unbound name refer to a slot.
        self.model(''.join(f'#guard (ThorOwnerInput.derive {list(s.encode())}).isNone\n' for s in bad))
        actual = self.emit(COPY)
        with self.assertRaises(Outside):
            reader.replay(bad[0].encode(), actual.encode(), self.source, *self.engine, evaluation=True)

    def test_permissions(self):
        self.model("""
#guard events (src ++ [.write 1 0 4,.read 0 1]) == some [.read 4,.released 0]
#guard (clean (src ++ [.freeze 0,.write 0 0 8])).isNone
#guard (clean (src ++ [.freeze 1,.slice 2 1 0 1 true,.write 2 0 4])).isNone
#guard (clean (src ++ [.slice 2 1 1 3 true])).isNone
#guard (clean (src ++ [.slice 2 0 0 3 true,.release 2 4])).isNone
#guard (clean (src ++ [.read 1 2])).isNone
#guard (clean (src ++ [.release 0 4])).isNone
#guard (clean [.make 0 0 [2],.later 0 1]).isNone
#guard (clean [.make 0 0 [2],.make 0 0 [3],.release 0 0]).isNone
""")

    def test_generation(self):
        self.model("""
def growth (move : Bool) : List Cmd := src ++ [.extend 0 move [4],.read 0 3]
#guard events (growth false ++ [.read 1 0]) == some [.read 4,.read 2,.released 0]
#guard events (growth true ++ [.size 1]) == some [.read 4,.read 2,.released 1]
#guard (clean (growth true ++ [.read 1 0])).isNone
#guard (clean (growth true ++ [.write 1 0 8])).isNone
#guard (clean (growth true ++ [.copy 2 1 4 0,.later 2 4])).isNone
#guard (clean [.make 0 4 [0],.move 1 0,.read 0 0,.release 1 4]).isNone
#guard events [.make 0 4 [7],.move 1 0,.read 1 0,.release 1 4] ==
  some [.read 7,.released 1]
#guard (clean (src ++ [.move 2 0,.release 2 4])).isNone
""")

    def test_defer(self):
        self.model("""
#guard events (src ++ [.copy 2 1 7 10,.later 2 7,.write 1 0 9,.use 2,.use 0]) ==
  some [.used [2,3],.used [1,9,3],.released 1,.released 0]
#guard events (src ++ [.release 0 4,.make 0 4 [8],.read 0 0]) ==
  some [.released 0,.read 8,.released 1]
#guard (clean (src ++ [.release 0 4,.make 0 5 [8]])).isNone
#guard (clean (src ++ [.release 0 4,.make 0 4 [8],.read 1 0])).isNone
#guard ThorUnwind.lexical (src ++ [.later 2 7,.read 1 0,.later 3 1]) ==
  [.release 3 1,.release 2 7,.release 0 4]
#guard (clean (src ++ [.later 0 4])).isNone
#guard (clean (src ++ [.copy 2 1 4 0,.release 2 4,.read 2 0])).isNone
""")

    def test_nested(self):
        self.model("""
def scratch := install blank [(0,some (backing 3 [7])),(1,some (backing 3 [8]))]
def result := Result.node (view 0) (.node (view 1) .nil (.node (view 1) .nil .nil)) .nil
def moved (dst : Nat) := send scratch [0,1] result 3 dst 10
#guard (moved 3).map (publish 3) == some (reserve 3 10 [[7],[8],[8]])
def chosen (a : Nat) := match moved a with
  | some (.block _ p _ (.block _ q _ _ (.block _ r ..)) _) => [p,q,r]
  | _ => []
#guard chosen 3 == [true,true,false]
#guard chosen 5 == [false,false,false]
#guard (send scratch [0,1] (.node (view 0) .nil .nil) 3 3 7).isNone
#guard (send scratch [0] (.node (borrow (view 0)) .nil .nil) 3 3 7).isNone
#guard (send (put scratch (1,none)) [0,1] result 3 3 7).isNone
#guard (send scratch [0] (.node (whole 0 0) .nil .nil) 3 3 7).isNone
#guard (send scratch [0] (.node (view 0) .nil .nil) 3 3 7).isSome
""")

    def test_partial(self):
        self.model("""
def transfer n recover := acquire recover 9 4 [] n [[1],[2,3],[],[1]]
#guard transfer 0 true == .rollback []
#guard transfer 1 true == .rollback [4]
#guard transfer 3 true == .rollback [6,5,4]
#guard transfer 3 false == .trap
#guard transfer 4 false == .complete (reserve 9 4 [[1],[2,3],[],[1]])
#guard acquire false 0 1 [] 0 [] == .complete []
def staged := install blank (reserve 9 4 [[1],[2,3]])
#guard (ThorUnwind.undo 9 [5,4] staged).any fun h => (h 4).isNone && (h 5).isNone
#guard (ThorUnwind.undo 9 [5,5] staged).isNone
#guard (ThorUnwind.undo 8 [5,4] staged).isNone
#guard (ThorUnwind.undo 9 [6,5,4] staged).isNone
""")

    def test_temporary(self):
        self.model("""
#guard events (argument true false 0 0 [2]) == some [.used [2],.released 0]
#guard events (argument false false 0 0 [2]) == some []
#guard (clean (argument true true 0 0 [2])).isNone
#guard events (argument true true 0 0 [2] ++ [.release 0 0]) == some [.used [2],.released 0]
#guard (clean (argument true false 0 0 [2] ++ [.use 0])).isNone
#guard (clean [.make 0 0 [2],.release 0 0,.use 0]).isNone
""")

    def test_renaming(self):
        self.model("""
def shift : Naming := ⟨(· + 11), fun i => if i < 11 then none else some (i-11),
  by intros; simp, by intros; split at * <;> simp_all <;> omega⟩
def probe := src ++ [.extend 0 true [4],.copy 2 0 7 3,.write 0 0 9,.use 2]
def obs := (run true (observe shift) (translate shift) probe {} blank).map fun w =>
  ([w.2 0,w.2 11,w.2 12,w.2 13],w.1.log)
#guard obs == some ([none,none,some (backing 4 [9,2,3,4]),some (backing 7 [1,2,3,4])],
  [.used [1,2,3,4]])
""")

    def test_native_grid(self):
        # Every nonempty interval, including a projection spanning the
        # whole allocation. Mutate each side after the return.
        rows = []
        lines = []
        for n in range(1, 7):
            for lo in range(n):
                for hi in range(lo + 1, n + 1):
                    first, last = 10 + lo, 9 + hi
                    final = 77 if hi == lo + 1 else first
                    rows.append((n, lo, hi, first, last, final))
                    lines.append(f'{first} {last} {final} 99')
        self.model("""
def grid := """ + str(rows) + """
#guard grid.all fun (n,lo,hi,x,y,z) =>
  let data := (List.range n).map (fun i => Int.ofNat (i+10))
  let ops : List Cmd := [
    .make 0 0 data,.later 0 0,.slice 1 0 lo hi true,.copy 2 1 0 1,.later 2 0,
    .write 1 0 99,.read 2 0,.read 2 (hi-lo-1),.write 2 (hi-lo-1) 77,.read 2 0,.read 0 lo]
  events ops == some [.read x,.read y,.read z,.read 99,.released 1,.released 0]
""")
        source = """package main
import "core:fmt"
import "thor:pure"
duplicate :: fn(xs: []int) -> []int { return pure.clone(xs) }
relay :: fn(xs: []int) -> []int { result := duplicate(xs); return result }
main :: proc() {
    for n in 1..<7 {
        for lo in 0..<n {
            for hi in (lo+1)..<(n+1) {
                a ~:= make([]int, n)
                for i in 0..<n { a[i] = i+10 }
                window := a[lo:hi]
                b ~:= relay(window)
                window[0] = 99
                x := b[0]
                y := b[len(b)-1]
                b[len(b)-1] = 77
                fmt.println(f"{x} {y} {b[0]} {a[lo]}")
            }
        }
    }
}
"""
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare(source, flags=flags, expected='\n'.join(lines))
                self.compare(FORMAT, flags=flags, expected='29')


class Staged(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp

    def test_runtime_root(self):
        self.source.write_text(COPY)
        home = str(driver.ROOT)
        with patch.object(driver, 'ROOT', self.root / 'proofs-only'), patch.dict(os.environ, THOR_ROOT=home):
            unit = driver.extract(base.RUST, self.source)
            self.assertIn('pure.promote(', unit.odin)
            # A user dependency outside that root must still fail.
            dep = self.app / 'other'
            dep.mkdir()
            (dep / 'other.odin').write_text('package other\nx :: 3\n')
            self.source.write_text('package main\nimport "other"\nmain :: proc(){ _ = other.x }\n')
            with self.assertRaisesRegex(Outside, 'one source unit'):
                driver.extract(base.RUST, self.source)
