"""Core 6. Independent observations for bounded programs and production images."""
import json
import os
from itertools import product
from typing import NamedTuple
import unittest

from tests import test_rust_compiler as native, test_translation_production as production
from tools import translation_production as typed
from tools.check_vet_source import kernel
from tools.translation_sites import Mismatch


class Case(NamedTuple):
    shadow: bool
    exit: str
    call: str
    separate: bool
    forced: bool
    positive: bool


BITS = (False, True)
EXITS = ('fall', 'continue', 'break', 'return')
CALLS = ('direct', 'generic', 'fixed', 'rebound')
CASES = tuple(Case(*row) for row in product(BITS, EXITS, CALLS, BITS, BITS, BITS))


def expected(c):
    """Closed form, without a compiler, mutable heap, call stack or loop."""
    before = 7 if c.positive else -7
    argument = 13 if c.positive else -7
    written = -argument if c.call in ('direct', 'fixed') else argument
    outer = before if c.separate else 41
    post = int(c.exit in ('fall', 'continue'))
    result = written if c.exit == 'return' else outer
    return [written, 41, post, outer, result]


# The counter is separate from the four observations so duplicates cannot
# cancel out. The allocator and checks are active even without assertions.
PRELUDE = """package main
import "core:fmt"
import "core:mem"

negate :: proc(x: int) -> int { return -x }
identity :: proc(x: $T) -> T { return x }
same :: proc(x: int) -> int { return x }
seen: [4]int
count: int
note :: proc(x: int) -> int {
    if count >= len(seen) { panic("extra observation") }
    seen[count] = x
    count += 1
    return x
}
"""


def render(c, name):
    local = 'row' if c.shadow else 'other'
    init = '~:= make([]int, 2)' if c.separate else ':= base[:]'
    seed = ('#run ' if c.forced else '') + ('same' if c.positive else 'negate')
    binding, callee = {
        'direct': ('', 'negate'),
        'generic': ('', 'identity'),
        'fixed': ('        op :> negate\n', 'op'),
        'rebound': ('        op: proc(int) -> int = negate\n        op = same\n', 'op'),
    }[c.call]
    leave = {'return': 'return '+local+'[-1]', 'fall': '', 'break': 'break',
             'continue': 'continue'}[c.exit]
    return f"""
{name} :: proc() -> int {{
    row ~:= make([]int, 2)
    row[1] = {seed}(7)
    base := row[:]
    defer {{
        row[0] = note(row[0])
        row[1] = note(row[1])
    }}
    for ; base[0] == 0; row[0] = 1 {{
        {local} {init}
{binding}        defer {{ {local}[1] = note({local}[-1]) }}
        defer {{
            {local}[1] = note({local}[-1])
            {local}[1] = 41
        }}
        if base[1] < 0 {{
            {local}[1] = {callee}(base[-1])
        }} else {{
            {local}[1] = {callee}(13)
        }}
        {leave}
    }}
    return row[-1]
}}
"""


def program(cases):
    definitions = [render(c, f'case_{i}') for i, c in enumerate(cases)]
    return PRELUDE + ''.join(definitions) + """
run_case :: proc(i: int, callback: proc() -> int) {
    count = 0
    tracker: mem.Tracking_Allocator
    backing := context.allocator
    mem.tracking_allocator_init(&tracker, backing, backing)
    defer mem.tracking_allocator_destroy(&tracker)
    context.allocator = mem.tracking_allocator(&tracker)
    result := callback()
    context.allocator = backing
    if count != 4 { panic("missing observation") }
    fmt.println(i, seen[0], seen[1], seen[2], seen[3], result, tracker.current_memory_allocated)
}
main :: proc() {
""" + ''.join(f'    run_case({i}, case_{i})\n' for i in range(len(cases))) + '}\n'


class Native(unittest.TestCase):
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        native.RustCompilerTests.setUpClass.__func__(cls)

    def test_cross_product(self):
        self.assertEqual((len(CASES), len(set(CASES))), (256, 256))
        # Shard to keep compile-time work per package small.
        for start in range(0, len(CASES), 32):
            cases = CASES[start:start+32]
            self.source.write_text(program(cases))
            for flags in ([], ['-disable-assert'], native.UNCHECKED):
                with self.subTest(start=start, flags=flags):
                    run = self.invoke('rust', directory=True, flags=flags)
                    self.assertEqual(run.returncode, 0, run.stderr[:1500])
                    rows = run.stdout.splitlines()
                    self.assertEqual(len(rows), len(cases))
                    for i, (c, line) in enumerate(zip(cases, rows)):
                        with self.subTest(case=c):
                            self.assertEqual(list(map(int, line.split())), [i, *expected(c), 0],
                                             render(c, 'witness'))


def trace(c, deny=0):
    """Expected event stream including phase choice, identity and storage lifetime.
    Event tags correspond to encode in translation_challenge.lean.
    """
    if deny == 1:
        return [[9, 1, 2], [11, 1], []]
    before = 7 if c.positive else -7
    events = [[1, 1, 0, 0, 2]]

    def invoke(site, key, arg, value):
        spec = int(key == 2)
        events.extend([[2, site, key, spec, arg], [3, site, key, spec, value]])

    if not c.forced:
        invoke(2, 3 if c.positive else 1, 7, before)
    events.append([4, 0, 1, before])
    root = int(c.separate)
    if c.separate:
        if deny == 8:
            return events + [[9, 8, 2], [11, 8], [1]]
        events.append([1, 8, 1, 1, 2])
    written, reset, post, outer, result = expected(c)
    key = dict(direct=1, generic=2, fixed=1, rebound=3)[c.call]
    invoke(5, key, 13 if c.positive else before, written)
    events.append([4, root, 1, written])
    if c.exit == 'panic':
        return events + [[12, 12], [1]*(root+1)]

    def note(generation, position, n):
        events.extend([[6, 22, n], [7, n], [4, generation, position, n]])

    events.append([5, 7])
    note(root, 1, written)
    events.extend([[4, root, 1, reset], [5, 6]])
    note(root, 1, reset)
    if c.separate:
        events.extend([[5, 8], [8, 8, 1]])
    if post:
        events.append([4, 0, 0, post])
    events.append([5, 9])
    note(0, 0, post)
    note(0, 1, outer)
    return events + [[5, 1], [8, 1, 0], [10, result], [0]*(root+1)]


def observations(test, output):
    policies, denied, inner, panic, edits, static = map(json.loads, output.splitlines())
    test.assertEqual(len(policies), 3)
    nested = [c for c in CASES if c.separate]
    traps = [c._replace(exit='panic') for c in CASES if c.exit == 'fall']
    for label, rows, cases, deny in [
        ('checked', policies[0], CASES, 0), ('noassert', policies[1], CASES, 0),
        ('unchecked', policies[2], CASES, 0), ('outer refusal', denied, CASES, 1),
        ('inner refusal', inner, nested, 8), ('panic', panic, traps, 0),
    ]:
        test.assertEqual(len(rows), len(cases), label)
        for c, row in zip(cases, rows):
            test.assertEqual(row, trace(c, deny), (label, c))
    test.assertEqual(len(edits), len(CASES))
    for c, row in zip(CASES, edits):
        test.assertEqual(row, [1]*(6 + int(c.separate)), c)
    test.assertEqual(static, [1]*len(CASES))


class Pilot(NamedTuple):
    reverse: bool
    negate: bool
    fold: bool
    overwrite: bool
    negative: bool


PILOTS = tuple(Pilot(*row) for row in product(BITS, repeat=5))


def delivery(c):
    decls = ['flip :: proc(x: int) -> int { return -x }',
             'keep :: proc(y: int) -> int { return y }',
             'echo :: proc(z: $T) -> T { return z }']
    if c.reverse:
        decls.reverse()
    binding = 'flip' if c.negate else 'keep'
    phase = '#run ' if c.fold else ''
    index = -1 if c.negative else 1
    text = 'package main\n\n' + '\n'.join(decls) + f"""
test :: proc() -> int {{
    data ~:= make([]int, 2)
    op :> {binding}
    data[0] = echo(3)
    data[1] = {phase}flip(7)
    data[{int(c.overwrite)}] = op(5)
    return op(data[{index}])
}}
"""
    # Two applications cancel the sign on the overwritten path.
    result = 5 if c.overwrite else (7 if c.negate else -7)
    return text, production.CLIENT.replace('-8', str(result)), result


def proof_unit(i, code, variants, result):
    """Share imports, never a previous case's facts or verdict."""
    header, body = code.split('\n', 1)
    if header != 'import ThorProductionReplay':
        raise ValueError(header)
    block = [f'namespace Delivery{i}\n', body, typed.PROVE, f"""
def targetRun := ThorTyped.Flow.path (ThorTyped.Flow.targetStep {{}} (fun _ _ _ => .fresh))
    (ThorTyped.Flow.start src.instructions ⟨[],{{}},fun _ n _ => .returns n⟩) 100
#guard match targetRun.final with
  | some (.result (.returned (.num v))) => v == ({result}) && targetRun.state.memory.heap.live == [false]
  | _ => false
"""]
    for j, candidate in enumerate(variants):
        actual = candidate.split('def received : Image := ', 1)[1].split('def expected', 1)[0]
        block.append(f'def changed{j} : Image := {actual}\n'
                     f'example : replay expected changed{j} = .incorrect := by decide +kernel\n')
    block.append(f'end Delivery{i}\n')
    return ''.join(block)


class Challenge(unittest.TestCase):
    setUp = native.RustCompilerTests.setUp

    @classmethod
    def setUpClass(cls):
        native.RustCompilerTests.setUpClass.__func__(cls)
        cm = kernel(typed.modules())
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def test_traces_and_mutations(self):
        lean, _ = self.engine
        output = lean('tests/translation_challenge.lean')
        observations(self, output)

    emit = production.Production.emit
    collect = production.Production.collect
    reseal = production.Production.reseal

    def challenge_delivery(self, c, i):
        src, client, result = delivery(c)
        # Each source occurs once in this ordering. All revisions share a
        # path, a cache and a native client filename.
        revision = self.emit(src, client, 'revision')
        first, view, report, files = self.collect()
        saved = self.target.read_bytes()
        view.check()
        if c.fold:
            # Edits outside a forced expression need not invalidate it.
            self.history.update(k for k in ('hits', 'misses') if revision['thor_cache'][k])
        for out, flags in [('warm', ()), ('plain', ('--no-cache',))]:
            stats = self.emit(src, client, out, *flags)
            if c.fold:
                counter = 'bypasses' if flags else 'hits'
                self.assertGreater(stats['thor_cache'][counter], 0)
                if not flags:
                    self.assertGreater(stats['thor_prepared_hits'], 0)
            code, view, rpt, actual = self.collect()
            view.check()
            self.assertEqual(actual, files)
            self.assertEqual(code, first)
            self.assertEqual(rpt['certificate'], report['certificate'])
        # Run only the real, unmodified output. The driver tests the result
        # with an ordinary conditional. The same input goes into the kernel.
        manifest = json.loads(self.manifest.read_bytes())
        args = [typed.whole.backend(native.ROOT), 'run', self.target.parent, *manifest['odin_flags']]
        stdout = typed.whole.command(args, self.root, os.environ, f'wrong result for {c}')
        self.assertEqual(stdout, '')
        view.check()
        altered = []
        # One-word edits with consistent digests and lengths. Include the
        # stale result of an otherwise valid, same-length callback binding.
        old = b'flip' if c.negate else b'keep'
        other = b'keep' if c.negate else b'flip'
        edits = [(b'op := '+old, b'op := '+other), (b'op(5)', b'op(6)'),
                 (b'defer {', b'      {'), (b'return op(', b'return '+b'  (')]
        for before, after in edits:
            self.assertEqual(saved.count(before), 1, before)
            self.assertEqual(len(before), len(after))
            self.reseal(saved.replace(before, after, 1))
            candidate, *_ = self.collect()
            altered.append(candidate)
        self.reseal(saved)
        return proof_unit(i, first, altered, result)

    def test_delivery_product(self):
        self.assertEqual((len(PILOTS), len(set(PILOTS))), (32, 32))
        lean, script = self.engine
        self.history = set()
        for start in range(0, len(PILOTS), 4):
            batch = ['import ThorProductionReplay\n']
            for i in range(start, start+4):
                with self.subTest(case=PILOTS[i]):
                    batch.append(self.challenge_delivery(PILOTS[i], i))
            script.write_text(''.join(batch))
            lean(str(script))
        self.assertEqual(self.history, {'hits', 'misses'})

    cli = production.Production.cli

    def test_minimal_map_witness(self):
        # Smallest supported package: no client, callback, store or helper.
        source = """package main

echo :: proc(x: $T) -> T { return x }
test :: proc() -> int {
    data ~:= make([]int, 1)
    return echo(data[0])
}
"""
        self.emit(source, None)
        self.cli()
        for path, keys, values in (
                (self.meta, ['version'], [True, 1.0, 2, None]),
                (self.manifest, ['source_map_version', 'debug_map_version'], [True, 1.0, 2, None]),
                (self.manifest, ['shared_maps', 'debug_roots'], [['other.odin'], None]),
                (self.manifest, ['debug_aliases'], [{'other': 'alias'}])):
            saved = path.read_bytes()
            for key, value in product(keys, values):
                with self.subTest(file=path.name, key=key, value=value):
                    doc = json.loads(saved)
                    if value is None:
                        del doc[key]
                    else:
                        doc[key] = value
                    production.write(path, doc)
                    try:
                        report = self.cli(status='incorrect')
                        self.assertRegex(report['detail'], 'map|debug')
                    finally:
                        path.write_bytes(saved)

    def test_native_map_identity_and_inventory(self):
        self.emit()
        _, view, *_ = self.collect()
        for folder in (self.out, self.target.parent):
            with self.subTest(folder=folder):
                orphan = folder/'stale.odin.map.json'
                orphan.write_bytes(self.meta.read_bytes())
                try:
                    with self.assertRaisesRegex(Mismatch, 'map inventory'):
                        view.check()
                    self.cli(status='incorrect')
                finally:
                    orphan.unlink()
        view.check()

        # A bytewise comparison cannot tell which of two spaces was copied.
        # Splitting an identity segment is valid, moving its origin is not.
        path = self.target.with_name('driver.odin.map.json')
        raw = self.target.with_name('driver.odin').read_bytes()
        doc = json.loads(path.read_bytes())
        name, = doc['sources']
        i = raw.index(b' ')
        j = raw.index(b' ', i+1)
        doc['segments'] = [[lo, hi, name, lo, hi, 'source', True]
                           for lo, hi in [(0, i), (i, i+1), (i+1, len(raw))]]
        production.write(path, doc)
        self.cli()
        for origin, role, exact in [(j, 'source', True), (i, 'support', True), (i, 'source', False)]:
            with self.subTest(origin=origin, role=role, exact=exact):
                doc['segments'][1][3:] = [origin, origin+1, role, exact]
                production.write(path, doc)
                report = self.cli(status='incorrect')
                self.assertIn('native source map', report['detail'])

    def test_revisit_forced_value(self):
        # The only source edit is one digit. All lengths and control sites
        # stay fixed. Check an old delivery both before and after restoring A.
        a = """package main

echo :: proc(x: $T) -> T { return x }
test :: proc() -> int {
    data ~:= make([]int, 1)
    data[0] = #run echo(7)
    return echo(data[0])
}
"""
        b = a.replace('echo(7)', 'echo(8)')
        cold = self.emit(a, None)
        self.assertGreater(cold['thor_cache']['misses'], 0)
        original = self.target.read_bytes()
        first = self.cli()
        self.source.write_text(b)
        self.cli(status='incorrect')
        changed = self.emit(b, None)
        self.assertGreater(changed['thor_cache']['misses'], 0)
        saved = self.target.read_bytes()
        self.assertEqual(len(original), len(saved))
        self.assertNotEqual(original, saved)
        self.cli()
        self.reseal(original)
        mismatch = self.cli(status='incorrect')
        self.assertIn('Odin bytes', mismatch['detail'])
        restored = self.emit(a, None)
        self.assertGreater(restored['thor_cache']['hits'], 0)
        self.assertEqual(self.target.read_bytes(), original)
        last = self.cli()
        self.assertEqual(first['certificate'], last['certificate'])
        self.reseal(saved)
        mismatch = self.cli(status='incorrect')
        self.assertIn('Odin bytes', mismatch['detail'])
