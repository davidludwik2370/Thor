"""Stage 7. Derive obligations before consulting the candidate output."""
import itertools
import json
import re
import unittest
from types import SimpleNamespace

from tests import test_rust_compiler as base
from tests import test_translation_input as inputs, test_translation_package as packages
from tests.test_project_ownership_transfers import DIRECT, FORWARD, MAYBE, SLOT, program
from tests.test_translation_owners import FORWARD as CHAIN
from tools import translation_input as reader, verify_translation as driver
from tools import translation_package
from tools.translation_sites import Mismatch, Outside


def helper(permission='read', body='_=xs[0]', main='a:=make([]int,2);defer delete(a);work(a)',
           attrs='', result='', extra=''):
    return program(f'@({attrs}contract={{.{permission}(xs){extra}}})\n'
                   f'work :: proc(xs: []int) {result}{{ {body} }}', main)


def view(permission='read'):
    return helper(permission, 'return xs[1:]',
                  'a:=make([]int,3);b:=work(a);_=b[0];delete(a)',
                  result='-> []int ', extra=', .return_view(xs)')


SINK = helper('consume', 'delete(xs)', 'a:=make([]int,2);work(a)')
SLOT_CALL = program(SLOT, 'dst: []int; a:=make([]int,3); ok:=put(&dst,a,true); '
                          'if ok {delete(dst)} else {delete(a)}')
CHOICE = program(MAYBE, 'a:=make([]int,2); ok:=maybe(a,false); if !ok {delete(a)}')
GIVE = program(FORWARD, 'a:=make([]int,2); b:=forward(a); delete(b)')
FRESH = program('@(contract={.return_owned})\nfresh :: proc()->[]int { return make([]int,2) }',
                'a:=fresh();delete(a)')
ROWS = program('@(contract={.drain(rows)})\n'
               'clear_rows :: proc(rows:[][]int) {for row in rows {delete(row)}}',
               'rows:=make([][]int,2);for i in 0..<len(rows) {rows[i]=make([]int,1)};'
               'clear_rows(rows);delete(rows)')
WORKERS = 'import w "thor:workers"\n'
JOB = program(WORKERS + 'bump :: proc(xs:[]int){xs[0]+=1}',
              'a:=make([]int,4); j:=w.split_write(a,2,bump); w.wait(j);delete(a)')
CELL = program(WORKERS, 'x:=w.cell(3); g:=w.read_lock(x); _=w.get(g); w.unlock(g); w.release(x)')
MODEL = """import ThorStaticInput
open ThorDuties ThorChecks ThorStatic
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
"""


class Statics(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    emit = inputs.Operands.emit

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(reader.EVALUATION_MODELS)
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def replay(self, src, *edits):
        target = self.emit(src)

        def check(candidate):
            return reader.replay(src.encode(), candidate.encode(), self.source,
                                 *self.engine, evaluation=True)

        report = check(target)
        self.assertEqual(report['theorem'], 'ThorStaticInput.checked')
        for before, after in edits:
            with self.subTest(change=(before, after)):
                changed = target.replace(before, after, 1)
                self.assertNotEqual(changed, target)
                with self.assertRaises(Mismatch):
                    check(changed)

    def model(self, checks):
        lean, script = self.engine
        script.write_text(MODEL + checks)
        lean(str(script))

    def test_read(self):
        self.replay(helper(attrs='private, no_alloc, '),
                    ('@(private)', ''), ('_=xs[0]', 'xs[0]=3'), ('work(a)', 'work(a[:])'))

    def test_write(self):
        self.replay(helper('write', 'xs[1]=7;_=xs[1]'), ('xs[1]=7', 'xs[0]=7'))
        self.replay(helper('exclusive', 'xs[0]=2'), ('defer delete(a);work(a)', 'delete(a);work(a)'))

    def test_unused(self):
        self.replay(helper(main='', attrs='unused, private, '), ('@(private)', '@(unused,private)'),
                    ('_=xs[0]', 'delete(xs)'))

    def test_consumption(self):
        self.replay(SINK, ('delete(xs)', '_=xs[0]'))
        self.replay(SINK.replace('delete(xs)', 'defer delete(xs)'), ('defer ', ''))
        self.replay(GIVE, ('return data', 'return data[:]'), ('delete(b)', 'delete(a)'))

    def test_view(self):
        self.replay(view(), ('return xs[1:]', 'return xs[:]'), ('_=b[0]', '_=a[0]'))
        self.replay(view('exclusive'), ('delete(a)', 'delete(b)'))

    def test_owned(self):
        self.replay(FRESH, ('make([]int,2)', 'make([]int,3)'), ('delete(a)', ''))

    def test_conditional(self):
        self.replay(SLOT_CALL, ('return false', 'return true'), ('dst^ = data', ''),
                    ('delete(dst)', 'delete(a)'), ('put(&dst,a,true)', 'put(&dst,a,false)'))
        self.replay(SLOT_CALL.replace('a,true', 'a,false'), ('else {delete(a)}', 'else {}'))
        self.replay(CHOICE, ('return accept', 'return !accept'))
        inverse = CHOICE.replace('if ok', 'if !ok').replace('return accept', 'return !accept')
        self.replay(inverse.replace('if !ok {delete(a)}', 'if ok {delete(a)}'),
                    ('return !accept', 'return accept'))
        self.replay(program(DIRECT, 'd: []int; x:=make([]int,2);store(&d,x);delete(d)'),
                    ('delete(d)', 'delete(x)'))

    def test_rows(self):
        self.replay(ROWS, ('delete(row)', ''), ('0..<len(rows)', '1..<len(rows)'),
                    ('delete(rows)', ''))
        self.model('''
#guard dropRows [4,8,12] == [.release 4 0,.release 8 0,.release 12 0]
#guard !decide (dropRows [4,8,4]).Nodup
''')

    def test_workers(self):
        self.replay(JOB, ('w.wait(j);delete(a)', 'delete(a);w.wait(j)'), ('a,2,bump', 'a,4,bump'),
                    ('xs[0]+=1', 'delete(xs)'))
        self.model('''
def oneJob : Task := .start 1 3 true false false true
#guard workers [] [oneJob,.wait 1,.access 3 true]
#guard !workers [] [oneJob,.access 3 false,.wait 1]
#guard !workers [] [oneJob,.wait 2]
#guard !workers [] [oneJob,.wait 1,.wait 1]
#guard !workers [] [oneJob]
#guard !workers [] [.start 0 1 false false false true,.wait 0]
#guard !workers [] [.start 0 1 true true false false,.wait 0]
#guard workers [] [.start 0 1 false false false false,.access 1 false,.wait 0]
''')

    def test_shared(self):
        self.replay(CELL, ('w.unlock(g)', 'w.unlock(g);_=w.get(g)'), ('read_lock', 'lock'))
        self.replay(CELL.replace('read_lock', 'lock').replace('_=w.get(g)', 'w.set(g,5)'),
                    ('w.set(g,5)', 'w.set(g,0)'))
        self.model('''
open VetTickets
def root : Ticket := ⟨1,.strong⟩
def reader : Ticket := ⟨2,.read⟩
def weak : Ticket := ⟨2,.weak⟩
#guard tickets initial [.issue root .read,.close root,.access reader false,.close reader]
#guard !tickets initial [.issue root .read,.access reader true,.close reader,.close root]
#guard !tickets initial [.issue root .weak,.close root,.issue weak .strong,.close weak]
#guard !tickets initial [.close root,.close root]
#guard !tickets initial [.issue root .write,.close root]
''')

    def test_policy(self):
        self.model('''
def proofOnly : Step := ⟨{},.typeOnly,.release 0 0⟩
def debugOnly : Step := ⟨{},.assertion,.read 0 0⟩
def op : Step := ⟨{bounds := some true},.required,.write 0 0 3⟩
def off : Policy := ⟨false,false,false⟩
#guard native off [debugOnly,proofOnly,op] == [(off,.write 0 0 3)]
#guard (effective {} {bounds := some false} {types := some false} {}) == ⟨true,false,false⟩
#guard (effective off {types := some true} {bounds := some true} {types := some false}) ==
  off
#guard effective {} {bounds := some false} {types := some false}
  {bounds := some true,types := some true} == ({} : Policy)
#guard effective off {} {} {bounds := some true,types := some true} == off
def recursive : List Node := [⟨[],[(.required,1)]⟩,⟨[],[(.required,0),(.assertion,2)]⟩,⟨[.required],[]⟩]
#guard noAlloc off recursive [0,1] 0
#guard !noAlloc {} recursive [0,1] 0
#guard !noAlloc {} recursive [0,1,2] 0
#guard !noAlloc off recursive [0] 0
#guard !noAlloc off recursive [0,1,9] 0
''')

    def test_callback(self):
        self.model('''
def reads : Claim := {input := .read}
def a : Decl := ⟨reads,[{touches := [.read 0]}],false,false⟩
def b : Decl := ⟨reads,[{touches := [.write 0 1]}],false,false⟩
#guard dispatch reads [a,a] == none
#guard dispatch reads [a,b] == some .permission
#guard dispatch reads [] == some .missing
#guard dispatch reads [{a with paths := []}] == some .missing
#guard dispatch reads [{a with unused := true}] == some .unused
#guard dispatch reads [{a with claim := {input := .write}}] == some .signature
''')

    def test_permissions(self):
        lines = []
        # Compare all combinations against an independent call-entry oracle.
        for kind in ('read', 'write', 'exclusive', 'take', 'consume'):
            for bits in itertools.product((False, True), repeat=5):
                live, whole, pending, other, loan = bits
                allowed = (live and (kind not in ('take', 'consume') or (whole and not pending))
                           and (kind in ('read', 'write') or not (other or loan)))
                args = f'⟨7,{live},{whole},{pending},true,{[7] if other else [5]},{[7] if loan else []}⟩'
                lines.append(f'#guard (entry {{input := .{kind}}} {args}).isNone == {allowed}'.replace('True', 'true').replace('False', 'false'))
        self.model('\n'.join(lines) + '''
#guard entry ⟨.take,.slot,.always⟩ ⟨2,true,true,false,false,[],[]⟩ == some .occupied
''')

    def test_exit_matrix(self):
        lines = []
        for kind, sign, reply, end in itertools.product(('consume', 'take'), (False, True),
                                                       (False, True), ('keep', 'free', 'insert')):
            for slot in (False, True) if kind == 'take' else (False,):
                expected = ('insert' if slot else 'free') if sign == reply else 'keep'
                claim = f'⟨.{kind},.{"slot" if slot else "unit"},.reply {sign}⟩'
                path = f'{{last := .{end},reply := some {reply}}}'
                lines.append(f'#guard (checkPath {claim} {path}).isNone == {expected == end}'
                             .replace('True', 'true').replace('False', 'false'))
        self.model('\n'.join(lines))

    def test_rejections(self):
        cases = [
            (helper('read', 'xs[0]=4', main=''), 'permission', 'is written', '.read(xs)'),
            (helper('consume', '_=xs[0]', main=''), 'ownership', 'is borrowed', '.consume(xs)'),
            (SINK.replace('work(a)', 'b:=a[:];work(b)'), 'whole', 'whole owner', 'work(b)'),
            (SINK.replace('work(a)', 'defer delete(a);work(a)'), 'whole', 'deferred', 'delete(a)'),
            (SINK.replace('work(a)', 'work(a);_=a[0]'), 'lifetime', 'live owner', 'a[0]'),
            (view().replace('_=b[0];delete(a)', 'delete(a);_=b[0]'), 'lifetime', 'live owner', 'b[0]'),
            (view().replace('.return_view(xs)', '.return_owned'), 'ownership', 'result', '.return_owned'),
            (GIVE.replace('delete(b)', 'delete(a)'), 'lifetime', 'live owner', 'a)'),
            (helper(attrs='unused, '), 'unused', 'marked @(unused)', 'work(a)'),
            (FRESH.replace('@(', '@(no_alloc, '), 'allocation', 'no_alloc', 'make([]int,2)'),
            (SLOT_CALL.replace('return false', 'return true'), 'ownership', 'ownership', 'if !accept'),
            (SLOT_CALL.replace('delete(dst)', 'delete(a)'), 'lifetime', 'live owner', 'a)} else'),
            (JOB.replace('w.wait(j);delete(a)', 'delete(a);w.wait(j)'), 'capture', 'exclusive', 'a);w.wait'),
            (CELL.replace('w.unlock(g)', 'w.unlock(g);_=w.get(g)'), 'ticket', 'closed', 'g); w.release'),
            (view('exclusive').replace('_=b[0]', '_=a[1];_=b[0]'), 'conflict', 'exclusive', 'b[0]'),
        ]
        cases_lean = []
        for source, issue, detail, marker in cases:
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(issue=issue, detail=detail, flags=flags):
                    self.source.write_text(source)
                    run = self.invoke('rust', 'build', [*flags, '-json-errors'])
                    self.assertNotEqual(run.returncode, 0)
                    entry = json.loads(run.stderr)['errors'][0]
                    self.assertIn(detail, entry['msgs'][0].lower())
                    pos = entry['pos']
                    line = source.splitlines()[pos['line']-1]
                    self.assertTrue(line[pos['column']-1:].startswith(marker), (pos, line, marker))
                    self.assertEqual(pos['offset'], source.rindex(marker))
            cases_lean.append(f'example : (ThorStaticInput.read {list(source.encode())}).map '
                              f'(fun p => failure p.program) = some (some .{issue}) := by decide +kernel')
        self.model('\n'.join(cases_lean))

    def test_outside(self):
        sources = [SLOT_CALL.replace('.owns(dst, data) if ok', '.owns(dst, data) if !ok'),
                   SLOT_CALL.replace('if !accept', 'if !ok'),
                   CHOICE.replace('.take(data)', '.take(unknown)'),
                   view().replace('.return_view(xs)', '.return_view(b)'),
                   JOB.replace('a,2,bump', 'a,4,bump'), JOB.replace('wait(j)', 'wait(k)'),
                   CELL.replace('w.get(g)', 'w.get(x)'), GIVE.replace('b:=forward(a)', 'a:=forward(a)'),
                   SINK.replace('work(a)', ''), helper(main='work(unknown)'),
                   helper().replace('a:=make', 'work:=make')]
        self.model('\n'.join(f'#guard (ThorStaticInput.derive {list(s.encode())}).isNone'
                             for s in sources))

    def test_package(self):
        package = packages.Packages.emit(self, SLOT_CALL)
        result = package.replay(*self.engine, evaluation=True)
        self.assertEqual(result['theorem'], 'ThorStaticInput.package_checked')
        package.output[self.source] = package.output[self.source].replace(b'dst^ = data', b'dst^ = nil')
        with self.assertRaises(Mismatch):
            package.replay(*self.engine, evaluation=True)

    def test_clone(self):
        target = self.emit(CHAIN)
        result = reader.replay(CHAIN.encode(), target.encode(), self.source,
                               *self.engine, evaluation=True)
        self.assertEqual(result['production'], 'owners')
        script = self.engine[1].read_text()
        self.assertIn('ThorCheckedFn.same_input admitted', script)
        # Check both sides of the literal boundary and a final partial
        # block. Distinct contents catch overlapping source/target names.
        raw = bytes(range(256)) * 16
        for src in (raw, raw + b'!'):
            dst = src[::-1] + b'\x00\xff'
            lean, path = self.engine
            path.write_text(reader.definitions(src, dst, self.source) +
                            '#eval IO.println (toString src)\n#eval IO.println (toString dst)\n')
            output = lean(str(path))
            self.assertEqual([bytes(json.loads(line)) for line in output.splitlines()], [src, dst])

    def test_worker_package(self):
        package = packages.Packages.emit(self, JOB)
        result = package.replay(*self.engine, evaluation=True)
        self.assertEqual(result['theorem'], 'ThorStaticInput.package_checked')
        self.assertEqual(result['dependencies']['thor:workers']['status'], 'trusted')
        package.interfaces['thor:workers']['direct_sources_sha256'] = 'changed'
        with self.assertRaises(Mismatch):
            package.check()
        for module in ('thor:unknown', 'thor:workers/extra', 'local:workers'):
            with self.assertRaises(Outside):
                list(translation_package.children(self.source, JOB.replace('thor:workers', module).encode()))

    def test_native_policy(self):
        # Use valid inputs and inspect the generated checks directly. Never
        # rely on executing an unchecked out-of-range index to distinguish policies.
        self.source.write_text("""package main
pick :: #force_no_inline proc(xs: []int, i: int) -> int #no_bounds_check {
    #bounds_check return xs[i]
}
plain :: #force_no_inline proc(xs: []int, i: int) -> int #no_bounds_check { return xs[i] }
test_type :: #force_no_inline proc(x: any) -> int {
    #type_assert return x.(int)
}
main :: proc() {
    a := [2]int{1,2}
    _ = pick(a[:],0)
    _ = plain(a[:],1)
    _ = test_type(int(3))
}
""")
        for i, flags in enumerate(([], ['-disable-assert'], ['-no-bounds-check'],
                                   ['-no-type-assert'], ['-no-type-assert', '-no-bounds-check'])):
            with self.subTest(flags=flags):
                out = self.root / f'llvm-{i}'
                out.mkdir()
                run = self.invoke('rust', 'build', [*flags, '-o:none', '-use-single-module',
                                                    '-build-mode:llvm-ir', '-out:'+str(out)])
                self.assertEqual(run.returncode, 0, run.stderr)
                ir = '\n'.join(path.read_text() for path in out.glob('*.ll'))
                bodies = re.findall(r'^(define[^\n]+)\n(.*?)^}', ir, re.M | re.S)

                def calls(name):
                    selected = [body for head, body in bodies
                                if re.search(r'(?:[.]|::)' + name + r'(?=[.:"(])', head)]
                    self.assertTrue(selected, name)
                    return '\n'.join(line for body in selected for line in body.splitlines()
                                     if 'call ' in line)

                self.assertIn('normalize_signed', calls('pick'))
                self.assertEqual('bounds_check_error' in calls('pick'), '-no-bounds-check' not in flags)
                self.assertNotIn('bounds_check_error', calls('plain'))
                self.assertEqual('type_assertion_check' in calls('test_type'), '-no-type-assert' not in flags)

    def test_profile(self):
        # Assertion elision is the language feature under test. The predicate
        # has no externally observable effects or required setup.
        self.source.write_text(program(
            'probe :: proc() -> bool { a:=make([]int,2); defer delete(a); return len(a)==2 }\n'
            '@(no_alloc)\nsee :: proc() { assert(probe()) }', 'see()'))
        args = SimpleNamespace(file=self.app, compiler=base.RUST, profile='checked', odin=None,
                               evaluation=True, comptime='normal')

        def reached_replay(models):
            raise Outside('reached replay')

        for profile, flags in reader.PROFILES.items():
            with self.subTest(profile=profile):
                args.profile = profile
                if '-disable-assert' in flags:
                    unit = driver.extract(base.RUST, self.source, emission_flags=flags)
                    self.assertIn('see :: proc()', unit.odin)
                    with self.assertRaisesRegex(Outside, 'reached replay'):
                        translation_package.verify(args, reached_replay)
                else:
                    with self.assertRaisesRegex(RuntimeError, 'no_alloc'):
                        driver.extract(base.RUST, self.source, emission_flags=flags)
                    with self.assertRaisesRegex(RuntimeError, 'no_alloc'):
                        translation_package.verify(args, reached_replay)

    def test_owners_package(self):
        package = packages.Packages.emit(self, CHAIN)
        result = package.replay(*self.engine, evaluation=True)
        self.assertEqual(result['theorem'], 'ThorOwnerInput.package_checked')
        self.assertEqual(result['dependencies']['thor:pure']['status'], 'trusted')
        self.assertIn('ThorCheckedFn.singleton admitted', self.engine[1].read_text())

    def test_cleanup_gap(self):
        # A proc may exit without cleanup. The stronger replay guarantee
        # needs a complete ledger, even when compilation succeeds.
        source = helper(main='a:=make([]int,2);work(a)')
        target = self.emit(source)
        self.model(f'example : (ThorStaticInput.read {list(source.encode())}).map '
                   '(fun p => failure p.program) = some (some .outstanding) := by decide +kernel')
        with self.assertRaises(Outside):
            reader.replay(source.encode(), target.encode(), self.source, *self.engine, evaluation=True)

    def test_native(self):
        changed = helper('write', 'xs[0]=7', 'a:=make([]int,2); work(a); '
                         'if a[0]!=7 {panic("missing write")};delete(a)')
        for src in (changed, CHOICE, SLOT_CALL, SLOT_CALL.replace('a,true', 'a,false'), GIVE,
                    ROWS, view(), CELL, JOB):
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(source=src, flags=flags):
                    self.source.write_text(src)
                    run = self.invoke('rust', 'run', flags)
                    self.assertEqual(run.returncode, 0, run.stderr)
