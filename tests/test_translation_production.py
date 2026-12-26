"""Core 5 production replay and rejection tests."""

import contextlib
import io
import json
import subprocess
import sys
import unittest
from unittest.mock import patch

from tests import test_rust_compiler as native
from tests.test_translation_frontend import modules
from tools import translation_production as typed, verify_translation as driver
from tools.translation_sites import Mismatch, Outside


SOURCE = '''package main

negate :: proc(x: int) -> int { return -x }
echo :: proc(x: $T) -> T { return x }
test :: proc() -> int {
    data ~:= make([]int, 2)
    op :> negate
    data[1] = #run echo(8)
    data[0] = op(5)
    return op(data[-1])
}
'''

CLIENT = '''package main
main :: proc() {
    if test() != -8 { panic("bad") }
}
'''

LEAN = '''
open ThorTyped
def observe (p : Storage.Policy) :=
  Flow.path (Flow.targetStep {} p) (Flow.start src.instructions ⟨[],{},fun _ n _ => .returns n⟩) 120
def fresh := observe (fun _ _ _ => .fresh)
#guard match fresh.final with
  | some (.result (.returned (.num (-8)))) => true
  | _ => false
#guard match fresh.state.events with
  | [.acquire _ _ _ 2,.write _ 1 8,.enter _ k [5],.leave _ _ (some (-5)),.write _ 0 (-5),
     .enter _ k' [8],.leave _ _ (some (-8)),.cleanup _,.retire _ _] =>
       k == k' && k == ⟨0,1,0⟩
  | _ => false
#guard (observe (fun _ _ _ => .refuse)).state.events == [.refused src.ownerAt 2]
example := unique_delivery expected accepted accepted
-- The target is still a perfectly well-typed word procedure. Changing
-- the answer, selecting a different callee or dropping cleanup must fail.
def replace (code : Flow.Instr) :=
  {expected with regions := [{src.entryPair with dst := ⟨api,code⟩}]}
def wrong := Flow.Instr.snapshot (.word (-8))
#guard Flow.admissible {} ⟨api,wrong⟩
#guard replay (replace wrong) received == .incorrect
def rerouted := {src with result := "echo"}
#guard Flow.admissible {} ⟨api,rerouted.instructions⟩
#guard replay (replace rerouted.instructions) received == .incorrect
def noRelease := match src.instructions with
  | .block a (.protect _ b _) => Flow.Instr.block a b
  | x => x
#guard Flow.admissible {} ⟨api,noRelease⟩
#guard replay (replace noRelease) received == .incorrect
def nativePair : Pair := ⟨⟨api,.native wrong⟩,⟨api,wrong⟩⟩
#guard agrees {} nativePair.src nativePair.dst
#guard !agrees {} nativePair.src ⟨api,.snapshot (.word 8)⟩
#guard !agrees {} nativePair.src ⟨{api with entry := ⟨7,0,0⟩},wrong⟩
#guard !agrees {} ⟨api,.native .nop⟩ ⟨api,.nop⟩
#guard !agrees {} ⟨api,.thor (.require src.ownerAt (.immutable dataKey [dataKey]) (.tail (.integer (-8))))⟩ nativePair.dst
#guard replay {expected with regions := []} received == .unsupported
#guard replay {expected with ready := false} received == .unsupported
#guard replay {expected with cfg := {word := .w32}} received == .incorrect
#guard replay {expected with cfg := {checked := false}} received == .incorrect
#guard replay expected {received with steps := []} == .incorrect
#guard replay expected {received with nativeIn := none} == .incorrect
#guard replay expected {received with nativeOut := none} == .incorrect
#guard replay expected {received with thor := received.thor ++ " "} == .incorrect
#guard replay expected {received with odin := received.odin ++ " "} == .incorrect
#guard replay expected {received with expanded := received.expanded.reverse} == .incorrect
#guard replay expected {received with regions := []} == .incorrect
#guard replay (plan src {origin with salt := "000000000000"}) received == .incorrect
#guard replay (plan src {origin with file := "different.thor"}) received == .incorrect
#guard !({src with owner := "op"} : Shape).good
#guard !({src with alias := some ("op","echo")} : Shape).good
#guard !({src with alias := some ("op","gone")} : Shape).good
#guard !({src with defs := src.defs ++ src.defs} : Shape).good
#guard !({src with stores := [⟨1,true,"op",4⟩]} : Shape).good
#guard !({src with stores := [⟨2,false,"echo",4⟩]} : Shape).good
#guard !({src with stores := [⟨1,false,"echo",2^63⟩]} : Shape).good
#guard !({src with entry := "__thor_reserved"} : Shape).good
#guard !({src with owner := "context"} : Shape).good
#guard !({src with size := 0} : Shape).good
#guard !({src with size := 4097} : Shape).good
#guard !({src with position := -3} : Shape).good
#guard !({src with position := 2} : Shape).good
#guard ({src with position := -2} : Shape).good
#guard ({src with position := 1} : Shape).good
'''


def write(path, obj):
    path.write_text(json.dumps(obj))


class Production(unittest.TestCase):
    setUp = native.RustCompilerTests.setUp
    invoke = native.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        native.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(typed.modules())
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def emit(self, src=SOURCE, client=CLIENT, out='out', *extra):
        self.source.write_text(src)
        if client is not None:
            (self.app/'driver.odin').write_text(client)
        self.out = self.root/out
        self.target = self.out/self.app.name/'main.odin'
        self.meta = self.target.with_suffix('.odin.map.json')
        self.cert = self.out/'thor-certificate.json'
        self.manifest = self.out/'thor-manifest.json'
        result = subprocess.run([native.RUST, 'transpile', self.app, '--certificate',
                                 '--output-dir', self.out, '--cache-dir', self.root/'cache',
                                 '--cache-report', *extra], capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = (result.stdout+result.stderr).splitlines()
        return next(json.loads(line) for line in lines if line.startswith('{"thor_cache"'))

    def cli(self, *opts, status='verified'):
        argv = ['verify-translation','--project',str(self.app),'--typed','--json',
                '--certificate',str(self.out),*map(str,opts)]
        out = io.StringIO()
        with patch.object(sys, 'argv', argv), contextlib.redirect_stdout(out), \
                patch.object(driver, 'kernel', return_value=contextlib.nullcontext(self.engine)):
            code = driver.main()
        report = json.loads(out.getvalue())
        expected = dict(verified=0, incorrect=1, unsupported=2, malformed=3, error=3, exhausted=4)
        self.assertEqual((code, report['scope'], report['status']),
                         (expected[status], 'typed', status), report['detail'][:1000])
        if status == 'verified':
            self.assertEqual(report['theorem'], 'ThorProduction.sound')
            self.assertTrue(report['assumptions'])
        else:
            self.assertNotIn('theorem', report)
        return report

    def collect(self):
        return typed.collect(self.app, self.out, native.ROOT)

    def test_cold_hit_and_changed_input(self):
        cold = self.emit()
        self.assertGreater(cold['thor_cache']['misses'], 0)
        first = self.cli()
        saved = self.target.read_bytes()
        hit = self.emit(out='again')
        self.assertGreater(hit['thor_cache']['hits'], 0)
        self.assertGreater(hit['thor_prepared_hits'], 0)
        second = self.cli()
        self.assertEqual(first['certificate'], second['certificate'])
        self.assertEqual(saved, self.target.read_bytes())
        self.assertEqual(first['controls'], 6)
        self.assertEqual(first['files']['driver.odin']['copied'], len(CLIENT))
        revised = SOURCE.replace('echo(8)', 'echo(9)')
        self.source.write_text(revised)
        self.cli(status='incorrect')
        self.emit(revised, CLIENT.replace('-8','-9'))
        self.cli()
        self.reseal(saved)
        detail = self.cli(status='incorrect')['detail']
        self.assertIn('Odin bytes', detail)

    def test_typed_changes_and_events(self):
        self.emit()
        lean, script = self.engine
        preamble, *_ = self.collect()
        script.write_text(preamble + typed.PROVE + LEAN)
        lean(str(script))
        # Even a classifier returning success cannot establish the theorem.
        changed = preamble.replace('checked=true', 'checked=false')
        self.assertNotEqual(changed, preamble)
        script.write_text(changed+typed.PROVE)
        with self.assertRaisesRegex(RuntimeError, 'false|failed|decide'):
            lean(str(script))

    def test_families(self):
        other = SOURCE.replace('negate :: proc(x: int) -> int { return -x }\n', '')
        other = other.replace('    op :> negate\n','').replace('op(', 'echo(')
        for src in (
            other.replace('[-1]','[1]'),
            other.replace('#run ', ''),
            other.replace('data','payload').replace('echo','take_word').replace('test','example'),
            other.replace('    data[1] = #run echo(8)\n    data[0] = echo(5)\n',''),
            SOURCE.replace('echo(8)', 'negate(8)').replace('op(5)', 'echo(5)').replace('[-1]', '[-2]'),
            SOURCE.replace('#run ', '').replace('[-1]','[0]'),
            SOURCE.replace('    data[0] = op(5)', '    data[1] = #run echo(8)\n    data[1] = op(9)'),
            SOURCE.replace('test ::', 'idle :: proc(y: int) -> int { return y }\ntest ::'),
            SOURCE.replace('data','row').replace('negate','flip').replace('op','chosen')
                  .replace('2)', '12)').replace('[-1]', '[-11]'),
        ):
            with self.subTest(source=src):
                self.emit(src, None)
                self.cli()

    def test_replay_limits(self):
        # Reach both ends of the slice, using the largest signed word as
        # the forced value. The size bound belongs to replay alone.
        source = (SOURCE.replace('int, 2)', 'int, 4096)')
                  .replace('data[1]', 'data[4095]').replace('data[-1]', 'data[-4096]')
                  .replace('echo(8)', 'echo(9223372036854775807)'))
        self.emit(source, None)
        self.cli()
        self.emit(source.replace('int, 4096)', 'int, 4097)'), None)
        self.cli(status='unsupported')

    def test_private_name_collisions_and_no_cache(self):
        salt = typed.api.digest(str(self.source).encode())[:12]
        initial = '__thor_'+salt+'_'
        src = SOURCE.replace('data','row'+initial+'x_end')
        self.emit(src)
        expected = self.target.read_bytes()
        self.assertIn((initial+'x_x_scope_allocator').encode(), expected)
        self.cli()
        run = subprocess.run([native.RUST, 'transpile', self.app, '--output-dir', self.root/'uncached',
                              '--no-cache'], text=True, capture_output=True, timeout=120)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual((self.root/'uncached'/self.app.name/'main.odin').read_bytes(), expected)
        code, *_ = self.collect()
        lean, script = self.engine
        script.write_text(code + typed.PROVE + """
#guard origin.skips == 2
#guard !({origin with skips := 0} : Origin).fresh src.source
#guard !({origin with skips := 1} : Origin).fresh src.source
#guard !({origin with skips := 3} : Origin).fresh src.source
""")
        lean(str(script))

    def test_native_modes(self):
        self.emit()
        for flags in ([], ['-disable-assert'], native.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags, directory=True)
                self.assertEqual(result.returncode, 0, result.stderr)

    def reseal(self, data):
        # Keep an internally consistent witness and complete map partition
        # so only the independent semantic/byte check can catch the change.
        self.target.write_bytes(data)
        obj = json.loads(self.cert.read_bytes())
        record = next(f for f in obj['files'] if f['file'].endswith('/main.odin'))
        record['target'] = typed.api.digest(data)
        write(self.cert, obj)
        mapping = json.loads(self.meta.read_bytes())
        mapping['generated_sha256'] = record['target']
        for seg in mapping['segments']:
            seg[-1] = False
        write(self.meta, mapping)

    def test_resealed_variants(self):
        self.emit()
        raw = self.target.read_bytes()
        cases = [(b'checked=true',b'checked=null'), (b'bound_0 := -1',b'bound_0 := -2'),
                 (b'_capture_0^',b'_capture_1^'), (b'_base :=',b'_baze :='),
                 (b'defer {',b'when  {'), (b'cleanup(&data',b'cleanup(&dats'),
                 (b'allocator_41^',b'allocator_40^'), (b'data[0]',b'data[1]'),
                 (b'op(5)',b'op(6)'), (b'op := negate',b'op := negatf'),
                 (b'return -x',b'return  x'), (b'0)(8)',b'0)(7)'),
                 (b'procedure_of(echo',b'procedure_of(echO'),
                 (b':sequence"',b':sequencE"'), (b'package main',b'package mine')]
        # Batch the independent exact byte judgments into one kernel run.
        rows = []
        for old, new in cases:
            changed = raw.replace(old,new,1)
            self.assertNotEqual(changed, raw, old)
            self.assertEqual(len(changed), len(raw), old)
            self.reseal(changed)
            code, *_ = self.collect()
            rows.append(code)
        self.reseal(raw)
        good, *_ = self.collect()
        lean, script = self.engine
        mutations = []
        for i, code in enumerate(rows):
            data = code.split('def received : Image := ',1)[1].split('def expected',1)[0]
            mutations.append(f'def bad{i} : Image := {data}\n'
                             f'example : replay expected bad{i} = .incorrect := by decide +kernel\n')
        script.write_text(good+typed.PROVE+''.join(mutations))
        lean(str(script))

    def test_saved_control_and_map_disagreements(self):
        self.emit()
        for file, change, reason in (
            (self.cert, lambda c: c['files'][-1]['steps'][-1].update(node=777), 'control record'),
            (self.cert, lambda c: c['files'][-1]['steps'][0].update(next=1), 'control record'),
            (self.cert, lambda c: c['files'][-1]['steps'][2].update(inputs=[[1,2]]), 'control record'),
            (self.cert, lambda c: c['files'][-1]['steps'][-1].update(target=[1,3]), 'control record'),
            (self.meta, lambda c: c['regions'].pop(), 'helper regions'),
            (self.meta, lambda c: c['regions'][1].__setitem__(0, 15), 'capture regions'),
            (self.meta, lambda c: c['expansions'].reverse(), 'expansion ranges'),
            (self.meta, lambda c: c['segments'][0].__setitem__(0, 1), 'discontinuous'),
        ):
            with self.subTest(reason=reason):
                raw = file.read_bytes()
                doc = json.loads(raw)
                change(doc)
                write(file, doc)
                try:
                    self.assertIn(reason, self.cli(status='incorrect')['detail'])
                finally:
                    file.write_bytes(raw)

    def test_rejected_context_and_inventory(self):
        self.emit()
        for options in (('--program',), ('--operands',), ('--structure',), ('--whole',),
                        ('--target','linux_amd64'), ('--comptime=required',), ('--odin',self.target)):
            with self.subTest(options=options):
                self.cli(*options,status='unsupported')
        for file, change in (
            (self.manifest, lambda m: m['odin_flags'].append('-no-bounds-check')),
            (self.manifest, lambda m: m.update(engine='other')),
            (self.manifest, lambda m: m.update(odin_environment={'OTHER':'1'})),
            (self.manifest, lambda m: m['generated'].pop()),
            (self.manifest, lambda m: m['odin_flags'].__setitem__(2, '-collection:thor=elsewhere')),
            (self.cert, lambda c: c.update(profile='unchecked')),
            (self.cert, lambda c: c.update(arch='other')),
            (self.cert, lambda c: c.update(comptime='override')),
            (self.cert, lambda c: c['files'].pop()),
        ):
            raw = file.read_bytes()
            doc = json.loads(raw)
            change(doc)
            write(file, doc)
            try:
                self.cli(status='incorrect')
            finally:
                file.write_bytes(raw)
        extra = self.target.parent/'extra.odin'
        extra.write_text('package main\n')
        self.cli(status='incorrect')
        extra.unlink()
        self.cert.write_bytes(b'{"schema":"a","schema":"b"}')
        self.cli(status='malformed')

    def test_uncovered_source_has_no_fallback(self):
        self.emit()
        for old, new in (('return op', 'return -op'), ('return -x','return -1'),
                         ('op :>', 'op :='), ('-> T', '-> int'), ('echo(8)', 'echo(1+2)'),
                         ('~:=', ':='), ('data[1]', 'other[1]'), ('data[-1]', 'data[-0]')):
            with self.subTest(syntax=new):
                self.source.write_text(SOURCE.replace(old,new))
                self.cli(status='unsupported')
        self.source.write_text(SOURCE)
        (self.app/'extra.thor').write_text('package main\n')
        self.cli(status='unsupported')
        with self.assertRaises(Outside):
            typed.string('abc\rdef')

    def test_snapshot_rechecks_and_native_membership(self):
        self.emit()
        _, view, _, _ = self.collect()
        self.assertEqual(set(view.support), {'scoped','sequence','big','sets','pure','allocsize','typeinfo'})
        # Lean module names have no special meaning in the Odin runtime tree.
        for label in ('thor:Std', '__thor_runtime:Lean', 'thor:unreviewed'):
            with self.subTest(label=label), patch.object(typed.api, 'support_imports', return_value=[label]):
                with self.assertRaisesRegex(Outside, 'unknown support dependency'):
                    view.check()
        with patch.object(typed, 'dependencies', return_value={}):
            with self.assertRaisesRegex(Mismatch,'runtime changed'):
                view.check()
        self.target.write_bytes(self.target.read_bytes()+b'\n')
        with self.assertRaisesRegex(Mismatch,'changed during replay'):
            view.check()
        self.emit()
        driver = self.target.with_name('driver.odin')
        driver.write_bytes(driver.read_bytes().replace(b'-8',b'-9'))
        self.cli(status='incorrect')
        self.emit()
        (self.app/'driver.odin').write_text(CLIENT.replace('test()', 'other()'))
        self.cli(status='unsupported')

    def test_no_claim_on_failed_proof_or_delivery(self):
        self.emit()
        for failure, status in ((RuntimeError('kernel failure'),'error'),
                                (subprocess.TimeoutExpired('lean', 1),'exhausted')):
            with patch.object(typed, 'prove', side_effect=failure):
                self.cli(status=status)
        with patch.object(typed.whole, 'command', side_effect=typed.whole.CommandFailure('check failed')):
            self.cli(status='error')

    def test_help_and_kernel_imports(self):
        self.assertEqual(list(typed.modules()), list(modules('ThorProductionReplay')))
        proc = subprocess.run([native.RUST,'help','verify-translation'],
                              capture_output=True, text=True, timeout=20)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn('--typed', proc.stdout)
        self.assertIn('--certificate', proc.stdout)
        self.assertIn('.github/workflows/translation.yml', proc.stdout)
