"""Generated service replay, worker interleavings and native failure paths."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest

from tests import test_rust_compiler as native
from tools import translation_input as reader, verify_translation as driver
from tools.translation_package import Package
from tools import translation_interfaces as api, translation_project as projects
from tools.translation_names import Binding, Definition, Use, native_context
from types import SimpleNamespace
from unittest.mock import patch
from tools.translation_sites import Mismatch, Outside
from tools.translation_artifacts import PROFILES

ROOT = Path(__file__).resolve().parents[1]

# Use explicit verdicts even in builds with assertions disabled. The allocator
# is used on the coordinator only. Each job has its own effect counter.
NATIVE = '''
package parallel_native
import "base:runtime"

Budget :: struct { backing: runtime.Allocator, left, live: int, failed: bool }
limit :: proc(data:rawptr,mode:runtime.Allocator_Mode,size,alignment:int,old:rawptr,
              old_size:int,loc:=#caller_location)->([]byte,runtime.Allocator_Error) {
    b:=cast(^Budget)data
    if size>0 && (mode==.Alloc || mode==.Alloc_Non_Zeroed) {
        if b.left==0 { b.failed=true; return nil,.Out_Of_Memory }
        b.left-=1
        b.live+=1
    }
    if mode==.Free && old!=nil { b.live-=1 }
    return b.backing.procedure(b.backing.data,mode,size,alignment,old,old_size,loc)
}
attempted,started,joined,destroyed:int
Job :: struct {x, count:int}
value :: proc(p:^Job)->int {
    if worker_count(7,7,#location())!=1 {panic("nested worker")}
    p.count+=1
    return p.x*7
}
visit :: proc(p:^Job) {p.count+=1}
main :: proc() {
    backing:=context.allocator
    for actions in ([2]bool{false,true}) {
        for available in 0..=2 {
            attempted,started,joined,destroyed=0,0,0,0
            b:=Budget{backing=backing,left=available+int(!actions)}
            allocator:=runtime.Allocator{limit,&b}
            cells:[11]Job
            jobs:[11]^Job
            for &cell,i in cells {cell.x=i+1;jobs[i]=&cell}
            if actions {
                map_actions(jobs[:],visit,4,allocator,backing,#location(),false)
            } else {
                results:=map_values(jobs[:],value,int,4,allocator,backing,#location(),false)
                if len(results)!=len(jobs) {panic("result length")}
                for x,i in results {if x!=(i+1)*7 {panic("result position")}}
                delete(results,allocator)
            }
            for cell in cells {if cell.count!=1 {panic("lost or repeated job")}}
            if worker_count(7,7,#location())!=7 || b.live!=0 || b.failed!=(available<2) {panic("allocation or depth")}
            if attempted!=(3 if available==2 else 0) || started!=joined || joined!=destroyed {
                panic("task lifetime")
            }
            if available==2 && started!=EXPECTED {panic("missing start")}
        }
    }
}
'''


class Workers(unittest.TestCase):
    def test_native_fallback(self):
        # Substitute only the OS creation outcome, retaining the actual loops,
        # allocator failure checks, dispatch, joins, destruction and cleanup.
        odin = os.environ.get('THOR_ODIN') or shutil.which('odin') or ROOT/'odin'/'odin'
        native = ROOT/'runtime/parallel/native'
        for condition, count in [('false', 0), ('i%2==0', 2), ('true', 3)]:
            with self.subTest(start=condition), tempfile.TemporaryDirectory() as tmp:
                pkg = Path(tmp)
                shutil.copyfile(native/'callbacks.odin', pkg/'callbacks.odin')
                raw = (native/'workers.odin').read_text()
                for op, replacement in [
                    ('task.thread=thread.create(entry)',
                     'attempted+=1; if '+condition+' {task.thread=thread.create(entry)}'),
                    ('thread.start(task.thread)', 'started+=1;thread.start(task.thread)'),
                    ('thread.join(task.thread)', 'thread.join(task.thread);joined+=1'),
                    ('thread.destroy(task.thread)', 'thread.destroy(task.thread);destroyed+=1'),
                ]:
                    self.assertEqual(raw.count(op), 1)
                    raw = raw.replace(op, replacement)
                (pkg/'workers.odin').write_text(raw)
                (pkg/'main.odin').write_text(NATIVE.replace('EXPECTED', str(count)))
                for profile in ('checked', 'no-assert', 'unchecked'):
                    with self.subTest(profile=profile):
                        result = subprocess.run([odin, 'run', '.', *PROFILES[profile]], cwd=pkg,
                                                capture_output=True, text=True, timeout=90)
                        self.assertEqual(result.returncode, 0, result.stderr)

    def test_interleavings(self):
        with driver.kernel(('ThorParallel', 'ThorWorkers', 'ThorSchedule')) as (lean, script):
            script.write_text('''import ThorSchedule
open ThorSchedule
def jobs := pool 5 3 true (fun i => i == 1)
def trace : List (Nat × Entry) := [
  (1,1,.start),(0,0,.job 0),(1,1,.job 2),(0,0,.job 1),(2,2,.job 4),
  (1,1,.job 3),(1,1,.join),(1,1,.destroy),(0,0,.retire),(1,1,.retire),(2,2,.retire)]
example : replay jobs trace := by decide +kernel
example := outputs (fun j => j*7)
  (show ThorParallel.workers 5 3 8 true false true = some 3 from rfl)
  (replay_sound jobs trace (by decide +kernel))
example : replay (pool 0 0 false (fun _ => false)) [] := by decide +kernel
example : replay (pool 1 1 true (fun _ => true)) [(0,0,.job 0),(0,0,.retire)] := by decide +kernel
example : replay (pool 1 1 true (fun _ => true)) [(0,0,.start),(0,0,.job 0),(0,0,.retire)]
    = false := by decide +kernel
example : (List.range trace.length).all (fun i =>
  !replay jobs (trace.eraseIdx i) && !replay jobs (trace.take i) &&
  !replay jobs (trace.insertIdx i (trace[i]?.getD (0,0,.start))) ) := by decide +kernel
example : replay jobs (trace.set 2 (1,1,.job 3)) = false := by decide +kernel
example : replay jobs (trace.set 6 (1,1,.destroy)) = false := by decide +kernel
example : replay jobs (trace.set 4 (2,2,.start)) = false := by decide +kernel
example : replay jobs (trace.set 4 (1,2,.job 4)) = false := by decide +kernel
example : replay jobs (trace.set 0 (3,1,.start)) = false := by decide +kernel
example : replay (pool 5 3 false (fun _ => true)) trace = false := by decide +kernel
''')
            lean(str(script))


FMT = '''package main
main :: proc() {
    x := 7
    s := f"value {x}!"
    defer delete(s)
}
'''
COLLECT = '''package main
main :: proc() {
    ns := []int{3,5,9}
    ys := [x*2 for x in ns]
    defer delete(ys)
}
'''
BIG = '''package main
import "thor:big"
main :: proc() {
    x := Integer(123456789012345678901234567890)
    delete(x)
}
'''


class Services(unittest.TestCase):
    setUp = native.RustCompilerTests.setUp

    @classmethod
    def setUpClass(cls):
        native.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(reader.EVALUATION_MODELS)
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def replay(self, src, raw):
        return reader.replay(src.encode(), raw.encode(), self.source, *self.engine, evaluation=True)

    def check_file(self, src, *edits):
        self.source.write_text(src)
        raw = driver.extract(native.RUST, self.source, cache=self.root/'cache').odin
        report = self.replay(src, raw)
        self.assertEqual(report['theorem'], 'ThorServiceInput.checked')
        self.assertTrue(report['interfaces']['runtime_contracts'])
        for a, b in edits:
            with self.subTest(change=b):
                changed = raw.replace(a, b, 1)
                self.assertNotEqual(changed, raw)
                with self.assertRaises(Mismatch):
                    self.replay(src, changed)
        return raw

    def test_format(self):
        self.check_file(FMT, ('"value "', '"!"'), ('capture_0^', 'capture_0'),
                        ('width=0', 'width=4'), ('verb=\'v\'', 'verb=\'d\''),
                        ('buffer_owned_text', 'buffer_view'), ('defer ', ''),
                        ('(&(x))', '(&(s))'), ('__thor_runtime:format', '__thor_runtime:big'))
        self.check_file(FMT.replace('7', '100000').replace('value ', 'total = ').replace('!', ' units'))

    def test_collect(self):
        self.check_file(COLLECT, ('x*2', 'x*3'), ('3,5,9', '9,3,5'), ('first(ns)', 'first(ys)'),
                        ('default_value((type_of(', 'altered_value((type_of('), ('append_one', 'append_many'), ('4,12,', '4,11,'),
                        ('finish_slice', 'finish_array'), ('defer delete(ys)', 'delete(ns)'))
        self.check_file(COLLECT.replace('3,5,9', '0,0,17,4').replace('*2', '*123'))
        self.check_file(COLLECT.replace('3,5,9', '999999999').replace('*2','*999999999'))

    def test_big(self):
        self.check_file(BIG, ('1234567890', '1234567899'), ('literal_integer', 'literal_rational'),
                        ('compiler_delete', 'destroy'), ('thor:big', 'thor:basic'))
        self.check_file(BIG.replace('123456789012345678901234567890', '0'))

    def test_unsupported(self):
        for src in [FMT.replace('!', '{x}'), FMT.replace('value ', '\\n'),
                    COLLECT.replace('x*2', 'x*x'), COLLECT.replace('*2', '*1000000000'),
                    BIG.replace('Integer(', 'Integer(-')]:
            with self.subTest(source=src), self.assertRaises(Outside):
                self.replay(src, 'package main\n')

    def test_packages(self):
        for i, src in enumerate([BIG, FMT, COLLECT]):
            with self.subTest(example=i):
                self.source.write_text(src)
                folder = self.root/str(i)
                pkg = Package(self.app)
                pkg.read()
                proc = subprocess.run([native.RUST, 'transpile', self.app, '--output-dir', folder,
                                       '--cache-dir', self.root/'cache'], text=True, capture_output=True,
                                      cwd=self.root, timeout=90)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                pkg.bind(folder/'input', container=folder)
                report = pkg.replay(*self.engine, evaluation=True)
                self.assertEqual(report['theorem'], 'ThorServiceInput.package_checked')
                self.assertTrue(report['dependencies'])
                pkg.output[self.source] += b'\n'
                with self.assertRaises(Mismatch):
                    pkg.replay(*self.engine, evaluation=True)


class Boundaries(unittest.TestCase):
    def test_coverage(self):
        runtime = ROOT/'runtime'
        packages = {p.parent.relative_to(runtime).as_posix() for ext in ('*.odin', '*.thor')
                    for p in runtime.rglob(ext) if not p.stem.endswith('_test')}
        self.assertEqual(packages, set(api.RUNTIME_PINS))
        self.assertEqual(packages, set(api.CONTRACTS))
        for folder in packages:
            item = api.reviewed(folder, runtime/folder)
            self.assertTrue(item['requires'] and item['outcomes'])
        report = api.complete(ROOT, {'thor:basic'}, set(), ['thor:basic::pmap'], 'normal')
        self.assertEqual(report['packages']['thor:parallel/native']['scheduler'], 'ThorSchedule.outputs')
        self.assertIn('graph', report['runtime_contracts'])
        self.assertIn('hash', report['runtime_contracts'])

    def test_runtime_drift(self):
        with tempfile.TemporaryDirectory() as tmp:
            home = Path(tmp).resolve()
            for label in ('parallel/native', 'workers', 'format', 'allocsize'):
                path = home/'runtime'/label
                path.mkdir(parents=True)
                for p in (ROOT/'runtime'/label).glob('*.odin'):
                    if not p.stem.endswith('_test'):
                        shutil.copyfile(p, path/p.name)
                api.reviewed(label, path)
                if label == 'parallel/native':
                    worker = path/'workers.odin'
                    worker.write_text(worker.read_text().replace('i<extra', 'i<=extra'))
                else:
                    (path/'extra.odin').write_text('package other\n')
                with self.assertRaisesRegex(Outside, 'unreviewed runtime implementation'):
                    api.complete(home, {'thor:'+label}, set(), (), 'normal')

    def test_providers(self):
        key = 'main::value'
        use = Use('value', 12, ((Binding('value', key, 0),),))
        def origin(path):
            return SimpleNamespace(definitions={key: Definition(path, 0, 0, key)})
        a, b = origin('a.thor'), origin('b.thor')
        accepted = native_context(a, a, [use], [use])
        with self.assertRaisesRegex(Mismatch, 'provider'):
            native_context(a, b, [use], [use])
        with driver.kernel(('ThorNames', 'ThorTrace', 'ThorMailbox')) as (lean, script):
            tampered = accepted.replace('a.thor', 'b.thor', 1)
            script.write_text('import ThorNames\nimport ThorTrace\nimport ThorMailbox\n' +
                              f'example : ThorNames.{accepted} := by decide +kernel\n' +
                              f'example : ThorNames.{tampered} = false := by decide +kernel\n' + '''
open ThorTrace
example : plan ⟨.trace,true⟩ true true [("link_name","naked")] = [.trace,.entry] := by decide
example : plan ⟨.basic,true⟩ true true [("no_sanitize_address","")] = [.basic] := by decide
example : plan ⟨.trace,true⟩ false true [] = [] := by decide
open ThorMailbox
example : advance ⟨false,true⟩ true .published = some (.free,.closed) := by decide
example : advance ⟨true,true⟩ false .published = some (.join,.joined) := by decide
example : advance ⟨false,false⟩ false .published = some (.invoke,.ran) := by decide
example : advance ⟨true,false⟩ true .armed = some (.park,.waiting) := by decide
example : slot 4 3 2 = 1 := by decide
''')
            lean(str(script))

    def test_ring(self):
        with driver.kernel(('ThorMailbox',)) as (lean, script):
            script.write_text('''import ThorMailbox
open ThorMailbox
def run (cap : Nat) := physical (α := Nat) cap ⟨0,0,fun _ => none⟩
def wrap : List (Command Nat) :=
  [.submit 73,.submit 29,.receive,.submit 41,.receive,.receive]
example : run 2 wrap = .got 73 (.got 29 (.got 41 .closed)) := by decide +kernel
example : run 2 wrap ≠ .got 73 (.got 41 (.got 29 .closed)) := by decide +kernel
example : run 1 wrap = .full := by decide +kernel
example : run 1 [.submit 4,.receive,.submit 8,.receive,.receive] =
  .got 4 (.got 8 .empty) := by decide +kernel
example : run 2 [.submit 1,.receive,.submit 2] = .got 1 .pending := by decide +kernel
example : run 2 [.submit 1,.receive,.submit 2,.submit 3,.submit 4] =
  .got 1 .full := by decide +kernel
''')
            lean(str(script))

    def test_queue_limits(self):
        code = '''
package workers
import "core:os"
visit :: proc(x:int) {}
main :: proc() {
    arg:=os.args[1]
    q:=queue(int,0 if arg=="capacity" else 1)
    submit(q,13,visit)
    _=receive(q)
    if arg=="empty" { _=receive(q) }
    submit(q,42,visit)
    if arg=="full" { submit(q,91,visit) }
    close(q)
}
'''
        odin = os.environ.get('THOR_ODIN') or shutil.which('odin') or ROOT/'odin'/'odin'
        with tempfile.TemporaryDirectory() as tmp:
            pkg = Path(tmp)
            for file in ('jobs.odin', 'channel.odin'):
                shutil.copyfile(ROOT/'runtime/workers'/file, pkg/file)
            (pkg/'main.odin').write_text(code)
            exe = pkg/('ring.exe' if os.name == 'nt' else 'ring')
            for profile in ('checked', 'no-assert', 'unchecked'):
                result = subprocess.run([odin, 'build', '.', '-out:'+str(exe), *PROFILES[profile]],
                                        cwd=pkg, capture_output=True, text=True, timeout=90)
                self.assertEqual(result.returncode, 0, result.stderr)
                for arg, expected in [('capacity', 'invalid worker queue capacity'),
                                      ('empty', 'worker queue empty'), ('full', 'worker queue full'),
                                      ('pending', 'receive pending worker results before close')]:
                    with self.subTest(profile=profile, operation=arg):
                        outcome = subprocess.run([exe, arg], cwd=pkg, capture_output=True,
                                                 text=True, timeout=20)
                        self.assertNotEqual(outcome.returncode, 0)
                        self.assertIn(expected, outcome.stderr + outcome.stdout)

    def test_support_replay(self):
        native.RustCompilerTests.setUpClass.__func__(type(self))
        with tempfile.TemporaryDirectory() as tmp:
            def collect():
                return projects.collect(native.RUST, ROOT/'examples/imports', driver.Unit, cache=Path(tmp))
            project = collect()
            self.assertEqual(project.trusted['parallel/pmap.thor']['validation']['defaults'], 4)
            self.assertGreater(project.trusted['basic/basic.thor']['validation']['fields'], 0)
            self.assertIn('field_operands', project.support_proof)
            # Alter the actual output after generation, without touching source.
            run = subprocess.run
            def change(args, *a, **kw):
                result = run(args, *a, **kw)
                if args[1] == 'transpile':
                    out = Path(args[args.index('--output-dir')+1])
                    file, = out.rglob('pmap.odin')
                    raw = file.read_bytes()
                    file.write_bytes(raw.replace(b'workers', b'wOrkers', 1))
                return result
            with patch.object(projects.subprocess, 'run', change), self.assertRaises(Mismatch):
                collect()

    def test_mailbox(self):
        code = '''
package workers
called:int
apply :: proc(x:int) {called+=x}
bump :: proc(x:^int) {x^+=1}
main :: proc() {
    for i in 1..=16 {
        c:=message(int)
        r:=listen(c,apply)
        before:=called
        if i%2==0 {
            cancel(c,r)
            if called!=before {panic("cancelled callback")}
        } else {
            send(c,i)
            x:=join(r)
            if x!=i || called!=before+i {panic("message")}
        }
    }
    for capacity in ([4]int{1,2,3,17}) {
        q:=queue(^int,capacity)
        data:[17]int
        for &x,i in data {
            if i>=capacity {
                p:=receive(q)
                if p!=&data[i-capacity] || p^!=i-capacity+1 {panic("order")}
            }
            x=i
            submit(q,&x,bump)
        }
        for j in len(data)-capacity..<len(data) {
            p:=receive(q)
            if p!=&data[j] || p^!=j+1 {panic("tail")}
        }
        close(q)
    }
}
'''
        odin = os.environ.get('THOR_ODIN') or shutil.which('odin') or ROOT/'odin'/'odin'
        for inline in (True, False):
            with tempfile.TemporaryDirectory() as tmp:
                pkg = Path(tmp)
                for file in ('jobs.odin', 'channel.odin'):
                    raw = (ROOT/'runtime/workers'/file).read_text()
                    if inline:
                        self.assertIn('when thread.IS_SUPPORTED', raw)
                        raw = raw.replace('when thread.IS_SUPPORTED', 'when false')
                    (pkg/file).write_text(raw)
                (pkg/'main.odin').write_text(code)
                for profile in ('checked', 'no-assert', 'unchecked'):
                    with self.subTest(inline=inline, profile=profile):
                        result = subprocess.run([odin, 'run', '.', *PROFILES[profile]], cwd=pkg,
                                                capture_output=True, text=True, timeout=90)
                        self.assertEqual(result.returncode, 0, result.stderr)
