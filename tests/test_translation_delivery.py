"""8.12g. Compare the actual Odin handoff to the plan, including reused state."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest

from tests import test_rust_compiler as base
from tests.cache_paths import entries
from tests.test_translation_frontend import modules
from tools.check_vet_source import kernel


PROGRAM = '''package main
import "core:fmt"
x := 4
main :: proc(){fmt.println(x)}
'''
GENERIC = '''package main
import "core:fmt"
Box :: struct($T:typeid){value:T}
answer :: proc(x:$T)->Box(T){return {x*2}}
VALUE :: #run answer(NUMBER)
main :: proc(){fmt.println(VALUE.value)}
'''

# Record bytes before the real consumer opens the package. Leave root/version,
# parser and native policy invocations alone.
OBSERVER = '''#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys

args = sys.argv[1:]
root = Path(os.environ['THOR_OBSERVE_DEST'])
if (args[:1] in (['check'],['build']) and '-collection:__thor_project='+str(root) in args
        and args[1] in (str(root/'input'),str(root/'input/main.odin'))):
    import fcntl
    fd = os.open(root,os.O_RDONLY)
    try:
        try:
            fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:
            busy = True
        else:
            busy = False
    finally:
        os.close(fd)
    manifest = (root/'thor-manifest.json').read_bytes()
    runtime, = (Path(x.split('=',1)[1]) for x in args if x.startswith('-collection:__thor_runtime='))
    record = dict(busy=busy,sequence=(runtime/'sequence/sequence.odin').read_bytes().hex(),
                  program=sys.argv[0],args=args,manifest=manifest.hex(),
                  env={name:os.environ.get(name) for name in json.loads(manifest)['odin_environment']},
                  marker=os.environ.get('THOR_OBSERVE_MARKER'),
                  files={str(f.relative_to(root)):f.read_bytes().hex()
                         for f in (root/'input').rglob('*') if f.is_file()})
    with Path(os.environ['THOR_OBSERVE_LOG']).open('a') as log:
        print(json.dumps(record),file=log)
odin = os.environ['THOR_OBSERVE_ODIN']
os.execv(odin,[odin,*args])
'''


class Delivery(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    invoke = base.RustCompilerTests.invoke

    def setUp(self):
        base.RustCompilerTests.setUp(self)
        self.out = self.root/'rust'
        self.package = self.out/'input'
        self.main = self.package/'main.odin'
        self.manifest = self.out/'thor-manifest.json'
        self.source.write_text(PROGRAM)

    def checked(self, command='run', flags=(), directory=True, env=None):
        result = self.invoke('rust', command, flags, directory, env=env)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout.strip()

    def test_target_conflicts_precede_publication(self):
        self.checked('transpile')
        before = self.manifest.read_bytes()
        for target in ('darwin_arm64','linux_amd64'):
            result = self.invoke('rust','transpile',['-target:darwin_arm64', '-target:'+target],True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('-target may only be supplied once', result.stderr)
            self.assertEqual(self.manifest.read_bytes(), before)

    def test_entry_and_import_choose_same_collection(self):
        for label in ('first','second'):
            for sub in ('bin','lib'):
                (self.root/label/sub).mkdir(parents=True)
            (self.root/label/'bin/main.thor').write_text(
                'package main\nimport "core:fmt"\nimport "demo:lib"\n'
                'main::proc(){fmt.println("'+label+'",lib.number)}\n')
            (self.root/label/'lib/n.thor').write_text('package lib\nnumber :: "'+label+'"\n')
        for a,b in [('first','second'),('second','first')]:
            result = subprocess.run([base.RUST,'run','demo:bin','-collection:demo='+a,
                                     '-collection:demo='+b,'--cache-dir',self.root/'cache',
                                     '--output-dir',self.out],cwd=self.root,capture_output=True,
                                    text=True,timeout=90)
            self.assertEqual(result.returncode,0,result.stderr)
            self.assertEqual(result.stdout.strip(),b+' '+b)

    def test_unknown_source_is_preserved_and_cannot_run(self):
        for options in ([],['-disable-assert'],base.UNCHECKED):
            with self.subTest(flags=options):
                good = self.checked(flags=options)
                self.assertEqual(good,'4')
                stale = self.package/'leftover.odin'
                stale.write_text('package main\n@(init) change :: proc "contextless"(){x = 21}\n')
                raw = stale.read_bytes()
                failed = self.invoke('rust','run',options,True)
                self.assertNotEqual(failed.returncode,0)
                self.assertIn('Unexpected Odin source',failed.stderr)
                self.assertIn(stale.name,failed.stderr)
                self.assertEqual(stale.read_bytes(),raw)
                self.assertNotIn('21',failed.stdout)
                stale.unlink()
                restored = self.checked(flags=options)
                self.assertEqual(restored,'4')

    def test_extra_hard_link_is_an_extra_member(self):
        self.checked('transpile')
        duplicate = self.package/'link.odin'
        os.link(self.main,duplicate)
        self.assertTrue(duplicate.samefile(self.main))
        original = duplicate.read_bytes()
        failed = self.invoke('rust','transpile',directory=True)
        self.assertNotEqual(failed.returncode,0)
        self.assertIn('link.odin',failed.stderr)
        self.assertEqual(duplicate.read_bytes(),original)
        duplicate.unlink()
        note = self.package/'preserve.txt'
        note.write_text('local note')
        self.checked('transpile')
        self.assertEqual(note.read_text(),'local note')

    def test_failed_publication_then_retirement_and_retry(self):
        other = self.app/'old.thor'
        other.write_text('package main\nold :: 123\n')
        self.checked('transpile')
        old = self.package/'old.odin'
        self.assertTrue(old.is_file())
        other.unlink()
        self.source.write_text(PROGRAM.replace(':= 4',':= 7'))
        self.main.unlink()
        self.main.mkdir()
        failed = self.invoke('rust','transpile',directory=True)
        self.assertNotEqual(failed.returncode,0)
        self.assertTrue(self.main.is_dir())
        self.main.rmdir()
        output = self.checked()
        self.assertEqual(output,'7')
        self.assertFalse(old.exists())
        self.assertEqual(json.loads(self.manifest.read_bytes())['generated'],['input/main.odin'])

    @unittest.skipUnless(os.name == 'posix','Unix directory reservations')
    def test_busy_output_does_not_replace_live_consumer_files(self):
        import fcntl
        self.checked('transpile')
        before = self.main.read_bytes()
        self.source.write_text(PROGRAM.replace(':= 4',':= 8'))
        fd = os.open(self.out,os.O_RDONLY)
        try:
            fcntl.flock(fd,fcntl.LOCK_EX)
            result = self.invoke('rust','transpile',directory=True)
            self.assertNotEqual(result.returncode,0)
            self.assertIn('separate --output-dir',result.stderr)
            self.assertEqual(self.main.read_bytes(),before)
            other = subprocess.run([base.RUST,'transpile',self.app,'--cache-dir',self.root/'cache',
                                    '--output-dir',self.root/'alt'],cwd=self.root,capture_output=True,
                                   text=True,timeout=60)
            self.assertEqual(other.returncode,0,other.stderr)
        finally:
            os.close(fd)
        changed = self.checked()
        self.assertEqual(changed,'8')

    def test_displaced_complete_alias_never_selects_another_result(self):
        def build(n):
            self.source.write_text(GENERIC.replace('NUMBER',str(n)))
            out = self.checked(flags=['--cache-report'])
            self.assertEqual(out.splitlines()[-1],str(n*2))
        build(5)
        root = self.root/'cache'
        old = {p:p.read_bytes() for p in entries(root,'request-v1')}
        self.assertEqual(len(old),1)
        build(6)
        fresh, = set(entries(root,'request-v1')) - old.keys()
        valid = json.loads(fresh.read_bytes())
        displaced, = old.values()
        moved = json.loads(displaced)
        self.assertNotEqual(valid['key'],moved['key'])
        moved['key'] = valid['key']
        legacy = dict(data=moved['data'],checksum=hashlib.sha256(json.dumps(
            moved['data'],sort_keys=True,separators=(',',':')).encode()).hexdigest())
        for packet in [displaced, json.dumps(moved).encode(), json.dumps(legacy).encode(),
                       json.dumps(dict(valid,namespace='prepared-v1')).encode(),displaced[:20]]:
            fresh.write_bytes(packet)
            build(6)
        build(5)

    def test_overlay_edits_and_same_timestamp_resources(self):
        self.source.write_text('package main\nimport "core:fmt"\nDATA :: #load("value.txt",string)\n'
                               'main :: proc(){fmt.println(DATA)}\n')
        value = self.app/'value.txt'
        value.write_text('first')
        before = value.stat()
        initial = self.checked()
        self.assertEqual(initial,'first')
        value.write_text('other')
        os.utime(value,ns=(before.st_atime_ns,before.st_mtime_ns))
        after = self.checked()
        self.assertEqual(after,'other')
        overlay = self.root/'overlay.json'
        replacement = self.root/'draft.thor'
        replacement.write_text(PROGRAM)
        overlay.write_text(json.dumps({'Replace':{str(self.source):str(replacement)}}))
        output = self.checked(flags=['--overlay',str(overlay)])
        self.assertEqual(output,'4')
        restored = self.checked()
        self.assertEqual(restored,'other')
        value.unlink()
        failed = self.invoke('rust','run',directory=True)
        self.assertNotEqual(failed.returncode,0)
        self.assertIn('value.txt',failed.stdout+failed.stderr)

    def test_native_route_matrix_and_wrong_routes(self):
        plan = (base.ROOT/'rust/src/delivery_plan.rs').read_text()
        expected = []
        for cmd in ['check','run','build','test','vet','doc','strip-semicolon','publish','transpile']:
            for testing in (False,True):
                verb = 'build' if cmd in ('run','test','publish') or cmd == 'vet' and testing else (
                    'check' if cmd in ('vet','strip-semicolon') else cmd)
                auto = verb == 'build' and cmd != 'publish'
                expected.append(f'{cmd} {verb} {str(auto).lower()}')
        def compiled(text):
            src = self.root/'main.rs'
            src.write_text('mod delivery {\n'+text+'\n}\n'+'''
fn main() {
    for cmd in ["check","run","build","test","vet","doc","strip-semicolon","publish","transpile"] {
        for testing in [false,true] {
            let verb = delivery::verb(cmd,testing);
            let auto = delivery::needs_output(cmd,testing);
            println!("{cmd} {verb} {auto}");
        }
    }
}
''')
            exe = self.root/('routes.exe' if os.name == 'nt' else 'routes')
            subprocess.run(['rustc','--edition=2021',src,'-o',exe],cwd=self.root,
                           capture_output=True,check=True,timeout=90)
            return subprocess.check_output([exe],cwd=self.root,text=True,timeout=30).splitlines()
        routes = compiled(plan)
        self.assertEqual(routes,expected)
        for old,new in [('("run", _) => "build"','("run", _) => "check"'),
                        ('("vet", true) => "build"','("vet", true) => "check"'),
                        (' | ("vet", true)',' | ("publish", true)')]:
            mutation = plan.replace(old,new)
            self.assertNotEqual(plan,mutation)
            broken = compiled(mutation)
            self.assertNotEqual(broken,expected)

    @unittest.skipUnless(os.name == 'posix','Executable observer uses a Unix script')
    def test_consumer_bytes_and_lean_command_replay(self):
        odin = shutil.which(os.environ.get('THOR_ODIN','odin'))
        self.assertIsNotNone(odin)
        observer = self.root/'observe ü'
        observer.write_text(OBSERVER)
        observer.chmod(0o755)
        log = self.root/'calls'
        env = dict(os.environ, THOR_OBSERVE_DEST=str(self.out), THOR_OBSERVE_LOG=str(log),
                   THOR_OBSERVE_MARKER='a b=γ', THOR_OBSERVE_ODIN=odin)
        self.source.write_text('package main\nimport "core:fmt"\nmain :: proc(){ v :> 42; fmt.println(v) }\n')
        flags = ['--odin',str(observer)]
        self.checked('transpile',flags,env=env)
        self.assertFalse(log.exists())
        script = ['import ThorShipBoundary','open ThorShipCall ThorShipInput']
        expected = []
        def encode(x):
            return json.dumps(x,ensure_ascii=False)
        for i,(action,directory,extra) in enumerate([
                ('check',True,['--raw-diagnostics']),
                ('run',False,['-debug','--source-maps']),
                ('run',True,['-disable-assert','-max-error-count:12']),
                ('run',True,base.UNCHECKED),
                ('run',True,base.UNCHECKED),
                ('build',True,['-out:'+str(self.root/'explicit ü')])]):
            with self.subTest(action=action,extra=extra):
                log.unlink(missing_ok=True)
                out = self.checked(action,flags+extra,directory,env)
                if action == 'run':
                    self.assertEqual(out,'42')
                if action == 'build':
                    self.assertTrue((self.root/'explicit ü').is_file())
                line, = log.read_text().splitlines()
                got = json.loads(line)
                self.assertEqual(got['marker'],'a b=γ')
                self.assertEqual(got['program'],str(observer))
                manifest = self.manifest.read_bytes()
                self.assertTrue(got['busy'])
                raw = bytes.fromhex(got['manifest'])
                info = json.loads(raw)
                if '-debug' in extra:
                    # The program identity is published only after a successful link.
                    post_link = json.loads(manifest)
                    debug = post_link.pop('debug_program')
                    self.assertEqual(Path(debug['path']),self.out/'program')
                    self.assertRegex(debug['sha256'],r'^[0-9a-f]{64}$')
                    self.assertEqual(info,post_link)
                else:
                    self.assertEqual(raw,manifest)
                self.assertEqual(got['env'],info['odin_environment'])
                files = {str(p.relative_to(self.out)):p.read_bytes()
                         for p in self.package.rglob('*') if p.is_file()}
                self.assertEqual(set(files),set(info['generated']))
                self.assertEqual({k:v.hex() for k,v in files.items()},got['files'])
                self.assertIn(b'v :=',files['input/main.odin'])
                if '--source-maps' in extra:
                    source_map = json.loads(files['input/main.odin.map.json'])
                    digest = hashlib.sha256(files['input/main.odin']).hexdigest()
                    self.assertEqual(digest,source_map['generated_sha256'])
                runtime, = [x.split('=',1)[1] for x in info['odin_flags']
                            if x.startswith('-collection:__thor_runtime=')]
                self.assertTrue((Path(runtime)/'sequence').is_dir())
                self.assertEqual(bytes.fromhex(got['sequence']),
                                 (base.ROOT/'runtime/sequence/sequence.odin').read_bytes())
                target = self.package if directory else self.main
                env_pairs = '['+','.join('('+encode(k)+','+encode(v)+')'
                                         for k,v in got['env'].items())+']'
                script.append(f'def r{i} : Request := ⟨.{action},("os","arch"),{encode(extra)},[],[]⟩')
                script.append(f'def o{i} : Options := ⟨{encode(str(observer))},{encode(str(target))},'
                              f'{encode(not directory)},{encode(info["odin_flags"])},{env_pairs},'
                              f'{encode(str(self.out/"program"))},{encode("--raw-diagnostics" in extra)}⟩')
                args = got['args']
                for actual in [args, args[:-1], [args[0],args[1]+'.different',*args[2:]],
                               [*args,'-no-bounds-check'],[args[1],args[0],*args[2:]]]:
                    script.append(f'#eval call r{i} o{i} == some ({encode(got["program"])},'
                                  f'{encode(actual)},{env_pairs})')
                    expected.append('true' if actual == args else 'false')
        with kernel(tuple(modules('ThorShipBoundary'))) as (run, path):
            result = run(str(base.ROOT/'tests/translation_delivery.lean'))
            self.assertEqual(result.strip(),'checked')
            path.write_text('\n'.join(script)+'\n')
            answers = run(str(path))
            self.assertEqual(answers.splitlines(),expected)

    def test_import_initialization_order_and_reused_dependency(self):
        for d in ('base','middle'):
            (self.app/d).mkdir()
        leaf = self.app/'base/base.thor'
        template = '''package base
value: int
@(init)
setup :: proc "contextless" () {value = NUMBER}
'''
        leaf.write_text(template.replace('NUMBER','3'))
        (self.app/'middle/middle.thor').write_text('''package middle
import "../base"
value: int
@(init)
setup :: proc "contextless" () {value = base.value * 2}
''')
        self.source.write_text('''package main
import "core:fmt"
import "middle"
import "base"
value: int
@(init)
setup :: proc "contextless" () {value = middle.value + base.value}
main :: proc(){fmt.println(value)}
''')
        before = leaf.stat()
        for n,options in [(3,[]),(5,[]),(5,['-disable-assert']),(3,base.UNCHECKED)]:
            leaf.write_text(template.replace('NUMBER',str(n)))
            os.utime(leaf,ns=(before.st_atime_ns,before.st_mtime_ns))
            output = self.checked(flags=options)
            self.assertEqual(output,str(3*n))
