"""8.12h. Ordinary (uncertified) entry points and the composition cut."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests import test_rust_compiler as base
from tests.native_paths import EXE_SUFFIX
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tests.test_translation_scalar import pair
from tests.test_translation_shared import native_replays
from tools.check_vet_source import kernel


class Composition(unittest.TestCase):
    @classmethod
    def models(cls):
        # Share the hundreds of common imports with the ordinary driver test.
        if not hasattr(cls, '_lean'):
            roots = ('ThorJoinBoundary','ThorJoinCompanions','ThorHandoffFiles')
            session = kernel(tuple(modules(*roots)))
            cls._lean = session.__enter__()
            cls.addClassCleanup(session.__exit__, None, None, None)
        return cls._lean

    def test_directory_handoff(self):
        run, _ = self.models()
        run('tests/translation_handoff.lean')

    def test_directory_launch_must_enforce_check(self):
        from tools.check_vet_proof import directory_driver
        run, script = self.models()
        project = (base.ROOT/'rust/src/project.rs').read_text()
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            p = root/'rust/src/project.rs'
            p.parent.mkdir(parents=True)
            for old, new in [(None, None),
                             ('boundary.verify(command, retry)?;', 'let _ = boundary.verify(command, retry);'),
                             ('let mut retry = false;', 'let mut retry = true;'),
                             ('let output = command.output()?;', 'command.arg("-file"); let output = command.output()?;')]:
                p.write_text(project if old is None else project.replace(old,new))
                script.write_text('import ThorHandoffInstalled\n'+directory_driver(root))
                if old is None:
                    run(str(script))
                else:
                    with self.assertRaisesRegex(RuntimeError,'(?s)decide.*is false'):
                        run(str(script))
            for changed in (project+project, project.replace('mod scalar_directory;', ''),
                            project.replace('let check = scalar_directory::prepare(self)?;', 'let check = None;')):
                p.write_text(changed)
                with self.assertRaisesRegex(ValueError, 'expected one scalar directory'):
                    directory_driver(root)

    def test_general_scalar_parser(self):
        run, _ = self.models()
        run('tests/translation_family_parser.lean')

    def test_native_scalar_syntax_packets(self):
        """Compare actual Odin rows, feature order and source details to the independent spec."""
        from tests.test_translation_parser import packet_literal
        from tests.test_translation_frames import seq, span
        run, script = self.models()
        checks = ['import ThorFamilyFrontend', 'open ThorScalar',
                  'set_option maxRecDepth 64000', 'set_option maxHeartbeats 50000000']
        with tempfile.TemporaryDirectory() as td:
            parser = Path(td)/('parser'+EXE_SUFFIX)
            source = Path(td)/'pilot.thor'
            subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'build', base.ROOT/'frontend',
                            '-custom-attribute:synchronizes', '-out:'+str(parser)],
                           cwd=base.ROOT, check=True, timeout=180)
            for lib in (False, True):
                package = 'table' if lib else 'main'
                for n, symbol, arg in [(1,'f','type_of'), (2,'unreachable','set'),
                                       (3,'bool','f'), (7,'string','x_1')]:
                    text = 'package '+package+'\n'+('@(export)\n' if lib else '')
                    text += f'{symbol} :: fn({arg}: int) -> int {{\n'
                    prev = arg
                    steps = []
                    for i in range(n):
                        name = 'type_of' if i == 1 else f'f_{i}'
                        op = '+-*'[i%3]
                        num = ('0','999999999','12')[i%3]
                        text += f'    {name} :> {num} {op} {prev}\n'
                        prev = name
                        steps.append(f'⟨ascii "{name}",ascii "{num}",{ord(op)}⟩')
                    text += '    '+prev+'\n}\n'+('' if lib else 'main :: proc() {}\n')
                    source.write_bytes(text.encode())
                    p = json.loads(subprocess.check_output([parser,source], timeout=60))
                    self.assertFalse(p['diagnostics'])
                    mode = str(lib).lower()
                    var = f'f{mode}{n}'
                    details = ','.join(seq(map(span,p[k])) for k in ('comments','do_tokens','immutables'))
                    for k in ('scoped','auto_parameters','mut_parameters','ro_parameters'):
                        self.assertFalse(p[k])
                    checks.extend([
                        f'def {var} : File := ⟨ascii "{package}",ascii "{symbol}",ascii "{arg}",{seq(steps)}⟩',
                        f'#guard admissible {mode} {var}',
                        f'#guard text .thor {mode} {var} == ascii {json.dumps(text)}',
                        f'#guard decide (ThorFamilyReader.syntaxData {mode} {var} = '
                        f'({packet_literal(p)},⟨{details},[],[],[],[]⟩))',
                    ])
            script.write_text('\n'.join(checks)+'\n')
            run(str(script))

    def test_general_scalar_resolution(self):
        run, _ = self.models()
        run('tests/translation_family_resolution.lean')

    def test_general_scalar_graph(self):
        run, _ = self.models()
        run('tests/translation_family_graph.lean')

    def test_general_scalar_coherence(self):
        run, _ = self.models()
        run('tests/translation_family_coherence.lean')

    def binding_project(self, root):
        """Use one cache for the whole test, including successive rewrites."""
        subprocess.run(['cargo', 'build', '--quiet', '--locked', '--release', '--offline',
                        '--manifest-path', base.ROOT/'rust/Cargo.toml', '--example', 'frontend_observer'],
                       cwd=base.ROOT, check=True, timeout=600)
        observer = base.rust_binary('frontend_observer', example=True)
        app = root/'input'
        app.mkdir()
        source, dump, request = app/'pilot.thor', root/'packet.json', root/'project.json'
        request.write_text(json.dumps([str(root), str(app), str(root/'cache'),
                                       ['-target:darwin_arm64'], {}]))
        return observer, source, dump, request

    def binding_table(self, paths, parser, text):
        from tests.test_translation_syntax import parse
        observer, source, dump, _ = paths
        source.write_bytes(text.encode())
        os.utime(source, (1750000000, 1750000000))
        packet = parse(parser, text.encode())
        self.assertFalse(packet['diagnostics'])
        dump.write_text(json.dumps(packet))
        table = json.loads(subprocess.check_output(
            [observer, '--table', source, dump], timeout=60))
        self.assertEqual(len(table), len(packet['nodes']))
        return [(i, frames, hit) for i, (kind, frames, hit, *_) in enumerate(table)
                if kind in {'Ident', 'PolyType', 'Selector'}]

    def check_binding_project(self, paths, text, actual):
        observer, _, _, request = paths
        runs = json.loads(subprocess.check_output(
            [observer, '--unified', request], timeout=90))
        self.assertEqual(len(runs), 2)
        self.assertEqual(runs[0], runs[1])
        listing, (cold, warm), (packets, answers) = runs[0]
        self.assertEqual(listing, [['input/pilot.thor', True]])
        self.assertEqual(cold, warm)
        self.assertEqual(packets[0][0], text)
        self.assertFalse(packets[0][1]['diagnostics'])
        sites = [[[0, i], [0, *hit] if hit else None] for i, _, hit in actual]
        self.assertEqual(answers, sites + sites[::-1] + sites[::2])
        return listing, cold

    def test_native_project_path_identity(self):
        """The observer and loader must agree on the source root through path aliases."""
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()/'work'
            root.mkdir()
            observer, source, _, request = self.binding_project(root)
            source.write_text(pair()[0])

            def observe(base_path):
                data = json.loads(request.read_text())
                data[0:2] = str(base_path), str(base_path/'input')
                request.write_text(json.dumps(data))
                return json.loads(subprocess.check_output([observer, '--unified', request], timeout=90))

            original = observe(root)
            self.assertEqual(original[0], original[1])
            self.assertEqual(original[0][0], [['input/pilot.thor', True]])
            through_parent = observe(root/'input'/'..')
            self.assertEqual(through_parent, original)
            if os.name == 'posix':
                alias = root.parent/'link'
                alias.symlink_to(root, target_is_directory=True)
                through_link = observe(alias)
                self.assertEqual(through_link, original)

    def test_native_scalar_binding_targets(self):
        """Compare the file table and cold/reloaded projects to the proved specification."""
        from tests.test_translation_syntax import build_parser
        run, script = self.models()
        from tests.test_translation_composed import report
        checks = ['import ThorFamilyReport', 'open ThorScalar ThorFamilyTargets',
                  'set_option maxRecDepth 24000', 'set_option maxHeartbeats 12000000']
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()
            paths = self.binding_project(root)
            reference = {}
            for mode, flags in enumerate(MODES):
                parser = build_parser(root, flags)
                for lib in (False, True):
                    # Vary the role of the attribute spelling and of the name
                    # potentially shadowing the generated type_of guard.
                    for count, pkg, symbol, arg, first in [
                            (1, 'export', 'export', 'set', 'type_of'),
                            (2, 'type_of', 'f', 'export', 'F'),
                            (3, 'calc', 'type_of', 'x', 'export'),
                            (4, 'data', 'string', 'type_of', 'len'),
                            (7, 'rawptr', 'bool', 'a', 'A'),
                            (32, 'test', 'unreachable', 'x0', 'x00'),
                            (129, 'test', 'scale', 'a0', 'total')]:
                        package = pkg if lib else 'main'
                        text = 'package '+package+'\n'+('@(export)\n' if lib else '')
                        text += f'{symbol} :: fn({arg}: int) -> int {{\n'
                        prev, steps = arg, []
                        for i in range(count):
                            name = first if not i else 'v_'+str(i)
                            op = '+-*'[i%3]
                            text += f'    {name} :> {i} {op} {prev}\n'
                            steps.append(f'⟨ascii "{name}",ascii "{i}",{ord(op)}⟩')
                            prev = name
                        text += '    '+prev+'\n}\n'+('' if lib else 'main :: proc() {}\n')
                        actual = self.binding_table(paths, parser, text)
                        self.assertEqual(len(actual), 2*count+6)
                        o = 5 if lib else 3
                        for i, frames, _ in actual:
                            if o < i < o+9:
                                expected = [o+1,o,0]
                            elif o+9 < i <= o+11+5*count:
                                expected = [o+9,o,0]
                            else:
                                expected = [0]
                            self.assertEqual(frames, expected, (lib,count,i))

                        if mode == 0:
                            observed = self.check_binding_project(paths, text, actual)
                            name = f'sample{int(lib)}_{count}'
                            label = str(lib).lower()
                            expr = ','.join(steps)
                            pairs = ','.join(f'({i},some ({h[0]},{h[1]}))' if h else f'({i},none)'
                                             for i,_,h in actual)
                            checks.extend([
                                f'def {name} : File := ⟨ascii "{package}",ascii "{symbol}",'
                                f'ascii "{arg}",[{expr}]⟩',
                                f'#guard admissible {label} {name}',
                                f'#guard text .thor {label} {name} == ascii {json.dumps(text)}',
                                f'#guard expected {label} {name} == [{pairs}]',
                                f'#guard ThorFamilyReport.expected {label} {name} == {report(observed)}',
                            ])
                            reference[lib,count] = actual
                        else:
                            self.assertEqual(actual, reference[lib,count])
            script.write_text('\n'.join(checks)+'\n')
            run(str(script))

    def test_native_scalar_binding_rewrites(self):
        """Change one operand at constant file size and mtime in a reused project."""
        from tests.test_translation_syntax import build_parser
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()
            paths = self.binding_project(root)
            parser = build_parser(root)
            for lib in (False, True):
                o = 5 if lib else 3
                text = ('package type_of\n@(export)\n' if lib else 'package main\n')
                text += 'export :: fn(x: int) -> int {\n    X :> 0 + x\n    Y :> 9 - X\n    Y\n}\n'
                if not lib:
                    text += 'main :: proc() {}\n'
                original = self.binding_table(paths, parser, text)
                self.check_binding_project(paths, text, original)
                for row, old, new, target in [
                        (14, '+ x', '+ X', None), (14, '+ x', '+ Y', None),
                        (19, '- X', '- Y', None), (19, '- X', '- x', [o+3,o+4]),
                        (21, '    Y\n', '    X\n', [o+10,o+11])]:
                    with self.subTest(lib=lib, row=row, replacement=new):
                        edited = text.replace(old, new)
                        expected = [(n, frames, target if n == o+row else hit)
                                    for n, frames, hit in original]
                        self.assertNotEqual(expected, original)
                        actual = self.binding_table(paths, parser, edited)
                        self.assertEqual(actual, expected)
                        self.check_binding_project(paths, edited, actual)

    def test_native_scalar_graph_rewrites(self):
        """Change an operator or move a slot without changing the source length or mtime."""
        from tests.test_translation_composed import report
        from tests.test_translation_unified import literal, seq, trace
        run, script = self.models()
        checks = ['import ThorFamilyCoherence', 'open ThorScalar ThorFrontUnified',
                  'set_option maxRecDepth 32000', 'set_option maxHeartbeats 30000000']
        with tempfile.TemporaryDirectory() as scratch:
            observer, source, _, request = self.binding_project(Path(scratch).resolve())
            for lib in (False, True):
                pkg = 'stage' if lib else 'main'
                label = str(lib).lower()
                previous = None
                for index, (arg, local, op) in enumerate([
                        ('x','XX','+'), ('x','XX','*'), ('xx','X','*'),
                        ('xx','X','-'), ('x','XX','+')]):
                    steps = [(local,'999999999',op), ('type_of','0','-')]
                    text, _ = pair(steps, 'export', arg, pkg)
                    source.write_bytes(text.encode())
                    os.utime(source, (1750000000, 1750000000))
                    runs = json.loads(subprocess.check_output(
                        [observer, '--unified', request], timeout=90))
                    self.assertEqual(len(runs), 2)
                    self.assertEqual(runs[0], runs[1])
                    listing, (cold, warm), (packets, answers) = runs[0]
                    self.assertEqual(cold, warm)
                    self.assertEqual(packets[0][0], text)
                    self.assertFalse(packets[0][1]['diagnostics'])
                    self.assertEqual(len(cold), 1 if lib else 2)
                    if previous is not None:
                        self.assertEqual(len(previous[0]), len(text))
                        self.assertNotEqual(previous[1], cold)
                    previous = text, cold
                    name = f'changed{int(lib)}_{index}'
                    checks.extend([
                        f'def {name} : File := ⟨ascii "{pkg}",ascii "export",ascii "{arg}",'
                        f'[⟨ascii "{local}",ascii "999999999",{ord(op)}⟩,⟨ascii "type_of",ascii "0",45⟩]⟩',
                        f'#guard admissible {label} {name}',
                        f'#guard text .thor {label} {name} == ascii {json.dumps(text)}',
                        f'def r{name} : ThorFrontCompose.Report := {report((listing, cold))}',
                        f'def native{name} : Run := ⟨r{name},r{name},'
                        f'⟨{seq(map(literal, packets))},{trace(answers)}⟩⟩',
                        f'#guard decide (ThorFamilyCoherence.run {label} {name} = native{name})',
                        f'#guard accepts (ThorFamilyCatalog.image {label} {name}) "input" [] '
                        f'native{name} native{name}',
                    ])
            script.write_text('\n'.join(checks)+'\n')
            run(str(script))

    def test_general_scalar_mandatory_review(self):
        run, _ = self.models()
        run('tests/translation_family_mandatory.lean')

    def test_general_scalar_full_translation(self):
        run, _ = self.models()
        run('tests/translation_family_full.lean')

    def test_typed_scalar_packet(self):
        run, _ = self.models()
        run('tests/translation_family.lean')

    def test_shared_package_and_mutations(self):
        run, _ = self.models()
        run('tests/translation_shared.lean')

    @unittest.skipUnless(os.name == 'posix', 'uses a POSIX Odin observer')
    def test_shared_files_at_odin_handoff(self):
        native_replays(self, *self.models())

    def test_program_and_rejected_plan_mutations(self):
        run, script = self.models()
        answer = run('tests/translation_driver.lean')
        self.assertEqual(answer.strip(), 'checked')
        route = (base.ROOT/'rust/src/driver_plan.rs').read_text()
        for before, after in [
            ('"build" => Some(Route::Native)', '"build" => Some(Route::Transpile)'),
            ('"ast" => Some(Route::Ast)', '"ast" => Some(Route::Native)'),
            ('"publish" => Some(Route::Publish)', '"publish" => Some(Route::Native)'),
            ('"--fn-safety"', '"--fn-safety-mode"'), ('"-target:?"', '"-target"'),
        ]:
            self.assertEqual(route.count(before), 1)
            (script.parent/'wrong.rs').write_text(route.replace(before, after))
            script.write_text('import ThorJoinPlan\nset_option maxRecDepth 10000\n'
                              'set_option maxHeartbeats 1000000\n'
                              'example : (include_str "wrong.rs").toList = '
                              'ThorJoinPlan.rust.toList := by decide +kernel\n')
            with self.assertRaisesRegex(RuntimeError, '(?s)decide.*is false'):
                run(str(script))

    def test_production_table_agrees_with_help_and_options(self):
        commands = json.loads((base.ROOT/'cli/help.json').read_bytes())['commands']
        routes = {c['name']: {'ast':'Ast', 'transpile':'Transpile', 'publish':'Publish'}.get(
            c['name'], 'Native') if c['source'] else '-' for c in commands}
        # These are separate-operand forms actually consumed by the command
        # parser. Other options are switches or require a joined spelling.
        operands = ('output-dir cache-dir odin diagnostic-format overlay run-timeout comptime '
                    'fn-safety track-allocations app-name app-id app-version app-icon app-type '
                    'app-resource app-library publish-dir').split()
        routes.update(('--'+k, 'value') for k in operands)
        routes.update((k, 'query') for k in ('-target:?', '-microarch:?', '-target-features:?'))
        routes.update((k, '-') for k in ('Build', 'compile', '--version', '--help', '--', '-h',
                                         '--source-maps', '--apply', '--fn-safety=strict',
                                         '-target:linux_amd64', '--output-dir=', '--native-policy-only'))
        with tempfile.TemporaryDirectory() as td:
            source = Path(td)/'main.rs'
            binary = source.with_suffix(EXE_SUFFIX)
            source.write_text((base.ROOT/'rust/src/driver_plan.rs').read_text()+'''
fn main() {
    for word in std::env::args().skip(1) {
        if let Some(route) = route(&word) { println!("{:?}", route) }
        else if takes_value(&word) { println!("value") }
        else if query(&word) { println!("query") }
        else { println!("-") }
    }
}
''')
            subprocess.run(['rustc','--edition=2021',source,'-o',binary], check=True,timeout=90)
            result = subprocess.run([binary,*routes], capture_output=True, text=True,
                                    check=True, timeout=20)
            self.assertEqual(result.stdout.splitlines(),list(routes.values()))


class Ordinary(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.app = self.root/'sample'
        self.app.mkdir()
        self.src = self.app/'pilot.thor'
        self.src.write_bytes(pair()[0].encode())
        self.out = self.app/'.thor-rust-build'
        self.generated = self.out/'sample/pilot.odin'
        self.launcher = base.RUST if os.name == 'nt' else base.ROOT/'thor'

    def invoke(self,*args,ok=True):
        result = subprocess.run([self.launcher,*args], cwd=self.app, text=True,
                                capture_output=True, timeout=150)
        self.assertEqual(result.returncode == 0,ok,(args,result.stdout,result.stderr))
        return result

    def test_checked_handoff_compares_actual_disk_and_arguments(self):
        # Run the actual Rust verifier against a real output directory. The
        # harness supplies just the fields it reads and never spawns Odin.
        import shutil
        src = base.ROOT/'rust/src'
        driver = self.root/'handoff.rs'
        driver.write_text(
            '#[path = '+json.dumps(str(src/'scalar.rs'))+'] mod scalar;\n'
            '#[path = '+json.dumps(str(src/'scalar_directory.rs'))+'] mod guard;\n'+r'''
use std::{fs, path::PathBuf, process::Command};
type Result<T> = std::result::Result<T,Error>;
#[derive(Debug)]
struct Error(String);
impl Error { fn new(s:String) -> Self { Self(s) } }
impl From<std::io::Error> for Error { fn from(e:std::io::Error) -> Self { Self(e.to_string()) } }
mod profile { pub fn count(_: &str, _: u64) {} }
mod platform_io { pub use std::fs::read; }
fn sha256(_: &[u8]) -> String { "0123456789ab".into() }
#[derive(Default)]
struct Options {
    command: String, entry: PathBuf, root: PathBuf, flags: Vec<String>,
    odin_compatible: bool, native_policy_probe: bool, native_policy_only: bool, maps: bool,
    editor_info: bool, vet: Option<()>, raw_diagnostics: bool, output: Option<()>, overlays: Vec<()>,
}
struct Memory;
impl Memory { fn enabled(&self) -> bool { false } }
struct Frontend { odin: PathBuf }
#[derive(Clone)]
struct Source { path: PathBuf, raw: String, thor: bool, excluded: bool, shared_native: bool }
struct Project { options: Options, memory: Memory, file_entry: bool, native_override: Option<()>,
                 sources: Vec<Source>, frontend: Frontend, backend_runtime: PathBuf,
                 native_environment: std::collections::BTreeMap<String,PathBuf> }
fn main() -> Result<()> {
    let cwd = std::env::current_dir()?;
    let path = cwd.join("pilot.thor");
    let raw = fs::read_to_string(&path)?;
    let s = Source { path, raw, thor:true, excluded:false, shared_native:false };
    let mut p = Project {
        options: Options { command:"build".into(), entry:cwd.clone(), ..Default::default() },
        memory:Memory, file_entry:false, native_override:None, frontend:Frontend { odin:"odin".into() },
        sources:vec![s.clone(), Source { shared_native:true,..s.clone() }], backend_runtime:"sdk".into(),
        native_environment:Default::default(),
    };
    let check = guard::prepare(&p)?.unwrap();
    p.sources[0].raw.push(' ');
    if guard::prepare(&p).is_ok() { panic!("stale AST") }
    p.sources[0] = s.clone();
    p.sources.push(s.clone());
    if guard::prepare(&p).is_ok() { panic!("duplicate project input") }
    p.sources.pop();
    let dir = cwd.join(".thor-rust-build/sample");
    fs::create_dir_all(&dir)?;
    let file = dir.join("pilot.odin");
    let binary = cwd.join(format!("sample{}",std::env::consts::EXE_SUFFIX));
    let mut cmd = Command::new("odin");
    cmd.arg("build").arg(&dir).arg(format!("-collection:__thor_project={}",dir.display()))
        .args(["-collection:__thor_runtime=sdk","-collection:thor=sdk","-json-errors"])
        .arg(format!("-out:{}",binary.display())).arg("-max-error-count:10000");
    if check.verify(&cmd,false).is_ok() { panic!("missing file") }
    let bytes = scalar::handoff::directory_expected(s.raw.as_bytes(),false,"0123456789ab").unwrap();
    fs::write(&file,&bytes)?;
    check.verify(&cmd,false)?;
    for marker in ["type_of(", "4 * x", "return result", "pure_validate_", "base:intrinsics"] {
        let mut changed = bytes.clone();
        let i = changed.windows(marker.len()).position(|w|w == marker.as_bytes()).unwrap();
        changed[i] ^= 1;
        fs::write(&file,changed)?;
        if check.verify(&cmd,false).is_ok() { panic!("accepted edit at {marker}") }
    }
    fs::write(&file, &bytes)?;
    fs::write(dir.join("other.odin"),"package main")?;
    if check.verify(&cmd,false).is_ok() { panic!("extra output") }
    fs::remove_file(dir.join("other.odin"))?;
    // Ignore inherited variables. Only an explicitly configured SDK
    // mirror may be added, including on a serial retry.
    let make = || {
        let mut alternate = Command::new("odin");
        alternate.args(cmd.get_args());
        alternate
    };
    let mut alternate = make();
    alternate.env("ODIN_ROOT","sdk-mirror");
    if check.verify(&alternate,false).is_ok() { panic!("unconfigured mirror") }
    p.native_environment.insert("ODIN_ROOT".into(), "sdk-mirror".into());
    let mirrored = guard::prepare(&p)?.unwrap();
    mirrored.verify(&alternate,false)?;
    if mirrored.verify(&cmd,false).is_ok() { panic!("missing mirror") }
    alternate.env("ODIN_ROOT","other");
    if mirrored.verify(&alternate,false).is_ok() { panic!("changed mirror") }
    alternate.env_remove("ODIN_ROOT");
    if check.verify(&alternate,false).is_ok() { panic!("environment removal") }
    alternate.env("ODIN_ROOT","sdk-mirror").arg("-thread-count:1");
    mirrored.verify(&alternate,true)?;
    alternate.env("EXTRA","1");
    if mirrored.verify(&alternate,true).is_ok() { panic!("unexpected retry environment") }
    let mut relocated = make();
    relocated.current_dir(&dir);
    if check.verify(&relocated,false).is_ok() { panic!("changed working directory") }
    let mut other = Command::new("different-odin");
    other.args(cmd.get_args());
    if check.verify(&other,false).is_ok() { panic!("changed compiler") }
    p.native_environment.clear();
    cmd.arg("-thread-count:1");
    if check.verify(&cmd,false).is_ok() { panic!("unexpected retry") }
    check.verify(&cmd,true)?;
    cmd.arg("-file");
    if check.verify(&cmd,true).is_ok() { panic!("changed mode") }
    let other = cwd.join("other.thor");
    fs::write(&other,"package main")?;
    let multi = guard::prepare(&p)?;
    if multi.is_some() { panic!("claimed a multi-file program") }
    fs::remove_file(other)?;
    fs::write(&s.path,format!("{}\n",s.raw))?;
    let outside = guard::prepare(&p)?;
    if outside.is_some() { panic!("claimed noncanonical input") }
    Ok(())
}
''')
        for flags in ([], ['-O','-C','debug-assertions=off']):
            runner = self.root/('runner'+EXE_SUFFIX)
            subprocess.run(['rustc', '--edition=2021','-Adead_code', *flags, driver, '-o', runner],
                           check=True,timeout=90)
            self.src.write_bytes(pair()[0].encode())
            subprocess.run([runner], cwd=self.app,check=True,timeout=30)
            shutil.rmtree(self.out)

    def test_directory_check_size_limit_and_scope(self):
        profile = self.root/'profile.json'
        for n in (65535,65536,65537,65536):
            name = 'f'*(n-len(pair(symbol='f')[0])+1)
            self.src.write_bytes(pair(symbol=name)[0].encode())
            self.assertEqual(self.src.stat().st_size,n)
            os.utime(self.src, ns=(1700000000000000000,)*2)
            proc = subprocess.run([self.launcher,'build','.'], cwd=self.app, text=True,
                                  env=dict(os.environ,THOR_PROFILE=str(profile)),
                                  capture_output=True,timeout=150)
            self.assertEqual(proc.returncode,0,proc.stderr)
            counters = json.loads(profile.read_bytes())['counters']
            self.assertEqual(counters.get('verify.scalar_directories',0), int(n <= 65536))
            self.assertIn(name+' :: proc(', self.generated.read_text())
        extra = self.generated.with_name('extra.odin')
        extra.write_bytes(b'package main\n')
        bad = self.invoke('build','.',ok=False)
        self.assertIn('Unexpected Odin source', bad.stderr)
        self.assertEqual(extra.read_bytes(),b'package main\n')
        extra.unlink()
        self.invoke('build','.')

    def test_shadowed_builtins_remain_callable_across_packages(self):
        package = self.root/'calc'
        package.mkdir()
        names = ('bool','string','rawptr','any','unreachable','type_of')
        declarations = ''.join(
            '@(export)\n'+name+' :: fn(a: int) -> int {\n'
            '    b :> 9 - a\n    c :> 12 * b\n    c\n}\n' for name in names)
        (package/'pilot.thor').write_text('package calc\n'+declarations)
        calls = ''.join(f'    fmt.println(calc.{name}(-1))\n' for name in names)
        self.src.write_text('package main\nimport "../calc"\nimport "core:fmt"\n'
                            'main :: proc() {\n'+calls+'}\n')
        for flags in MODES:
            with self.subTest(flags=flags):
                self.invoke('build','.',*flags)
                result = subprocess.run([self.app/('sample'+EXE_SUFFIX)], cwd=self.app,
                                        text=True, capture_output=True, check=True, timeout=20)
                self.assertEqual(result.stdout.splitlines(), ['120']*len(names))

    def test_direct_and_shared_compute_same_values(self):
        # No flags on the first builds. Compile an unchanged copy of the
        # published Odin in another package with a separate observing file.
        check = self.root/'observe'
        check.mkdir()
        (check/'observe.odin').write_text('''package main
import "base:runtime"
import "core:fmt"
@(init)
sample :: proc "contextless" () {
    context = runtime.default_context()
    fmt.println(quad(-2), quad(0), quad(7))
}
''')
        for flags in MODES:
            for steps, expected in [([('result','4','*')],'-8 0 28'),
                                    ([('a','5','-'),('b','7','*'),('c','8','+')],'57 43 -6')]:
                src, target = pair(steps)
                self.src.write_bytes(src.encode())
                for entry in [self.src.name,'.']:
                    with self.subTest(flags=flags,steps=steps,entry=entry):
                        self.invoke('build',entry,*flags)
                        raw = self.generated.read_bytes()
                        if entry == '.':
                            self.assertIn(b'_pure_validate_',raw)
                        else:
                            self.assertEqual(raw,target.encode())
                        manifest = json.loads((self.generated.parent/'thor-manifest.json').read_bytes())
                        collections = [s for s in manifest['odin_flags'] if s.startswith('-collection:')]
                        (check/'pilot.odin').write_bytes(raw)
                        run = subprocess.run([os.environ.get('THOR_ODIN','odin'),'run','.',
                                              *collections,*flags],cwd=check,capture_output=True,
                                             text=True,timeout=90)
                        self.assertEqual(run.returncode,0,run.stderr)
                        self.assertEqual(run.stdout.strip(),expected)

    def test_single_file_siblings_and_directory_guard(self):
        self.invoke('build',self.src.name)
        extra = self.generated.with_name('unrelated.odin')
        original = b'package main\nthis should never be compiled\n'
        extra.write_bytes(original)
        for flags in MODES:
            self.generated.write_bytes(b'package wrong\n')
            self.invoke('build',self.src.name,*flags)
            self.assertEqual(self.generated.read_bytes(),pair()[1].encode())
            self.invoke('build',self.src.name,'--source-maps',*flags)
            self.assertIn(b'_pure_validate_',self.generated.read_bytes())
            rejected = self.invoke('build','.',*flags,ok=False)
            self.assertIn('Unexpected Odin source',rejected.stderr)
            self.assertEqual(extra.read_bytes(),original)
        extra.unlink()
        self.invoke('build','.')

    def test_separate_options_and_joined_options_before_source(self):
        for key,value in [('fn-safety','strict'),('comptime','normal'),('diagnostic-format','json'),
                          ('cache-dir',str(self.root/'cache ü'))]:
            for opt in [('--'+key,value),('--'+key+'='+value,)]:
                with self.subTest(option=opt):
                    self.invoke('check',*opt,self.src.name)
                    self.assertTrue(self.generated.is_file())
                    self.generated.unlink()
        for arg in ['--version','-help','--help','--diagnostic-format=json','--app-name=demo',
                    '--odin=not-a-tool','ünicode path']:
            out = self.app/arg
            for opt in [('--output-dir',arg),('--output-dir='+arg,)]:
                with self.subTest(option=opt):
                    self.invoke('build',*opt,self.src.name)
                    generated = out/'sample/pilot.odin'
                    self.assertEqual(generated.read_bytes(),pair()[1].encode())
                    generated.unlink()
        self.invoke('build','--output-dir=--',self.src.name)
        self.assertTrue((self.app/'--/sample/pilot.odin').is_file())
        for key in ['--comptime','--fn-safety','--diagnostic-format']:
            failed = self.invoke('check',key,'--version',self.src.name,ok=False)
            self.assertEqual(failed.returncode,2)
            self.assertNotIn('Thor 0.',failed.stdout)

    def test_runtime_tail_and_literal_diagnostics(self):
        self.src.write_text('package main\nimport "core:os"\nimport "core:fmt"\n'
                            'main :: proc(){ for a in os.args[1:] { fmt.println(a) } }\n')
        tail = ['--version','-help','--output-dir=second','--fn-safety','strict','--','a b']
        run = self.invoke('run',self.src.name,'--',*tail)
        self.assertEqual(run.stdout.splitlines(),tail)
        self.src.write_text('package main\nmain :: proc() { unresolved() }\n')
        normal = self.invoke('run',self.src.name,ok=False)
        self.assertIn('unresolved',normal.stderr)
        for literal in ('-terse-errors','-error-pos-style:unix','-json-errors','--diagnostic-format=json'):
            if ':' not in literal or os.name != 'nt':
                out = self.invoke('run',self.src.name,'--cache-dir',literal,ok=False)
                self.assertEqual(out.stderr,normal.stderr)
            out = self.invoke('run',self.src.name,'--',literal,ok=False)
            self.assertEqual(out.stderr,normal.stderr)

    def test_early_exits_never_publish(self):
        for args in [(),('help','build'),('version',),('--capabilities',),
                     ('build','--version'),('build','-target:?'),('ast',self.src.name),
                     ('ast',self.src.name,'--record-inputs')]:
            with self.subTest(args=args):
                info = self.invoke(*args)
                self.assertTrue(info.stdout or info.stderr)
                self.assertFalse(self.generated.exists())
        for args in [('build','--certificate'),('check','--record-inputs'),
                     ('run','--native-policy-only'),('build','--fn-safety','--'),
                     ('unknown',),('build','missing.thor'),('check','--','--version')]:
            with self.subTest(args=args):
                self.invoke(*args,ok=False)
                self.assertFalse(self.generated.exists())

    def test_shared_import_is_still_a_directory(self):
        dep = self.app/'other'
        dep.mkdir()
        (dep/'lib.thor').write_text('package other\nVALUE :: 28\n')
        self.src.write_text('package main\nimport "other"\nimport "core:fmt"\n'
                            'main :: proc(){ fmt.println(other.VALUE) }\n')
        good = self.invoke('run',self.src.name)
        self.assertEqual(good.stdout.strip(),'28')
        output, = self.out.rglob('lib.odin')
        extra = output.with_name('leftover.odin')
        extra.write_text('package other\n')
        bad = self.invoke('run',self.src.name,ok=False)
        self.assertIn('Unexpected Odin source',bad.stderr)
        self.assertIn('leftover.odin',bad.stderr)
        self.assertTrue(extra.exists())
        extra.unlink()
        recovered = self.invoke('run',self.src.name)
        self.assertEqual(recovered.stdout.strip(),'28')

    def test_fallback_never_reuses_last_success(self):
        for flags in MODES:
            self.src.write_bytes(pair()[0].encode())
            self.invoke('build',self.src.name,*flags)
            # Decline the scalar shape with a trailing comment, then
            # require an ordinary frontend diagnostic on the next change.
            self.src.write_text(pair()[0]+'// shared\n')
            self.invoke('build',self.src.name,*flags)
            self.assertIn('_pure_validate_',self.generated.read_text())
            self.src.write_text(pair()[0].replace('4 * x','4 * missing_value'))
            bad = self.invoke('build',self.src.name,*flags,ok=False)
            self.assertIn('missing_value',bad.stderr)
            self.assertIn('pilot.thor',bad.stderr)
            self.assertNotIn('Thor 0.',bad.stdout)

    def test_companion_edits_are_rechecked(self):
        self.src.write_text('package main;\nimport "core:fmt"\nmain :: proc(){\n'
                            '    x := 17\n    fmt.println(x);\n}\n')
        before = self.invoke('run','.')
        self.assertEqual(before.stdout.strip(),'17')
        self.invoke('strip-semicolon','.')
        self.assertNotIn(';',self.src.read_text())
        self.invoke('vet','--apply','.')
        self.assertIn('x :> 17',self.src.read_text())
        edited = self.src.read_text().replace('fmt.println(x)','x = 43\n    fmt.println(x)')
        self.src.write_text(edited)
        rejected = self.invoke('run','.',ok=False)
        self.assertIn('pilot.thor',rejected.stderr)
        self.assertIn('immutable',rejected.stderr.lower())
        self.assertNotIn('43',rejected.stdout)
        self.src.write_text(edited.replace('x = 43','').replace('17','24'))
        after = self.invoke('run','.')
        self.assertEqual(after.stdout.strip(),'24')

    def test_migrated_source_replaces_previous_observations(self):
        original = self.root/'example'
        original.mkdir()
        native = original/'main.odin'
        program = 'package main\nimport "core:fmt"\nmain :: proc(){ fmt.println(43) }\n'
        native.write_text(program)
        dest = self.root/'copy'
        self.invoke('migrate',original,'--output-dir',dest)
        migrated, = dest.rglob('main.thor')
        first = self.invoke('run',migrated.parent)
        self.assertEqual(first.stdout.strip(),'43')
        changed = migrated.read_text().replace('43','27')
        migrated.write_text(changed)
        second = self.invoke('run',migrated.parent)
        self.assertEqual(second.stdout.strip(),'27')
        self.assertEqual(native.read_text(),program)
