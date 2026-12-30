"""Kernel-checked package operands. Supply file bytes, never a producer AST."""
from dataclasses import dataclass, field
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from .translation_input import byte_literal
    from .translation_artifacts import PROFILES, command_flags, resource_inputs
    from .translation_lex import scan_source
    from .translation_interfaces import manifest, service_manifest
    from .translation_project import Snapshot
    from .translation_structure import Target
    from .translation_sites import match, require
else:
    from translation_input import byte_literal
    from translation_artifacts import PROFILES, command_flags, resource_inputs
    from translation_lex import scan_source
    from translation_interfaces import manifest, service_manifest
    from translation_project import Snapshot
    from translation_structure import Target
    from translation_sites import match, require


# Closed runtime imports have no descendant source directory. Bind their
# interfaces just like the generated helper imports before accepting replay.
RUNTIME_IMPORTS = ('thor:pure', 'thor:workers', 'thor:big', 'core:fmt')


def children(path, raw):
    tokens = [t for t in scan_source(raw, thor=path.suffix == '.thor') if not t.trivia]
    for i, t in enumerate(tokens):
        if t.text != 'import':
            continue
        string = next((x for x in tokens[i+1:i+3] if x.kind == 'string'), None)
        if string is not None and string.text[1:-1] in RUNTIME_IMPORTS:
            continue
        require(string is not None and re.fullmatch(r'"[A-Za-z0-9_.\-/]+"', string.text),
                f'expected a local package at {path} byte {t.start}')
        parts = string.text[1:-1].split('/')
        require(all(p not in ('', '.', '..') for p in parts), 'expected a descendant package')
        yield path.parent.joinpath(*parts)


@dataclass
class Package:
    root: Path
    snapshot: Snapshot = field(default_factory=Snapshot)
    source: dict = field(default_factory=dict)
    active: dict = field(default_factory=dict)
    assets: dict = field(default_factory=dict)
    output: dict = field(default_factory=dict)
    destinations: dict = field(default_factory=dict)

    def read(self):
        self.target = Target.host(self.root)
        self.home = Path(os.environ.get('THOR_ROOT', Path(__file__).resolve().parents[1])).resolve()
        self.libraries = ('base:intrinsics', 'base:builtin', '__thor_runtime:sequence',
                          '__thor_runtime:numeric', '__thor_runtime:pure', '__thor_runtime:scoped',
                          '__thor_runtime:format', '__thor_runtime:comprehension', '__thor_runtime:big',
                          *RUNTIME_IMPORTS)
        self.interfaces = manifest(self.home, self.libraries)['packages']
        todo = [self.root]
        while todo:
            folder = todo.pop()
            if folder in self.snapshot.packages:
                continue
            require(folder.is_dir() and folder.resolve() == folder, f'expected a local package {folder}')
            for path in self.snapshot.package(folder):
                raw = self.snapshot.read(path)
                self.source[path] = raw
                on = self.target.select(path, raw) is None
                self.active[path] = on
                if on:
                    require(raw.isascii() and b'\0' not in raw, 'expected ASCII package inputs')
                    self.assets[path] = resource_inputs(path, raw)
                    todo.extend(children(path, raw))
        self.snapshot.check()

    def bind(self, folder, *, container=None):
        require(folder.is_dir() and folder.resolve() == folder, f'expected an emitted directory {folder}')
        root = container or folder
        paths = {p:folder / p.relative_to(self.root).with_suffix('.odin') for p in self.source}
        expected = set(paths.values())
        match(set(root.rglob('*.odin')) == expected, 'emitted package inventory differs')
        self.snapshot.outputs[root] = expected
        for p, path in paths.items():
            match(path.is_file() and path.resolve() == path, f'expected regular Odin file {path}')
            self.destinations[p] = path.relative_to(folder).as_posix()
            self.output[p] = self.snapshot.read(path)
        self.check()

    def check(self):
        self.snapshot.check()
        current = manifest(self.home, self.libraries)['packages']
        for label in self.libraries:
            if any(b'"' + label.encode() + b'"' in dst for dst in self.output.values()):
                require(self.interfaces[label]['status'] == 'trusted', f'unknown support package {label}')
                match(current[label] == self.interfaces[label], f'changed support package {label}')
        for path, before in self.assets.items():
            match(resource_inputs(path, self.source[path]) == before, f'resource changed during replay: {path}')

    def definitions(self):
        # Every spelling, path and proposed nonce enters as decimal bytes.
        # Never interpolate a file name or source token as Lean syntax.
        declarations = []
        def buf(s):
            return byte_literal(s.encode('ascii') if isinstance(s, str) else s, declarations)
        def seq(rows):
            return '[' + ',\n'.join(rows) + ']'
        def flag(b):
            return str(b).lower()

        fs, out, hints, obs = [], [], [], []
        for path, raw in self.source.items():
            rel = path.relative_to(self.root)
            folder = '' if rel.parent == Path('.') else rel.parent.as_posix()
            fs.append(f'⟨{buf(folder)}, {buf(path.stem)}, {flag(path.suffix == ".odin")}, '
                      f'{buf(raw)}, {flag(self.active[path])}⟩')
            dst = self.output[path]
            out.append(f'⟨{buf(self.destinations[path])}, {buf(dst)}⟩')
            nonce = re.findall(rb'(?m)^import __thor_([0-9a-f]{12})_(?:meta|builtin|sequence|numeric|scoped|format|big|comprehension|import_[0-9]+) "', dst)
            if not nonce:
                nonce = re.findall(rb'(?m)^__thor_([0-9a-f]{12})_switch_[0-9]+_[0-9]+ :: proc ', dst)
            hints.append(buf(nonce[-1] if nonce else b'000000000000'))
            for a in self.assets.get(path, ()):
                obs.append(f'({buf(a["op"])}, {buf((path.parent/a["path"]).as_posix())})')
        target = self.target
        config = (f'def config : Config := ⟨{buf(self.root.as_posix())}, {buf(self.root.name)}, '
                  f'{buf(target.system)}, {buf(target.arch)}⟩\n')
        return (
            'import ThorPackage\nopen ThorPackage\n'
            'set_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n'
            f'{"".join(declarations)}{config}'
            f'def files : List File := {seq(fs)}\n'
            f'def emitted : List Output := {seq(out)}\n'
            f'def proposals : List Hint := {seq(hints)}\n'
            f'def observations : List (ThorInput.Bytes × ThorInput.Bytes) := {seq(obs)}\n'
        )

    def run_assets(self):
        """Bind observed file bytes, distinguishing an empty file from absence."""
        rows = []
        for path, assets in self.assets.items():
            for asset in assets:
                target = path.parent/asset['path']
                observed = asset['observation']
                if observed['kind'] == 'missing':
                    payload = 'none'
                elif asset['op'] == 'exists':
                    # #exists observes presence alone, including directories.
                    payload = 'some []'
                else:
                    require(asset['op'] == 'load' and observed['kind'] == 'file',
                            'compile-time resource requires a literal file')
                    data = target.read_bytes()
                    match(hashlib.sha256(data).hexdigest() == observed['sha256'],
                          'compile-time file changed during replay')
                    payload = 'some ' + str(list(data))
                rows.append(f'({list(target.as_posix().encode())},{payload})')
        return 'def runAssets : ThorReuse.Files := [' + ','.join(rows) + ']\n'

    def replay(self, lean, script, *, evaluation=False, mode='normal', profile='checked', tools=()):
        self.check()
        definitions = self.definitions()
        goal = 'ThorPackage.check config files emitted proposals observations'
        script.write_text(definitions + f'''
#eval IO.println <| match ThorPackage.read config files with
  | none => "outside"
  | some book => if !supported config book then "outside"
    else if {goal} then "accepted" else "different"
''', encoding='utf8')
        result = lean(str(script)).strip()
        production = 'package'
        claim = 'ThorEvaluation.package' if evaluation else 'ThorPackage.package_checked'
        if evaluation:
            definitions = 'import ThorStructured\n' + definitions
            if result == 'outside' and len(self.source) == 1:
                production = 'structured-package'
                claim = 'ThorStructured.package_checked'
                goal = 'ThorStructured.packageCheck config files emitted proposals observations'
                script.write_text(definitions + f"""
#eval IO.println <| match files with
  | [f] => if (ThorStructured.read f.raw (List.replicate 12 48)).isNone then "outside"
    else if {goal} then "accepted" else "different"
  | _ => "outside"
""", encoding='utf8')
                result = lean(str(script)).strip()
                if result == 'outside':
                    if __package__:
                        from .translation_input import OWNERS, call_hints
                    else:
                        from translation_input import OWNERS, call_hints
                    definitions = ('import ThorCallInput\n' + definitions
                                   + call_hints(next(iter(self.output.values()))))
                    production = 'calls-package'
                    claim = 'ThorCallInput.package_checked'
                    goal = ('ThorCallInput.packageCheck config files emitted proposals '
                            'observations runtimeRoot callHints')
                    script.write_text(definitions + f"""
#eval IO.println <| match files with
  | [f] => if !ThorCallInput.supported f.raw then "outside"
    else if {goal} then "accepted" else "different"
  | _ => "outside"
""", encoding='utf8')
                    result = lean(str(script)).strip()
                    for production_name, module, extra in (
                            ('owners-package', 'ThorOwnerInput', ' ownerHints'),
                            ('contracts-package', 'ThorStaticInput', ''),
                            ('services-package', 'ThorServiceInput', '')):
                        if result != 'outside':
                            break
                        definitions = f'import {module}\n' + definitions
                        if extra:
                            definitions += OWNERS
                        production = production_name
                        claim = f'{module}.package_checked'
                        goal = f'{module}.packageCheck config files emitted proposals observations{extra}'
                        script.write_text(definitions + f"""
#eval IO.println <| match files with
  | [f] => if ({module}.derive f.raw).isNone then "outside"
    else if {goal} then "accepted" else "different"
  | _ => "outside"
""", encoding='utf8')
                        result = lean(str(script)).strip()
            if result == 'outside':
                if __package__:
                    from .translation_input import run_context, run_hint
                else:
                    from translation_input import run_context, run_hint
                helper = run_hint(next(iter(self.output.values()), b''))
                definitions = ('import ThorRunPackage\n' + self.definitions() + self.run_assets()
                               + run_context(mode, profile, self.target, tools))
                production = 'comptime-package'
                claim = 'ThorRunPackage.package_checked'
                goal = ('ThorRunPackage.check runEnv config files emitted proposals '
                        f'runAssets observations {helper}')
                script.write_text(definitions + f"""
#eval IO.println <| if !(ThorRunPackage.read config files proposals runAssets observations).any
    (fun p => ThorRunInput.supported runEnv p.entry)
  then "outside" else if {goal} then "accepted" else "different"
""", encoding='utf8')
                result = lean(str(script)).strip()
                match(result != 'different', 'compile-time result, dependency, or package bytes differ')
        require(result != 'outside', 'unsupported package selection, header, binding, procedure or helper shape')
        match(result != 'different', 'package operations, helpers, resource origins or bytes differ')
        if result != 'accepted':
            raise RuntimeError('unexpected package reader response')
        extra_claim = ''
        if production == 'owners-package':
            definitions = 'import ThorCheckedFn\n' + definitions
            extra_claim = 'example := ThorCheckedFn.same_input (ThorCheckedFn.singleton admitted)'
        script.write_text(definitions + f'''
theorem admitted : {goal} = true := by decide +kernel
example := {claim} admitted
{extra_claim}
''', encoding='utf8')
        lean(str(script))
        self.check()
        metadata = {}
        if production == 'services-package':
            path, = self.source
            metadata['interfaces'] = service_manifest(self.source[path], self.output[path], mode)
        return dict(production=production, theorem=claim, **metadata,
                    target=vars(self.target), dependencies={
                        key: value for key, value in self.interfaces.items()
                        if any(b'"' + key.encode() + b'"' in d for d in self.output.values())},
                    files={
                        path.relative_to(self.root).as_posix(): dict(
                            source_sha256=hashlib.sha256(raw).hexdigest(),
                            odin_sha256=hashlib.sha256(self.output[path]).hexdigest(),
                            active=self.active[path], resources=self.assets.get(path, []))
                        for path, raw in self.source.items()})


def verify(args, kernel):
    package = Package(args.file.resolve())
    package.read()
    evaluation = getattr(args, 'evaluation', False)
    tools = ()
    if evaluation:
        if __package__:
            from .translation_input import EVALUATION_MODELS, tool_ids
        else:
            from translation_input import EVALUATION_MODELS, tool_ids
        tools = tool_ids(args.compiler)
    with tempfile.TemporaryDirectory(prefix='thor-operands-') as tmp:
        output = Path(tmp).resolve()/('emitted' if package.root.name == 'out' else 'out')
        for command in (['check'] if args.odin else ['check', 'transpile']):
            flags = command_flags(command, PROFILES[args.profile or 'checked'])
            proc = subprocess.run([str(args.compiler.resolve()), command, str(package.root),
                                   '--output-dir', str(output), '--comptime='+args.comptime, *flags],
                                  capture_output=True, text=True, cwd=tmp, timeout=180,
                                  env=dict(os.environ, THOR_ROOT=os.environ.get(
                                      'THOR_ROOT', str(Path(__file__).resolve().parents[1]))))
            if proc.returncode:
                raise RuntimeError(f'thor {command} failed\n{proc.stderr or proc.stdout}')
            package.check()
        if args.odin:
            package.bind(args.odin.resolve())
        else:
            package.bind(output/package.root.name, container=output)
        models = EVALUATION_MODELS if evaluation else ('ThorInput', 'ThorOrigins', 'ThorPackage')
        with kernel(models) as engine:
            result = package.replay(*engine, evaluation=evaluation, mode=args.comptime,
                                    profile=args.profile or 'checked', tools=tools)
        if result['production'] == 'comptime-package':
            match(tool_ids(args.compiler) == tools, 'compiler changed during replay')
            result['tools'] = [x.hex() for x in tools]
        match(args.file.resolve() == package.root, 'entry changed during replay')
        if args.odin:
            match(args.odin.resolve() in package.snapshot.outputs, 'candidate moved during replay')
        result["comptime"] = args.comptime
        return result
