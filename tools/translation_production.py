"""Closed typed production replay. Python proposes data, Lean checks both
complete files, control records and the two independent typed projections.
The verifier never runs the supplied program or reads an old proof result.
"""
from pathlib import Path
import json
import os
import re
import tempfile

if __package__:
    from . import translation_artifacts as artifacts, translation_interfaces as api, translation_whole as whole
    from .translation_certificate import Certificate, Malformed, unique
    from .translation_project import Snapshot
    from .translation_sites import match, require
    from .translation_structure import Target
else:
    import translation_artifacts as artifacts, translation_interfaces as api, translation_whole as whole
    from translation_certificate import Certificate, Malformed, unique
    from translation_project import Snapshot
    from translation_sites import match, require
    from translation_structure import Target

ROOT = Path(__file__).resolve().parents[1]
MODEL = 'ThorProductionReplay'
NAME = r'([a-zA-Z][a-zA-Z0-9_]*)'
NUM = r'(0|[1-9][0-9]{0,18})'
UNARY = re.compile(NAME + r' :: proc\(' + NAME + r': (int|\$T)\) -> (int|T) \{ return (-?)' + NAME + r' \}')
ENTRY = re.compile(NAME + r' :: proc\(\) -> int \{')
OWNER = re.compile('    ' + NAME + r' ~:= make\(\[\]int, ' + NUM + r'\)')
CALLBACK = re.compile('    ' + NAME + ' :> ' + NAME)
STORE = re.compile('    ' + NAME + r'\[' + NUM + r'\] = (#run )?' + NAME + r'\(' + NUM + r'\)')
RETURN = re.compile('    return ' + NAME + r'\(' + NAME + r'\[(-?(?:0|[1-9][0-9]{0,18}))\]\)')
CLIENT = re.compile(r'package main\nmain :: proc\(\) \{\n    if ' + NAME +
                    r'\(\) != (-?(?:0|[1-9][0-9]{0,18})) \{ panic\("bad"\) \}\n\}\n')


def modules():
    """Postorder of this entry point only. Rebuild in the disposable kernel."""
    seen = set()

    def visit(name):
        if name in seen or name in ('Std', 'Lean'):
            return
        seen.add(name)
        for line in (ROOT/'proofs'/f'{name}.lean').read_text().splitlines():
            if line.startswith('import '):
                yield from visit(line.split()[1])
        yield name
    return tuple(visit(MODEL))


def string(text):
    # The printable ASCII and newline subset has the same escaping in Lean
    # and JSON. No raw user-supplied Lean identifiers or syntax.
    require(all(c == '\n' or ' ' <= c <= '~' for c in text), 'expected printable ASCII and LF')
    return json.dumps(text)


def items(values):
    return '[' + ','.join(values) + ']'


def shape(raw, driver):
    require(raw.isascii() and (driver is None or driver.isascii()), 'expected ASCII sources')
    lines = raw.decode().split('\n')
    require(lines[:2] == ['package main', ''] and lines[-2:] == ['}', ''], 'expected a canonical main package')
    i = 2
    defs, stores = [], []
    while i < len(lines) and (m := UNARY.fullmatch(lines[i])):
        name, param, arg, out, neg, use = m.groups()
        require(use == param and (arg == 'int') == (out == 'int'), 'expected a unary word helper')
        defs.append(f'⟨{string(name)},{string(param)},{str(arg != "int").lower()},{str(bool(neg)).lower()}⟩')
        i += 1
    require(defs and i+5 <= len(lines), 'expected unary declarations and a scoped result')
    fn = ENTRY.fullmatch(lines[i])
    own = OWNER.fullmatch(lines[i+1])
    require(fn and own, 'expected a word procedure with a scoped slice')
    entry, owner, count = fn[1], own[1], own[2]
    i += 2
    alias = 'none'
    if cb := CALLBACK.fullmatch(lines[i]):
        alias = f'some ({string(cb[1])},{string(cb[2])})'
        i += 1
    while i < len(lines) and (w := STORE.fullmatch(lines[i])):
        require(w[1] == owner, 'expected a store to the scoped owner')
        stores.append(f'⟨{w[2]},{str(bool(w[3])).lower()},{string(w[4])},{w[5]}⟩')
        i += 1
    ret = RETURN.fullmatch(lines[-3])
    require(i == len(lines)-3 and ret and ret[2] == owner and ret[3] != '-0',
            'expected one final call on an indexed read')
    client = 'none'
    if driver is not None:
        main = CLIENT.fullmatch(driver.decode())
        require(main and main[1] == entry and main[2] != '-0', 'expected a native result check on this entry')
        client = f'some ({main[2]})'
    return (f'⟨{items(defs)},{string(entry)},{string(owner)},{count},{alias},{items(stores)},'
            f'{string(ret[1])},{ret[3]},{client}⟩')


def span(pair):
    return f'({pair[0]},{pair[1]})'


def control(step):
    match(step['rule'] in ('proc', 'explicit'), 'unexpected control rule')
    return (f'⟨{str(step["rule"] == "explicit").lower()},{step["node"]},'
            f'{span(step["source"])},{span(step["target"])},'
            f'{items(map(span, step["inputs"]))},{step["next"]}⟩')


def projection(rows, file, *, regions=False):
    match(type(rows) is list, 'missing source map locations')
    if regions and rows:
        match(len(rows) == 2 and all(type(r) is list and len(r) == 6 for r in rows) and
              [r[2] for r in rows] == ['expression-helper', 'debug-capture'], 'helper regions differ')
    result = []
    for row in rows:
        match(type(row) is list and len(row) == 5+int(regions) and row[-3] == str(file)
              and all(type(n) is int and 0 <= n < 2**63 for n in row[:2]+row[-2:]),
              'invalid expansion location')
        result.append(f'({span(row[:2])},{span(row[-2:])})')
    return items(result)


def literal(raw):
    match(raw.isascii() and all(c == 10 or 32 <= c < 127 for c in raw), 'unexpected emitted bytes')
    return string(raw.decode())


def declarations(origin, proposal, raw, data, native, copied, steps, mapping):
    salt = api.digest(str(origin).encode())[:12]
    skips = 0
    while ('__thor_'+salt+'_'+'x_'*skips).encode() in raw:
        skips += 1
    before = 'none' if native is None else 'some '+literal(native)
    after = 'none' if copied is None else 'some '+literal(copied)
    return f'''import {MODEL}
open ThorProduction
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
def src : Shape := {proposal}
def origin : Origin := ⟨{string(str(origin))},{string(salt)},{skips}⟩
def received : Image := ⟨{literal(raw)},{literal(data)},{before},{after},
  {items(map(control, steps))},{projection(mapping.get('expansions'), origin)},
  {projection(mapping.get('regions'), origin, regions=True)}⟩
def expected := plan src origin
'''


# Evaluation is diagnostic only. A positive answer requires kernel reduction
# of the same data followed by applications of the soundness theorems.
SELECT = '''
#eval IO.println (
  if !expected.ready || expected.image.thor != received.thor then "outside"
  else if expected.image.odin != received.odin then "Odin bytes"
  else if expected.image.nativeIn != received.nativeIn || received.nativeIn != received.nativeOut then "native bytes"
  else if expected.image.steps != received.steps then "control record"
  else if expected.image.expanded != received.expanded then "expansion ranges"
  else if expected.image.regions != received.regions then "capture regions"
  else if replay expected received != .verified then "typed projection"
  else "candidate")
'''
PROVE = '''
theorem accepted : replay (plan src origin) received = .verified := by decide +kernel
example := sound src origin received accepted
example := gates src origin received accepted
example := firstUnused origin src.source (sound src origin received accepted).2.1
'''


def prove(engine, preamble):
    lean, script = engine
    script.write_text(preamble+SELECT, encoding='utf8')
    result = lean(str(script)).strip()
    require(result != 'outside', 'unsupported names, bindings, lengths, literal, index or phase')
    if result not in ('candidate', 'Odin bytes', 'native bytes', 'control record',
                      'expansion ranges', 'capture regions', 'typed projection'):
        raise RuntimeError('unexpected typed classifier output')
    match(result == 'candidate', f'{result} differ from the resolved production plan')
    script.write_text(preamble+PROVE, encoding='utf8')
    lean(str(script))


def document(snapshot, path):
    match(path.is_file() and path.resolve() == path, f'missing regular {path.name}')
    try:
        doc = json.loads(snapshot.read(path).decode(), object_pairs_hook=unique)
    except (ValueError, RecursionError) as exc:
        raise Malformed(f'cannot decode {path.name}: {exc}') from exc
    if not isinstance(doc, dict):
        raise Malformed(f'expected an object in {path.name}')
    return doc


def dependencies(folder, home):
    """Compiler runtime trees can link whole packages or individual files."""
    seen = {}
    todo = ['scoped', 'sequence']
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        require(name in api.RUNTIME_PINS, f'unknown support dependency {name}')
        package = folder/name
        match(package.is_dir() and package.resolve() in (package, home/'runtime'/name),
              'unexpected runtime package '+name)
        api.reviewed(name, package)
        seen[name] = {}
        for path in sorted(package.iterdir()):
            if path.suffix not in ('.odin', '.thor') or path.stem.endswith('_test'):
                continue
            match(path.is_file() and path.resolve() in (path, home/'runtime'/name/path.name),
                  'unexpected runtime file '+path.name)
            data = path.read_bytes()
            seen[name][path.name] = (str(path.resolve()), api.digest(data))
            for label in api.support_imports(data, path.suffix == '.thor'):
                if label.startswith(('thor:', '__thor_runtime:')):
                    todo.append(label.split(':', 1)[1])
    return seen


class ProductionView(Snapshot):
    runtime = None

    def check(self):
        super().check()
        for directory, paths in self.outputs.items():
            expected = {p.with_suffix('.odin.map.json') for p in paths}
            match(set(directory.rglob('*.odin.map.json')) == expected,
                  'source map inventory differs from the typed output')
        if self.runtime:
            match(dependencies(self.runtime, self.home) == self.support,
                  'runtime changed during replay')


def runtime(snapshot, out, root, home, outputs):
    manifest = document(snapshot, out/'thor-manifest.json')
    # The typed projection only reads local v1 maps. Check what the producer
    # declares as well as each file, even when the Odin bytes are unchanged.
    match(all(artifacts.map_v1(manifest.get(k)) for k in ('source_map_version', 'debug_map_version')),
          'expected version 1 source and debug maps')
    match(manifest.get('shared_maps') == [] and manifest.get('debug_roots') == []
          and 'debug_aliases' not in manifest, 'unexpected shared maps or debug bindings')
    generated = sorted([p.relative_to(out).as_posix() + suffix
                        for p in outputs.values() for suffix in ('', '.map.json')] + ['thor-certificate.json'])
    match(manifest.get('engine') == 'rust' and manifest.get('entry') == str(root)
          and manifest.get('migration_complete') is False and manifest.get('odin_environment') == {}
          and manifest.get('generated') == generated, 'manifest engine, input or inventory differs')
    flags = manifest.get('odin_flags')
    prefix = '-collection:__thor_runtime='
    match(type(flags) is list and len(flags) == 3 and all(isinstance(x,str) for x in flags)
          and flags[1].startswith(prefix), 'unexpected collection flags')
    folder = Path(flags[1][len(prefix):])
    match(folder.parent == home/'lib' and re.fullmatch('runtime-rust-[a-f0-9]{24}', folder.name)
          and folder.is_dir() and folder.resolve() == folder and
          flags == [f'-collection:__thor_project={out}', prefix+str(folder), f'-collection:thor={folder}'],
          'unexpected compiler runtime or collection binding')
    snapshot.runtime = folder
    snapshot.home = home
    snapshot.support = dependencies(folder, home)
    return folder


def collect(root, output, home):
    view = ProductionView()
    host = Target.host(root)
    require(root.is_dir() and host.arch in ('arm64','amd64'), 'expected a 64-bit host package')
    files = view.package(root)
    require([p.suffix for p in files] in (['.thor'], ['.thor','.odin'])
            and all(str(p).isascii() and host.select(p, view.read(p)) is None for p in files),
            'expected one active Thor file and optionally one native driver')
    file = files[0]
    raw = view.read(file)
    native = view.read(files[1]) if len(files) == 2 else None
    proposal = shape(raw, native)
    cert = Certificate(output, root, 'normal')
    out = cert.directory
    match(api.digest(view.read(out/'thor-certificate.json')) == cert.digest, 'certificate changed during decode')
    outputs = {p: out/root.name/p.with_suffix('.odin').name for p in files}
    cert.inventory(outputs)
    view.outputs[out] = set(outputs.values())
    runtime_root = runtime(view, out, root, home, outputs)
    results, records, mappings, parts = {}, {}, {}, {}
    for path, dest in outputs.items():
        src, dst = view.read(path), view.read(dest)
        results[path] = dst
        records[path] = cert.bind(dest, src, dst, inactive=path != file)
        m = document(view, dest.with_suffix('.odin.map.json'))
        match(m.get('generated') == str(dest), 'source map points to a different target')
        try:
            parts[path.name] = artifacts.partition(dst, m, path, src)
        except (KeyError, TypeError, IndexError) as exc:
            raise Malformed(f'invalid map for {path.name}') from exc
        if path != file:
            # Equal bytes alone cannot distinguish repeated tokens. The
            # native driver is an identity copy, including its coordinates.
            match(m.get('regions') == [] and m.get('expansions') == [] and
                  src == dst and all(exact and role == 'source' and (lo, hi) == (start, end)
                                     for lo, hi, _, start, end, role, exact in m['segments']),
                  'changed native source map or contents')
        mappings[path] = m
    view.check()
    steps = records[file]['steps']
    copied = results[files[1]] if native is not None else None
    code = declarations(file, proposal, raw, results[file], native, copied, steps, mappings[file])
    report = dict(files=parts, certificate=cert.digest, controls=len(steps), runtime=str(runtime_root),
                  configuration=cert.info)
    return code, view, report, {outputs[p].name: data for p,data in results.items()}


def verify(args, kernel):
    require(args.certificate and args.comptime == 'normal' and not any((
        args.whole, args.artifacts, args.program, args.structure, args.operands, args.evaluation,
        args.target, args.profile not in (None, 'checked'), args.odin)),
        '--typed requires a saved --certificate directory, normal phase and checked host profile')
    root = args.file.resolve()
    home = Path(os.environ.get('THOR_ROOT', ROOT)).resolve()
    preamble, view, report, outputs = collect(root, args.certificate, home)
    with kernel(modules()) as engine:
        prove(engine, preamble)
    view.check()
    # Type-check exactly the captured text against the same runtime. The
    # temporary directory cannot acquire ambient imports from the original.
    with tempfile.TemporaryDirectory(prefix='thor-typed-') as tmp:
        folder = Path(tmp).resolve()/root.name
        folder.mkdir()
        for name, data in outputs.items():
            (folder/name).write_bytes(data)
        sdk = api.sdk_directory(home)
        require(sdk is not None, 'cannot identify the host SDK')
        env = dict(os.environ, ODIN_ROOT=str(sdk))
        runtime_root = report['runtime']
        argv = [whole.backend(home), 'check', folder, f'-collection:__thor_project={folder.parent}',
                f'-collection:__thor_runtime={runtime_root}', f'-collection:thor={runtime_root}']
        if len(outputs) == 1:
            argv.append('-no-entry-point')
        view.check()
        match(whole.listing(folder, outputs) == outputs, 'changed Odin input')
        whole.command(argv, folder.parent, env, 'Odin rejected the typed projection')
        match(whole.listing(folder, outputs) == outputs, 'changed Odin input during check')
    view.check()
    return dict(report, theorem='ThorProduction.sound',
                assumptions=['checked host ABI and canonical grammar', 'stable input and runtime snapshots',
                             'native driver and Odin semantics', 'SDK, allocator and reviewed runtime contracts'])
