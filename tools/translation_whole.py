"""Strict project replay over complete files and the actual Odin check invocation.

The proposal supplies bytes and private names. The kernel derives the source
family and checks all of its output. No other checker can rescue a rejection.
"""
from pathlib import Path
import hashlib
import os
import shutil
import subprocess
import tempfile

if __package__:
    from . import translation_input as reader, translation_interfaces as api
    from .translation_package import Package
    from .translation_certificate import Certificate
    from .translation_sites import match, require
else:
    import translation_input as reader, translation_interfaces as api
    from translation_package import Package
    from translation_certificate import Certificate
    from translation_sites import match, require

MODELS = (*reader.EVALUATION_MODELS, 'ThorDelivery', 'ThorPipeline', 'ThorWhole')
FAMILIES = ('linked', 'control', 'calls', 'owners', 'contracts', 'services', 'comptime', 'pipeline')
# One fixed conservative environment. It may contain unused contracts. It
# never trusts a package just because the candidate asked to import it.
RUNTIME = ('allocsize', 'big', 'comprehension', 'format', 'numeric', 'pure',
           'scoped', 'sequence', 'sets', 'temporaries', 'typeinfo', 'workers')
SDK = ('base:intrinsics', 'base:builtin', 'base:runtime', 'core:fmt')


class CommandFailure(RuntimeError):
    """Source or backend diagnostic. Its quoted code is not a Lean failure."""


class Exhausted(RuntimeError):
    """Resource exhaustion says nothing about the proposed transformation."""


def exhausted(text):
    lowered = text.lower()
    return any(marker in lowered for marker in (
        'maximum recursion depth', 'maximum heartbeats', 'maxheartbeats', 'maxrecdepth',
        'deterministic timeout', 'out of memory', 'stack overflow', 'allocation failed'))


def command(argv, cwd, env, failure):
    result = subprocess.run(list(map(str, argv)), cwd=cwd, env=env, capture_output=True,
                            text=True, timeout=180)
    if result.returncode:
        reason = (result.stderr or result.stdout).strip()
        if exhausted(reason.split('\n', 1)[0]):
            raise Exhausted(reason)
        if result.returncode < 0:
            raise RuntimeError(f'{failure}, process stopped by signal {-result.returncode}')
        raise CommandFailure(f'{failure}\n{reason}')
    return result.stdout


def backend(home):
    local = home/'odin'/('odin.exe' if os.name == 'nt' else 'odin')
    path = shutil.which(os.environ.get('THOR_ODIN') or (str(local) if local.is_file() else 'odin'))
    if not path:
        raise RuntimeError('Odin is needed for whole-project replay')
    return Path(path).resolve()


def environment(pkg, compiler, mode):
    labels = {*SDK, *('thor:'+name for name in RUNTIME)}
    info = api.complete(pkg.home, labels, set(api.HELPERS), ('core:fmt::println',), mode)
    contracts = info['runtime_contracts']
    require(tuple(contracts) == RUNTIME, 'whole-project runtime contract inventory changed')
    stamp = {'sdk/base': info['trees']['base'], 'sdk/core': info['trees']['core'],
             'thor/runtime': info['trees']['runtime'], 'interfaces': info}
    stamp.update({key: [api.RUNTIME_PINS[key], value] for key, value in contracts.items()})
    odin = backend(pkg.home)
    sdk = api.sdk_directory(pkg.home)
    tools = reader.tool_ids(compiler)
    require(len(tools) == 2 and sdk is not None, 'cannot identify compiler, Odin and SDK')
    identities = {key: api.identity(value) for key, value in stamp.items()}
    return dict(home=pkg.home, sdk=sdk, odin=odin, tools=tools, identities=identities,
                interfaces=info, mode=mode)


def literal(data):
    return str(list(data if isinstance(data, bytes) else str(data).encode('utf8')))


def pairs(rows):
    return '[' + ',\n'.join(f'({literal(k)},{literal(v)})' for k, v in rows) + ']'


def context(pkg, env, tag):
    stamps = pairs((key, bytes.fromhex(value)) for key, value in env['identities'].items())
    return (f'namespace {tag}\n' + pkg.run_assets() +
            reader.run_context(env['mode'], 'checked', pkg.target, env['tools']) +
            f'def ctx : ThorDelivery.Context := ⟨runEnv,{literal(env["home"])},'
            f'{literal(env["sdk"])},{stamps},runAssets⟩\nend {tag}\n')


def declarations(pkg, env):
    raw = next(iter(pkg.output.values()))
    return ('import ThorWhole\n' + pkg.definitions() + reader.call_hints(raw) + reader.OWNERS +
            context(pkg, env, 'Before') +
            'open ThorWhole\n'
            'def request : ThorDelivery.Request := ⟨config,files,observations,Before.ctx⟩\n'
            'def evidence : Evidence := ⟨proposals,callHints,ownerHints,'
            f'{reader.run_hint(raw)}⟩\n')


# The evaluator proposes only an enum. Kernel reduction checks selection,
# exact delivery and the semantic derivation again, on the same inputs.
SELECT = """
#eval IO.println <| match ThorWhole.classify request with
  | none => "unsupported"
  | some k =>
    if !ThorDelivery.approved request then "context"
    else if !(ThorDelivery.inventory request emitted && semantic request emitted evidence k)
      then "mismatch"
    else match k with
""" + ''.join(f'      | .{name} => "{name}"\n' for name in FAMILIES)


def propose(engine, preamble):
    lean, script = engine
    script.write_text(preamble + SELECT, encoding='utf8')
    chosen = lean(str(script)).strip()
    require(chosen != 'unsupported', 'no whole-project derivation for these sources and dependencies')
    require(chosen != 'context', 'unsupported whole-project host, interface or asset configuration')
    match(chosen != 'mismatch', 'the complete Odin output does not match the source derivation')
    if chosen not in FAMILIES:
        raise RuntimeError('unexpected whole-project classifier response')
    return chosen


def prove(engine, preamble, pkg, invocation, received, family):
    lean, script = engine
    if family not in FAMILIES:
        raise RuntimeError('unknown proof family')
    script.write_text(preamble + context(pkg, invocation, 'AtCall') +
                      f'def delivered : ThorDelivery.Invocation := ⟨{literal(pkg.root.name)},'
                      f'{pairs(received.items())},AtCall.ctx⟩\n'
                      f'theorem accepted : accepts request emitted evidence .{family} delivered = true := '
                      'by decide +kernel\n'
                      'theorem checkedProject : Correct request delivered := sound accepted\n',
                      encoding='utf8')
    lean(str(script))


def listing(folder, paths):
    leaves = [p for p in folder.rglob('*') if not p.is_dir() or p.is_symlink()]
    match(all(p.resolve() == p and p.is_file() for p in leaves) and
          set(leaves) == {folder/key for key in paths}, 'Odin input membership changed')
    return {key: (folder/key).read_bytes() for key in paths}


def check_odin(folder, env, expected):
    """Odin sees only these approved package files and the explicit collections."""
    match(listing(folder, expected) == expected, 'Odin input changed before invocation')
    command([env['odin'], 'check', folder, '-collection:__thor_project='+str(folder.parent),
             '-collection:thor='+str(env['home']/'runtime'),
             '-collection:__thor_runtime='+str(env['home']/'runtime')],
            folder.parent, dict(os.environ, ODIN_ROOT=str(env['sdk'])), 'Odin rejected the checked package')
    match(listing(folder, expected) == expected, 'Odin input changed during invocation')


def check_evidence(pkg, cert, fresh):
    outputs = {p: cert.directory/pkg.root.name/pkg.destinations[p] for p in pkg.source}
    cert.inventory(outputs)
    # A saved control index must still describe this host emission. The
    # index never supplies semantics or selects a theorem. Even a producer
    # that repeats a bad transformation must pass independent byte replay.
    for p, file in outputs.items():
        entry = cert.bind(file, pkg.source[p], pkg.output[p], inactive=not pkg.active[p])
        key = file.relative_to(cert.directory).as_posix()
        match(key in fresh.files and entry['steps'] == fresh.files[key]['steps'],
              f'{key} control occurrences differ from the fresh emission')
    match(cert.files.keys() == fresh.files.keys(), 'fresh and saved control inventories differ')


def verify(args, kernel):
    require(args.file.is_dir(), '--whole requires a project directory')
    require(not any((args.artifacts, args.program, args.structure, args.operands, args.evaluation,
                     args.target, args.profile not in (None, 'checked'), args.certificate and args.odin)),
            '--whole uses the checked host profile and at most one saved candidate')
    compiler = args.compiler.resolve()
    pkg = Package(args.file.resolve())
    pkg.read()
    require(pkg.root.name.isascii() and str(pkg.root).isascii() and
            all(str(f).isascii() for f in pkg.source), 'whole-project replay requires ASCII paths')
    env = environment(pkg, compiler, args.comptime)
    child = dict(os.environ, THOR_ROOT=str(pkg.home), THOR_ODIN=str(env['odin']),
                 ODIN_ROOT=str(env['sdk']))
    cert = None
    if args.certificate:
        cert = Certificate(args.certificate, pkg.root, args.comptime)
        pkg.snapshot.read(cert.directory/'thor-certificate.json')
        match(cert.digest == pkg.snapshot.files[cert.directory/'thor-certificate.json'],
              'certificate changed during decoding')
    with tempfile.TemporaryDirectory(prefix='thor-whole-') as tmp:
        work = Path(tmp).resolve()
        out = work/'proposal'
        options = [pkg.root, '--comptime='+args.comptime, '--output-dir', out]
        command([compiler, 'check', *options], work, child, 'source check failed')
        pkg.check()
        if not args.odin:
            command([compiler, 'transpile', *options, '--certificate'], work, child, 'emission failed')
            fresh = Certificate(out, pkg.root, args.comptime)
            root = cert.directory if cert else out
            pkg.bind(root/pkg.root.name, container=root)
            check_evidence(pkg, cert or fresh, fresh)
        else:
            pkg.bind(args.odin.resolve())
        expected = {pkg.destinations[p]: data for p, data in pkg.output.items()}
        with kernel(MODELS) as engine:
            preamble = declarations(pkg, env)
            family = propose(engine, preamble)
            folder = work/'delivery'/pkg.root.name
            for key, data in expected.items():
                dest = folder/key
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
            received = listing(folder, expected)
            match(received == expected, 'Odin staging changed file contents')
            at_call = environment(pkg, compiler, args.comptime)
            match(at_call == env, 'toolchain or runtime changed before delivery')
            prove(engine, preamble, pkg, at_call, received, family)
            pkg.check()
            match(environment(pkg, compiler, args.comptime) == at_call,
                  'toolchain or runtime changed during kernel replay')
            check_odin(folder, at_call, received)
        pkg.check()
        match(args.file.resolve() == pkg.root and args.compiler.resolve() == compiler,
              'project or compiler moved during proof')
        if cert:
            match(args.certificate.resolve() == cert.directory, 'certificate directory moved during proof')
        if args.odin:
            match(args.odin.resolve() in pkg.snapshot.outputs, 'candidate directory moved during proof')
        match(environment(pkg, compiler, args.comptime) == env, 'toolchain or runtime changed during proof')
    return dict(theorem='ThorWhole.sound', family=family, profile='checked', comptime=args.comptime,
                target=vars(pkg.target), tools=[v.hex() for v in env['tools']],
                interfaces=env['interfaces'], context=env['identities'],
                certificate_sha256=cert.digest if cert else None,
                files={p.relative_to(pkg.root).as_posix():dict(
                    source_sha256=hashlib.sha256(pkg.source[p]).hexdigest(), active=pkg.active[p],
                    odin=pkg.destinations[p], odin_sha256=hashlib.sha256(pkg.output[p]).hexdigest(),
                    resources=pkg.assets.get(p, [])) for p in pkg.source},
                assumptions=['faithful filesystem observations and host tool invocation',
                             'Lean kernel and established Thor and Odin models',
                             'reviewed native contracts, SDK, allocator and platform semantics'])
