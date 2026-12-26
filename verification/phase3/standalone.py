"""Exercise standalone Odin directly, with no retry or source modification."""
from pathlib import Path
import json
import re
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
THOR = HERE.parents[1] / 'thor'
MODES = ((), ('--no-cache',), ())


def observe(entry, package):
    if entry.is_symlink():
        raise RuntimeError('Expected a generated entry, not a redirect')
    if not package:
        if entry.suffix != '.odin' or not entry.is_file():
            raise RuntimeError('Expected a local .odin file')
        return {entry.name: entry.read_bytes()}
    if not entry.is_dir():
        raise RuntimeError('Expected a package directory')
    files = {}
    for child in entry.rglob('*'):
        if child.is_symlink():
            raise RuntimeError('Unexpected redirected package member')
        if child.is_file():
            files[child.relative_to(entry)] = child.read_bytes()
    if not any(k.parent == Path('.') and k.suffix == '.odin' for k in files):
        raise RuntimeError('No Odin source at the generated entry')
    return files


# Local controls have no user collections or extra flags. Exercise just
# the three collection roots used by the default compiler invocation.
# A manifest may locate dependencies but may never choose the command.
def output_manifest(cwd, emitted):
    root = cwd / '.thor-rust-build'
    manifests = [p / 'thor-manifest.json' for p in (emitted, *emitted.parents)
                 if p.is_relative_to(root) and (p / 'thor-manifest.json').is_file()]
    if len(manifests) != 1:
        raise RuntimeError('Expected exactly one generated manifest')
    return manifests[0]


def collection_args(cwd, emitted):
    manifest = output_manifest(cwd, emitted)
    data = json.loads(manifest.read_bytes())
    if data['odin_environment']:
        raise RuntimeError('Unexpected environment change')
    return collection_flags(cwd, manifest, data)


def collection_flags(cwd, manifest, data):
    root = cwd / '.thor-rust-build'
    paths = {}
    for flag in data['odin_flags']:
        name, equal, spelling = flag.partition('=')
        if not equal or not name.startswith('-collection:') or not spelling:
            raise RuntimeError('Expected collection settings only')
        key = name.removeprefix('-collection:')
        if key in paths or not Path(spelling).is_absolute():
            raise RuntimeError('Ambiguous collection setting')
        paths[key] = Path(spelling).resolve(strict=True)
    if set(paths) != {'__thor_project','__thor_runtime','thor'}:
        raise RuntimeError('Unexpected collection names')
    if paths['__thor_project'] != manifest.parent or not manifest.parent.is_relative_to(root):
        raise RuntimeError('Different project collection')
    runtime = paths['__thor_runtime']
    if (runtime != paths['thor'] or runtime.parent != (THOR.parent / 'lib').resolve()
            or not re.fullmatch(r'runtime-rust-[0-9a-f]{24}',runtime.name)
            or not runtime.is_dir()):
        raise RuntimeError('Different runtime collection')
    return tuple(data['odin_flags'])


def observe_all(cwd, emitted, package, collections):
    local = observe(emitted,package)
    if not collections:
        return local, {}
    # The entry directory can be several levels below the collection
    # root. Also observe imported generated packages and their manifest.
    root = output_manifest(cwd, emitted).parent
    tree = {}
    for child in root.rglob('*'):
        if child.is_symlink():
            raise RuntimeError('Unexpected redirected dependency')
        if child.is_file():
            tree[child.relative_to(root)] = child.read_bytes()
    return local, tree


def exercise(path, run=subprocess.run, *, collections=False):
    with tempfile.TemporaryDirectory(prefix='thor-standalone-') as folder:
        cwd = Path(folder).resolve()
        source = cwd / path.name
        package = path.is_dir()
        if package:
            source.mkdir()
            for child in path.glob('*.thor'):
                (source / child.name).write_bytes(child.read_bytes())
        else:
            source.write_bytes(path.read_bytes())

        def command(*args):
            return run(args, cwd=cwd, capture_output=True, text=True, timeout=90)

        # Populate the local cache only with this fixture's generation runs.
        # A separate check may repair output, so do it last, in another tree.
        errors = []
        for name, flags in zip(('initial', 'isolated', 'warm'), MODES, strict=True):
            result = command(THOR, 'transpile', source, '--cache-dir', cwd / 'cache', *flags)
            if result.returncode:
                raise RuntimeError('Generation failed\n' + result.stderr)
            entry = result.stdout.removesuffix('\n')
            if not entry or '\n' in entry or not result.stdout.endswith('\n'):
                raise RuntimeError('Expected a single printed entry path')
            emitted = cwd / entry
            resolved = emitted.resolve(strict=True)
            if not resolved.is_relative_to(cwd) or resolved == cwd or resolved.is_relative_to(source):
                raise RuntimeError('Unexpected output location')
            before = observe_all(cwd, emitted, package, collections)
            settings = collection_args(cwd, emitted) if collections else ()
            direct = command('odin', 'check', emitted, *(() if package else ('-file',)), *settings)
            if collections and settings != collection_args(cwd, emitted):
                raise RuntimeError('The collection settings changed while being checked')
            if emitted.resolve(strict=True) != resolved or observe_all(cwd, emitted, package, collections) != before:
                raise RuntimeError('The generated artifact changed while being checked')
            if direct.returncode:
                errors.append((name, direct.stderr))

        checked = command(THOR, 'check', source, '--output-dir', cwd / 'checked', '--no-cache')
        if checked.returncode:
            raise RuntimeError('Positive fixture was refused by thor check\n' + checked.stderr)
        return errors


def main():
    failed = False
    for name in ['quad.thor', 'two files', 'unused_block.thor']:
        errors = exercise(HERE / 'fixtures' / name)
        if errors:
            failed = True
            print(f'{name} failed standalone checking in ' + ', '.join(k for k, _ in errors))
            print(errors[0][1].strip())
        else:
            print(f'{name} passed standalone checking in all three modes')
    return int(failed)


if __name__ == '__main__':
    sys.exit(main())
