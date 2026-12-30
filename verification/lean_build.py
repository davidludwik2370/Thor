"""Shared test-only Lean imports. No replay, verdict or proof claim is memoized."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import time

from verification.part_c import check as base
from verification.phase3 import library
from verification.practical import batch, ownership


def resolve_lean(scratch):
    """Select the very same toolchain once, only inside this runner process."""
    launch = shutil.which('lean')
    base.need(launch, 'Lean 4 is required')
    version = base.version()
    if shutil.which('elan'):
        resolved = subprocess.run(['elan', 'which', 'lean'], cwd=base.ROOT, text=True,
                                  capture_output=True, timeout=60)
        binary = Path(resolved.stdout.strip())
        if resolved.returncode == 0 and binary.is_file() and binary.is_absolute():
            direct = subprocess.check_output([binary, '--version'], text=True).strip()
            if version == direct and not binary.samefile(launch):
                # Lean ships its own clang and linker. Prepending that whole
                # directory can break Odin debug builds and change the test.
                bindir = scratch/'lean-only'
                bindir.mkdir()
                try:
                    (bindir/'lean').symlink_to(binary)
                except OSError:
                    pass  # Leave the original launcher in place.
                else:
                    os.environ['PATH'] = str(bindir) + os.pathsep + os.environ['PATH']
    base.need(base.version() == version, 'Lean version changed while resolving executable')
    return dict(version=version, launcher=launch, executable=shutil.which('lean'))


def publish_common(root, common, artifacts, key):
    """Give the independent Part C run the same freshly checked imports."""
    import fcntl
    cache = base.CACHE
    cache.parent.mkdir(parents=True, exist_ok=True)
    with (cache.parent/(cache.name+'.lock')).open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        base.need(not cache.is_symlink(), 'linked import directory')
        with tempfile.TemporaryDirectory(dir=cache.parent, prefix='.part-c-') as tmp:
            out = Path(tmp)/'out'
            out.mkdir()
            for name in common:
                obj = name+'.olean'
                shutil.copyfile(root/obj, out/obj)
            expected = {n+'.olean': artifacts[n+'.olean'] for n in common}
            base.compare(expected, base.artifacts(out, common), 'fresh Part C imports')
            base.need(base.import_key(common) == key, 'inputs changed during build')
            (out/'index.json').write_bytes(base.canonical([key, expected]))
            if cache.exists():
                cache.rename(Path(tmp)/'previous')
            out.rename(cache)


def populate(root, jobs, fresh):
    """Produce the union of Part C imports and the remaining proof library exactly once."""
    start = time.monotonic()
    files, deps = batch.graph()
    key = base.import_key(files)
    common, _ = base.imports()
    extra = library.extension()
    base.need(set(common).isdisjoint(extra) and common.keys() | extra.keys() == files.keys(),
              'incomplete proof library')
    if fresh:
        common_key = base.import_key(common)
        # All imports have to be rebuilt. Schedule the entire dependency
        # graph into the disposable suite workspace in one pass.
        library.compile_imports(root, str(root), deps, jobs)
    else:
        cache = base.prepare()
        for name in common:
            obj = name + '.olean'
            # A concurrent replacement of the development cache must not
            # replace the objects used by the suite.
            shutil.copyfile(cache/obj, root/obj)
        library.compile_imports(root, str(root), extra, jobs)
    artifacts = base.artifacts(root, files)
    grid = root/'grid'
    grid.mkdir()
    ownership.build_grid(grid)
    index = dict(grid={n:base.digest(base.read(grid/(n+'.olean'))) for n in ownership.GRID},
                 root=str(base.ROOT), lean=shutil.which('lean'), key=key,
                 modules={n:dict(source=base.digest(base.read(f)), object=artifacts[n+'.olean'],
                                 imports=sorted(deps[n])) for n,f in files.items()})
    (root/'imports.json').write_bytes(base.canonical(index))
    validate(root, index)
    if fresh:
        publish_common(root, common, artifacts, common_key)
    return index, dict(common=len(common), additional=len(extra), fresh=fresh, key=key,
                       seconds=time.monotonic()-start)


def validate(root, index):
    files, _ = batch.graph()
    base.need(index['key'] == base.import_key(files) and index['lean'] == shutil.which('lean'),
              'proof inputs or toolchain changed')
    base.need(index['modules'].keys() == files.keys(), 'proof library membership changed')
    for name in ownership.GRID:
        grid = root/'grid'
        base.need(base.read(grid/(name+'.lean')) == base.read(ownership.HERE/(name+'.lean')) and
                  base.digest(base.read(grid/(name+'.olean'))) == index['grid'][name],
                  'changed ownership grid import: '+name)
    for name, row in index['modules'].items():
        base.need(row['object'] == base.digest(base.read(root/(name+'.olean'))),
                  'compiled proof changed: '+name)
    base.need(base.read(root/'imports.json') == base.canonical(index), 'proof index changed')
