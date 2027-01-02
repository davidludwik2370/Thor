"""Share just the final native link/codegen of two positive fixture observations.

Only for hermetic, sequential tests. The first invocation must build a real
executable. The second still runs Thor, compares the emitted input and all
Odin dependencies, and launches a separate executable. No cross-test cache.
"""
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile

SHIM = Path(__file__).resolve().with_name('odin-pair')
FLAGS = {'-file', '-disable-assert', '-no-bounds-check', '-no-type-assert',
         '-o:speed', '-json-errors', '-max-error-count:10000'}
COLLECTIONS = ('-collection:thor=', '-collection:__thor_runtime=', '-collection:__thor_project=')


@contextmanager
def environments(directory, command):
    """Return two child-only env overlays. None is the ordinary compiler path."""
    odin = shutil.which('odin') if command else None
    root = Path(os.environ.get('THOR_ROOT', SHIM.parents[1]))
    # The tier runner puts Thor's pinned backend first on PATH. Preserve
    # fallback when the CLI and the independent observation would disagree.
    private = root/'odin/odin'
    if (command not in ('build-run','build','run') or os.name != 'posix'
            or os.getenv('THOR_TEST_REBUILD_ODIN') or 'THOR_ODIN' in os.environ
            or not odin or not os.access(SHIM, os.X_OK)
            or (private.exists() and os.path.abspath(odin) != os.path.abspath(private))):
        yield None, None
        return
    work = directory.resolve()
    if command == 'build-run':
        target = work/'.thor-rust-build'/work.name
        outputs = (work/work.name, target/'program')
    else:
        target = work/'out'/work.name/'main.odin'
        outputs = (work/'out/program' if command == 'run' else work/'observed',)*2
    with tempfile.TemporaryDirectory(prefix='thor-native-pair-') as scratch:
        overlay = dict(THOR_ODIN=str(SHIM), THOR_PAIR_ODIN=os.path.abspath(odin),
                       THOR_PAIR_SCRIPT=str(SHIM.with_name('native_pair.py')),
                       THOR_PAIR_PYTHON=sys.executable, THOR_PAIR_TARGET=str(target),
                       THOR_PAIR_DIR=scratch)
        yield tuple(dict(overlay, THOR_PAIR_PHASE=phase, THOR_PAIR_OUTPUT=str(output))
                    for phase, output in zip(('first','second'), outputs))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def project_inputs(flags, target):
    # Odin can canonicalize imports in the dependency file. A replaced
    # collection link must invalidate the pair even if its old target remains.
    links = {}
    for flag in flags:
        if not flag.startswith(COLLECTIONS):
            continue
        root = Path(flag.split('=',1)[1])
        if not root.is_absolute() or root.resolve(strict=True)!=root:
            raise ValueError('non-canonical collection')
        if str(root) in links:
            continue
        entries = {}
        for folder, dirs, files in os.walk(root, onerror=raise_error):
            for name in dirs + files:
                path = Path(folder)/name
                if path.is_symlink():
                    entries[str(path)] = str(path.resolve(strict=True))
                elif name.lower().endswith('.odin'):
                    entries[str(path)] = None
        links[str(root)] = entries
    if target.resolve(strict=True)!=target:
        raise ValueError('non-canonical input')
    return links


def raise_error(error):
    raise error


def snapshot(odin, args, target, manifest):
    # Explicit -out is checked at each endpoint. Preserve the exact position
    # and spelling of every other flag, including optimization and collections.
    env = {k:v for k,v in os.environ.items() if k not in ('THOR_PAIR_PHASE','THOR_PAIR_OUTPUT')}
    data = json.loads(manifest.read_bytes())
    if set(data) != {'load_files','source_files'} or data['load_files'] or not data['source_files']:
        return None
    sources = {}
    dirs = set()
    project = False
    cwd = Path.cwd()
    for name in data['source_files']:
        path = Path(name)
        if not path.is_absolute() or path.suffix != '.odin':
            return None
        content = path.read_bytes()
        if path == target or path.is_relative_to(target):
            project = True
        if path.is_relative_to(cwd) and any(op in content for op in
                (b'#load', b'#exists', b'#directory', b'foreign', b'#config')):
            return None
        sources[name] = hashlib.sha256(content).hexdigest()
        dirs.add(path.parent)
    if not project:
        return None
    # Odin omits inactive build-tagged files. Their contents can make
    # them active even if no file is added, removed or renamed.
    membership = {}
    for directory in dirs:
        names = sorted(n for n in os.listdir(directory) if n.lower().endswith('.odin'))
        membership[str(directory)] = (str(directory.resolve(strict=True)),names)
        for name in names:
            sibling = directory/name
            if str(sibling) not in sources:
                sources[str(sibling)] = digest(sibling)
    inputs = [str(cwd), odin, digest(Path(odin)), env, args, sources, membership,
              project_inputs(args,target)]
    return hashlib.sha256(json.dumps(inputs,sort_keys=True).encode()).hexdigest()


def main(args):
    odin = os.environ['THOR_PAIR_ODIN']
    root = Path(os.environ['THOR_PAIR_DIR'])
    target = Path(os.environ['THOR_PAIR_TARGET'])
    output = Path(os.environ['THOR_PAIR_OUTPUT'])
    phase = os.environ['THOR_PAIR_PHASE']
    manifest, record, image = root/'deps.json', root/'record', root/'image'
    out = '-out:'+str(output)
    def forward():
        os.execv(odin, [odin,*args])

    # A diagnostic retry is a new observation, never a second chance to hit.
    try:
        (root/phase).touch(exist_ok=False)
    except OSError:
        forward()
    flags = args[2:]
    if (args[:2] != ['build',str(target)] or flags.count(out)!=1
            or '-json-errors' not in flags or '-max-error-count:10000' not in flags
            or any(f!=out and f not in FLAGS and not f.startswith(COLLECTIONS) for f in flags)
            or output.is_symlink() or output.resolve()!=output or not output.parent.is_dir()
            or (output.exists() and (not output.is_file() or output.stat().st_nlink!=1
                                     or not os.access(output,os.W_OK)))):
        forward()
    normalized = ['-out:' if arg==out else arg for arg in args]
    if phase == 'first':
        result = subprocess.run([odin,*args,'-export-dependencies:json',
                                 '-export-dependencies-file:'+str(manifest)],capture_output=True)
        sys.stdout.buffer.write(result.stdout)
        sys.stderr.buffer.write(result.stderr)
        if result.returncode or result.stdout or result.stderr:
            return result.returncode
        try:
            key = snapshot(odin,normalized,target,manifest)
            if key and output.is_file() and os.access(output,os.X_OK):
                shutil.copy(output,image)
                record.write_text(key+' '+digest(image))
        except (OSError,ValueError,KeyError,TypeError,RuntimeError):
            pass  # No reliable dependency inventory. Rebuild next time.
        return 0
    try:
        key, expected = record.read_text().split()
        if (snapshot(odin,normalized,target,manifest)==key and digest(image)==expected
                and os.access(image,os.X_OK)):
            # Never modify a running image in place or share its inode.
            with tempfile.TemporaryDirectory(dir=output.parent) as temp:
                staged = Path(temp)/'program'
                shutil.copy(image,staged)
                staged.replace(output)
            report = os.environ.get('THOR_TEST_ODIN_REPORT')
            if report:
                with open(report,'a') as log:
                    log.write(('speed' if '-o:speed' in flags else
                               'no-assert' if '-disable-assert' in flags else 'checked')+'\n')
            return 0
    except (OSError,ValueError,KeyError,TypeError,RuntimeError):
        pass
    forward()


def finish(status):
    # Popen represents signal termination as a negative number. Passing it
    # to sys.exit would turn SIGSEGV into 245 and defeat Thor's existing
    # diagnostic-free backend retry. Leave the retry decision to Thor.
    if status < 0:
        sys.stdout.flush()
        sys.stderr.flush()
        signum = -status
        if signum not in (signal.SIGKILL, signal.SIGSTOP):
            signal.signal(signum,signal.SIG_DFL)
        os.kill(os.getpid(),signum)
    sys.exit(status)


if __name__ == '__main__':
    finish(main(sys.argv[1:]))
