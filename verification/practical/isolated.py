"""Build source-level test variants without editing the worktree or its installed compiler."""
from pathlib import Path
import contextlib
import os
import shutil
import subprocess
import tempfile
from tests.native_paths import EXE_SUFFIX
from tools.translation_gate import ROOT, require


@contextlib.contextmanager
def workspace():
    # Keep dependencies for this batch only. Cargo otherwise keeps every
    # old copy of the Thor library and executable across mutation runs.
    with tempfile.TemporaryDirectory(prefix="thor-variant-") as name:
        root = Path(name).resolve()
        for directory in ('rust/src', 'rust/data', 'rust/examples'):
            shutil.copytree(ROOT/directory, root/directory)
        for item in ('rust/Cargo.toml','rust/Cargo.lock','rust/build.rs','cli/help.json','.cargo/config.toml'):
            (root/item).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT/item, root/item)
        yield root


def compile_variant(root):
    require(root.resolve() != ROOT.resolve(), 'expected an isolated workspace')
    env = dict(os.environ, CARGO_TARGET_DIR=str(root/'artifacts'),
               CARGO_PROFILE_DEV_DEBUG='0', CARGO_INCREMENTAL='0')
    subprocess.run(['cargo','build','--manifest-path','rust/Cargo.toml','--locked','--offline',
                    '--bin','thor-rust','--jobs','4'], cwd=root, env=env,
                   capture_output=True, text=True, timeout=600, check=True)
    binary = root/'artifacts/debug'/('thor-rust'+EXE_SUFFIX)
    require(binary.is_file(), 'missing test compiler')
    return binary



@contextlib.contextmanager
def replacing(root, filename, old, new):
    file = root/'rust/src'/filename
    require(root.resolve()!=ROOT.resolve() and file.resolve().is_relative_to(root.resolve()/'rust/src'),
            'edit belongs in an isolated copy')
    original = file.read_text()
    require(old and old!=new and original.count(old)==1, 'variant needs exactly one match')
    try:
        file.write_text(original.replace(old,new))
        yield
    finally:
        file.write_text(original)


@contextlib.contextmanager
def prior_diagnostic(root):
    """Recreate just the build-option handling from before the seed 0 fix."""
    source = (root/'rust/src/project.rs').read_text()
    start = source.index('            // This is an Odin check even when')
    stop = source.index('                // This auxiliary check diagnoses',start)
    old = """            command.args(flags.iter().filter(|flag|!flag.starts_with("-out:")));
            if self.frontend.test && !flags.iter().any(|f| f.starts_with("-build-mode:")) {
                command.arg("-build-mode:test");
            } else if !flags.iter().any(|f| f == "-no-entry-point") {
"""
    with replacing(root,'project.rs',source[start:stop],old):
        yield compile_variant(root)

