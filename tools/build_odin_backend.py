#!/usr/bin/env python3
"""Build Thor's private Odin backend from the reviewed upstream release. No network or in-place updates."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

BASE = '0cb00f88951f916d16aa08739f4550b7a975e555'
TAG = 'dev-2026-12a'
VERSION = 'dev-2026-12:' + BASE[:9]
MARKER = 'thor-odin-backend.json'
SOURCES = {
    'src/check_escape.cpp': 'b8ec1ef7c41919826195d2c2c2184af941067a3e9686c422de42bd4ee8e922c2',
    'src/entity.cpp': 'd42eb0d4031f559cffb40f4af1076ea0e1d840e4d8b41c09e21d6ccd9d0a88a4',
    'src/llvm_backend_general.cpp': '6a6ee53e10d475022ee2cd5c1481dca106b3d3c39d16157dfd6a4139147f1f3d',
    'src/llvm_backend_proc.cpp': '80f2bcd41cd760b96403a2b7bb0c626b71409e4e4c429221872d940119f54090',
    'src/llvm_backend_stmt.cpp': '28520066f91ba04af2036decead84a36f0e01aba8fb08d71713f8587c314df85',
    'src/thread_pool.cpp': '7edf8377f50854133c915afb19e948d2b13d8820309e20d707dcc76aa807ac2f',
}


PATCHED_SOURCES = {
    **SOURCES,
    'src/check_escape.cpp': 'facd7cc2f28d117f6092afeee6082f373be7221e8ad9b1b60f0f343ce60e3f80',
    'src/llvm_backend_general.cpp': 'ed1e20d3b1527b102b3aec7fcd5f7003c3adf1c0ccabadf023c364ee3554d5a6',
    'src/llvm_backend_proc.cpp': '46d43b633967142248f48d18901f0c2e566be30a02f388c7536adbf71da5e363',
}


def verify_sources(tree, *, patched=False):
    # These sources include the two reliability fixes and assignment lowering.
    for name, expected in (PATCHED_SOURCES if patched else SOURCES).items():
        if hashlib.sha256((tree/name).read_bytes().replace(b'\r\n', b'\n')).hexdigest() != expected:
            raise ValueError('Unexpected compiler source: ' + name)


def apply_backend_fixes(tree):
    """Apply only to the disposable build tree, keeping the SDK unchanged."""
    verify_sources(tree)
    # The optimizer snapshots loop effects before LLVM emits each call.
    # Mirror lb_build_call_expr for disabled direct calls, including arguments.
    # An indirect call through a value must still have its effects checked.
    escape = tree/'src/check_escape.cpp'
    old = ('\t\t} else if (tv.mode != Addressing_Type && !escape_range_snapshot_call(s, ce->proc)) {\n'
           '\t\t\treturn false;')
    new = ('\t\t} else if (tv.mode != Addressing_Type) {\n'
           '\t\t\tEntity *callee = entity_of_node(unparen_expr(ce->proc));\n'
           '\t\t\tif (callee != nullptr && (callee->flags & EntityFlag_Disabled)) {\n'
           '\t\t\t\treturn true;\n'
           '\t\t\t}\n'
           '\t\t\tif (!escape_range_snapshot_call(s, ce->proc)) {\n'
           '\t\t\t\treturn false;\n'
           '\t\t\t}')
    text = escape.read_text(encoding='utf-8')
    if text.count(old) != 1:
        raise ValueError('Unexpected range snapshot site')
    escape.write_text(text.replace(old, new), encoding='utf-8')
    edits = (
        # LLVM can reuse a static stack address at subsequent references.
        # The alloca's declaration line then interrupts an unrelated step.
        ('src/llvm_backend_general.cpp',
         'LLVMValueRef val = LLVMBuildAlloca(p->builder, llvm_type, name);',
         '\n\tif (build_context.ODIN_DEBUG) LLVMInstructionSetDebugLoc(val, nullptr);'),
        # Keep callers in address-sanitized stacks, including small forwarding
        # functions which no longer create their own stack temporaries.
        ('src/llvm_backend_proc.cpp',
         'lb_add_attribute_to_proc(m, p->value, "sanitize_address");',
         '\n\t\t\tlb_add_attribute_to_proc_with_string(m, p->value, str_lit("frame-pointer"), str_lit("all"));'),
    )
    for name, anchor, tail in edits:
        path = tree/name
        text = path.read_text(encoding='utf-8')
        if text.count(anchor) != 1:
            raise ValueError('Unexpected debug fix site: ' + name)
        path.write_text(text.replace(anchor, anchor + tail), encoding='utf-8')
    verify_sources(tree, patched=True)


def verify_sdk(tree):
    # Preserve the exact library bodies the memory checker reviewed.
    pin = Path(__file__).resolve().parents[1]/'rust/data/noalloc-io-sdk.json'
    refs = json.loads(pin.read_bytes())
    if (refs.get('revision') or refs['reviewed_sdk_revision']) != BASE or not refs['sdk']:
        raise ValueError('Expected SDK review for ' + BASE)
    for name, expected in refs['sdk'].items():
        if hashlib.sha256((tree/name).read_bytes().replace(b'\r\n', b'\n')).hexdigest() != expected:
            raise ValueError('Unexpected SDK source: ' + name)


def materialize_assets(tree, source):
    # Read only the checked-out bytes matching each tracked LFS pointer.
    # A vendor symlink outside the SDK breaks canonical import verification.
    for folder in ('vendor', 'shared', 'bin'):
        for target in (tree/folder).rglob('*'):
            if target.is_symlink() or not target.is_file() or target.stat().st_size > 1024:
                continue
            info = target.read_bytes()
            if not info.startswith(b'version https://git-lfs.github.com/spec/v1'):
                continue
            relative = target.relative_to(tree)
            asset = source/relative
            fields = dict(line.split(b' ', 1) for line in info.splitlines())
            if asset.stat().st_size != int(fields[b'size']):
                raise ValueError(f'Missing or modified LFS asset {relative}. Run git lfs pull.')
            shutil.copyfile(asset, target)
            if fields[b'oid'] != b'sha256:' + hashlib.sha256(target.read_bytes()).hexdigest().encode():
                raise ValueError(f'Unexpected LFS contents for {relative}')


def build(source, output):
    if os.name != 'posix':
        raise ValueError('This local build uses the Unix Odin build script')
    source = source.resolve(strict=True)
    if output.exists() or output.is_symlink():
        raise FileExistsError(f'Refusing to overwrite {output}')

    def git(*args):
        return subprocess.check_output(['git', '-C', source, *args],
                                       env=dict(os.environ, GIT_LFS_SKIP_SMUDGE='1'))

    if git('rev-parse', 'HEAD').decode().strip() != BASE:
        raise ValueError('Expected a local Odin checkout at ' + BASE)
    # Work only on tracked sources. Keep the installed compiler and any
    # local edits out of the build. Vendor binaries can be Git LFS assets.
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent, prefix='.build-odin-') as temporary:
        tmp = Path(temporary).resolve()
        tree, sdk = tmp/'build', tmp/'sdk'
        tree.mkdir()
        sdk.mkdir()
        archive = tmp/'source.tar'
        git('archive', '-o', str(archive), BASE, 'build_odin.sh', 'src', 'LICENSE', 'base', 'core', 'vendor', 'shared', 'bin')
        subprocess.run(['tar','-xf',archive],cwd=tree,check=True)
        materialize_assets(tree, source)
        apply_backend_fixes(tree)
        verify_sdk(tree)
        script = tree/'build_odin.sh'
        text = script.read_text()
        # The source archive has no .git directory. Pin the commit month
        # so a later rebuild has the same version and frontend cache key.
        fallback = 'GIT_DATE=$(date +"%Y-%m")'
        if text.count(fallback) != 1:
            raise ValueError('Unexpected Odin build script')
        script.write_text(text.replace(fallback, 'GIT_DATE=2026-12'))
        env = dict(os.environ, CPPFLAGS='-DGIT_SHA="' + VERSION.split(':')[1] + '"')
        env.pop('ODIN_ROOT', None)
        subprocess.run(['sh', 'build_odin.sh', 'release'], cwd=tree, env=env, check=True)
        for item in ('odin', 'LICENSE', 'base', 'core', 'src', 'vendor', 'shared', 'bin'):
            (tree/item).rename(sdk/item)
        tool = sdk/'odin'
        version = subprocess.check_output([tool, 'version'], env=env, text=True)
        if not version.strip().endswith(' version ' + VERSION):
            raise ValueError('Wrong backend identity ' + version)
        if Path(subprocess.check_output([tool, 'root'], env=env, text=True).strip()).resolve() != sdk:
            raise ValueError('Unexpected SDK root')
        details = dict(tag=TAG, revision=BASE, version=VERSION, sources=PATCHED_SOURCES,
                       upstream_sources=SOURCES, debug_fixes=['alloca-location', 'address-frame-pointers'],
                       optimizer_fixes=['elide-disabled-range-calls'],
                       executable_sha256=hashlib.sha256(tool.read_bytes()).hexdigest())
        (sdk/MARKER).write_text(json.dumps(details,indent=2)+'\n')
        (sdk/'.gitignore').write_text('*\n')
        if output.exists() or output.is_symlink():
            raise FileExistsError(output)
        sdk.rename(output)
        print(output/'odin', VERSION)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='local dev-2026-12a checkout with Git LFS assets')
    parser.add_argument('output', type=Path, help='new private SDK directory on the same machine')
    args = parser.parse_args()
    build(args.source, args.output)
