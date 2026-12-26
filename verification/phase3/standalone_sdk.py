"""Compare the SDK-linked packages under the standalone theorem's settings.

The compiler can prepare a parallel SDK for its own build. The independent
Odin process must still run against its original SDK, with collections only.
Run this module directly to require successful standalone generation.
"""
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from . import standalone


def snapshot(cwd, package):
    """Record generated files and link text without traversing SDK links."""
    if package.is_symlink() or not package.is_dir() or package.resolve() != package:
        raise RuntimeError('Expected a local generated package')
    manifest = standalone.output_manifest(cwd, package)
    if manifest.parent != package or manifest.is_symlink():
        raise RuntimeError('Expected the manifest at the generated package')
    data = json.loads(manifest.read_bytes())
    env = data['odin_environment']
    if not env:
        return standalone.observe(package, True), standalone.collection_args(cwd, package), None
    if set(env) != {'ODIN_ROOT'}:
        raise RuntimeError('Unexpected environment change')
    sdk = Path(env['ODIN_ROOT'])
    if (sdk.name != 'odin' or sdk.parent.parent != package
            or not re.fullmatch(r'\.thor-sdk-linked-[0-9a-f]{12}', sdk.parent.name)
            or not sdk.is_dir() or sdk.resolve(strict=True) != sdk):
        raise RuntimeError('Expected a generated SDK mirror below the output')
    # The name of the mirror is used only for inspection. Do not pass
    # ODIN_ROOT, change the native tool or add a fallback command.
    files = {}
    for child in package.rglob('*'):
        key = child.relative_to(package)
        if child.is_symlink():
            if not child.is_relative_to(sdk):
                raise RuntimeError('Unexpected redirected package member')
            files[key] = child.readlink()
        elif child.is_file():
            files[key] = child.read_bytes()
    return files, standalone.collection_flags(cwd, manifest, data), sdk.relative_to(package)


MIRRORS = {'core:math': 'core/math/math_basic.odin', 'core:time': 'core/time/time.odin'}


def compare(cwd, package, expected, run=subprocess.run, *, module='core:math'):
    """Return the name of a missing checked SDK declaration, or None on success."""
    files, flags, sdk = snapshot(cwd, package)
    native = run(['odin', 'run', package, *flags], cwd=cwd, text=True,
                 capture_output=True, timeout=90)
    if snapshot(cwd, package) != (files, flags, sdk):
        raise RuntimeError('Generated package changed during the standalone test')
    if native.returncode == 0:
        if native.stdout != expected:
            raise RuntimeError(f'Unexpected output {native.stdout!r}')
        return None
    # A tracked disagreement needs evidence in the diagnostic, the
    # emitted caller and the private mirror. Never classify arbitrary
    # errors or a failed launch as the tracked missing declaration.
    cause = re.compile(r"'(__thor_[0-9a-f]{12}_checked_[0-9]+)' is not declared by '([^']+)'")
    secondary = "Mixture of 'field = value' and value elements in a procedure call is not allowed"
    if sdk is None or native.returncode != 1:
        raise RuntimeError(native.stderr)
    source = files.get(sdk / MIRRORS[module])
    helpers = []
    sites = set()
    for line in native.stderr.splitlines():
        location, marker, reason = line.partition(' Error: ')
        if not marker:
            continue
        site = location.rsplit(':', 1)[0]
        if reason.strip() == secondary and site in sites:
            continue
        hit = cause.fullmatch(reason.strip())
        if not hit:
            raise RuntimeError(native.stderr)
        name, alias = hit.groups()
        if not any(isinstance(v, bytes) and k.parent == Path('.') and k.suffix == '.odin'
                   and f'import {alias} "{module}"'.encode() in v and f'{alias}.{name}('.encode() in v
                   for k, v in files.items()):
            raise RuntimeError(native.stderr)
        if not isinstance(source, bytes) or f'{name} :: proc'.encode() not in source:
            raise RuntimeError(native.stderr)
        helpers.append(name)
        sites.add(site)
    if not helpers:
        raise RuntimeError(native.stderr)
    return ', '.join(helpers)


CASES = {
    'nominal-timed': 'true',
    'pure_calls': 'Transitive fn/proc calls passed at compile time and runtime.',
    'atcall': '6 6', 'compose': '10 5', 'half': '1.414 1.414 true',
    'negative': '-0 -0 -0 -0', 'root': '3 1.4142135623730951 0.3535533905932738',
    'single': '1.4142135 1.4142135 true',
}


def module_for(name):
    return 'core:time' if name == 'nominal-timed' else 'core:math'


def source(name):
    if name == 'nominal-timed':
        return standalone.HERE / 'fixtures' / name / 'main.thor'
    if name == 'pure_calls':
        return standalone.THOR.parent / 'examples/pure_calls/demo.thor'
    return standalone.HERE / 'fixtures' / ('finite-' + name) / 'main.thor'


def main():
    failed = False
    for name, expected in CASES.items():
        with tempfile.TemporaryDirectory(prefix='thor-sdk-case-') as tmp:
            cwd = Path(tmp).resolve()
            origin = source(name)
            shutil.copyfile(origin, cwd / origin.name)
            result = subprocess.run([standalone.THOR, 'transpile'], check=True,
                                    capture_output=True, text=True, cwd=cwd, timeout=90)
            module = module_for(name)
            missing = compare(cwd, Path(result.stdout.strip()), expected + '\n', module=module)
            if missing:
                print(f'{name} failed standalone Odin, missing {module} member {missing}')
                failed = True
            else:
                print(f'{name} passed standalone Odin')
    return int(failed)


if __name__ == '__main__':
    raise SystemExit(main())
