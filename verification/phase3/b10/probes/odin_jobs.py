"""Local discrimination checks for the proposed Odin contracts, outside the theorem."""
from pathlib import Path
import subprocess
import tempfile


def invoke(root, *args, reject=None):
    p = subprocess.run(args, cwd=root, text=True, capture_output=True, timeout=90)
    if reject is None:
        good = p.returncode == 0
    else:
        good = p.returncode > 0 and reject in p.stderr + p.stdout
    if not good:
        raise RuntimeError((args, p.returncode, p.stdout[:400], p.stderr[:600]))
    return p.stdout.strip()


def exercise(root, flags):
    collection = root / 'test collection'
    lib = collection / 'ops'
    lib.mkdir(parents=True)
    dep = lib / 'ops.odin'
    app = root / 'main.odin'
    app.write_text('''package main
import "core:fmt"
import "trial:ops"
when ODIN_BUILD_MODE == .Object {
    #panic("job selected object")
}
main :: proc() { fmt.println(ops.scale(3)) }
''')
    args = ['main.odin', '-file', f'-collection:trial={collection}']
    checks = [f for f in flags if not f.startswith('-o:')]
    out = root / 'app'
    product = [*args, *flags, '-out:app']
    for scalar in (4, 5):
        dep.write_text(f'package ops\nscale :: proc(x: int) -> int {{ return {scalar}*x }}\n')
        invoke(root, 'odin', 'check', *args, *checks)
        invoke(root, 'odin', 'build', *product)
        result = invoke(root, str(out))
        if result != str(3 * scalar):
            raise RuntimeError(('execution', flags, scalar, result))
        out.unlink()
    invoke(root, 'odin', 'build', *product, '-build-mode:obj', reject='job selected object')
    dep.write_text('package ops\nscale :: proc(x: int) -> int { return NoSuchValue }\n')
    for missing in (False, True):
        if missing:
            dep.unlink()
            lib.rmdir()
        marker = 'ops' if missing else 'NoSuchValue'
        invoke(root, 'odin', 'check', *args, *checks, reject=marker)
        invoke(root, 'odin', 'build', *product, reject=marker)
        if out.exists():
            raise RuntimeError(('unexpected executable', flags, missing))


if __name__ == '__main__':
    print(invoke(Path.cwd(), 'odin', 'version'), flush=True)
    for options in ([], ['-disable-assert'], ['-disable-assert', '-no-bounds-check', '-o:speed']):
        with tempfile.TemporaryDirectory() as directory:
            exercise(Path(directory), options)
        print('passed', options, flush=True)
