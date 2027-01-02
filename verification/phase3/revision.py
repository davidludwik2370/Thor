"""Create Lean input *data* for the reviewed compiler, never claims about its behavior."""
from pathlib import Path
import hashlib
import json


def revision(root: Path, review: dict) -> dict[str, str]:
    items = {name: value for name, value in review['inputs'].items()
             if name.split('/')[0] in {'.cargo', 'cli', 'rust', 'frontend', 'runtime', 'thor', 'thor-rust'}}
    required = {'thor', 'thor-rust', 'cli/help.json', '.cargo/config.toml',
                'rust/Cargo.toml', 'rust/Cargo.lock', 'rust/build.rs', 'rust/examples/frontend_observer.rs'}
    for folder in ['rust/src', 'rust/data', 'frontend', 'runtime']:
        for f in (root / folder).rglob('*'):
            if f.is_file() and f.suffix in {'.rs', '.odin', '.thor', '.json'}:
                required.add(f.relative_to(root).as_posix())
    if items.keys() != required:
        raise ValueError(f'Unreviewed source set change: {sorted(required ^ items.keys())[:10]}')
    for name, pin in items.items():
        f = root / name
        raw = f.read_bytes()
        if f.is_symlink() or hashlib.sha256(raw).hexdigest() != pin:
            raise ValueError(f'Changed production source: {name}')
        if b'\r' in raw or raw.decode().encode() != raw:
            raise ValueError(f'Expected exact UTF-8/LF input: {name}')
    return items


def source_module(root, items):
    # Keep each body a single string literal in Lean. Paths are relative to
    # the checkout in the kernel, even when the temporary build root differs.
    lines = ['namespace Production.Revision', 'set_option maxRecDepth 8000']
    names = []
    for i, path in enumerate(sorted(items)):
        key = 'unit' + str(i)
        lines.append(f'def {key} : String := include_str {json.dumps(str(root/path),ensure_ascii=False)}')
        names.append(f'({json.dumps(path)},{key})')
    lines.append('def sources : List (String × String) := [\n  ' + ',\n  '.join(names) + ']')
    # Supply positions only. Lean still checks every byte of both regions
    # against its independent configuration rules in P3VetConfigSource.
    verdict = 'rust/src/memory_verdict.rs'
    if verdict in items:
        data = (root/verdict).read_bytes()
        for label, marker in [('vetTableStart', b'fn covered_flag(flag: &str) -> bool {'),
                              ('vetEntryStart', b'    if project.frontend.test {\n')]:
            if data.count(marker) != 1:
                raise ValueError(f'Expected one {label} in {verdict}')
            lines.append(f'def {label} : Nat := {data.index(marker)}')
    lines.append('end Production.Revision')
    return '\n'.join(lines) + '\n'
