"""Cross-check application inputs, output manifests and map partitions.

This second inventory is deliberately independent of the semantic verdict.
A non-copy segment is a correspondence proposal, never evidence for a rewrite.
"""
from bisect import bisect_right
from collections import Counter
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from .translation_flow import quote, ls, words, boolean
    from .translation_interfaces import sdk_directory, manifest as interfaces
    from .translation_structure import Target, inventory, inputs
    from .translation_lex import scan_source
    from .translation_sites import match, require, Outside
else:
    from translation_flow import quote, ls, words, boolean
    from translation_interfaces import sdk_directory, manifest as interfaces
    from translation_structure import Target, inventory, inputs
    from translation_lex import scan_source
    from translation_sites import match, require, Outside


PROFILES = {
    'checked': (),
    'debug': ('-debug',),
    'no-assert': ('-disable-assert',),
    'release': ('-o:speed',),
    'unchecked': ('-o:speed', '-disable-assert', '-no-bounds-check', '-no-type-assert'),
}
TARGETS = [f'{os}_{arch}' for os in ('darwin', 'linux', 'windows') for arch in ('arm64', 'amd64')]
MODES = ('normal', 'required', 'aggressive', 'override')


def command_flags(command, flags):
    """Keep semantic switches identical on preflight and fresh emission."""
    if command == 'ast':
        return [x for x in flags if x.startswith('-target:')]
    if command == 'check':
        # Optimization selection alone is invalid for the check command.
        return [x for x in flags if not x.startswith('-o:')]
    return flags


def sha(data):
    return hashlib.sha256(data).hexdigest()


def map_v1(version):
    # JSON true and 1.0 compare equal to 1 in Python. Neither is a schema ID.
    return type(version) is int and version == 1


def partition(data, mapping, source, raw):
    """Check all lengths in UTF-8 bytes. Reject gaps, overlap and fictitious copies."""
    match(map_v1(mapping.get('version')) and mapping.get('encoding') == 'utf-8', 'unexpected map format')
    match(mapping['generated_sha256'] == sha(data), 'wrong generated digest')
    match(mapping['sources'] == {str(source): raw.decode()}, 'wrong source snapshot')
    n = copied = 0
    roles = Counter()
    for row in mapping['segments']:
        match(len(row) == 7, 'unexpected map row')
        lo, hi, path, start, end, role, exact = row
        match(path == str(source), 'wrong segment source')
        match(type(exact) is bool and isinstance(role, str) and role, 'invalid segment attributes')
        match(all(type(x) is int for x in (lo, hi, start, end)), 'invalid segment offset')
        match(n == lo < hi <= len(data) and 0 <= start <= end <= len(raw), 'discontinuous map or bad span')
        if exact:
            match(data[lo:hi] == raw[start:end], 'changed exact copy')
            copied += hi - lo
        roles[role] += hi - lo
        n = hi
    match(n == len(data), 'truncated map')
    return dict(bytes=n, copied=copied, roles=dict(roles), sha256=sha(data))


def native_insertions(mapping, size):
    """The application may acquire wrappers. No original bytes may move or vanish."""
    cursor = 0
    inserted = 0
    for lo, hi, _, start, end, _, exact in mapping['segments']:
        if exact and start == cursor:
            cursor = end
        else:
            match(not exact or end <= cursor, 'reordered native source')
            inserted += hi - lo
    match(cursor == size, 'missing native bytes')
    return inserted


def operations(mapping, nodes):
    """Classify every source span without presuming a rewrite is correct."""
    def index(copies):
        ends, starts = [], []
        for start, end in sorted((s[3], s[4]) for s in mapping['segments'] if s[6] or not copies):
            starts.append(start)
            ends.append(max(end, ends[-1] if ends else 0))
        return starts, ends

    exact, any_span = index(True), index(False)
    counts = Counter()
    for _, a, b, _ in nodes:
        role = 'open'
        if a == b:
            role = 'synthetic'
        else:
            for k, (starts, ends) in [('copy', exact), ('mapped', any_span)]:
                i = bisect_right(starts, a)
                if i and b <= ends[i-1]:
                    role = k
                    break
        counts[role] += 1
    return dict(counts)


def graph_code(graph, name='view', negative=False):
    def row(v):
        p = Path(v['source'])
        m = f'(.mk {words(p.parent.parts)} {quote(p.stem)} {boolean(p.suffix == ".odin")})'
        fields = ' '.join(quote(v[k]) for k in ('source','target','before','after'))
        deps = ' '.join(words(v[k]) for k in ('relative','direct','extra'))
        return f'(.mk {m} {fields} {deps})'

    program = f'def {name} : List ThorWorkspace.View := {ls(map(row, graph))}\n'
    if negative:
        return program + f'example : ¬ ThorWorkspace.Closed {name} := by decide +kernel\n'
    return program + f'example := @ThorWorkspace.compose {name} (by decide +kernel)\n'


def replay_graphs(rows, lean, script):
    script.write_text('import ThorWorkspace\nimport ThorOrigins\nset_option maxRecDepth 8192\n' + ''.join(
        graph_code(row['graph'], f'view{i}') for i, row in enumerate(rows)), encoding='utf-8')
    lean(str(script))
    for row in rows:
        row['graph_proof'] = 'ThorWorkspace.compose'


def partition_code(record, name):
    """Bound kernel reductions without changing the checked proposition."""
    spans = record['ranges']
    program, parts = [], []
    for at in range(0, len(spans) or 1, 128):
        block = spans[at:at + 128]
        lo = block[0][0] if block else 0
        hi = block[-1][1] if block else 0
        ident = f'{name}_{at}'
        value = ls(f'({a},{b})' for a, b in block)
        program.append(f'private theorem {ident} : ThorWorkspace.Block {lo} {hi} {value} := ⟨by decide +kernel⟩')
        parts.append(ident)
    while len(parts) > 1:
        parts = [f'(ThorWorkspace.join {a} {b})' for a, b in zip(parts[::2], parts[1::2])] + (
            parts[-1:] if len(parts) % 2 else [])
    program.append(f'example := ThorWorkspace.complete {record["bytes"]} {parts[0]}')
    return '\n'.join(program) + '\n'


def readonly_literals(raw, data, segments, nodes):
    """Recover simple promotions independently from their declaration bytes."""
    declarations = {(a, b): parent for kind, a, b, parent in nodes if kind == 'Declaration'}
    plain = re.compile(rb'[a-zA-Z_]\w*\s*:>\s*\[\]int\{[\d, \t]*\}')
    required = {(a,b) for a,b in declarations if plain.fullmatch(raw[a:b])}
    checked, pending, seen = [], 0, set()
    for lo, hi, _, start, end, role, exact in segments:
        if role != 'readonly-data':
            continue
        parent = declarations.get((start, end))
        match(parent is not None and not exact, 'unlinked read-only attribute')
        match((start, end) not in seen, 'duplicate read-only promotion')
        seen.add((start, end))
        top = True
        while parent >= 0:
            kind, _, _, parent = nodes[parent]
            if kind == 'Procedure':
                top = False
                break
        source = raw[start:end]
        attr = b'@(rodata)\n' if top else b'@(static, rodata)\n'
        match(data[lo:hi] == attr, 'incorrect static storage duration')
        if re.fullmatch(rb'\w+\s*:>\s*\w+', source):
            match(False, 'read-only promotion of an existing binding')
        # Keep complex constants, nested aggregates, negative and nondecimal
        # syntax outside the kernel claim. They still get a map partition.
        if not plain.fullmatch(source):
            pending += 1
            continue
        stop = hi + len(source)
        output = data[lo:stop]
        match(output == attr + source.replace(b':>', b':=', 1), 'changed read-only initializer')
        match(stop == len(data) or data[stop:stop+1] in b' \t\r\n;}', 'extended read-only initializer')
        checked.append(dict(top=top, source=source.decode('ascii'), target=output.decode('ascii'),
                            start=start, emitted=lo))
    match(required <= seen, 'missing read-only promotion')
    return dict(checked=checked, pending=pending)


def origin_goals(row):
    # No claims about parsing the SDK itself. The kernel checks each
    # selected member's relative identity when changing roots and compares
    # the resource lists occurrence by occurrence, including duplicates.
    def reference(operation, root, path):
        return f'(.mk {quote(operation)} {words(root)} {words(path)})'

    items = []
    for path, rec in row.get('support', {}).items():
        if 'overlay' in rec:
            src = rec['overlay']
            key = src['collection']
            target = Path(path).parts
            items.append((reference(key, src['root'], src['path']),
                          reference(target[1], target[:2], target)))
    for rec in row['files'].values():
        for r in rec.get('resources', []):
            items.append((reference(r['op'], [], Path(r['path']).parts),
                          reference(r['target_op'], Path(r['origin']).parts, Path(r['emitted']).parts)))
        for d in rec.get('readonly', {}).get('checked', []):
            top = boolean(d['top'])
            source, target = list(d['source'].encode()), list(d['target'].encode())
            yield (f'example : ThorOrigins.promoted {top} {source} {target} = true '
                   ':= by decide +kernel\n')
    for pos in range(0, len(items), 32):
        before, after = zip(*items[pos:pos+32])
        yield (f'example : ThorOrigins.ordered {ls(before)} {ls(after)} = true '
               ':= by decide +kernel\n')


def replay_partitions(rows, lean, script):
    # Never attach this result to a failed or partially replayed batch.
    contents, count = [], 0

    def flush():
        script.write_text('import ThorWorkspace\nimport ThorOrigins\nset_option maxRecDepth 8192\n' + ''.join(contents),
                          encoding='utf-8')
        lean(str(script))
        contents.clear()

    for row in rows:
        for goal in origin_goals(row):
            contents.append(goal)
            count += 128
            if count >= 4096:
                flush()
                count = 0
        for file in row['files'].values():
            contents.append(partition_code(file, f'chunk{len(contents)}'))
            count += len(file['ranges'])
            if count >= 4096:
                flush()
                count = 0
    if contents:
        flush()
    for row in rows:
        row['partition_proof'] = 'ThorWorkspace.complete'
        row['origin_checks'] = dict(
            resources=sum(len(f.get('resources', [])) for f in row['files'].values()),
            overlays=sum('overlay' in f for f in row.get('support', {}).values()),
            literal_promotions=sum(len(f.get('readonly', {}).get('checked', [])) for f in row['files'].values()),
            other_promotions=sum(f.get('readonly', {}).get('pending', 0) for f in row['files'].values()),
        )


def surface(data):
    """Independently partition the target and extract package/import spellings."""
    tokens = []
    pos = 0
    for word in scan_source(data, thor=False):
        match(pos == word.start < word.end and data[pos:word.end] == word.text.encode(), 'incomplete target')
        pos = word.end
        if not word.trivia:
            tokens.append(word.text)
    match(pos == len(data), 'truncated target')
    declared, imports = [], []
    for i, word in enumerate(tokens):
        if word == 'package':
            match(i + 1 < len(tokens), 'missing package name')
            declared.append(tokens[i + 1])
        if word == 'import' and not (i and tokens[i-1] == 'foreign'):
            j = i + 1
            if j < len(tokens) and not tokens[j].startswith('"'):
                j += 1
            require(j < len(tokens) and tokens[j].startswith('"'), 'unmodeled import syntax')
            imports.append((tokens[i + 1] if j == i + 2 else '', tokens[j][1:-1]))
    match(len(declared) == 1, 'expected one target package name')
    return declared[0], imports, len(tokens)


RESOURCE_CALLS = {'load', 'load_hash', 'load_directory', 'exists'}


def resource_uses(data, thor):
    tokens = [t for t in scan_source(data, thor=thor) if not t.trivia]
    for i, tag in enumerate(tokens):
        if tag.text != '#' or i + 1 == len(tokens) or tokens[i+1].text not in RESOURCE_CALLS:
            continue
        require(i+4 < len(tokens) and tokens[i+2].text == '(' and
                tokens[i+3].kind == 'string' and tokens[i+4].text in (',', ')'),
                f'nonliteral resource at byte {tag.start}')
        name = tokens[i+3]
        # Restrict escapes to the generated JSON representation. Odin
        # escape sequences and collection paths need their own resolution.
        if thor:
            require(name.text[0] in ('"', '`') and '\\' not in name.text,
                    f'unsupported resource literal at byte {name.start}')
            value = name.text[1:-1]
        else:
            require(name.text.startswith('"'), 'expected a generated resource string')
            value = json.loads(name.text)
        yield tokens[i+1].text, value, [name.start, name.end]


def observe_resource(path, existence_only=False):
    require(not path.is_symlink() and path.resolve() == path, 'resource path crosses a symlink')
    if not path.exists():
        return {'kind': 'missing'}
    if existence_only:
        return {'kind': 'present'}
    if path.is_file():
        return dict(kind='file', sha256=sha(path.read_bytes()))
    require(path.is_dir(), 'resource must be a file or directory')
    return dict(kind='directory', members={p.name: observe_resource(p) for p in sorted(path.iterdir())})


def resource_inputs(source, raw):
    if source.suffix == '.odin':
        # Native Odin has its own resource resolution.
        return []
    result = []
    for op, relative, span in resource_uses(raw, True):
        require(':' not in relative and '\x00' not in relative and not Path(relative).is_absolute()
                and all(x not in ('', '.', '..') for x in relative.split('/')),
                f'unmodeled resource path at byte {span[0]}')
        path = source.parent / relative
        result.append(dict(op=op, path=relative, source=span, origin=source.parent.as_posix(),
                           observation=observe_resource(path, op == 'exists')))
    return result


def check_resources(source, raw, data, segments, before=None):
    expected = resource_inputs(source, raw)
    if before is not None:
        match(before == expected, f'resource input changed during emission at {source}')
    if source.suffix == '.odin':
        return []
    emitted = list(resource_uses(data, False))
    match(len(expected) == len(emitted), f'resource use count changed at {source}')
    checked = []
    for old, (op, value, span) in zip(expected, emitted):
        actual = Path(value)
        match(old['op'] == op and actual == source.parent / old['path'] and actual.is_absolute(),
              f'redirected resource at {source} byte {old["source"][0]}')
        match(any([lo,hi] == span and [a,b] == old['source'] and kind == 'resource' and not exact
                  for lo,hi,_,a,b,kind,exact in segments), f'wrong resource origin at {source}')
        checked.append(dict(old, target=span, target_op=op, emitted=actual.as_posix()))
    return checked


class ArtifactInputs:
    """Keep observations alive after the temporary output tree has gone away."""

    def __init__(self):
        self.files = {}
        self.folders = {}
        self.assets = {}
        self.dependencies = []

    def observe(self, path, data):
        digest = sha(data)
        match(self.files.setdefault(path, digest) == digest, f'input changed during emission at {path}')

    def capture(self, entry, structure, root):
        self.dependencies.append((root, structure['libraries'], structure['interfaces']))
        base = entry if entry.is_dir() else entry.parent
        paths = {(base/k).resolve() for k in [*structure['files'], *structure['excluded']]}
        runtime = {root/'runtime'/k for k in structure['runtime_files']}
        folders = {p.parent for p in paths | runtime if p != entry}
        for folder in folders:
            members = tuple(inputs(folder))
            match(self.folders.setdefault(folder, members) == members, f'changed directory at {folder}')
        for p in paths | runtime:
            self.observe(p, p.read_bytes())
        result = {}
        for k in structure['files']:
            p = (base/k).resolve()
            values = resource_inputs(p, p.read_bytes())
            if values:
                match(self.assets.setdefault(p, values) == values, f'changed resources at {p}')
            result[k] = values
        return result

    def check(self):
        for p, expected in self.files.items():
            match(p.is_file() and not p.is_symlink() and sha(p.read_bytes()) == expected,
                  f'input changed during replay at {p}')
        for folder, members in self.folders.items():
            match(tuple(inputs(folder)) == members, f'package membership changed at {folder}')
        for p, expected in self.assets.items():
            match(resource_inputs(p, p.read_bytes()) == expected, f'resource changed during replay at {p}')
        for root, labels, expected in self.dependencies:
            match(interfaces(root, labels) == expected, 'library inputs changed during replay')


def audit(entry, out, target, flags, structure, runtime, *, snapshots=None, resources=None, guard=None):
    manifest = json.loads((out / 'thor-manifest.json').read_bytes())
    match(Path(manifest['entry']).resolve() == entry, 'different entry point')
    actual = [x for x in manifest['odin_flags'] if not x.startswith('-collection:')]
    if 'thor:app' in structure['libraries']:
        flags = [*flags, f'-define:THOR_APP_SOURCE_ROOT={entry if entry.is_dir() else entry.parent}']
    match(actual == list(flags), f'unexpected Odin configuration {actual}')
    project_dirs = [x for x in manifest['odin_flags'] if x.startswith('-collection:__thor_project=')]
    match(project_dirs == [f'-collection:__thor_project={out}'], 'wrong project collection')
    paths = manifest['generated']
    match(len(set(paths)) == len(paths), 'duplicate output in manifest')
    root = entry if entry.is_dir() else entry.parent
    active = structure['files']
    excluded = structure['excluded']
    app = {(root / k).resolve(): k for k in [*active, *excluded]}
    match(len(app) == len(active) + len(excluded), 'duplicate application member')
    members = set(inputs(entry))
    support = {runtime / k for k in structure['runtime_files']}
    # Application and runtime sources retain their path below the common
    # directory. SDK overlays have a separate manifest and are trusted.
    origins = [root, *(x.parent for x in app), *(x.parent for x in support if x.suffix == '.thor')]
    common = Path(os.path.commonpath(origins))
    base = common.parent if common.name != out.name else common
    expected = {}
    for src in app.keys() | {p for p in support if p.suffix == '.thor'}:
        path = src.relative_to(base).with_suffix('.odin').as_posix()
        match(path not in expected, 'source stem collision')
        expected[path] = src
    generated = {p.relative_to(out).as_posix() for p in out.rglob('*')
                 if p.name.endswith(('.odin', '.odin.map.json')) and p.is_file()}
    recorded = {p for p in paths if p.endswith(('.odin', '.odin.map.json'))}
    match(generated == recorded, 'output manifest differs from disk')
    files = {p for p in generated if p.endswith('.odin')}
    match(all(p[:-9] in files for p in generated - files), 'orphan source map')
    app_records, other, graph = {}, {}, []
    sdk = sdk_directory(runtime.parent)
    for path in sorted(files):
        output = out / path
        src = expected.pop(path, None)
        overlay = src is None
        if overlay:
            parts = Path(path).parts
            require(len(parts) >= 4 and parts[0].startswith('.thor-sdk-linked-'), f'unexpected generated path {path}')
            if parts[1] == 'odin':
                require(sdk is not None, 'unknown Odin SDK')
                src = sdk.joinpath(*parts[2:])
            else:
                match(parts[1] == 'collection-' + sha(str(runtime).encode())[:12], 'unknown SDK overlay')
                src = runtime.joinpath(*parts[2:])
            require(src.is_file() and src.resolve() == src, 'unknown overlay source')
            if guard is not None:
                guard.observe(src, src.read_bytes())
            origin = dict(collection=parts[1], root=(sdk if parts[1] == 'odin' else runtime).parts,
                          path=src.parts)
            if path + '.map.json' not in generated:
                data = output.read_bytes()
                match(data == src.read_bytes(), f'changed untracked SDK file {path}')
                other[path] = dict(bytes=len(data), copied=len(data), roles={'sdk': len(data)},
                                   sha256=sha(data), overlay=origin)
                continue
        match(path + '.map.json' in generated, 'missing source map')
        mapping = json.loads(Path(str(output) + '.map.json').read_bytes())
        match(Path(mapping['generated']) == output, 'misdirected map')
        if overlay and len(mapping['sources']) == 1:
            # On case-insensitive volumes Odin can canonicalize the SDK spelling.
            reported = Path(next(iter(mapping['sources'])))
            match(reported.is_absolute() and src.samefile(reported), 'wrong SDK source')
            src = reported
        raw, data = src.read_bytes(), output.read_bytes()
        if guard is not None:
            guard.observe(src, raw)
        record = partition(data, mapping, src, raw)
        if src not in app:
            if overlay:
                record['overlay'] = origin
            other[path] = record
            continue
        key = app[src]
        source = (active if key in active else excluded)[key]
        match(source['sha256'] == sha(raw), 'source changed during emission')
        if key in excluded:
            match(data == raw, f'changed inactive source {key}')
            match(target.select(output, data) == source['reason'], f'changed exclusion for {key}')
        else:
            match(target.select(output, data, package=src != entry) is None, f'deselected output at {key}')
            if src.suffix == '.odin':
                record['native_insertions'] = native_insertions(mapping, len(raw))
            record['resources'] = check_resources(
                src, raw, data, mapping['segments'], resources[key] if resources is not None else None)
            record['readonly'] = readonly_literals(raw, data, mapping['segments'], source['operations'])
            record['operations'] = operations(mapping, source['operations'])
            pkg, imports, count = surface(data)
            match(pkg == source['package'], f'changed package at {key}')
            record.update(tokens=count, imports=imports)
            if snapshots is not None:
                snapshots[key] = (src, raw, data, mapping['segments'])
            local = []
            for dep in source['imports']:
                if ':' not in dep:
                    folder = (src.parent / dep).resolve()
                    members.update(inputs(folder))
                    local.append('__thor_project:' + folder.relative_to(base).as_posix())
            redirects = {'__thor_project:' + x.parent.relative_to(base).as_posix()
                         for x in support if x.suffix == '.thor'}
            direct, extra = [], []
            for alias, dep in imports:
                # All modeled local edges have been relocated to the
                # application collection. Do not drop a raw relative edge.
                require(':' in dep, f'unmodeled relative target import at {key}')
                if not dep.startswith('__thor_project:') or dep in redirects:
                    continue
                if re.fullmatch(r'__thor_[0-9a-f]{12}_(context_package|import|checked_package)_\d+', alias):
                    match(dep in local, f'unknown generated dependency at {key}')
                    extra.append(dep)
                else:
                    direct.append(dep)
            match(direct == local, f'changed local dependencies at {key}')
            prefix = '__thor_project:' + root.relative_to(base).as_posix() + '/'
            require(all(x.startswith(prefix) for x in direct + extra), 'dependency outside project root')
            graph.append(dict(source=Path(key).as_posix(), target=output.relative_to(out/root.relative_to(base)).as_posix(),
                              before=source['package'], after=pkg,
                              relative=[x for x in source['imports'] if ':' not in x],
                              direct=[x[len(prefix):] for x in direct], extra=[x[len(prefix):] for x in extra]))
        record['ranges'] = [s[:2] for s in mapping['segments']]
        app_records[key] = record
    match(members == app.keys(), 'package membership changed during emission')
    match(app_records.keys() == set(app.values()), 'missing emitted application source')
    match(not expected, 'missing generated runtime')
    return dict(files=app_records, support=other, active_files=len(active),
                operations=sum(len(f['operations']) for f in active.values()),
                scope='artifact inventory', graph=graph, semantic_verdict=None)


def collect(compiler, path, mode='normal', profile='checked', target=None, cache=None, *, snapshots=None, guard=None):
    entry = path.resolve()
    runtime = Path(os.environ.get('THOR_ROOT', Path(__file__).resolve().parents[1])).resolve()
    host = Target.host(entry)
    require(mode in MODES and profile in PROFILES and (target is None or target in TARGETS), 'unknown configuration')
    selection = Target(*target.split('_'), host.project) if target else host
    flags = [*PROFILES[profile], *(['-target:' + target] if target else [])]
    with tempfile.TemporaryDirectory(prefix='thor-artifacts-') as tmp:
        out = Path(tmp).resolve() / 'out' if entry.name != 'out' else Path(tmp).resolve() / 'emitted'

        def run(cmd, *extra):
            args = [str(compiler.resolve()), cmd, str(entry), '--output-dir', str(out), '--comptime=' + mode]
            if cache:
                args.extend(['--cache-dir', str(cache.resolve())])
            # ast consumes selection flags only. The manifest must carry
            # every backend flag requested from the transpiler.
            options = command_flags(cmd, flags)
            proc = subprocess.run([*args, *extra, *options], cwd=tmp, capture_output=True, timeout=180,
                                  env=dict(os.environ, THOR_ROOT=str(runtime)))
            if proc.returncode:
                detail = proc.stderr.decode(errors='replace')
                if target and 'Compile-time execution supports native targets only' in detail:
                    raise Outside(f'{target} requires native compile-time execution. ' + detail.strip())
                raise RuntimeError(f'thor {cmd} failed: ' + detail)
            return proc.stdout

        front = json.loads(run('ast'))
        structure = inventory(entry, front['sources'], selection, runtime / 'runtime')
        guard = guard if guard is not None else ArtifactInputs()
        resources = guard.capture(entry, structure, runtime)
        run('transpile', '--source-maps')
        pairs = {} if snapshots is not None else None
        evidence = audit(entry, out, selection, flags, structure, runtime / 'runtime', snapshots=pairs,
                         resources=resources, guard=guard)
        guard.check()
        if pairs is not None:
            # Expose only the original bytes of active application units,
            # after the entire manifest and all map partitions have passed.
            parsed = {Path(s['path']).resolve(): s['frontend'] for s in front['sources']}
            snapshots.update({k: (p, src, parsed[p], dst, spans)
                              for k, (p, src, dst, spans) in pairs.items()})
        evidence.update(comptime=mode, profile=profile, target=vars(selection))
        return evidence
