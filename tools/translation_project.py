"""Build and replay a closed, single-configuration project certificate."""

from collections import Counter
from dataclasses import dataclass, field, replace
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess
import tempfile

if __package__:
    from .program_accounting import TokenMismatch, ledger
    from .translation_structure import Target
    from .translation_lex import line_column
    from .translation_interfaces import project_manifest, support_imports, check_ledger
    from .translation_flow import HEADER, Plan, Reader, Symbols, canon, quote, ls, words, boolean
    from .translation_sites import Outside, Mismatch, require, match
else:
    from program_accounting import TokenMismatch, ledger
    from translation_structure import Target
    from translation_lex import line_column
    from translation_interfaces import project_manifest, support_imports, check_ledger
    from translation_flow import HEADER, Plan, Reader, Symbols, canon, quote, ls, words, boolean
    from translation_sites import Outside, Mismatch, require, match


# These sources form the trusted library side of the interface. Never
# automatically extend it to another file discovered by the compiler.
LIBRARY = {
    'basic/basic.thor': '0fc3920323d24c3549ed54ac3beab4ddda6cb04454857110a7b3f6599809f24e',
    'parallel/pmap.thor': '73eeb64d3fd10aa302e016db6bfc02dc0d79b2d745be0e68fbac24c544cdf362',
    'intrinsics/intrinsics.thor': '7c55abebc6d203337e003ac225dcd4448ab6c333d2278ecc98bf4364b3b0aa3c',
}


def sha(raw):
    return hashlib.sha256(raw.encode()).hexdigest()


def source_files(path):
    if path.is_file():
        require(path.suffix == '.thor', 'expected a .thor file')
        return [path]
    require(path.is_dir(), f'missing package {path}')
    files = sorted(path.glob('*.thor'))
    require(files or any(path.glob('*.odin')), f'no sources in {path.name}')
    files += sorted(path.glob('*.odin'))
    require(len({f.stem for f in files}) == len(files), 'Thor/Odin output stem collision')
    require(not any(f.is_symlink() for f in files), 'source symlinks need path resolution')
    return files


def located(path, raw, exc):
    reason = str(exc)
    pos = re.match(r'source byte (\d+), ', reason)
    if pos:
        offset = int(pos[1])
        data = raw.encode()
        if offset <= len(data) and (offset == len(data) or data[offset] & 0xc0 != 0x80):
            line, col = line_column(data, offset)
            return f'{path}({line}:{col}) {reason[pos.end():]}'
    return f'{path} {reason}'


def mismatch_site(plan, section, pair, error):
    """Refine a failed comparison only. Never use candidate tokens or a
    producer's offset claims to identify a Thor expression.
    """
    if not isinstance(error, TokenMismatch) or error.side != 'target':
        return None
    _, _, frontend, _ = pair
    nodes = frontend['nodes']
    group, index = error.expected, error.index
    # The grammar names access helpers by the source expression's byte
    # interval. For a capture argument use the innermost enclosing call.
    if error.role in ('path-helper', 'index-helper', 'cell-helper'):
        label = group[0]
    else:
        stack = []
        for i, token in enumerate(group[:index]):
            if token == '(':
                stack.append(group[i-1] if i else '')
            elif token == ')' and stack:
                stack.pop()
        labels = [group[index], *reversed(stack)]
        label = next((s for s in labels if s.startswith(('__access_', '__address_'))), '')
    helper = re.fullmatch(r'__(?:access|address)_(\d+)_(\d+)', label)
    if helper:
        start, end = map(int, helper.groups())
        for n in nodes:
            if (n['start'], n['end']) == (start, end):
                if n['kind'] == 'Index':
                    return 'subscript', n['roles']['index']
                if n['kind'] == 'Slice':
                    return 'slice', [start, end]

    # A copied declaration may contain several identical extents. Match
    # the entire expected group and then use the token ordinal within it.
    # If two source groups fit, retain the ordinary enclosing diagnostic.
    if error.role in ('procedure', 'statement', 'phase'):
        matches = []
        for part in ledger(section, 'source', plan.source):
            first, last = part['tokens']
            words = plan.source[first:last]
            if part['role'] != error.role:
                continue
            # A staged initializer is rewritten, but preserves the binding
            # and separator. Do not choose between same-named declarations.
            if error.role == 'phase':
                if [w.text for w in words[:2]] == group[:2]:
                    matches.append(part['span'])
            elif [w.text for w in words] == group:
                matches.append(words[index].start)
        if len(matches) == 1:
            if error.role == 'phase':
                a, b = matches[0]
                sites = [n for n in nodes if n['kind'] in ('Run', 'Runtime')
                         and a <= n['start'] < n['end'] <= b]
                if len(sites) == 1:
                    return 'initializer', [sites[0]['start'], sites[0]['end']]
                return None
            for kind, role, name in [('ArrayType', 'len', 'array length'), ('Declaration', 'type', 'type')]:
                spans = [n['roles'][role] for n in nodes if n['kind'] == kind and n['roles'].get(role)]
                inside = [s for s in spans if s[0] <= matches[0] < s[1]]
                if inside:
                    return name, min(inside, key=lambda s: s[1]-s[0])
    return None


@dataclass
class Snapshot:
    """Keep the input set and its actual bytes stable through the last proof.

    Generated, private temporary files have no lifetime outside collect().
    Saved output and caller-supplied candidates do, even after collection.
    """
    files: dict = field(default_factory=dict)
    packages: dict = field(default_factory=dict)
    outputs: dict = field(default_factory=dict)

    def observe(self, path, data):
        digest = hashlib.sha256(data).hexdigest()
        match(self.files.setdefault(path, digest) == digest, f'input changed during collection: {path}')
        return data

    def read(self, path):
        return self.observe(path, path.read_bytes())

    def package(self, directory):
        paths = source_files(directory)
        match(self.packages.setdefault(directory, tuple(paths)) == tuple(paths),
              f'package membership changed during collection: {directory}')
        return paths

    def check(self):
        for path, digest in self.files.items():
            match(path.is_file() and not path.is_symlink() and hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                  f'input changed during replay: {path}')
        for directory, paths in self.packages.items():
            match(tuple(source_files(directory)) == paths, f'package membership changed during replay: {directory}')
        for directory, paths in self.outputs.items():
            match(set(directory.rglob('*.odin')) == paths, f'output membership changed during replay: {directory}')


@dataclass
class Project:
    mode: str
    root: str
    plans: dict
    evidence: dict
    trusted: dict = field(default_factory=dict)
    pairs: dict = field(default_factory=dict)
    excluded: dict = field(default_factory=dict)

    buffers: bool = False
    vet_projection: bool = False
    native_inputs: tuple = ()
    support_proof: str = field(default='', repr=False)

    inputs: tuple = ()
    outputs: tuple = ()
    snapshot: Snapshot = field(default_factory=Snapshot, repr=False, compare=False)

    def workspace(self):
        def member(key):
            p = Path(key)
            return f'(.mk {words(p.parent.parts)} {quote(p.stem)} {boolean(p.suffix == ".odin")})'

        return (
            f'def active : List ThorWorkspace.Member := {ls(map(member, self.plans))}\n'
            f'def excluded : List ThorWorkspace.Member := {ls(map(member, self.excluded))}\n'
            f'def sources := {words(self.inputs)}\n'
            f'def destinations := {words(self.outputs)}\n'
            'private theorem layout : ThorWorkspace.Checked active excluded sources destinations units '
            ':= by decide +kernel\n'
            'example := ThorWorkspace.project layout replayed\n'
        )

    def code(self, describe=False, negative=False):
        text = ''
        units = []
        for i, p in enumerate(self.plans.values()):
            ns = f'U{i}'
            declaration = p.declarations(describe)
            if describe:
                declaration = f'#eval IO.println "UNIT {i}"\n' + declaration
            text += f'namespace {ns}\n{declaration}end {ns}\n'
            units.append(f'(.mk {ns}.src {ns}.dst {ns}.proposed)')
        if describe:
            siblings = ls(f'U{i}.proposed' for i in range(len(units)))
            text += f'def files : List ThorLink.File := {siblings}\n'
            text += (
                '#eval if ThorSafety.joint files then IO.println "JOINT" '
                'else if ThorSafety.entry files then IO.println "BUFFERS" else IO.println "PENDING"\n'
            )
            text += '#eval if files.all (fun f => f.ready files) then IO.println "READY" else IO.println "OUTSIDE"\n'
        else:
            text += f'def units : List Bundle := {ls(units)}\n'
            params = f'units .{self.mode} {quote(self.root)}'
            if negative:
                text += f'example : ¬ Linked {params} := by decide +kernel\n'
            else:
                text += f'private theorem replayed : Linked {params} := by decide +kernel\n'
                text += f'example := project {params} replayed\n'
                if self.vet_projection:
                    text += f'example := ThorSafety.transfer {params} replayed (by decide +kernel)\n'
                elif self.buffers:
                    text += f'example := ThorSafety.linked {params} replayed (by decide +kernel)\n'
        return text

    def account(self, output, certificate=None):
        sections = re.split(r'(?m)^UNIT [0-9]+\n', output)
        if len(sections) != len(self.plans) + 1:
            raise RuntimeError('incomplete file accounting')
        require(
            output.endswith('READY\n'), 'project needs additional ownership or closed evaluation evidence'
        )
        for path, section in zip(self.plans, sections[1:]):
            try:
                self.evidence[path]['accounting'] = self.plans[path].account(section)
            except Mismatch as exc:
                detail = certificate.diagnostic(path, str(exc)) if certificate is not None else f'{path} {exc}'
                if path in self.pairs:
                    site = mismatch_site(self.plans[path], section, self.pairs[path], exc)
                    if site:
                        role, span = site
                        line, col = line_column(self.pairs[path][1].encode(), span[0])
                        detail = f'{path}({line}:{col}) {role} {span} — {detail}'
                raise Mismatch(detail) from exc

    def replay(self, lean, script, certificate=None):
        script.write_text(HEADER + self.code(describe=True), encoding='utf-8')
        output = lean(str(script))
        self.account(output, certificate)
        # The evaluator only proposes a goal. A success must be independently
        # decided by the kernel on the same units as the translation.
        self.vet_projection = output.endswith('JOINT\nREADY\n')
        self.buffers = self.vet_projection or output.endswith('BUFFERS\nREADY\n')
        checks = ''
        for i, (key, plan) in enumerate(self.plans.items()):
            for side, flag in (('source', 'false'), ('target', 'true')):
                checks += check_ledger(f'U{i}.proposed.render {flag}', getattr(plan, side),
                                       self.evidence[key]['accounting'][side], quote)
        extra = ''
        if certificate is not None:
            extra = 'import ThorCertificate\n'
            checks += certificate.proof(self)
        elif self.support_proof:
            extra = 'import ThorCertificate\n'
            checks += self.support_proof
        script.write_text(
            extra + 'import ThorWorkspace\nimport ThorInterfaces\n' + HEADER + self.code() + self.workspace() + checks,
            encoding='utf-8',
        )
        lean(str(script))


def collect(compiler, path, unit_type, *, mode='normal', candidate=None, cache=None, certificate=None):
    """Collect the transitive closure once and check both inventories."""
    require(mode in ('required', 'normal', 'aggressive', 'override'), 'unsupported mode')
    path = path.resolve()
    directory = path if path.is_dir() else path.parent
    runtime = Path(os.environ.get('THOR_ROOT', Path(__file__).resolve().parents[1])).resolve()
    intrinsic = runtime / 'runtime/intrinsics/intrinsics.thor'
    snapshot = Snapshot()
    entry = snapshot.package(path)
    initial = {p: snapshot.read(p).decode() for p in entry}
    host = Target.host(path)
    for p, raw in initial.items():
        try:
            if not host.select(p, raw.encode(), package=path.is_dir()):
                canon(raw)
        except Outside as exc:
            raise Outside(located(p, raw, exc)) from exc

    with tempfile.TemporaryDirectory(prefix='thor-project-') as tmp:

        def run(command, *extra):
            args = [str(compiler.resolve()), command, str(path), '--output-dir', tmp, '--comptime=' + mode, *extra]
            if cache is not None:
                args.extend(['--cache-dir', str(cache.resolve())])
            proc = subprocess.run(
                args,
                cwd=tmp,
                env=dict(os.environ, THOR_ROOT=str(runtime)),
                capture_output=True,
                text=True,
                timeout=120,
            )
            if proc.returncode:
                raise RuntimeError(f'thor {command} failed\n{proc.stderr or proc.stdout}')
            return proc.stdout

        sources = json.loads(run('ast'))['sources']
        indexed = {Path(s['path']).resolve(): s for s in sources}
        require(len(sources) == len(indexed), 'repeated source file')
        units = {}
        inactive = {}
        imports = {}
        declarations = set()
        has_intrinsic = has_basic = False

        symbols = {}

        package_names = {"main": "main"}
        package_paths = {"main": "main"}

        providers = {}

        def add_package(paths, pkg):
            names = Symbols(package=pkg, providers=providers)
            active_paths = []
            for p in paths:
                require(p in indexed, f'{p} was excluded by source selection')
                if p not in initial:
                    initial[p] = snapshot.read(p).decode()
                raw = initial[p]
                reason = host.select(p, raw.encode(), package=p != path)
                front = indexed[p]['frontend']
                match(bool(front['excluded']) == bool(reason), f'selection disagrees at {p}')
                if reason:
                    envelope = dict(kind='File', parent=-1, start=0, end=len(raw.encode()))
                    match(front['nodes'] in ([], [envelope]), f'excluded file has operations at {p}')
                    inactive[p] = reason
                    continue
                active_paths.append(p)
                try:
                    Reader(raw, indexed[p]['frontend']['nodes'], mode, names).index()
                except Outside as exc:
                    raise Outside(located(p, raw, exc)) from exc
                symbols[p] = names
            require(active_paths, f'no active sources in {pkg}')
            for p in active_paths:
                add(p, pkg)

        def add(p, pkg):
            nonlocal has_intrinsic, has_basic
            raw = initial[p]
            front = indexed[p]['frontend']
            require(
                not (set(front['file_tags']) - {'#+vet no_alloc', '#+feature using-stmt'}) and not front['excluded'],
                f'{p} has file selection rules',
            )
            try:
                r = Reader(raw, front['nodes'], mode, symbols[p])
                r.file()
                require(package_names.setdefault(pkg, r.pkg) == r.pkg, f'inconsistent package in {pkg}')
                require(package_paths.setdefault(r.pkg, pkg) == pkg, f'duplicate package name {r.pkg}')
                if p.suffix == '.odin':
                    require(r.names and not r.imports, 'native Odin support needs inherited declarations')
                require(len(set(a for a, _ in r.imports)) == len(r.imports), 'duplicate alias')
                for name in r.names:
                    require((pkg, name) not in declarations, f'duplicate declaration {name}')
                    declarations.add((pkg, name))
                    providers[pkg, name] = (dict(r.imports), r.declaration_tokens[name])
                imports.setdefault(pkg, set()).update(q for _, q in r.imports)
                has_intrinsic |= bool(r.intrinsic)
                has_basic |= r.has_basic
            except Outside as exc:
                raise Outside(located(p, raw, exc)) from exc
            units[p] = unit_type(p, raw, {'sources': [indexed[p]]}, '', mode)

        add_package(entry, 'main')
        order = []
        waiting = ['main']
        active = set()
        while waiting:
            pkg = waiting[-1]
            if pkg not in imports:
                sub = directory / pkg
                require(sub.resolve() == sub, 'unsupported package layout')
                add_package(snapshot.package(sub), pkg)
            active.add(pkg)
            require(not imports[pkg].intersection(active), 'package cycle')
            children = imports[pkg].difference(order)
            if children:
                waiting.append(min(children))
            else:
                active.remove(waiting.pop())
                order.append(pkg)
        ranks = {name: i for i, name in enumerate(order)}
        units = dict(
            sorted(
                units.items(),
                key=lambda item: ranks['main' if item[0].parent == directory else item[0].parent.relative_to(directory).as_posix()],
            )
        )
        require(('main', 'main') in declarations, 'no main procedure')
        # Thor preserves the common source directory's basename. When
        # running a different checkout's compiler the common ancestor can
        # be well above both the entry and its imported type-query shim.
        common = directory
        support_sources = {}
        basic_id = None
        if has_basic or has_intrinsic:
            for rel, digest in LIBRARY.items():
                src = runtime / 'runtime' / rel
                if not has_basic and src != intrinsic:
                    continue
                require(
                    src in indexed
                    and src.is_file()
                    and src.resolve() == src
                    and sha(src.read_text(encoding='utf-8')) == digest,
                    f'unreviewed runtime source {rel}',
                )
                support_sources[src] = rel
            if has_basic:
                basic_id = list(indexed).index(runtime / 'runtime/basic/basic.thor')
            try:
                common = Path(os.path.commonpath([directory, *(src.parent for src in support_sources)]))
            except ValueError as exc:
                raise Outside('project sources must share a volume') from exc
        destination = certificate.directory if certificate else Path(tmp).resolve()
        if certificate:
            require(candidate is None, 'a certificate already supplies the destination')
        base = common if common.name == destination.name else common.parent
        root = directory.relative_to(base).as_posix()
        runtime_dir = (runtime / 'runtime').relative_to(base).as_posix() if support_sources else ''
        for p in indexed.keys() - units.keys() - inactive.keys():
            require(
                p in support_sources or (p.suffix == '.odin' and p.is_relative_to(runtime / 'runtime')),
                f'unaccounted source dependency {p}',
            )
            snapshot.read(p)
        # Check freshly emitted support by the same rules as a detached
        # certificate. The generated library lives outside the app folder.
        library_witness = certificate
        if certificate:
            snapshot.files[destination / 'thor-certificate.json'] = certificate.digest
            out = destination / root
        else:
            # Odin 8169255b9 has trapped in escape_group_worker during
            # parallel macOS project preflight. Serialize this check only.
            # Keep the real SDK path and the original emission flags.
            scheduling = ('-thread-count:1',) if platform.system() == 'Darwin' else ()
            run('check', *scheduling)
            if support_sources:
                if __package__:
                    from .translation_certificate import Certificate
                else:
                    from translation_certificate import Certificate
                outputs = run('transpile', '--certificate').strip().splitlines()
                library_witness = Certificate(destination, path, mode)
            else:
                outputs = run('transpile').strip().splitlines()
            match(len(outputs) == 1, 'expected one project output directory')
            out = Path(outputs[0])
            if path.is_file():
                match(out.name == path.with_suffix('.odin').name, 'unexpected output file')
                out = out.parent
            match(
                out.is_dir() and out.resolve() == (Path(tmp) / root).resolve(),
                'unexpected generated project root',
            )
        emitted = {p: out / p.relative_to(directory).with_suffix('.odin') for p in (*units, *inactive)}
        support = {destination / src.relative_to(base).with_suffix('.odin'): src for src in support_sources}
        if library_witness:
            library_witness.inventory({**emitted, **{src: dst for dst, src in support.items()}})
        actual = set(destination.rglob('*.odin'))
        match(
            actual == {*emitted.values(), *support},
            'generated file set differs from selected sources and runtime imports',
        )
        if certificate:
            snapshot.outputs[destination] = actual

        def emitted_bytes(file):
            return snapshot.read(file) if certificate else file.read_bytes()

        trusted = {}
        less = None
        records = []
        if library_witness and has_basic:
            # Re-read declarations in the same configuration. No output
            # generation or compiler invocation on paths from the certificate.
            inputs = json.loads(run('ast', '--record-inputs'))
            require(inputs.get('version') == 1, 'unknown record input format')
            records = inputs['sources']
            match([Path(u['path']).resolve() for u in records[:len(indexed)]] == list(indexed),
                  'record inputs differ from selected sources')
        for output, src in support.items():
            rel = support_sources[src]
            raw = src.read_bytes()
            require(sha(raw.decode().replace('\r\n', '\n')) == LIBRARY[rel], f'{rel} changed during extraction')
            generated = emitted_bytes(output)
            library_witness.runtime(rel, src, raw, output, generated, indexed[src]['frontend'], runtime_dir, records)
            trusted[rel] = dict(source_sha256=LIBRARY[rel], odin_sha256=hashlib.sha256(generated).hexdigest())
            trusted[rel]['validation'] = library_witness.support[rel]
            trusted[rel]['package'] = '__thor_project:' + src.parent.relative_to(base).as_posix()
            trusted[rel]['imports'] = dict(
                source=support_imports(raw, True),
                target=support_imports(generated, False),
            )
            if src == intrinsic:
                match(generated == raw, 'unexpected change in the type-query shim')
            if rel == 'basic/basic.thor':
                # Resolve the cross-package private name from its declaration,
                # never from the call or candidate being validated.
                decls = re.findall(
                    r'(?m)^(__thor_[0-9a-f]{12}_default_65f614692127830a) :: proc\(i, j: \$E\) -> bool \{',
                    generated.decode(),
                )
                if len(decls) == 1:
                    less = decls[0]
        if candidate is not None:
            if candidate.is_dir():
                snapshot.outputs[candidate] = {candidate / p.relative_to(out) for p in emitted.values()}
                match(
                    {p.relative_to(candidate) for p in candidate.rglob('*.odin')}
                    == {p.relative_to(out) for p in emitted.values()},
                    'candidate file set differs',
                )
            else:
                match(candidate.is_file() and len(emitted) == 1, 'expected a complete candidate project')
        excluded = {}
        for p, reason in inactive.items():
            data = initial[p].encode()
            require(p.read_bytes() == data, f'{p} changed during extraction')
            target = emitted[p]
            if certificate:
                certificate.bind(target, data, data, inactive=True)
            require(emitted_bytes(target) == data, f'inactive file was transformed at {p}')
            if candidate is not None:
                match(
                    snapshot.read(candidate / target.relative_to(out)) == data,
                    f'changed excluded file {p.name}',
                )
            require(host.select(target, data) == reason, f'exclusion changed after emission at {p}')
            excluded[p.relative_to(directory).as_posix()] = dict(reason=reason, sha256=sha(initial[p]))
        # Only operations with representation-dependent rewrites need
        # type elaboration during planning. Rebuild both sides separately
        # during replay, including the actual projected target.
        source_side = None

        def source_unit(path):
            nonlocal source_side
            if source_side is None:
                if __package__:
                    from .translation_pair import Side, Workspace, Tree, EXPOSED
                else:
                    from translation_pair import Side, Workspace, Tree, EXPOSED
                trees = {
                    f.relative_to(directory).as_posix(): Tree(
                        f, unit.raw.encode(), indexed[f]['frontend']
                    ).check()
                    for f, unit in units.items()
                }
                source_side = Side(Workspace(trees, EXPOSED), host.arch)
            return source_side, source_side.ws.units[Path(path).relative_to(directory).as_posix()]

        plans, evidence, pairs = {}, {}, {}
        for sym in symbols.values():
            sym.source_unit = source_unit
        for p, unit in units.items():
            require(p.read_bytes().decode() == unit.raw, f'{p} changed during extraction')
            output = emitted[p]
            original = emitted_bytes(output).decode()
            match(host.select(output, original.encode(), package=p != path) is None,
                  f'deselected output at {p.name}')
            if certificate:
                key = p.relative_to(directory).as_posix()
                certificate.records[key] = certificate.bind(output, unit.raw.encode(), original.encode())
            try:
                plan = Plan.read(replace(unit, odin=original), root, runtime_dir, symbols[p], basic_id, less)
            except Outside as exc:
                # The second pass has type and binding information. It can
                # stop later than the syntax pass, at a different operand.
                if str(exc).startswith('source byte '):
                    raise Outside(located(p, unit.raw, exc)) from exc
                raise
            if candidate is not None:
                alt = candidate / output.relative_to(out) if candidate.is_dir() else candidate
                original = snapshot.read(alt).decode()
                # A candidate filename is arbitrary. Use the selected
                # destination name when interpreting header directives.
                match(host.select(output, original.encode(), package=p != path) is None,
                      f'deselected candidate at {p.name}')
                plan = replace(plan, target=canon(original, True, less=less, expanded=plan.expanded))
            if p.suffix == '.odin':
                match(original == unit.raw, f'changed native Odin source {p.name}')
            key = p.relative_to(directory).as_posix()
            plans[key] = plan
            pairs[key] = (p, unit.raw, indexed[p]['frontend'], original)
            evidence[key] = dict(
                source_sha256=sha(unit.raw), odin_sha256=sha(original), families=sorted(plan.families)
            )
        selected = set(source_files(path))
        for pkg in imports.keys() - {'main'}:
            selected.update(source_files(directory / pkg))
        require(selected == units.keys() | inactive.keys(), 'package membership changed during extraction')
        native = tuple(sorted(p.relative_to(runtime / 'runtime').as_posix()
                              for p in indexed.keys() - units.keys() - inactive.keys() - support_sources.keys()))
        paths = [*units, *inactive]
        inputs = tuple(p.relative_to(directory).as_posix() for p in paths)
        outputs = tuple(emitted[p].relative_to(out).as_posix() for p in paths)
        match(len(set(outputs)) == len(outputs), 'multiple sources emitted to one file')
        snapshot.check()
        return Project(mode, root, plans, evidence, trusted, pairs, excluded, native_inputs=native,
                       support_proof=library_witness.field_proof() if library_witness and not certificate else '',
                       inputs=inputs, outputs=outputs, snapshot=snapshot)


def verify(args, report, unit_type, kernel, models):
    report.update(scope='project', comptime=args.comptime, host=platform.system() + '-' + platform.machine())
    certificate = None
    if getattr(args, 'certificate', None):
        if __package__:
            from .translation_certificate import Certificate
        else:
            from translation_certificate import Certificate
        report.update(scope='certificate', candidate=str(args.certificate))
        certificate = Certificate(args.certificate, args.file, args.comptime)
        report['certificate'] = dict(**certificate.info, sha256=certificate.digest)
    project = collect(args.compiler, args.file, unit_type, mode=args.comptime, candidate=args.odin,
                      certificate=certificate)
    if certificate:
        certificate.check(args.compiler, project)
    with kernel(models) as (lean, script):
        project.replay(lean, script, certificate)
        if __package__:
            from .translation_pair import replay as replay_resolution
        else:
            from translation_pair import replay as replay_resolution
        report['resolution'] = replay_resolution(args.compiler, project, lean, script)
    project.snapshot.check()
    # A conditional link theorem alone does not establish that an Odin
    # reference denotes the declaration used by the Thor expression.
    resolution = report['resolution']
    require(
        resolution['status'] == 'checked',
        'unresolved paired analysis: ' + resolution.get('detail', 'unknown'),
    )
    report['interfaces'] = project_manifest(project, resolution['external'])
    report['buffer_safety'] = dict(
        status='checked' if project.buffers else 'pending',
        theorem='ThorSafety.transfer' if project.vet_projection else 'ThorSafety.linked',
        vet_projection='checked' if project.vet_projection else 'pending',
        mode=args.comptime,
        scope='Closed main with distinct buffer bindings, empty initial heap, successful allocations, '
        'read-only output, checked accesses and every append relocation choice. '
        'Normal completion includes a void return after cleanup. No live modeled allocations. '
        'The optional vet projection checks this entry only. Startup and library internals are outside it.',
    )
    counts = Counter(g['kind'] for f in project.evidence.values() for g in f['accounting']['target'])
    report.update(
        files=project.evidence,
        excluded=project.excluded,
        trusted_runtime=project.trusted,
        groups=dict(counts),
        theorem='ThorLink.project',
        workspace=dict(theorem='ThorWorkspace.project', inputs=project.inputs, outputs=project.outputs),
        assumptions=[
            'checked input, source selection and tokenization',
            'scope extraction, candidate completeness, specialization and native operations',
            'runtime libraries, helpers and native backend',
        ],
    )
    if certificate:
        report['assumptions'][0] = 'well-typed source, frontend and SDK declarations, host selection, byte decoding and tokenization'
        report['theorem'] = 'ThorCertificate.preserve'
        report['certificate']['steps'] = sum(f['control_steps'] for f in project.evidence.values())
        report['certificate']['runtime'] = certificate.support
        report['certificate']['runtime_steps'] = sum(f['steps'] for f in certificate.support.values())
    label = 'file' if len(project.plans) == 1 else 'files'
    return (
        f'{len(project.plans)} {label}, {sum(counts.values())} Odin groups, '
        'zero unaccounted groups, paired resolution checked under the listed assumptions'
    )
