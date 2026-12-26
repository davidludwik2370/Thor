"""Collect the inputs of ThorIndexDelivery.handoff from the native CLI.

The packet is a projection of thor ast. The proof checks it against the
original file. Project membership, the physical module selection and byte
identity at the Odin subprocess boundary are observations by this adapter.
"""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path

from .translation_sites import Outside, match, require

ROOT = Path(__file__).resolve().parents[1]
RUNTIME = ROOT / 'runtime/sequence/sequence.odin'


def span(node):
    return [node['start'], node['end']]


def one(items, label):
    match(len(items) == 1, 'expected exactly one ' + label)
    return items[0]


def edge_text(roles, groups, element):
    fields = ','.join(f'({json.dumps(k)},{element(v)})' for k,v in sorted(roles.items()))
    arrays = ','.join(f'({json.dumps(k)},[{",".join(map(element,v))}])' for k,v in sorted(groups.items()))
    return f'⟨[{fields}],[{arrays}]⟩'


def wire_text(nodes):
    """Preserve parent order, unresolved role spans and same-span nodes."""
    def pos(pair):
        a, b = pair
        match(type(a) is int and type(b) is int and 0 <= a <= b, 'invalid wire span')
        return f'({a},{b})'

    fields_used = {'kind', 'parent', 'start', 'end', 'name', 'op', 'roles', 'lists', 'bounds_check'}
    flags = {'mutable', 'immutable', 'by_ptr', 'automatic', 'using_field', 'variadic',
             'optional_ok', 'optional_allocator_error', 'diverging', 'partial', 'subtype_field'}
    strings = {'calling_convention', 'struct_flags', 'field_tag'}
    known = fields_used | flags | strings | {'type_assert_check'}
    rows = []
    for i,n in enumerate(nodes):
        parent = n['parent']
        match(type(parent) is int and -1 <= parent < i, 'wire parent order')
        require(n.keys() <= known, 'unclassified index metadata')
        require(all(n.get(k, False) is False for k in flags) and
                all(n.get(k, '') == '' for k in strings) and
                type(n.get('type_assert_check')) is int and n['type_assert_check'] == 0,
                'extended frontend mode')
        match(type(n['bounds_check']) is int and n['bounds_check'] in (-1, 0, 1), 'invalid bounds mode')
        roles = {k:v for k,v in n['roles'].items() if v != [-1,-1]}
        fields = edge_text(roles,n['lists'],pos)
        up = 'none' if parent == -1 else f'some {parent}'
        rows.append(f'⟨{json.dumps(n["kind"])},{pos(span(n))},{up},{json.dumps(n["name"])},'
                    f'{json.dumps(n["op"])},{n["bounds_check"]},{fields}⟩')
    return '[\n  ' + ',\n  '.join(rows) + ']'


def projection(source, raw, ast):
    unit = one(ast['sources'], 'source')
    frontend = unit['frontend']
    match(unit['path'] == str(source) and not frontend['excluded'] and not frontend['diagnostics'],
          'inactive or mismatched source')
    require(not frontend['edits'] and not frontend['migration_file_tags'], 'changed frontend text')
    nodes = frontend['nodes']

    def parent(n, kind):
        i = n['parent']
        match(0 <= i < len(nodes) and nodes[i]['kind'] == kind, 'expected enclosing ' + kind)
        return nodes[i]

    def children(n):
        return [c for c in nodes if c['parent'] >= 0 and nodes[c['parent']] is n]

    def role(n, name):
        return one([c for c in children(n) if span(c) == n['roles'][name]], name)

    def token(n):
        lo, hi = span(n)
        match(0 <= lo < hi <= len(raw), 'out-of-file token')
        return raw[lo:hi]

    def ident(n):
        match(n['kind'] == 'Ident' and token(n) == n['name'].encode(), 'identifier spelling')
        return span(n)

    read = one([n for n in nodes if n['kind'] == 'Index'], 'index expression')
    ret = parent(read, 'Return')
    block = parent(ret, 'Block')
    proc = parent(block, 'Procedure')
    decl = parent(proc, 'Declaration')
    parent(decl, 'File')
    match(ret['lists']['values'] == [span(read)] and role(proc, 'body') is block, 'return context')
    name = one(decl['lists']['names'], 'procedure name')
    signature = role(proc, 'type')
    results = one(children(role(signature, 'results')), 'result')
    require(token(role(results, 'type')) == b'int' and not results['lists']['names'], 'result shape')
    decls = []
    for field in children(role(signature, 'params')):
        require(field['kind'] == 'Field' and not any(field[k] for k in
                ('by_ptr', 'variadic', 'mutable', 'using_field')), 'parameter passing mode')
        kind = role(field, 'type')
        if kind['kind'] == 'ArrayType':
            require(kind['roles']['len'] == [-1, -1] and token(role(kind, 'elem')) == b'int',
                    'expected []int')
            ty = '.slice'
        else:
            require(kind['kind'] == 'Ident' and token(kind) == b'int', 'expected int')
            ty = '.int'
        for label in field['lists']['names']:
            parameter = one([n for n in children(field) if span(n) == label], 'parameter')
            decls.append(f'({tuple(ident(parameter))},{ty})')
    base, bound = role(read, 'expr'), role(read, 'index')
    negative = bound['kind'] == 'Unary' and bound['op'] == '-'
    if negative:
        require(role(bound, 'expr')['kind'] == 'Literal', 'expected a literal bound')
        digits = token(bound)[1:]
        require(1 <= len(digits) <= 9 and digits.isdigit() and not digits.startswith(b'0'),
                'pilot requires a contiguous negative decimal literal with 1 to 9 digits')
    else:
        ident(bound)
    modes = [n['bounds_check'] for n in (read, ret, block, proc)]
    packet = (f'⟨{tuple(name)}, {block["start"]}, [{",".join(decls)}], {tuple(span(read))}, '
              f'{tuple(ident(base))}, {tuple(span(bound))}, {str(negative).lower()}, '
              f'{modes}, {signature["bounds_check"]}⟩')
    return packet, read, ret


def mapped(source, raw, target, out, mapping, certificate, read, ret):
    """Check the locations of the guard, live captures, type witness and edits."""
    match(mapping['generated'] == str(target) and mapping['generated_sha256'] == sha256(out).hexdigest()
          and mapping['sources'] == {str(source): raw.decode()}, 'source map identity')
    base, bound = read['roles']['expr'], read['roles']['index']
    start, end, path, a, b = one(mapping['expansions'], 'expansion')
    match([a, b] == span(read) and path == str(source) and 0 <= start < end <= len(out),
          'expansion origin')
    previous = 0
    guards, actuals = [], []
    for lo, hi, path, i, j, kind, exact in mapping['segments']:
        match(path == str(source) and previous == lo < hi <= len(out)
              and 0 <= i <= j <= len(raw), 'source segment')
        previous = hi
        if exact:
            match(raw[i:j] == out[lo:hi], 'exact source bytes')
            if start <= lo < end:
                actuals.append(([lo, hi], [i, j]))
        if kind == 'sequence-bound':
            match([i, j] == bound and b'.normalize(' in out[lo:hi], 'bound origin')
            guards.append((lo, hi))
    match(previous == len(out), 'truncated source map')
    guard = one(guards, 'guard')
    captures = [base] + ([] if raw[slice(*bound)].startswith(b'-') else [bound])
    match([x[1] for x in actuals] == [*captures, base], 'call arguments and type witness')
    helper, *regions = mapping['regions']
    match(helper[2:] == ['expression-helper', str(source), a, b]
          and helper[0] <= guard[0] < guard[1] <= helper[1] <= start, 'helper region')
    match(regions == [[*location, 'debug-capture', str(source), a, b]
                      for location, _ in actuals[:-1]], 'capture regions')
    if certificate is None:
        return
    unit = one(certificate['files'], 'certificate file')
    match(certificate['profile'] == 'checked' and unit['source'] == sha256(raw).hexdigest()
          and unit['target'] == sha256(out).hexdigest()
          and unit['file'] == target.relative_to(target.parent.parent).as_posix(), 'certificate identity')
    step = one([s for s in unit['steps'] if s['rule'] == 'explicit'], 'return step')
    match(step['source'] == span(ret) and step['inputs'] == [span(read)] and
          step['target'][1] == end and out[step['target'][0]:start] == raw[ret['start']:a], 'return step spans')


def collection(flags, name):
    prefix = '-collection:' + name + '='
    return Path(one([x[len(prefix):] for x in flags if x.startswith(prefix)], name))


def selected(root, output, flags):
    match(collection(flags, '__thor_project') == root, 'project collection')
    runtime = collection(flags, '__thor_runtime') / 'sequence'
    match(sorted(p.name for p in runtime.glob('*.odin')) == ['sequence.odin'], 'sequence package')
    contents = (runtime/'sequence.odin').read_bytes()
    match(contents == RUNTIME.read_bytes(), 'sequence runtime')
    match(sorted(root.rglob('*.odin')) == [output], 'unexpected project source')
    names = sorted(flag.split('=', 1)[0] for flag in flags)
    match(names == ['-collection:__thor_project', '-collection:__thor_runtime', '-collection:thor'],
          f'unexpected compiler flag {flags}')
    return contents


@dataclass(frozen=True)
class Observation:
    source: Path
    raw: bytes
    relative: str
    out: bytes
    packet: str
    wire: str
    active: str
    declaration: str
    checked: bool

    def proof(self, n):
        # The input path exclusively determines the salt in this grammar.
        # Do not read either from emitted identifiers or a source location.
        path = str(self.source)
        require(path.isascii() and '"' not in path and '\\' not in path and path.isprintable(),
                'pilot requires a printable unescaped path')
        salt = sha256(path.encode()).hexdigest()[:12]
        require(b'__thor_' not in self.raw and self.raw.isascii() and self.out.isascii(),
                'outside the pilot byte grammar')
        return f'''namespace Run{n}
def src := word {json.dumps(self.raw.decode())}
def dst := word {json.dumps(self.out.decode())}
def filename := word {json.dumps(self.relative)}
def packet : ThorIndexRoute.Packet := {self.packet}
def wire : ThorIndexFrontend.Wire := {self.wire}
theorem frontend : ThorIndexFrontend.parse src wire = some packet := by decide +kernel
theorem gates : ThorIndexDispatch.dispatch src wire packet = ThorIndexSource.project src :=
  by decide +kernel
def salt := "{salt}"
def path := {json.dumps(path)}
def options := accepts src packet salt path filename
def received : Delivery :=
  ⟨[(word {json.dumps(self.active)},dst)],{json.dumps(self.declaration)},{str(self.checked).lower()}⟩
theorem admitted : supported src = true := by decide +kernel
theorem delivered : options received = true := by decide +kernel
end Run{n}
'''


def observe(source, raw, ast, root, *, certificate=False, backend=None):
    """Read a finished output tree. Preserve only inputs to the kernel replay."""
    packet, read, ret = projection(source, raw, ast)
    target = root / source.parent.name / source.with_suffix('.odin').name
    rel = target.relative_to(root).as_posix()
    manifest = json.loads((root/'thor-manifest.json').read_bytes())
    expected = [rel] if backend else [rel, rel+'.map.json']
    if certificate:
        expected.append('thor-certificate.json')
    match(manifest['entry'] == str(source.parent) and manifest['engine'] == 'rust'
          and not manifest['odin_environment'] and sorted(manifest['generated']) == sorted(expected),
          f"manifest identity for {root}, expected {expected}, got {manifest['generated']}")
    match([p for p in source.parent.iterdir() if p.suffix in ('.thor', '.odin')] == [source]
          and source.read_bytes() == raw, 'source snapshot')
    flags = manifest['odin_flags']
    runtime = selected(root, target, flags)
    out = target.read_bytes()
    if backend is None:
        mapped(source, raw, target, out, json.loads(Path(str(target)+'.map.json').read_bytes()),
               json.loads((root/'thor-certificate.json').read_bytes()) if certificate else None, read, ret)
    else:
        argv = json.loads((backend/'args.json').read_bytes())
        match(argv[:2] == ['build', str(target.parent)] and argv[2:2+len(flags)] == flags,
              'backend command')
        match(all(x == '-json-errors' or x.startswith(('-out:', '-max-error-count:'))
                  for x in argv[2+len(flags):]), 'backend flags')
        received = (backend/target.name).read_bytes()
        module = (backend/'sequence.odin').read_bytes()
        match(received == out and module == runtime, 'backend bytes')
        out, runtime, flags = received, module, argv[2:]
    active = one([name for name in manifest['generated'] if name.endswith('.odin')], 'active file')
    start = runtime.index(b'normalize_signed :: ')
    stop = runtime.index(b'\nnormalize_unsigned :: ', start)
    wire = wire_text(ast['sources'][0]['frontend']['nodes'])
    return Observation(source, raw, rel, out, packet, wire, active, runtime[start:stop].decode(),
                       '-no-bounds-check' not in flags)


def check(records, *, regressions=(), replies=()):
    """Kernel-check each distinct observation. No native_decide or guessed output."""
    from . import translation_input, verify_translation

    require(bool(records), 'no indexing observations')
    rows = ['import ThorIndexGeneral\nimport ThorIndexRendering' if replies else 'import ThorIndexProduction', 'open ThorInput ThorIndexDelivery',
            'set_option maxRecDepth 32000', 'set_option maxHeartbeats 8000000']
    rows.extend(record.proof(n) for n, record in enumerate(records))
    models = translation_input.EVALUATION_MODELS
    extra = ('ThorIndexExternal', 'ThorIndexProtocol', 'ThorIndexResolve',
             'ThorIndexState', 'ThorIndexPublish', 'ThorIndexReplay', 'ThorIndexProgram', 'ThorIndexExpressions', 'ThorIndexGeneral', 'ThorIndexRendering') if replies else ()
    with verify_translation.kernel((*models[:models.index('ThorEvaluation')+1],
                                    'ThorIndexPlan', 'ThorIndex', 'ThorIndexBytes',
                                    'ThorIndexDecode', 'ThorIndexBridge', 'ThorIndexSource',
                                    'ThorIndexRoute', 'ThorIndexOdin', 'ThorIndexDelivery',
                                    'ThorIndexFrontend', 'ThorIndexRows', 'ThorIndexDispatch',
                                    'ThorIndexCache', 'ThorIndexArena', 'ThorIndexProduction', *extra)) as (lean, file):
        # Check one native packet per process to bound peak kernel memory.
        for proof in replies:
            file.write_text(proof, encoding='utf-8')
            lean(str(file))
        file.write_text('\n'.join([*rows, *regressions])+'\n', encoding='utf-8')
        lean(str(file))


def main():
    """Replay a saved transpile directory without running the supplied program."""
    import argparse
    import subprocess

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='one saved .thor file in the checked read grammar')
    parser.add_argument('output', type=Path, help='the matching thor transpile --output-dir directory')
    args = parser.parse_args()
    source = args.source.resolve(strict=True)
    output = args.output.resolve(strict=True)
    if source.suffix != '.thor':
        parser.error('expected a .thor source')
    raw = source.read_bytes()
    result = subprocess.run([ROOT/'thor', 'ast', source.parent, '--no-cache'],
                            capture_output=True, timeout=120)
    if result.returncode:
        parser.error(result.stderr.decode(errors='replace'))
    try:
        item = observe(source, raw, json.loads(result.stdout), output,
                       certificate=(output/'thor-certificate.json').exists())
        check([item])
    except Outside as exc:
        parser.error(f'{source} is outside the indexing pilot\n{exc}')
    except (KeyError, ValueError, RuntimeError, OSError) as exc:
        parser.error(f'indexing proof did not pass for {source}\n{exc}')
    print(f'Lean verified {source.name} → {item.relative} under ThorIndexDelivery.handoff.')


if __name__ == '__main__':
    main()
