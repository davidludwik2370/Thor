"""Detached checks for generated support. No producer invocation or execution.

The library itself is a pinned primitive contract. Check its *instantiation*
separately. Derive paths, declaration identities, reflected schemas, callback
bodies and control positions without trusting any saved file's digest.
"""
from pathlib import Path
import hashlib
import json
import re

if __package__:
    from .translation_sites import match, require
    from .translation_certificate import controls, rule, span
else:
    from translation_sites import match, require
    from translation_certificate import controls, rule, span


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prefix(source):
    name = '__thor_' + digest(str(source).encode())[:12] + '_'
    data = source.read_bytes()
    while name.encode() in data:
        name += 'x_'
    return name


def catalog(units):
    names, unions, padding = set(), set(), set()
    for unit in units:
        for record in unit['records']:
            members = tuple((name, ('using ' if using else '') + ('#subtype ' if subtype else ''), tag)
                            for name, using, subtype, tag in record['members'])
            fields = tuple(k for k, _, _ in members)
            visible = [k for k in fields if k != '_']
            names.update(visible)
            if record['union']:
                if '_' not in fields:
                    unions.add(fields)
            elif '_' in fields and len(set(visible)) == len(visible):
                padding.add((record['flags'], members))
    return sorted(names), sorted(unions), sorted(padding)


def balanced(items, combine):
    if not items:
        return '0'
    if len(items) == 1:
        return items[0]
    split = len(items) // 2
    return combine(balanced(items[:split], combine), balanced(items[split:], combine))


def padding_guards(layouts, fn, meta, builtin):
    """Reconstruct explicit padding by whole layout, including tags and using."""
    if not layouts:
        return '', '0'
    fields = fn + 'padding_types'
    count = fn + 'padding_count'
    total = f'{meta}.type_struct_field_count(T)'
    reflected = f'{meta}.type_field_type({fields},"value")'
    using = {i for _, members in layouts for i, (_, flags, _) in enumerate(members) if flags}
    lines = ['', f'{fields}::struct{{value:({builtin}.type_of({builtin}.compress_values('
             f'{builtin}.expand_values(T{{}}))) when {total}>0 else struct{{}})}}']
    for i in range(max(len(group) for _, group in layouts)):
        ty = f'{fn}padding_type_{i}'
        lines.append(f'{ty}::struct{{value:(({reflected} when {total}==1 else '
                     f'({meta}.type_elem_type({reflected}) when {meta}.type_is_array({reflected}) else '
                     f'{meta}.type_field_type({reflected},"v{i}"))) when {total}>{i} else struct{{}})}}')
        if i in using:
            actual = f'{meta}.type_field_type({ty},"value")'
            base = f'{meta}.type_field_type({ty}_base,"value")'
            lines.append(f'{ty}_base::struct{{value:({meta}.type_elem_type({actual}) when '
                         f'{actual}!={builtin}.rawptr && {meta}.type_is_pointer({actual}) else {actual})}}')
            lines.append(f'{ty}_using::struct{{value:({actual} when {meta}.type_is_struct({base}) || '
                         f'{meta}.type_is_bit_field({base}) || ({builtin}.len({base})<=4 when '
                         f'{meta}.type_is_array({base}) else false) else struct{{}})}}')
    cases = []
    for flags, group in layouts:
        n = sum(k == '_' for k, _, _ in group)
        align = '' if '#packed' in flags else f' #align({builtin}.align_of(T))'
        schema = ','.join(f'{qual}{k}:{meta}.type_field_type({fn}padding_type_{i}'
                          + ('_using' if qual else '') + f',"value") {tag}'
                          for i, (k, qual, tag) in enumerate(group))
        cases.append(f'({n} when ({meta}.type_base_type(T)==struct{flags}{align}{{{schema}}} '
                     f'when {total}=={len(group)} else false) else 0)')
    lines.append(count + '::' + balanced(cases, lambda a, b: f'{builtin}.max({a},{b})'))
    return '\n'.join(lines) + '\n', count


def record_body(prefix_, names, unions, padding):
    """The record-dependent portion of the generic addition helper."""
    fn = prefix_ + 'struct_generic_add'
    meta = prefix_ + 'meta'
    builtin = prefix_ + 'builtin'

    def direct(k):
        return (f'({meta}.type_has_shared_fields(T,struct{{{k}:{meta}.type_field_type(T,"{k}")}}) '
                f'when {meta}.type_has_field(T,"{k}") else false)')

    lines = []
    for group in unions:
        schema = ','.join(f'{k}:{meta}.type_field_type(T,"{k}")' for k in group)
        check = f'when {meta}.type_base_type(T)==struct #raw_union #align({builtin}.align_of(T)){{{schema}}}{{#panic(Site)}}\n'
        if group:
            check = 'when ' + ' && '.join(map(direct, group)) + '{' + check + '}\n'
        lines.append(check)
    add = lambda a, b: f'({a}+{b})'
    n = balanced([f'(1 when {direct(k)} else 0)' for k in names], add)
    overlap = balanced([f'((1 when {builtin}.offset_of(T,{k})==0 && '
                        f'{builtin}.size_of({meta}.type_field_type(T,"{k}"))>0 else 0) '
                        f'when {direct(k)} else 0)' for k in names], add)
    guards, extra = padding_guards(padding, fn, meta, builtin)
    check = f'when {meta}.type_struct_field_count(T)!=({n})'
    lines.append(f'when ({overlap})>1 {{#panic(Site)}} else {{{check} {{{guards}'
                 f'{check}+{extra} {{#panic(Site)}}}}\nresult:T\n')
    lines.extend(f'when {direct(k)} {{result.{k}={fn}(a.{k},b.{k},Site)}}\n' for k in names)
    return ''.join(lines)


def marked(blob, steps, side):
    """Bind every interval to its actual position, including in repeated text.

    Private delimiters cannot come from the candidate. Number the endpoints by
    their checked source AST ids, so exchanging equal-looking bodies fails.
    """
    match(b'\0' not in blob, 'NUL in runtime unit')
    events = []
    for s in steps:
        start, end = s[side]
        match(end <= len(blob), 'runtime control interval outside file')
        events.extend([(start, f'+{s["node"]}'), (end, f'-{s["node"]}')])
    out, prior = [], 0
    for offset, marker in sorted(events):
        out.extend([blob[prior:offset], b'\0' + marker.encode() + b'\0'])
        prior = offset
    out.append(blob[prior:])
    try:
        return b''.join(out).decode()
    except UnicodeDecodeError as exc:
        match(False, f'runtime interval splits a character at {exc.start}')


def section_hashes(text, source, root):
    # These fields vary with the checkout. Replace only exact independently
    # derived spellings. The substitute bytes are forbidden in the input.
    match('\x01' not in text, 'unexpected control byte in basic')
    normalized = (text.replace(prefix(source), '\x01prefix\x01')
                  .replace(json.dumps(str(source), ensure_ascii=False), '\x01location\x01')
                  .replace(f'"__thor_project:{root}/parallel"', '\x01parallel\x01'))
    parts = re.split(r'(?m)(?=^(?:input|read|write) :: )', normalized)
    match(len(parts) == 4, 'basic runtime definition boundaries differ')
    return [digest(part.encode()) for part in parts]


def basic_parts(generated, inputs, source, root):
    names, unions, padding = catalog(inputs)
    expansion = record_body(prefix(source), names, unions, padding)
    start = f'when T!=U {{#panic(Site)}} else when {prefix(source)}meta.type_is_struct(T){{\n'
    match(generated.count(start) == 1, 'missing or repeated generic addition helper')
    before, _, rest = generated.partition(start)
    match(rest.startswith(expansion), 'basic generic record guards or field operations differ')
    stable = before + start + rest[len(expansion):]
    rows = re.findall(r'^when \(\w+meta\.type_has_shared_fields\(T,struct\{(\w+):[^\n]*?'
                      r'\{result\.(\w+)=\w+struct_generic_add\(a\.(\w+),b\.(\w+),Site\)\}$',
                      rest[:len(expansion)], re.MULTILINE)
    match(len(rows) == len(names), 'incomplete generic record projection')
    return section_hashes(stable, source, root), names, rows, len(unions), len(padding)


# Interface pins for the four *fixed* regions of basic/basic.thor. These
# include every control endpoint. In contrast to the source pin in
# translation_project, they bind actual lowered tokens, helper definitions,
# source locations and private references. Never learn these from a replay.
# They are reviewed library assumptions, not theorems about library internals.
# input depends on resolved errors and SDK location defaults. read depends
# on os, the remaining text operations on strings and the location import.
PRELUDE = 'ea4654e34fe5cf834740a567e09018d63dc43cafa111caf8bd9c8d46b96fa860'
INPUT = {
    (False, False, False): 'b9a7f60432804bb71fc48a710b42bac25c6b84ad61b61668c4bbeeb9c6c20638',
    (True, False, False): '2a7b7f39e3773ae6eab647d7db2c53dc6cb00b68b77889ddab9cff43865e3a1f',
    (True, True, False): 'dc7f3a820c83854e862e91d7077ae8b6e56a36af70f0de5ff0bc375a3dc6369b',
    (True, False, True): 'f58e1bac084cf110e65d9dea9a50b7ce23c0af7ddf89a753c41dd3a6b26fc476',
    (True, True, True): '43ff840f483472ad9ff2dad86fcd5f0e62ff77c84152983e569b017437eaa65d',
}
READ = {
    False: 'da38bc541bf1a2d23231cdc555a15f05df911b070d0ca4df3680fe8a40c99284',
    True: 'a1e977bc83ba499add67fe81077174af47444cef1daff848d4983bb53ce7342d',
}
OPERATIONS = {
    (False, False): '3e5c9587c8d6e4f87d717fb2658ebe9ee4b1503ecbd5fd3eec9d30d80be8af64',
    (True, False): '8a9c06d631517581218570a559809d382d7b0c82ea9e30958df78033489a553e',
    (True, True): 'fb0230a9d5882153948f888d42d1f7cb7ec900a8e29b9606da64c84e8c39e646',
}


def validate_runtime(rel, source, raw, generated, steps, frontend, root, inputs):
    expected = controls(frontend['nodes'], lift_defaults=True)
    match(len(steps) == len(expected), f'{rel} control count differs')
    for step, (idx, node, args, end) in zip(steps, expected):
        for field, value in [('node', idx), ('source', span(node)), ('inputs', args),
                             ('rule', rule(node)), ('next', end)]:
            match(step[field] == value, f'{rel} source byte {node["start"]}, {field} differs')
    # With boundaries embedded in the compared text no control can be
    # redirected to an unrelated occurrence even if it has the same spelling.
    target = marked(generated, steps, 'target')
    origin = marked(raw, steps, 'source')
    info = dict(steps=len(steps))
    if rel == 'intrinsics/intrinsics.thor':
        match(origin == target, 'intrinsics identity or control positions differ')
        return dict(info, method='byte identity'), None
    require(bool(inputs) and frontend.get('odin_root'), f'{rel} missing SDK record inputs')
    sdk = Path(frontend['odin_root']).resolve()
    packages = {Path(s['path']).parent for s in inputs}
    runtime = sdk/'base/runtime' in packages
    os_api = sdk/'core/os' in packages
    strings = sdk/'core/strings' in packages
    if rel == 'parallel/pmap.thor':
        # Dependent defaults move to the application. No other formal,
        # worker option or ordering change is allowed.
        text = origin.replace('"thor:intrinsics"', f'"__thor_project:{root}/intrinsics"')
        text, count = re.subn(r'\$result_type: *typeid *= *ti\.result_type_of\(calculate\(Job\{\}\)\)',
                              '$result_type: typeid', text)
        require(count == 4, 'unrecognized mapping signatures')
        if runtime:
            text += f'\nimport {prefix(source)}meta "base:intrinsics"\n'
        match(target == text, 'parallel mapping signature, body or control positions differ')
        return dict(info, method='dependent defaults', defaults=count), None
    require(rel == 'basic/basic.thor', 'unknown library unit')
    profile = (runtime, os_api, strings)
    require(profile in INPUT, 'unreviewed SDK specialization of basic')
    hashes, names, rows, unions, padding = basic_parts(target, inputs, source, root)
    expected = [PRELUDE, INPUT[profile], READ[os_api], OPERATIONS[os_api or strings, strings]]
    for part, actual, pin in zip(('prelude', 'input', 'read', 'operations'), hashes, expected):
        match(actual == pin, f'{rel} {part} library body or control positions differ')
    return dict(info, method='pinned regions and reconstructed record code',
                fields=len(names), raw_unions=unions, padded_layouts=padding,
                theorem='ThorCertificate.field_operands'), (names, rows)
