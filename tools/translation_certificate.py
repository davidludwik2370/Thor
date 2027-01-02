"""Replay thor-control-v1 from saved files. Never take file paths, Lean
terms, procedure names or operand values from a witness. Its only role is
to identify sites in independently selected, parsed and accounted streams.
"""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from pathlib import Path
import hashlib
import json
import re

if __package__:
    from .translation_flow import ls, words, quote
    from .translation_pair import read_pair
    from .translation_sites import match, require
    from .translation_structure import Target
    from .translation_lex import line_column
else:
    from translation_flow import ls, words, quote
    from translation_pair import read_pair
    from translation_sites import match, require
    from translation_structure import Target
    from translation_lex import line_column


RULES = dict(fn='pureFn', proc='ordinary', tail='tail', explicit='explicit', bare='bare', defer='cleanup')
KINDS = {'Procedure', 'Return', 'Defer'}


class Malformed(ValueError):
    """The document cannot be decoded as a v1 witness."""


def expect(ok, message):
    if not ok:
        raise Malformed(message)


def unique(items):
    result = dict(items)
    expect(len(items) == len(result), 'duplicate JSON key')
    return result


def fields(obj, names):
    expect(type(obj) is dict and obj.keys() == set(names.split()), f'expected fields {names}')


def nat(x):
    return type(x) is int and 0 <= x < 2**63


def interval(x):
    return type(x) is list and len(x) == 2 and all(map(nat, x)) and x[0] < x[1]


def decode(path):
    try:
        raw = path.read_bytes()
        doc = json.loads(raw.decode(), object_pairs_hook=unique)
    except Malformed:
        raise
    except (ValueError, FileNotFoundError, RecursionError) as exc:
        raise Malformed(f'cannot read {path.name}: {exc}') from exc
    fields(doc, 'schema system arch profile comptime files')
    for key in ('schema', 'system', 'arch', 'profile', 'comptime'):
        expect(type(doc[key]) is str, f'invalid {key}')
    expect(doc['schema'] == 'thor-control-v1', 'unknown certificate schema')
    expect(type(doc['files']) is list, 'files must be an array')
    files = {}
    for f in doc.pop('files'):
        fields(f, 'file source target steps')
        name = f['file']
        expect(type(name) is str and name and name not in files, 'empty or repeated file identity')
        files[name] = f
        for key in ('source', 'target'):
            digest = f[key]
            expect(type(digest) is str and len(digest) == 64 and
                   all(c in '0123456789abcdef' for c in digest), f'invalid {key} digest')
        steps = f['steps']
        expect(type(steps) is list, 'steps must be an array')
        seen = set()
        for i, s in enumerate(steps):
            fields(s, 'node rule source target inputs next')
            expect(type(s['rule']) is str and s['rule'] in RULES, 'unknown control rule')
            expect(interval(s['source']) and interval(s['target']), 'invalid source or target interval')
            # One original may produce several distinct specializations.
            # Replaying the same occurrence twice is always malformed.
            occurrence = (s['node'], *s['target'])
            expect(nat(s['node']) and occurrence not in seen, 'invalid or duplicate occurrence')
            seen.add(occurrence)
            expect(type(s['inputs']) is list and all(map(interval, s['inputs'])), 'invalid input intervals')
            expect(nat(s['next']) and i < s['next'] <= len(steps), 'invalid subtree end')
    return doc, files, hashlib.sha256(raw).hexdigest()


def span(n):
    return [n['start'], n['end']]


def rule(n):
    if n['kind'] == 'Procedure':
        return 'fn' if n.get('pure') else 'proc'
    if n['kind'] == 'Defer':
        return 'defer'
    if n.get('implicit_return'):
        return 'tail'
    return 'explicit' if n['lists']['values'] else 'bare'


def controls(nodes, *, lift_defaults=False):
    children = defaultdict(list)
    order = []
    for i, n in enumerate(nodes):
        children[n['parent']].append(i)
    # A procedure literal in a parameter default is emitted as a sibling
    # of its owner. Derive this edge from the actual source, never from the
    # witness order or the helper's spelling. Keep the original AST intact.
    lifted = defaultdict(list)
    moved = set()
    if lift_defaults:
        for i, n in enumerate(nodes):
            if n['kind'] != 'Procedure':
                continue
            field = nodes[n['parent']]
            if field['kind'] != 'Field' or field['roles'].get('default') != span(n):
                continue
            fields = nodes[field['parent']]
            sig = nodes[fields['parent']]
            owner = sig['parent']
            require(fields['kind'] == 'Fields' and sig['kind'] == 'ProcedureType'
                    and sig['roles'].get('params') == span(fields) and nodes[owner]['kind'] == 'Procedure',
                    'default callback needs an enclosing procedure')
            lifted[owner].append(i)
            moved.add(i)
    # Reconstruct child ordering and exclusive subtree ends from the parsed
    # tree, without traversing any edge supplied by the certificate.
    ends = {}
    pending = [(0, False)]
    while pending:
        i, closing = pending.pop()
        if closing:
            ends[i] = len(order)
            pending.extend((j, False) for j in reversed(lifted.get(i, ())))
            continue
        # The last expression in a comprehension is represented internally
        # as a return from a synthetic routine. It does not exit the user's
        # procedure. Its separate lowering is covered by the full ledger.
        if nodes[i]['kind'] == 'ComprehensionBody':
            continue
        if nodes[i]['kind'] in KINDS:
            order.append(i)
            pending.append((i, True))
        pending.extend((j, False) for j in reversed(children[i]) if j not in moved)
    return [(i, nodes[i], [span(nodes[k]) for k in children[i]], ends[i]) for i in order]


HEADINGS = {'procedure', 'caller-heading', 'access-heading', 'type-filter', 'comparator-signature'}
COMPOSED = {'scalar-identity': 'identity', 'scalar-square': 'square', 'forward': 'forward', 'slice-clone': 'clone',
            'optional-list': 'optional', 'constant-text': 'text',
            'selector': 'choice', 'switch-return': 'choice'}


class Stream:
    """Translate a checked byte witness into an index in the full ledger."""
    def __init__(self, words, parts, dst):
        self.words, self.parts, self.dst = words, parts, dst
        self.starts = [w.start for w in words]
        self.groups = [p['tokens'][0] for p in parts]

    def site(self, n, where):
        i = bisect_left(self.starts, n['start'])
        while i < len(self.words) and self.words[i].end == self.words[i].start:
            i += 1
        require(i < len(self.words) and self.words[i].start == n['start'],
                f'{where} control site needs additional token mapping')
        part = self.parts[bisect_right(self.groups, i) - 1]
        role = part['role']
        first, last = part['tokens']
        count = 1
        if (role == 'default-comparator' or (role == 'comparator-signature' and i > first + 2)
                or (role == 'statement' and n['kind'] in ('Procedure', 'Return') and i > first)):
            tokens = [w.text for w in self.words[first:last]]
            require('proc' in tokens and 'return' in tokens, f'{where} expected callback body')
            if n['kind'] == 'Procedure':
                match(tokens[i-first] == 'proc', f'{where} callback heading differs')
                name = 'inlineProc' if role == 'statement' else 'liftedProc'
            else:
                match(n['kind'] == 'Return' and tokens[i-first] == 'return',
                      f'{where} callback return differs')
                name = 'explicit'
                count = bisect_left(self.starts, n['end']) - i
                match(count > 1 and i+count < last and self.words[i+count-1].end == n['end']
                      and self.words[i+count].text == ';', f'{where} callback operands differ')
        elif n['kind'] == 'Procedure':
            require(role in HEADINGS and i == first + 2, f'{where} nested procedure needs its own heading')
            name = RULES[rule(n)]
        elif n['kind'] == 'Defer':
            require(role == 'register' and i == first, f'{where} needs a cleanup registration rule')
            name = 'cleanup'
        elif role == 'value-read':
            # Anchor the entire explicit return on both sides. The indexed
            # operand can change spelling, so its tokens (including every
            # generated helper) are compared by the linked read plan.
            match(n['kind'] == 'Return' and rule(n) == 'explicit' and i == first
                  and last > first + 2 and self.words[i].text == 'return'
                  and self.words[last-1].text == ';' and self.words[last-2].end == n['end'],
                  f'{where} indexed return does not cover its operand')
            name = 'indexedReturn'
        elif role == 'text-switch':
            # A promoted switch return expands to three sibling statements.
            # Project the switch keyword on both sides. The linked ledger
            # checks the saved selector, pattern order and promoted result.
            tokens = [w.text for w in self.words[first:last]]
            match(i == first and n['kind'] == ('PromotedSwitch' if self.dst else 'Return'),
                  f'{where} expected a complete text switch')
            match('switch' in tokens, f'{where} missing switch')
            i += tokens.index('switch')
            name = 'textSwitch'
        elif role in COMPOSED:
            name = COMPOSED[role]
            if self.dst and name in ('identity', 'square', 'forward'):
                # In the promoted body identify the actual block after defer,
                # rather than an unrelated return in a generated helper.
                tokens = [w.text for w in self.words[first:last]]
                after = tokens.index('}') + 1
                match(n['kind'] == 'Block' and i == first + tokens.index('{', after),
                      f'{where} wrong promotion block')
            else:
                match(n['kind'] == 'Return' and i == first, f'{where} wrong composite return')
        else:
            require(n['kind'] == 'Return' and role in
                    ('return', 'implicit-return', 'named-return', 'statement', 'formula'),
                    f'{where} needs a control rule for {role}')
            count = last - first - 1
            match(i == first and count > 0 and self.words[i+count-1].end == n['end'],
                  f'{where} return does not cover its operands')
            name = RULES[rule(n)]
            arg = i + (name == 'explicit')
            if [w.text for w in self.words[arg:arg+2]] == ['#', 'runtime']:
                name = 'barrier'
        return (role == 'default-comparator' or (role == 'comparator-signature' and i > first + 2),
                f'(.mk .{name} {i} {count})')


class Certificate:
    def __init__(self, output, entry, mode):
        self.directory = output.resolve()
        self.info, self.files, self.digest = decode(self.directory / 'thor-certificate.json')
        host = Target.host(entry)
        expected = dict(system={'darwin': 'macos'}.get(host.system, host.system),
                        arch={'arm64': 'aarch64', 'amd64': 'x86_64'}.get(host.arch, host.arch),
                        profile='checked', comptime=mode)
        for key, value in expected.items():
            match(self.info[key] == value, f'certificate {key} differs, expected {value}')
        self.records = {}
        self.sites = {}
        self.support = {}
        self.fields = None

    def runtime(self, rel, source, raw, output, generated, frontend, root, records):
        if __package__:
            from .translation_runtime import validate_runtime
        else:
            from translation_runtime import validate_runtime
        row = self.bind(output, raw, generated)
        info, fields = validate_runtime(rel, source, raw, generated, row['steps'], frontend, root, records)
        self.support[rel] = info
        if fields is not None:
            self.fields = fields

    def field_proof(self):
        if self.fields is None:
            return ''
        names, rows = self.fields
        # Small closed terms avoid increasing kernel recursion limits on SDK
        # tables. Concatenation preserves the cross-chunk order.
        lines = ['open ThorCertificate']
        term = '(show ([] : List FieldStep) = fieldPlan [] from rfl)'
        for i in range(0, len(names), 48):
            steps = ls('(.mk ' + ' '.join(map(quote, row)) + ')' for row in rows[i:i+48])
            lines.append(f'private theorem recordPart{i} : ({steps} : List FieldStep) = '
                         f'fieldPlan {words(names[i:i+48])} := by decide +kernel')
            term = f'(field_append {term} recordPart{i})'
        lines.append(f'example := @field_operands Int _ _ {term}')
        return '\n'.join(lines) + '\n'

    def inventory(self, emitted):
        match({p.relative_to(self.directory).as_posix() for p in emitted.values()} == self.files.keys(),
              'certificate file set differs from selected sources')
        for p in emitted.values():
            match(p.resolve() == p and p.is_file(), 'expected regular project outputs without symlinks')

    def bind(self, path, src, dst, inactive=False):
        name = path.relative_to(self.directory).as_posix()
        record = self.files[name]
        for side, data in [('source', src), ('target', dst)]:
            match(record[side] == hashlib.sha256(data).hexdigest(), f'{name} {side} digest differs')
        if inactive:
            match(not record['steps'], f'{name} excluded file has active steps')
        return record

    def check(self, compiler, project):
        # Native project imports have already been qualified. The parse-only
        # frontend does not follow these from a temporary package, so parse
        # each known directory separately. The later resolution check links
        # all of them together using the original path identities.
        packages = defaultdict(dict)
        for key, pair in project.pairs.items():
            p = Path(key)
            packages[p.parent][p.name] = pair
        for parent, units in packages.items():
            left, right = read_pair(compiler, units)
            for name in units:
                self.check_file(project, (parent / name).as_posix(), left.units[name].t, right.units[name].t)

    def check_file(self, project, key, before, after):
        steps = self.records[key]['steps']
        src = controls(before.nodes, lift_defaults=key.endswith('.thor'))
        count = len(steps)
        if key.endswith('.odin'):
            # Copied units have no Rust rewrites. Reconstruct identity
            # positions only for byte-identical files (also checked by
            # ThorWorkspace.fits). Keep these out of the emission count.
            match(not steps and before.data == after.data, f'{key} expected unchanged native file')
            steps = [dict(rule=rule(n), node=i, inputs=args, next=end, source=span(n), target=span(n))
                     for i, n, args, end in src]
            project.evidence[key]['native_identity_steps'] = len(steps)
        require(len({s['node'] for s in steps}) == len(steps),
                f'{key} multiple specializations need distinct derivations')
        match(len(src) == len(steps), f'{key} expected {len(src)} control steps, found {len(steps)}')
        targets = {(n['kind'], *span(n)): n for n in after.nodes if n['kind'] in KINDS | {'Block'}}
        for siblings in after.children.values():
            if len(siblings) < 3:
                continue
            direct = list(siblings.values())
            for a, b, c in zip(direct, direct[1:], direct[2:]):
                if (a['kind'], b['kind'], c['kind']) == ('Declaration', 'If', 'Switch') and \
                        after.data[c['end']:c['end'] + 1] == b'\n':
                    targets['PromotedSwitch', a['start'], c['end'] + 1] = dict(
                        kind='PromotedSwitch', start=a['start'], end=c['end'] + 1)
        self.sites[key] = []
        prior = -1
        for (i, node, args, end), step in zip(src, steps):
            line, col = line_column(before.data, node['start'])
            what = rule(node)
            where = f"{key}({line}:{col}) {what} {span(node)} -> {self.records[key]['file']} {step['target']}"
            for field, value in [('rule', what), ('node', i), ('source', span(node)),
                                 ('inputs', args), ('next', end)]:
                match(step[field] == value, f'{where} {field} disagrees with source tree')
            other = targets.get((node['kind'], *step['target']))
            if other is None and node['kind'] == 'Return':
                other = targets.get(('Block', *step['target']))
                if other is None:
                    other = targets.get(('PromotedSwitch', *step['target']))
            match(other is not None and other['start'] > prior,
                  f'{where} expected corresponding Odin {node["kind"]} in emission order')
            prior = other['start']
            self.sites[key].append((node, other, where))
        project.evidence[key]['control_steps'] = count

    def diagnostic(self, key, message):
        """Report the innermost recorded rewrite containing a token mismatch."""
        position = re.search(r'\b(source|target) byte (\d+)', message)
        if position:
            side = 0 if position[1] == 'source' else 1
            offset = int(position[2])
            for record in reversed(self.sites[key]):
                node = record[side]
                if node['start'] <= offset < node['end']:
                    return f'{record[2]} {message}'
        return f'{key} {message}'

    def proof(self, project):
        terms = []
        for key, plan in project.plans.items():
            parts = project.evidence[key]['accounting']
            source = Stream(plan.source, parts['source'], False)
            target = Stream(plan.target, parts['target'], True)
            a, b, lifts, helpers = [], [], [], []
            for node, other, where in self.sites[key]:
                moved, src = source.site(node, where)
                generated, dst = target.site(other, where)
                match(moved == generated, f'{where} callback moved to the wrong scope')
                (lifts if moved else a).append(src)
                (helpers if generated else b).append(dst)
            terms.append(f'(.mk {ls(a+lifts)} {ls(b+helpers)})')
        return (
            'def witnesses : List ThorCertificate.Witness := ' + ls(terms) + '\n'
            'private theorem checkedControl : ThorCertificate.validate units witnesses := by decide +kernel\n'
            'example := ThorCertificate.preserve layout replayed checkedControl\n'
            + self.field_proof()
        )
