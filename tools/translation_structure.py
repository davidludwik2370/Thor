"""Source accounting, independent of the supported semantic replay fragment.

The frontend proposes a tree. Check spans and productions against lossless
source lexemes, including all delimiters, names, operators and file choices.
The frontend is still trusted for parsing. No target or behavioral claim here.
"""

from bisect import bisect_left
from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess

if __package__:
    from .translation_lex import Scanner, scan_source, line_column, PAIRS
    from .translation_sites import Mismatch, Outside, match, require
else:
    from translation_lex import Scanner, scan_source, line_column, PAIRS
    from translation_sites import Mismatch, Outside, match, require


SYSTEMS = 'windows darwin linux freebsd openbsd netbsd wasi js orca freestanding'.split()
ARCHES = 'amd64 i386 arm32 arm64 wasm32 wasm64p32 riscv64'.split()


@dataclass(frozen=True)
class Target:
    system: str
    arch: str
    project: str
    test: bool = False

    @classmethod
    def host(cls, entry):
        arch = platform.machine().lower()
        arch = {'x86_64': 'amd64', 'aarch64': 'arm64'}.get(arch, arch)
        return cls(platform.system().lower(), arch, (entry.parent if entry.is_file() else entry).name)

    def filename(self, stem):
        parts = stem.lower().split('_')
        if len(parts) < 2:
            return True
        last, prev = parts[-1], parts[-2]
        if last in SYSTEMS:
            return last == self.system and (prev not in ARCHES or prev == self.arch)
        if last in ARCHES:
            return last == self.arch and (prev not in SYSTEMS or prev == self.system)
        return True

    def group(self, words):
        pos, neg = set(), set()
        for word in words:
            label = word.removeprefix('!').lower().split(':', 1)[0]
            require(label in SYSTEMS or label in ARCHES, f'unknown build selector {word!r}')
            (neg if word.startswith('!') else pos).add(label)
        return all(
            value not in neg and (not pos.intersection(axis) or value in pos)
            for value, axis in ((self.system, SYSTEMS), (self.arch, ARCHES))
        )

    def select(self, path, data, *, package=True):
        require(self.system in SYSTEMS and self.arch in ARCHES, 'unknown build target')
        if package and (path.name.startswith('.') or not self.filename(path.stem)):
            return 'filename'
        # Only header tags are selectors. The frontend selects before parsing
        # docs, so a comment saying "+build" does not deselect the file here.
        projects = []
        for t in Scanner(data.decode('utf8'), thor=path.suffix == '.thor').read():
            if t.text == 'package':
                break
            if t.kind != 'tag':
                continue
            fields = t.text[2:].split(None, 1)
            if not fields:
                raise Outside(f'empty tag at byte {t.start}')
            tag = fields[0]
            groups = [g.split() for g in (fields[1] if len(fields) > 1 else '').split(',')]
            if tag == 'ignore' or (tag == 'test' and len(fields) == 1 and not self.test):
                return tag
            if tag == 'build':
                if any(w.removeprefix('!') == 'ignore' for g in groups for w in g):
                    return 'ignore'
                if not any(self.group(g) for g in groups):
                    return 'build'
            if tag == 'build-project-name':
                projects.extend(groups)
        if (
            projects
            and self.project
            and not any(
                all((w.removeprefix('!') == self.project) != w.startswith('!') for w in group)
                for group in projects
            )
        ):
            return 'build-project-name'
        return None


# Explicit grammar families. No catch-all accepts a new frontend node.
FAMILIES = {
    'unit': 'File Package Import ForeignImport ForeignBlock Attribute Using Directive Comment',
    'binding': 'Declaration Assignment Fields Field FieldValue',
    'type': """ArrayType MatrixType DynamicArrayType MapType SetType PointerType MultiPointerType
               ProcedureType StructType EnumType BitSetType BitFieldType UnionType DistinctType
               TypeidType HelperType PolyType""",
    'expression': """Ident Implicit Literal Unsafe ImplicitSelector Compound Binary Unary Paren
                     Selector SelectorCall Call Index MatrixIndex Slice Deref Cast AutoCast
                     TypeAssertion OrElse OrPanic OrReturn OrBranch Ellipsis Ternary WhenExpr ProcedureGroup
                     Interpolation Run Runtime Comprehension FallbackList""",
    'control': """Procedure ComprehensionBody If For Range Switch TypeSwitch Case CaseComparison
                  SwitchExpr CompileSwitch CompileSwitchExpr SwitchBreak SwitchResults When
                  Return Defer Block ExpressionStatement Branch""",
}
FAMILY = {k: group for group, kinds in FAMILIES.items() for k in kinds.split()}
PREC = {
    op: i
    for i, group in enumerate(
        (
            '',
            'or_else ? if when',
            '.. ..< ..=',
            '||',
            '&&',
            '== != < > <= >=',
            '+ - | ~ in not_in ++',
            '* / % %% & &~ << >>',
            '**',
        )
    )
    for op in group.split()
}
SYNTHETIC = {
    'Interpolation': {'__thor_interpolation'},
    'Run': {'__thor_run'},
    'Runtime': {'__thor_runtime'},
    'SetType': {'__thor_set_type'},
    'SwitchExpr': {'__thor_switch_expression'},
    'CompileSwitchExpr': {'__thor_switch_expression'},
    'SwitchBreak': {'__thor_switch_break'},
    'Comprehension': {'__thor_comprehension', '__thor_comprehension_unpack'},
    'FallbackList': {'__thor_fallback_list'},
    'SwitchResults': {'__thor_switch_results'},
}


# Each non-optional role must have a real operand. A missing
# optional role is represented by [-1, -1], never a zero byte.
REQUIRED = {
    'Binary': ('left', 'right'),
    'Unary': ('expr',),
    'Paren': ('expr',),
    'Index': ('expr', 'index'),
    'Slice': ('expr',), 'Selector': ('expr', 'field'),
    'OrReturn': ('expr',), 'OrBranch': ('expr',), 'OrPanic': ('expr',),
    'ExpressionStatement': ('expr',), 'Deref': ('expr',),
    'Compound': ('open',),
    'FieldValue': ('value',),
    'File': ('package',),
    'Import': ('path',),
    'Call': ('callee',),
    'ArrayType': ('elem',),
    'DynamicArrayType': ('elem',),
    'PointerType': ('elem',),
    'MapType': ('key', 'value'),
    'DistinctType': ('type',),
    'OrElse': ('x', 'y'),
    'Cast': ('type', 'expr'),
    'If': ('cond', 'body'),
    'Defer': ('stmt',),
}


def grouped(tokens):
    """Match punctuation in code only. Interpolation fields are separate groups."""
    stack, pairs = [], {}
    for t in tokens:
        if t.kind in ('field-start', 'width-start'):
            stack.append((t.start, 'field-end'))
        elif t.kind == 'operator' and t.text in PAIRS:
            stack.append((t.start, PAIRS[t.text]))
        elif t.kind == 'field-end' or t.kind == 'operator' and t.text in (')', ']', '}'):
            want = 'field-end' if t.kind == 'field-end' else t.text
            match(stack and stack[-1][1] == want, f'byte {t.start}, unmatched {t.text!r}')
            start, _ = stack.pop()
            pairs[start] = t.end
    if stack:
        raise Mismatch(f'byte {stack[-1][0]}, missing {stack[-1][1]!r}')
    return pairs


def span(n):
    return n['start'], n['end']


def child_spans(n):
    yield from n['roles'].items()
    for role, items in n['lists'].items():
        for extent in items:
            yield role, extent


class Tree:
    def __init__(self, path, data, frontend):
        self.path, self.data, self.nodes = path, data, frontend['nodes']
        self.private = frontend.get('private', False)
        self.private_file = frontend.get('private_file', False)
        self.tokens = scan_source(data, thor=path.suffix == '.thor')
        self.groups = grouped(self.tokens)
        self.starts = {t.start: t for t in self.tokens}
        self.ends = {t.end: t for t in self.tokens}
        self.code = [t for t in self.tokens if not t.trivia]
        self.positions = [t.start for t in self.code]
        self.children = defaultdict(dict)
        self.kinds = []
        self.imports = []
        self.synthetic = set()

    def between(self, a, b):
        return self.code[bisect_left(self.positions, a) : bisect_left(self.positions, b)]

    def spelling(self, pos):
        a, b = pos
        return self.data[a:b].decode()

    def problem(self, n, detail, error=Mismatch):
        loc = line_column(self.data, n['start'])
        raise error(f'{self.path}:{loc[0]}:{loc[1]}: {n["kind"]} {detail}')

    def anonymous(self, n, xy):
        return (
            n['kind'] == 'Field'
            and n['lists']['names'] == [list(xy)]
            and n['roles']['type'][0] == xy[0]
            and n['start'] == xy[0] == xy[1]
            and n['roles']['type'][1] > xy[0]
        )

    def kind(self, i, n):
        k = n['kind']
        if k == 'Other':
            a, b = span(n)
            if n['op'] in ('break', 'continue', 'fallthrough') and self.starts[a].text == n['op']:
                return 'Branch'
            if self.starts[a].kind == 'comment' and not self.between(a, b):
                return 'Comment'
            kids = self.children[i]
            if (
                len(kids) == 2
                and kids.get((a, b), {}).get('kind') == 'Call'
                and any(x['kind'] == 'Selector' and x['op'] == '->' for x in kids.values())
            ):
                return 'SelectorCall'
        if k not in FAMILY:
            self.problem(n, 'unclassified syntax', Outside)
        return k

    def prefix_tag(self, parent, child):
        # Odin places the type start at the bracket even when the attached
        # directive precedes it. Never extend the span over unrelated tokens.
        if not child or child['kind'] != 'Directive' or parent['kind'] != 'ArrayType':
            return False
        a, b = span(child)
        op = parent['op']
        return (
            op in ('sparse', 'soa', 'simd')
            and child['name'] == op
            and parent['roles'].get('tag') == [a, b]
            and self.nodes[parent['parent']]['start'] <= a < b <= parent['start']
            and self.starts[parent['start']].text == '['
            and [t.text for t in self.between(a, b)] == ['#', op]
            and not self.between(b, parent['start'])
        )

    def topology(self):
        ns, data = self.nodes, self.data
        match(ns and ns[0]['kind'] == 'File' and span(ns[0]) == (0, len(data)), 'incomplete source file')
        match(ns[0]['parent'] == -1, 'invalid file parent')
        ancestors = [0]
        for i, n in enumerate(ns[1:], 1):
            a, b = span(n)
            p = n['parent']
            while ancestors and ancestors[-1] != p:
                ancestors.pop()
            match(
                ancestors and 0 <= a <= b <= len(data) and n['kind'] != 'File',
                f'node {i}, invalid source tree',
            )
            ancestors.append(i)
            parent = ns[p]
            if not (a in self.starts and b in self.ends):
                if not (n['kind'] == 'Ident' and n['name'] == '_' and self.anonymous(parent, (a, b))):
                    raise Mismatch(f'node {i}, span splits a source token')
            if not parent['start'] <= a <= b <= parent['end']:
                if not self.prefix_tag(parent, n) and (
                    n['kind'] != 'Other' or self.starts[a].kind != 'comment'
                ):
                    self.problem(n, 'outside parent span')
            # The blank for an unnamed field is zero-width. Even a
            # one-byte type has its own distinct nonempty span.
            if (a, b) in self.children[p]:
                self.problem(n, 'duplicate operation span')
            self.children[p][a, b] = n

    def role(self, i, n, key, pos):
        if pos == [-1, -1]:
            return
        a, b = pos
        k = self.kinds[i]
        if not n['start'] <= a <= b <= n['end']:
            if key != 'tag' or not self.prefix_tag(n, self.children[i].get((a, b))):
                self.problem(n, f'{key} outside node')
        if key == 'separator' and k == 'Declaration':
            # The frontend exposes the final byte of ::, := and :>.
            t = self.ends.get(b)
            if not (t and a + 1 == b and t.text in (':', '::', ':=', '=', ':>', '>')):
                self.problem(n, 'incorrect declaration separator')
            return
        if a not in self.starts or b not in self.ends:
            if key == 'names' and self.anonymous(n, pos) and (a, b) in self.children[i]:
                return
            self.problem(n, f'{key} splits a token')
        if (a, b) in self.children[i]:
            return
        if (k, key) in {
            ('File', 'package'),
            ('Import', 'alias'),
            ('Import', 'path'),
            ('ForeignImport', 'alias'),
            ('ForeignImport', 'path'),
            ('Compound', 'open'),
            ('Case', 'colon'),
            ('Call', 'ellipsis'),
        }:
            if b != self.starts[a].end:
                self.problem(n, f'unexpected {key} extent')
            return
        if k in ('TypeSwitch', 'Range') and key in ('names', 'expr', 'value_type', 'index_type'):
            if any(tuple(pos) == span(c) for c in self.descendants(i)):
                return
        self.problem(n, f'unlinked {key} operand')

    def descendant_indices(self, root):
        for j in self.indices[root]:
            yield j
            yield from self.descendant_indices(j)

    def descendants(self, root):
        # Typed loop bindings and type-switch names live one level deeper.
        for j in self.indices[root]:
            yield self.nodes[j]
            yield from self.descendants(j)

    def binary(self, i, n):
        a, b = span(n)
        lhs, rhs = (tuple(n['roles'][key]) for key in ('left', 'right'))
        op = n['op']
        if op not in PREC:
            self.problem(n, f'unknown operator {op!r}', Outside)
        if not (
            a == lhs[0] < lhs[1] <= rhs[0] < rhs[1] == b
            and [t.text for t in self.between(lhs[1], rhs[0])] == [op]
        ):
            self.problem(n, 'wrong operator or operand order')
        for right, xy in enumerate((lhs, rhs)):
            c = self.children[i][xy]
            if op == '**' and not right and c['kind'] == 'Unary':
                self.problem(n, 'power grouped after unary sign')
            if c['kind'] != 'Binary':
                continue
            inner = PREC.get(c['op'], 0)
            # The in/not_in RHS admits an unparenthesized interval.
            if right and op in ('in', 'not_in') and inner == 2:
                continue
            if inner < PREC[op] or (inner == PREC[op] and bool(right) != (op == '**')):
                self.problem(n, 'operator precedence or associativity')

    def production(self, i, n):
        k, (a, b) = self.kinds[i], span(n)
        roles, lists = n['roles'], n['lists']
        for role in REQUIRED.get(k, ()):
            if roles.get(role, [-1, -1]) == [-1, -1] and not (k == 'Unary' and n['op'] == '?'):
                self.problem(n, f'missing {role} operand')
        if k == 'File':
            if self.spelling(roles['package']) != n['name']:
                self.problem(n, 'wrong package name')
        if k == 'Import':
            path = self.spelling(roles['path'])
            if path != n['op'] or self.starts[roles['path'][0]].kind != 'string':
                self.problem(n, 'wrong import path')
            self.imports.append(path[1:-1])
        if k == 'Ident':
            parent = self.nodes[n['parent']]
            if (
                a == b
                and n['name'] in SYNTHETIC.get(parent['kind'], ())
                and parent['roles'].get('callee') == [a, b]
            ) or (n['name'] == '_' and self.anonymous(parent, (a, b))):
                self.synthetic.add(i)
            elif (
                self.starts[a].kind != 'word' or self.starts[a].end != b or self.spelling((a, b)) != n['name']
            ):
                self.problem(n, 'wrong identifier')
        if k == 'Declaration':
            if not lists['names'] or 'separator' in roles and not lists['values']:
                self.problem(n, 'incomplete declaration')
            if lists['values']:
                # Native Odin has no separate separator metadata.
                left = max(lists['names'][-1][1], roles['type'][1])
                markers = [
                    t
                    for t in self.between(left, lists['values'][0][0])
                    if t.text in (':', '::', ':=', '=', ':>', '>')
                ]
                if not markers or markers[-1].text not in (':', '::', ':=', '=', ':>', '>'):
                    self.problem(n, 'missing declaration separator')
                sep = markers[-1]
                if (
                    sep.text.endswith(':') == n['mutable']
                    or 'separator' in roles
                    and roles['separator'][1] != sep.end
                ):
                    self.problem(n, 'incorrect declaration mode')
            if not lists['values'] and roles['type'] == [-1, -1]:
                self.problem(n, 'missing type and initializer')
        if k == 'Binary':
            self.binary(i, n)
        if k == 'Compound':
            start = roles['open'][0]
            if self.starts[start].text not in ('{', '[') or self.groups.get(start) != b:
                self.problem(n, 'incorrect literal extent')
        if k == 'Assignment' and lists['lhs'] and lists['rhs']:
            start, end = lists['lhs'][-1][1], lists['rhs'][0][0]
            if [t.text for t in self.between(start, end)] != [n['op']]:
                self.problem(n, 'incorrect assignment operator')
        if k in ('Unary', 'CaseComparison'):
            end = roles['expr'][0]
            if end < 0 and n['op'] == '?':
                end = b  # inferred array length [?]T
            if [t.text for t in self.between(a, end)] != [n['op']]:
                self.problem(n, 'incorrect prefix operator')
        if k == 'Case' and self.spelling(roles['colon']) != ':':
            self.problem(n, 'incorrect colon')
        for key in ('values', 'elems', 'names', 'lhs', 'rhs', 'fields', 'variants', 'members'):
            if key in lists and any(x[1] > y[0] for x, y in zip(lists[key], lists[key][1:])):
                self.problem(n, f'out-of-order {key}')

    def operands(self, i, n, linked):
        """Check oriented grammar edges, not just membership in the child set."""
        k = self.kinds[i]
        a, b = span(n)
        roles, lists = n['roles'], n['lists']

        def expect(ok, detail):
            if not ok:
                self.problem(n, detail)

        def gap(x, y):
            return [t.text for t in self.between(x, y)] if x <= y else None

        def series(xs):
            return all(gap(l[1], r[0]) == [','] for l, r in zip(xs, xs[1:]))

        if k == 'Assignment':
            lhs, rhs = lists.get('lhs'), lists.get('rhs')
            expect(lhs and rhs and lhs[0][0] == a and rhs[-1][1] == b
                   and series(lhs) and series(rhs), 'missing or reordered assignment operand')
        elif k in ('Index', 'Slice'):
            base = roles['expr']
            expect(a == base[0] and base[1] < b, 'incorrect base expression')
            if k == 'Index':
                lo, hi = roles['index']
                expect(gap(base[1], lo) == ['['] and gap(hi, b) == [']'], 'incorrect index operands')
            else:
                pos = base[1]
                required = ['[']
                for key in ('low', 'high'):
                    endpoint = roles.get(key, [-1,-1])
                    if endpoint != [-1,-1]:
                        expect(gap(pos, endpoint[0]) == required, f'incorrect {key} endpoint')
                        pos = endpoint[1]
                        required = []
                    if key == 'low':
                        required.append(':')
                expect(gap(pos, b) == required + [']'], 'incomplete slice')
        elif k == 'Selector':
            base, field = roles['expr'], roles['field']
            expect(base[0] == a and field[1] == b and n['op'] in ('.', '->') and
                   gap(base[1], field[0]) == [n['op']], 'incorrect selector operands')
        elif k == 'Call':
            callee, args = roles['callee'], lists.get('args', [])
            expect(callee[0] == a, 'incorrect callee')
            ellipsis = roles.get('ellipsis', [-1,-1])
            pos = callee[1]
            sep = '('
            for arg in args:
                parts = gap(pos, arg[0])
                if parts == [sep, '..'] and pos <= ellipsis[0] < arg[0] and self.spelling(ellipsis) == '..':
                    ellipsis = [-1,-1]
                else:
                    expect(parts == [sep], 'unclaimed or reordered call argument')
                pos = arg[1]
                sep = ','
            expect(ellipsis == [-1,-1] and gap(pos,b) in ([[')'], [',',')']] if args else [['(',')']]),
                   'unclaimed or missing call argument')
        elif k in ('OrPanic', 'OrReturn', 'OrBranch', 'Deref', 'Paren', 'ExpressionStatement'):
            tokens = {'OrPanic': ['or_panic'], 'OrReturn': ['or_return'],
                      'OrBranch': ['or_break','or_continue'], 'Deref': ['^'], 'Paren': [')']}
            lo, hi = roles['expr']
            tail = gap(hi, b)
            if k == 'OrBranch' and tail and len(tail) == 2:
                # The native frontend supplies a label child but no role.
                # Recover the link only for the exact suffix and a visible
                # target. A procedure body cannot break to an outer loop.
                label = self.ends[b]
                key = (label.start, b)
                child = self.children[i].get(key)
                expect(child and child['kind'] == 'Ident' and child['name'] == tail[1],
                       'missing branch label')
                target = None
                for j in self.parents(i):
                    if self.kinds[j] == 'Procedure':
                        break
                    location = self.nodes[j]['roles'].get('label', [-1, -1])
                    if location != [-1, -1] and self.spelling(location) == tail[1]:
                        target = self.kinds[j]
                        break
                expect(target in ('For', 'Range') or
                       (tail[0] == 'or_break' and target in ('Block', 'Switch', 'TypeSwitch', 'If')),
                       'unresolved branch label')
                linked.add(key)
                tail = tail[:1]
            expect(gap(a,lo) == (['('] if k == 'Paren' else []) and
                   (tail == [] if k == 'ExpressionStatement' else
                    tail is not None and len(tail) == 1 and tail[0] in tokens[k]), 'incorrect operand suffix')
        elif k == 'Declaration' and lists['values']:
            start = max(lists['names'][-1][1],roles['type'][1])
            marks = [v for v in gap(start, lists['values'][0][0]) or []
                     if v in (':', '::', ':=', '=', ':>', '>')]
            expect(bool(n.get('immutable')) == bool(marks and marks[-1] in (':>', '>')),
                   'incorrect immutable declaration mode')
        elif k == 'Field' and lists.get('names') and roles.get('default',[-1,-1]) != [-1,-1]:
            start = max(lists['names'][-1][1], roles['type'][1])
            marks = [v for v in gap(start, roles['default'][0]) or []
                     if v in (':', '::', ':=', '=', ':>', '>')]
            expect(bool(n.get('automatic')) == bool(marks and marks[-1] in (':>', '>')),
                   'incorrect automatic parameter mode')
        elif k == 'Procedure':
            first = self.starts[a].text
            if first in ('fn','proc'):
                expect(bool(n.get('pure')) == (first == 'fn'), 'incorrect procedure purity')
        elif k == 'Return':
            implicit = n.get('implicit_return', False)
            values = lists.get('values', [])
            if implicit:
                expect(len(values) == 1 and tuple(values[0]) == (a,b)
                       and self.starts[a].text != 'return', 'incorrect implicit return')
            elif self.starts[a].text != 'return':
                expect(self.kinds[n['parent']] == 'Block' and
                       any(self.kinds[j] == 'ComprehensionBody' for j in self.parents(i)),
                       'missing return keyword')
            else:
                expect(series(values) and (gap(a, values[0][0]) == ['return'] and values[-1][1] == b
                       if values else gap(a,b) == ['return']), 'unclaimed return value')

    def parents(self, i):
        while i:
            i = self.nodes[i]['parent']
            yield i

    def check(self):
        self.topology()
        self.indices = defaultdict(list)
        for i, n in enumerate(self.nodes[1:], 1):
            self.indices[n['parent']].append(i)
        for i, n in enumerate(self.nodes):
            self.kinds.append(self.kind(i, n))
            for key, pos in child_spans(n):
                self.role(i, n, key, pos)
            self.production(i, n)
        for i, n in enumerate(self.nodes):
            k = self.kinds[i]
            if k in ('File', 'Fields', 'Block'):
                # Unlike role operands, statements are identified by their
                # order in the child stream.
                starts = [self.nodes[j]['start'] for j in self.indices[i]
                          if self.kinds[j] != 'Comment']
                if any(a >= b for a, b in zip(starts, starts[1:])):
                    self.problem(n, 'out-of-order statement or declaration')
                continue
            linked = {tuple(x) for _, x in child_spans(n)}
            self.operands(i, n, linked)
            for j in self.indices[i]:
                if self.kinds[j] == 'Comment' or span(self.nodes[j]) in linked:
                    continue
                if (k, self.kinds[j]) in {
                    ('ImplicitSelector', 'Ident'),
                    ('PolyType', 'Ident'),
                    ('SelectorCall', 'Selector'),
                    ('SelectorCall', 'Call'),
                    ('TypeSwitch', 'Assignment'),
                }:
                    continue
                self.problem(n, f'unclaimed {self.kinds[j]} child')
        # Paired resolution and project planning must not bypass the checks
        # for tokens the frontend omitted from its list of children.
        self.owners = self.ledger()
        return self

    def ledger(self):
        """Assign each lexeme once, including syntax absent from AST spans.

        Some synthetic comprehension blocks wrap an entire expression. The
        narrowest node wins over these wrappers, even across sibling ranges.
        """
        owners = [0] * len(self.code)
        for i, n in enumerate(self.nodes):
            if i in self.synthetic or self.kinds[i] == 'Comment':
                continue
            a, b = span(n)
            for j in range(bisect_left(self.positions, a), bisect_left(self.positions, b)):
                parent = self.nodes[owners[j]]
                if b - a <= parent['end'] - parent['start']:
                    owners[j] = i
        pieces = defaultdict(list)
        for t, i in zip(self.code, owners):
            pieces[i].append(t)
        # A dropped top-level declaration or statement must never be absorbed
        # by a file or block. Names after a selective import belong to the
        # file in the frontend protocol. Recover them from source order.
        self.selected = {}
        file = self.nodes[0]
        import_ends = {n['end']: i for i, n in enumerate(self.nodes) if self.kinds[i] == 'Import'}
        package = file['roles']['package']
        for j, t in enumerate(self.code):
            if owners[j] != 0 or t.kind == 'tag' or t.text == ';':
                continue
            if t.start == package[0] or (
                t.text == 'package' and j + 1 < len(self.code) and self.code[j + 1].start == package[0]
            ):
                continue
            if t.text != '/' or not j or self.code[j - 1].end not in import_ends:
                self.problem(file, f'unaccounted top-level token at byte {t.start}')
            owner = import_ends[self.code[j - 1].end]
            names = []
            while j < len(self.code) and self.code[j].text in ('/', ',') and owners[j] == 0:
                owners[j] = owner
                j += 1
                if j == len(self.code) or self.code[j].kind != 'word' or owners[j] != 0:
                    self.problem(file, 'missing selected import')
                owners[j] = owner
                names.append(self.code[j].text)
                j += 1
                if j == len(self.code) or self.code[j].text != ',':
                    break
            self.selected[owner] = names
        for i, ts in pieces.items():
            n, k = self.nodes[i], self.kinds[i]
            if k == 'Block':
                # The blocks synthesized by a comprehension all share the
                # original brackets. Its for/if keywords can tie on width.
                comprehension = self.nodes[n['parent']]['kind'] in (
                    'If',
                    'Range',
                    'ComprehensionBody',
                ) and (
                    self.nodes[n['parent']]['start'] == n['start']
                    and self.nodes[n['parent']]['end'] == n['end']
                )
                for t in ts:
                    if comprehension and t.text in ('in', 'if', 'for'):
                        continue
                    if t.kind in ('word', 'string', 'rune', 'number') and t.text not in (
                        'do',
                        'reverse',
                        'partial',
                    ):
                        self.problem(n, f'unaccounted statement at byte {t.start}')
            if k in (
                'Call',
                'Declaration',
                'Return',
                'Field',
                'Assignment',
                'Compound',
                'ProcedureType',
                'ArrayType',
                'PointerType',
                'StructType',
                'MapType',
                'Unary',
                'CaseComparison',
                'Cast',
            ):
                for j, t in enumerate(ts):
                    if t.kind in ('rune', 'number') or t.kind == 'string' and k != 'ProcedureType':
                        self.problem(n, f'unaccounted literal at byte {t.start}')
                    if (
                        t.kind == 'word'
                        and t.text
                        not in (
                            'proc',
                            'fn',
                            'struct',
                            'map',
                            'cast',
                            'transmute',
                            'return',
                            'for',
                            'in',
                            'not_in',
                            'using',
                        )
                        and not (j and ts[j - 1].text == '#')
                    ):
                        self.problem(n, f'unaccounted identifier at byte {t.start}')
        return owners

    def evidence(self):
        owners = iter(self.owners)
        digest = hashlib.sha256()
        offset = 0
        for t in self.tokens:
            match(
                t.start == offset and t.end > offset and self.data[offset : t.end] == t.text.encode(),
                f'discontinuous source partition at byte {offset}',
            )
            owner = -1 if t.trivia else next(owners)
            digest.update(f'{offset}:{t.end}:{t.kind}:{owner}\n'.encode())
            offset = t.end
        match(offset == len(self.data), 'truncated source partition')
        return dict(
            sha256=hashlib.sha256(self.data).hexdigest(),
            bytes=offset,
            tokens=len(self.tokens),
            partition_sha256=digest.hexdigest(),
            groups=len(self.groups),
            kinds=dict(Counter(self.kinds)),
            synthetic_names=len(self.synthetic),
            package=self.nodes[0]['name'],
            imports=self.imports,
            selections=self.selected,
            operations=[[k, n['start'], n['end'], n['parent']] for k, n in zip(self.kinds, self.nodes)],
        )


def inputs(entry):
    if entry.is_file():
        require(entry.suffix in ('.thor', '.odin'), f'unknown source file {entry}')
        return [entry]
    require(entry.is_dir(), f'missing package {entry}')
    paths = sorted(p for p in entry.iterdir() if p.suffix in ('.thor', '.odin') and p.is_file())
    require(not any(p.is_symlink() for p in paths), f'symlink in package {entry}')
    return paths


def inventory(path, sources, target, runtime):
    entry = path.resolve()
    root = entry if entry.is_dir() else entry.parent
    units = {Path(s['path']).resolve(): s['frontend'] for s in sources}
    match(len(units) == len(sources), 'duplicate frontend file')
    pending = [entry]
    files, excluded, libraries, trees = {}, {}, set(), {}
    while pending:
        directory = pending.pop()
        for p in inputs(directory):
            if p in trees or p in excluded:
                continue
            raw = p.read_bytes()
            reason = target.select(p, raw, package=directory.is_dir())
            match(p in units, f'missing source {p}')
            view = units[p]
            match(bool(view['excluded']) == bool(reason), f'selection disagrees at {p}')
            if reason:
                # The Rust reader may retain an empty File envelope.
                envelope = dict(kind='File', parent=-1, start=0, end=len(raw))
                match(view['nodes'] in ([], [envelope]), f'excluded file has operations at {p}')
                excluded[p] = dict(reason=reason, sha256=hashlib.sha256(raw).hexdigest())
                continue
            tree = Tree(p, raw, view).check()
            trees[p] = tree
            files[os.path.relpath(p, root)] = tree.evidence()
            for imp in tree.imports:
                require(
                    chr(92) not in imp and not Path(imp).is_absolute(),
                    f'escaped or absolute import {imp!r} needs path resolution',
                )
                if ':' in imp:
                    libraries.add(imp)
                else:
                    pending.append((p.parent / imp).resolve())
    match(files, 'project has no active source files')
    remaining = set(units) - set(trees) - set(excluded)
    for p in remaining:
        match(
            p.is_relative_to(runtime) and any(x.startswith('thor:') for x in libraries),
            f'unexpected application source {p}',
        )
    # Resolution is a separate ledger. Unsupported reference forms are
    # recorded per node and cannot turn into successful name checks.
    if __package__:
        from .translation_flow import EXPOSED
        from .translation_names import Workspace
        from .translation_interfaces import manifest, calls
    else:
        from translation_flow import EXPOSED
        from translation_names import Workspace
        from translation_interfaces import manifest, calls
    paths = {os.path.relpath(p, root): tree for p, tree in trees.items()}
    environment = Workspace({Path(k).as_posix(): tree for k, tree in paths.items()}, EXPOSED)
    dependencies = manifest(runtime.parent, libraries)
    for k in paths:
        unit = environment.units[Path(k).as_posix()]
        files[k]['names'] = unit.evidence()
        files[k]['external_calls'] = calls(unit, dependencies['packages'])
    return dict(
        files=files,
        excluded={os.path.relpath(p, root): v for p, v in excluded.items()},
        libraries=sorted(libraries),
        interfaces=dependencies,
        runtime_files=sorted(str(p.relative_to(runtime)) for p in remaining),
        target=vars(target),
        scope='structure',
        assumptions=['frontend parse proposal', 'host build configuration'],
        obligations=['name and type resolution', 'behavioral preservation', 'library contracts'],
    )


def collect(compiler, path, mode='normal'):
    entry = path.resolve()
    runtime = Path(os.environ.get('THOR_ROOT', Path(__file__).resolve().parents[1])).resolve()
    proc = subprocess.run(
        [str(compiler.resolve()), 'ast', str(entry), '--comptime=' + mode],
        capture_output=True,
        timeout=120,
        env=dict(os.environ, THOR_ROOT=str(runtime)),
    )
    if proc.returncode:
        raise RuntimeError('thor ast failed\n' + (proc.stderr or proc.stdout).decode(errors='replace'))
    return inventory(entry, json.loads(proc.stdout)['sources'], Target.host(entry), runtime / 'runtime')
