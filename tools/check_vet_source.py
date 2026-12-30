"""Replay an ordinary-buffer Thor program or a checked fn through vet and Lean.

The kernel rereads the original buffer program bytes. For checked functions
it checks lexical binding edges and the separate specialized effect graph.
"""
import argparse
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


class OutsideFloor(ValueError):
    """This source needs a richer model. No certificate may be issued."""


def require(ok, reason):
    if not ok:
        raise OutsideFloor(reason)


def number(token):
    require(re.fullmatch(r'0|[1-9][0-9]{0,8}', token), 'expected a small decimal literal')
    return int(token)


def series(first, rest):
    return first if rest == 'done' else f'(seq {first} {rest})'


@dataclass
class Binding:
    slot: int
    value: str
    scoped: bool


class Source:
    """Strict structural adapter for the single-file AST returned by thor ast."""

    allow_caller_strings = False
    ownership = False

    def __init__(self, raw, packet, *, summarize=True):
        self.summarize = summarize
        require(raw.isascii(), 'expected ASCII source')
        self.raw = raw.decode('ascii')
        require(not re.search(r'[#\x00]' if self.ownership else r'[#@\x00]', self.raw)
                and (self.allow_caller_strings or '"' not in self.raw), 'unsupported directive or literal')
        files = packet['sources']
        require(len(files) == 1, 'expected one file')
        f = files[0]['frontend']
        require(not f['excluded'] and not f['diagnostics'] and not f['file_tags']
                and not f['comments'] and not f['selections'], 'unsupported file metadata')
        self.nodes = f['nodes']
        require(0 < len(self.nodes) <= 1024, 'source outside the certificate size bound')
        self.children = [[] for n in self.nodes]
        for i, n in enumerate(self.nodes):
            if i:
                require(0 <= n['parent'] < i, 'bad syntax tree')
                self.children[n['parent']].append(i)
            require(not n['bounds_check'] and not n['partial'], 'unsupported directive')
        self.slots = {}
        self.indices = set()
        self.maps = set()
        self.ids = 0
        self.procs = {}
        self.contracts = {}
        self.forks = 0
        self.active = []
        self.result = None
        self.calls = 0

    def text(self, i):
        n = self.nodes[i]
        return self.raw[n['start']:n['end']]

    def kind(self, i):
        return self.nodes[i]['kind']

    def name(self, token):
        require(re.fullmatch(r'[A-Za-z][A-Za-z_0-9]*', token)
                and token not in ('make', 'delete', 'len', 'int', 'u8', 'true', 'false', 'main'),
                'expected a plain, non-builtin name')
        return token

    def define(self, name):
        self.name(name)
        require(name not in self.slots and name not in self.procs and name not in self.indices,
                'shadowing or duplicate name')
        slot = self.ids
        self.ids += 1
        self.slots[name] = slot
        return slot

    def find(self, name):
        require(name in self.slots, 'unbound buffer')
        return self.slots[name]

    def one(self, i, role):
        span = self.nodes[i]['roles'][role]
        hits = [j for j in self.children[i]
                if [self.nodes[j]['start'], self.nodes[j]['end']] == span]
        require(len(hits) == 1, 'missing or ambiguous ' + role)
        return hits[0]

    def cover(self, lo, hi):
        require(not self.raw[lo:hi].strip(' \t\r\n;'), 'unmodeled source between statements')

    def declarations(self, *, allow_fn_types=False):
        """Validate the complete file boundary before selecting a procedure."""
        found = {}
        require(self.kind(0) == 'File', 'expected file')
        items = self.children[0]
        require(items and re.fullmatch(r'\s*package\s+main[;\s]*',
                self.raw[:self.nodes[items[0]]['start']]), 'expected package main')
        end = self.nodes[items[0]]['start']
        for i in items:
            self.cover(end, self.nodes[i]['start'])
            children = self.children[i]
            start = self.nodes[i]['start']
            annotation = None
            if self.ownership and len(children) == 3 and self.kind(children[0]) == 'Attribute':
                attr, *children = children
                require(self.nodes[attr]['start'] == start, 'unexpected text before contract')
                annotation = ''.join(self.text(attr).split())
                start = self.nodes[attr]['end']
            require(self.kind(i) == 'Declaration' and len(children) == 2,
                    'only procedures may appear at file scope')
            name, p = children
            if allow_fn_types and self.kind(p) == 'ProcedureType':
                alias = self.name(self.text(name))
                require(alias not in found and alias not in self.aliases, 'duplicate callback type')
                self.aliases[alias] = ''.join(self.text(p).split())
                end = self.nodes[i]['end']
                continue
            require(self.kind(p) == 'Procedure' and self.kind(name) == 'Ident', 'expected procedure')
            body = self.one(p, 'body')
            header = ''.join(self.raw[start:self.nodes[body]['start']].split())
            label = self.text(name)
            require(label not in found, 'duplicate procedure')
            if annotation is not None:
                require(label != 'main', 'expected an unannotated main')
                self.contracts[label] = annotation
            if label == 'main':
                require(header == 'main::proc()', 'expected plain main procedure')
            else:
                self.name(label)
            self.cover(self.nodes[body]['end'], self.nodes[i]['end'])
            end = self.nodes[i]['end']
            found[label] = p, body, header
        self.cover(end, len(self.raw))
        require('main' in found, 'missing main')
        return found

    def program(self):
        for label, (_, body, header) in self.declarations().items():
            if label == 'main':
                self.procs[label] = (body, None, None)
            else:
                m = re.fullmatch(r'\w+::proc\((\w+):\[\](?:int|u8)\)->'
                                 r'(?:\[\](?:int|u8)|\((\w+):\[\](?:int|u8)\))', header)
                if self.ownership and not m:
                    void = re.fullmatch(r'\w+::proc\((\w+):\[\](?:int|u8)\)', header)
                    if void:
                        param = self.name(void[1])
                        require(self.contracts.get(label) == f'@(contract={{.consume({param})}})',
                                'expected an explicit consume contract')
                        self.contracts[label] = 'consume'
                        self.procs[label] = (body, param, None)
                        continue
                if self.ownership and not m:
                    # The same element type must flow from argument to result.
                    m = re.fullmatch(r'\w+::proc\((\w+):\[\]\$T\)->(?:\[\]T|\((\w+):\[\]T\))', header)
                require(m, 'expected helper with one slice input and one slice result')
                if label in self.contracts:
                    contracts = {
                        f'@(contract={{.read({m[1]}),.return_view({m[1]})}})': 'callView',
                        f'@(contract={{.read({m[1]}),.return_owned}})': 'callOwner',
                        f'@(contract={{.take({m[1]}),.return_owned}})': 'transfer',
                    }
                    kind = contracts.get(self.contracts[label])
                    require(kind, 'expected a read or take contract with one borrowed or owned result')
                    self.contracts[label] = kind
                self.procs[label] = (body, self.name(m[1]), self.name(m[2]) if m[2] else None)
        return self.block(self.procs['main'][0])

    def helper(self, name, arg, *, release=False):
        self.calls += 1
        require(name in self.procs and name != 'main' and name not in self.active
                and name not in self.slots and self.calls <= 16, 'expected a direct nonrecursive call')
        body, param, named = self.procs[name]
        caller = self.slots, self.ids, self.result, self.indices, self.maps
        self.slots, self.ids, self.indices, self.maps = {}, 0, set(), set()
        self.define(param)
        self.result = self.define(named) if named else None
        self.active.append(name)
        code = self.block(body)
        self.active.pop()
        self.slots, self.ids, self.result, self.indices, self.maps = caller
        if self.ownership:
            op = self.contracts.get(name, 'call')
            if release:
                require(op == 'consume' and code in ('(act (.free 0))', '(unwind 0 done)'),
                        'expected a single unconditional release')
                return arg
            require(op != 'consume', 'consumption has no result')
            if op == 'transfer':
                require(code == '(result 0)' and named is None, 'expected an unchanged whole owner')
                return lambda dst: f'(transfer {dst} {arg})'
            return lambda dst: f'({op} {dst} {arg} {code})'
        # This is exactly VetSource.projecting. The generic proof lets us
        # use the relative slice summary without replaying the callee.
        projection = re.fullmatch(r'\(seq \(act \(\.slice 1 0 (\d+) (none|\(some \d+\))\)\)'
                                  r' \(result 1\)\)', code)
        if self.summarize and projection:
            return lambda dst: f'(borrow {dst} {arg} {projection[1]} {projection[2]})'
        allocation = re.fullmatch(r'\(seq \(act \(\.make 1 (\d+)\)\) \(result 1\)\)', code)
        if self.summarize and allocation:
            return lambda dst: f'(supply {dst} {arg} {allocation[1]})'
        return lambda dst: f'(call {dst} {arg} {code})'

    def block(self, i):
        require(self.kind(i) == 'Block' and self.text(i).startswith('{')
                and self.text(i).endswith('}'), 'expected block')
        return self.sequence(self.children[i], self.nodes[i]['start'] + 1, self.nodes[i]['end'] - 1)

    def sequence(self, items, start, end):
        outer = self.slots.copy()
        ops = []
        for n in items:
            self.cover(start, self.nodes[n]['start'])
            start = self.nodes[n]['end']
            try:
                ops.append(self.statement(n))
            except OutsideFloor as error:
                line = self.raw.count('\n', 0, self.nodes[n]['start']) + 1
                raise OutsideFloor(f'line {line}, {error}') from error
        self.cover(start, end)
        self.slots = outer
        rest = 'done'
        for op in reversed(ops):
            if isinstance(op, Binding):
                if op.scoped:
                    rest = f'(unwind {op.slot} {rest})'
                rest = f'(scope {op.slot} {series(op.value, rest)})'
            elif isinstance(op, int):
                rest = f'(unwind {op} {rest})'
            else:
                rest = series(op, rest)
        return rest

    def choice(self, a, b):
        self.forks += 1
        require(self.forks <= 5, 'too many alternatives for source replay')
        return f'(fork {a} {b})'

    def conditional(self, i):
        # A scalar comparison can choose either arm. Its memory read cannot
        # disappear even if both arms are empty.
        cond, body = self.one(i, 'cond'), self.one(i, 'body')
        require(len(self.children[i]) in (2, 3) and self.children[i][:2] == [cond, body]
                and self.raw[self.nodes[i]['start']:self.nodes[cond]['start']].strip() == 'if',
                'unsupported conditional')
        left = self.block(body)
        right = self.block(self.one(i, 'else')) if len(self.children[i]) == 3 else 'done'
        condition = ''.join(self.text(cond).split())
        if condition in ('true', 'false'):
            return left if condition == 'true' else right
        m = re.fullmatch(r'(\w+)\[(\d+)\](?:==|!=|[<>]=?)\d+', condition)
        require(m, 'expected a scalar element comparison')
        read = f'(act (.touch {self.find(m[1])} {number(m[2])}))'
        return series(read, self.choice(left, right))

    def switch(self, i):
        tag, body = self.one(i, 'expr'), self.one(i, 'body')
        require(self.children[i] == [tag, body] and self.kind(body) == 'Block'
                and self.raw[self.nodes[i]['start']:self.nodes[tag]['start']].strip() == 'switch',
                'unsupported switch')
        m = re.fullmatch(r'(\w+)\[(\d+)\]', ''.join(self.text(tag).split()))
        require(m, 'expected a scalar buffer element as switch subject')
        read = f'(act (.touch {self.find(m[1])} {number(m[2])}))'
        arms = []
        default = 'done'
        seen_default = False
        for case in self.children[body]:
            require(self.kind(case) == 'Case', 'unsupported switch body')
            node = self.nodes[case]
            labels = node['lists']['types']
            children = self.children[case]
            require(len(children) >= len(labels) and all(
                self.kind(j) == 'Literal' and self.nodes[j]['op'] == 'integer'
                and [self.nodes[j]['start'], self.nodes[j]['end']] == span
                for j, span in zip(children, labels)), 'expected integer cases')
            branch = self.sequence(children[len(labels):], node['roles']['colon'][1], node['end'])
            if labels:
                arms.append(branch)
            else:
                require(not seen_default, 'duplicate default')
                seen_default = True
                default = branch
        for arm in reversed(arms):
            default = self.choice(arm, default)
        return series(read, default)

    def loop(self, i):
        body, expr = self.one(i, 'body'), self.one(i, 'expr')
        children = self.children[i]
        require(len(children) == 3 and children[1:] == [expr, body]
                and self.kind(children[0]) == 'Ident' and self.nodes[expr]['op'] == '..<',
                'expected one half-open range')
        header = self.raw[self.nodes[i]['start']:self.nodes[body]['start']]
        m = re.fullmatch(r'for\s+(\w+)\s+in\s+0\s*\.\.<\s*(?:(\d+)|len\s*\(\s*(\w+)\s*\))\s*',
                         header)
        require(m and self.text(children[0]) == m[1], 'unsupported range expression')
        index = self.name(m[1])
        require(index not in self.slots and index not in self.indices and index not in self.procs,
                'shadowed loop index')
        if m[2]:
            number(m[2])
        else:
            self.find(m[3])  # len only reads the header
        self.indices.add(index)
        code = self.block(body)
        self.indices.remove(index)
        # Check arbitrary indices and every trip count, including zero.
        return f'(loop {code})'

    def statement(self, i):
        kind = self.kind(i)
        raw = self.text(i)
        text = ''.join(raw.split())
        if kind == 'Range':
            return self.loop(i)
        if kind == 'If':
            return self.conditional(i)
        if kind == 'Switch':
            return self.switch(i)
        if kind == 'Block':
            return self.block(i)
        if kind == 'Return':
            if not self.children[i]:
                require(text == 'return', 'unsupported return')
                if not self.active:
                    return 'leave'
                require(self.result is not None, 'missing result')
                return f'(result {self.result})'
            require(self.active and len(self.children[i]) == 1, 'expected one return value')
            value = ''.join(self.text(self.children[i][0]).split())
            require(text == 'return'+value, 'unsupported return expression')
            node = self.children[i][0]
            if self.kind(node) == 'Ident' and value in self.slots and self.result is None:
                return f'(result {self.find(value)})'
            # Explicit returns assign the result before deferred cleanup.
            op = self.value(node, value)
            dst = self.ids if self.result is None else self.result
            return series(op(dst), f'(result {dst})')
        if kind == 'Defer' and (m := re.fullmatch(r'deferdelete\((\w+)\)', text)):
            return self.find(m[1])
        if kind == 'ExpressionStatement' and (m := re.fullmatch(r'delete\((\w+)\)', text)):
            return f'(act (.free {self.find(m[1])}))'
        if self.ownership and kind in ('ExpressionStatement', 'Defer'):
            m = re.fullmatch(r'(\w+)\((\w+)\)', text.removeprefix('defer') if kind == 'Defer' else text)
            require(m and self.contracts.get(m[1]) == 'consume', 'expected a consuming helper')
            slot = self.helper(m[1], self.find(m[2]), release=True)
            return slot if kind == 'Defer' else f'(act (.free {slot}))'
        if kind == 'Assignment':
            require(self.nodes[i]['op'] == '=', 'unsupported assignment operator')
            m = re.fullmatch(r'_=(\w+)\[(\w+)\]', text)
            if not m:
                m = re.fullmatch(r'(\w+)\[(\w+)\]=\d+', text)
                require(not (m and self.ownership and self.active),
                        'ownership replay requires read-only helpers')
            if m:
                if self.find(m[1]) in self.maps:
                    number(m[2])
                    return f'(act (.touch {self.find(m[1])} 0))'
                if m[2] in self.indices:
                    return f'(indexed {self.find(m[1])})'
                return f'(act (.touch {self.find(m[1])} {number(m[2])}))'
        if kind in ('Declaration', 'Assignment'):
            m = re.fullmatch(r'(\w+)(~?:=|~?:>|=)(.+)', text)
            require(m and (m[2] == '=') == (kind == 'Assignment') and len(self.children[i]) == 2,
                    'expected one buffer binding')
            dst, rhs = m[1], m[3]
            require(self.text(self.children[i][0]) == dst, 'expected a local name')
            if rhs == 'make(map[int]int)' and kind == 'Declaration' and not self.active:
                x = self.define(dst)
                self.maps.add(x)
                return Binding(x, f'(act (.make {x} 1))', m[2].startswith('~'))
            require(self.slots.get(rhs) not in self.maps and self.slots.get(dst) not in self.maps,
                    'map replay requires a unique handle')
            op = self.value(self.children[i][1], rhs)
            if kind == 'Assignment':
                return op(self.find(dst))
            x = self.define(dst)
            return Binding(x, op(x), m[2].startswith('~'))
        raise OutsideFloor('unsupported ' + kind)

    def value(self, node, rhs):
        kind = self.kind(node)
        original = self.text(node)
        require(''.join(original.split()) == rhs and not re.search(r'\w\s+\w', original),
                'unsupported expression')
        if kind == 'OrPanic' and (m := re.fullmatch(r'make\(\[\](?:int|u8),(\d+)\)or_panic', rhs)):
            length = number(m[1])
            require(length > 0, 'expected nonempty buffer')
            return lambda dst: f'(act (.make {dst} {length}))'
        if kind == 'Slice' and (m := re.fullmatch(r'(\w+)\[(\d*):(\d*)\]', rhs)):
            y, lo = self.find(m[1]), number(m[2] or '0')
            hi = f'(some {number(m[3])})' if m[3] else 'none'
            return lambda dst: f'(act (.slice {dst} {y} {lo} {hi}))'
        if kind == 'Call' and (m := re.fullmatch(r'(\w+)\((\w+)\)', rhs)):
            return self.helper(m[1], self.find(m[2]))
        require(kind == 'Ident', 'expected a simple buffer expression')
        y = self.find(rhs)
        return lambda dst: f'(act (.copy {dst} {y}))'


class OwnershipSource(Source):
    ownership = True


@dataclass
class Result:
    term: str
    verdict: dict
    digest: str
    expanded: str
    raw: bytes
    emitted: bytes | None = None


def proof_input(raw, verdict):
    candidate = verdict.get('proof_input')
    require(isinstance(candidate, dict) and type(candidate.get('version')) is int
            and candidate['version'] == 1, 'no matching Rust proof input for this file')
    digest = hashlib.sha256(raw).hexdigest()
    require(candidate.get('sha256') == digest, 'source digest mismatch')
    return candidate, digest


def validate(raw, ast, verdict, *, ownership=False):
    """Use only locally reconstructed syntax as Lean input, never compiler text."""
    candidate, digest = proof_input(raw, verdict)
    reader = OwnershipSource if ownership else Source
    expanded = reader(raw, ast, summarize=False).program()
    require(expanded == candidate.get('code'), 'Rust and source operations disagree')
    inputs = candidate.get('decision')
    require(isinstance(inputs, list) and len(inputs) == 4 and all(type(b) is bool for b in inputs),
            'malformed decision inputs')
    start, witness, complete, alternative = inputs
    require(sum((witness, complete, alternative)) <= 1, 'conflicting proof routes')
    outcome = ('undetermined' if not start else 'unsafe' if witness else
               'safe' if complete or alternative else 'undetermined')
    require(verdict['verdict'] == outcome and bool(verdict['trace']) == (outcome == 'unsafe'),
            'proof inputs disagree with project verdict')
    term = expanded if ownership else Source(raw, ast).program()
    return Result(term, verdict, digest, expanded, raw)


@dataclass
class CheckedFn:
    identity: dict
    term: str
    digest: str
    entries: tuple = ()
    raw: bytes | None = None  # absent only for isolated model controls
    records: tuple = ()
    inferred: bool = False
    emitted: bytes | None = None


def validate_function(raw, verdict, identity, term, entries=(), *, inferred=False):
    candidate, digest = proof_input(raw, verdict)
    checked = candidate.get('checked_functions')
    require(isinstance(checked, list), 'missing checked specializations')
    selected = {}
    for ident in [identity, *(entry.identity for entry in entries)]:
        # True is not a byte offset even though Python treats True == 1.
        require(sum(isinstance(item, dict) and type(item.get('start')) is int
                    and type(item.get('end')) is int and item == ident for item in checked) == 1,
                f'missing or ambiguous checked specialization for {ident["name"]} '
                f'{ident.get("types", {})} at {ident["start"]}')
        selected[ident['start']] = ident['end']
    evidence = candidate.get('function_bindings')
    require(isinstance(evidence, list), 'missing source binding evidence')
    records = []
    for start, end in sorted(selected.items()):
        hits = [x for x in evidence if isinstance(x, dict) and x.get('start') == start]
        require(len(hits) == 1 and type(hits[0]['start']) is int,
                'missing or duplicate binding evidence')
        uses = hits[0].get('uses')
        require(isinstance(uses, list) and all(
            isinstance(pair, list) and len(pair) == 2 and
            all(type(n) is int and 0 <= n < len(raw) for n in pair) and start < pair[0] < end
            for pair in uses), 'invalid identifier offsets')
        require(all(a[0] < b[0] for a, b in zip(uses, uses[1:])), 'unordered identifier offsets')
        records.append((start, end, tuple(map(tuple, uses))))
    return CheckedFn(identity, term, digest, entries, raw, tuple(records), inferred)


def extract(exe, raw, *, function=None, types=None, callbacks=None, ownership=False, infer_callbacks=False,
            check_odin=False):
    require(not check_odin or ownership or function, "--check-odin requires --ownership or --fn")
    require(not (function and ownership), 'select either fn or project ownership replay')
    require(function or not (types or callbacks or infer_callbacks), 'type and callback bindings need --fn')
    with tempfile.TemporaryDirectory(prefix='thor-source-') as tmp:
        path = Path(tmp, 'main.thor')
        path.write_bytes(raw)

        def invoke(*args):
            return subprocess.run([exe, *args, str(path)], cwd=tmp,
                                  env=dict(os.environ, THOR_ROOT=str(ROOT), THOR_VET_PROOF="1"),
                                  capture_output=True, text=True, encoding='utf-8', timeout=90)

        parsed = invoke('ast')
        require(parsed.returncode == 0, parsed.stderr)
        ast = json.loads(parsed.stdout)
        # Reject unsupported syntax before vet or any lowering.
        if function is None:
            reader = OwnershipSource if ownership else Source
            reader(raw, ast).program()
        else:
            if __package__:
                from .fn_certificate import Function
            else:
                from fn_certificate import Function
            reader = Function(raw, ast)
            term = reader.normalize(function, types=types, callbacks=callbacks, infer_callbacks=infer_callbacks)
        run = invoke('vet', '--unverified', '--vet=lifetime,leak', '-thread-count:1', '-json-errors')
        require(run.returncode in (0, 3), run.stderr)
        packet = json.loads(run.stderr)
        require(not packet['error_count'], run.stderr)
        require(run.returncode == (3 if packet['memory_safety']['verdict'] == 'unsafe' else 0),
                'inconsistent project verdict and exit code')
        if function is None:
            result = validate(raw, ast, packet['memory_safety'], ownership=ownership)
            if check_odin:
                if __package__:
                    from .odin_certificate import normalize
                else:
                    from odin_certificate import normalize
                emitted = invoke('transpile')
                require(emitted.returncode == 0, emitted.stderr)
                result.emitted = normalize(Path(emitted.stdout.strip()).read_text(encoding='utf-8'))
            return result
        result = validate_function(raw, packet['memory_safety'], reader.identity, term, reader.entries,
                                   inferred=infer_callbacks)
        if check_odin:
            if __package__:
                from .odin_certificate import pure
            else:
                from odin_certificate import pure
            require(len(result.entries) == 1, 'Odin replay requires one checked leaf')
            emitted = invoke('transpile')
            require(emitted.returncode == 0, emitted.stderr)
            result.emitted = pure(Path(emitted.stdout.strip()).read_text(encoding='utf-8'),
                                  function, reader.identity['start'])
        return result


@lru_cache(maxsize=1)
def _test_library(path):
    # Only the tier runner supplies this per-run directory. Recheck the
    # manifest in each process. The parent also checks all sources, included
    # files and artifacts before accepting the run.
    root = Path(path)
    index = json.loads((root/'imports.json').read_bytes())
    if index['root'] != str(ROOT) or index['lean'] != shutil.which('lean'):
        raise ValueError('wrong Lean test library')
    return root, index['modules']


@lru_cache(maxsize=1024)
def _verified_digest(path, identity):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _expose(library, name, destination, visible):
    root, modules = library
    row = modules.get(name)
    if row is None or not set(row['imports']) <= visible:
        return False
    obj = root/(name+'.olean')
    for path, key in ((obj, 'object'), (ROOT/'proofs'/(name+'.lean'), 'source')):
        st = path.stat()
        identity = (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
        if path.is_symlink() or _verified_digest(path, identity) != row[key]:
            raise ValueError(f'changed Lean test input: {path.name}')
    # Preserve the exact import visibility of this invocation. In particular
    # a missing import must still fail even though other tests need it.
    try:
        destination.symlink_to(obj)
    except OSError:
        shutil.copyfile(obj, destination)
    return True


replay_worker = ContextVar("replay_worker", default=None)


@contextmanager
def kernel(models):
    with tempfile.TemporaryDirectory(prefix='thor-lean-') as tmp:
        shared = os.environ.get('THOR_TEST_LEAN_IMPORTS')
        library = _test_library(shared) if shared else None
        built = set()
        worker = replay_worker.get() if library else None

        def lean(*args):
            nonlocal worker
            # Some helper replays request extra imports lazily. Only reuse
            # the exact library build form. Always run custom files, mutation
            # probes and the actual replay with the real kernel.
            if library and len(args) == 3 and args[0] == '-o':
                name = Path(args[2]).stem
                dest = Path(tmp, name+'.olean')
                if (args[2] == f'proofs/{name}.lean' and Path(args[1]) == dest and
                        not dest.exists() and _expose(library, name, dest, built)):
                    built.add(name)
                    return ''
            if library and '-o' in args and Path(args[args.index('-o')+1]).is_symlink():
                raise ValueError('refusing to overwrite a shared Lean import')
            # Only fresh, generated scripts with a tier-managed import
            # directory may use the warm frontend. A custom import build
            # permanently returns this session to separate CLI invocations.
            if worker is not None:
                if (args == (str(Path(tmp, 'Replay.lean')),) and Path(args[0]).is_file()
                        and tmp == tmp.strip()
                        and '\n' not in tmp and '\r' not in tmp
                        and all(p.name == 'Replay.lean' or
                                (p.suffix == '.olean' and p.stem in built and p.is_symlink()
                                 and p.readlink() == library[0]/p.name) for p in Path(tmp).iterdir())):
                    if worker.eligible(tmp):
                        reply = worker.check(tmp)
                        if reply is not None:
                            return reply
                else:
                    worker.release(tmp)
                    worker = None
            run = subprocess.run(['lean', '-DwarningAsError=true', *args], cwd=ROOT,
                                 env=dict(os.environ, LEAN_PATH=tmp), text=True,
                                 stdout=subprocess.PIPE, timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout)
            return run.stdout

        # Historical assignment, package and call replay lists start at
        # ThorInput. They now share the packet scanner and token definitions.
        for model in models:
            deps = ('ThorTokens', 'ThorFrontAlphabet', 'ThorFrontLex') if model == 'ThorInput' else ()
            for name in (*deps, model):
                if name in built:
                    continue
                lean('-o', str(Path(tmp, name+'.olean')), f'proofs/{name}.lean')
                built.add(name)
        try:
            yield lean, Path(tmp, 'Replay.lean')
        finally:
            if worker is not None:
                worker.release(tmp)


BUFFERS = ('VetAccess', 'VetSource')
OWNERSHIP = (*BUFFERS, 'VetOwnership', 'VetGenerations', 'VetFlow', 'VetProcedure',
             'VetVerdict', 'VetReplay', 'ThorSource', 'OdinReplay')
FUNCTIONS = (*OWNERSHIP, 'VetStorage', 'VetFn', 'VetFloor', 'VetCall', 'VetScope', 'VetCompose',
             'ThorBindings', 'ThorTypes', 'ThorRepeat', 'ThorEffects')


def source_bytes(case, i):
    """The kernel receives the whole file, not just its digest or parsed spans."""
    require(hashlib.sha256(case.raw).hexdigest() == case.digest, 'source bytes changed after extraction')
    return f'-- SHA256 {case.digest}\ndef raw{i} : List Nat := {list(case.raw)}\n'


def translation(i, program):
    # Kernel decision of structural equality. No native evaluation, decision bit, or
    # Python-generated proof of equality is accepted as evidence.
    return f'theorem translation{i} : ThorSource.translate raw{i} = some {program} := by decide +kernel\n'


def prove_ownership(cases):
    """One closed program per digest. #eval only selects claims for kernel reduction."""
    source = 'import OdinReplay\nopen VetReplay VetReplay.Program\n'
    evaluations = []
    claims = []
    for i, case in enumerate(cases):
        bits = case.verdict['proof_input']['decision']
        args = ' '.join('true' if b else 'false' for b in bits)
        bindings = ' '.join(f'({name} := {v})' for name, v in zip(
            ('startup', 'witness', 'complete', 'alternate'), args.split()))
        source += source_bytes(case, i) + f'def p{i} : Program := {case.expanded}\n'
        check = f'accept p{i} {args}'
        preserved = ''
        if case.emitted is not None:
            source += f'def out{i} : List Nat := {list(case.emitted)}\n'
            check += f' && OdinReplay.agrees p{i} out{i}'
            preserved = (f'theorem preserved{i} : OdinReplay.Preserved raw{i} out{i} := '
                         f'OdinReplay.preservation translation{i} ownership{i} (by decide +kernel)\n')
        evaluations.append(f'#eval {check}\n')
        claims.append(f'theorem ownership{i} : Guarantee p{i} :=\n'
                      f'  (verified p{i} {bindings} (by decide +kernel)).2.2.2\n'
                      f'theorem checkedSource{i} : ThorSource.Checked raw{i} := '
                      f'ThorSource.from_source translation{i} ownership{i}\n' + preserved)
    with kernel(OWNERSHIP) as (lean, script):
        script.write_text(source + ''.join(evaluations), encoding='utf-8')
        answers = lean(str(script)).splitlines()
        if len(answers) != len(cases) or set(answers) - {'true', 'false'}:
            raise RuntimeError('unexpected ownership replay results')
        source += ''.join(translation(i, f'p{i}') for i in range(len(cases)))
        source += ''.join(claim for claim, a in zip(claims, answers) if a == 'true')
        script.write_text(source, encoding='utf-8')
        lean(str(script))
        return source, [a == 'true' for a in answers]


def prove_functions(cases):
    """Replay every positive result as a theorem for arbitrary callers."""
    with kernel(FUNCTIONS) as (lean, script):
        source = 'import ThorEffects\nopen VetFn\n'
        checks = []
        for i, c in enumerate(cases):
            ident = c.identity
            source += f"-- SHA256 {c.digest} fn {ident['name']} [{ident['start']}, {ident['end']})\n"
            if c.entries:
                names = []
                for j, entry in enumerate(c.entries):
                    name = f'item{i}_{j}'
                    names.append(name)
                    source += (f'-- {entry.identity["name"]}\n'
                               f'def {name} : Entry := ⟨{entry.key}, {entry.term}⟩\n')
                source += f'def graph{i} : List Entry := [{", ".join(names)}]\n'
                check = f'admitGraph 4096 graph{i}'
                if c.raw is not None:
                    source += source_bytes(c, i)
                    edges = ', '.join(f'⟨{a}, {b}, {list(uses)}⟩' for a,b,uses in c.records)
                    source += f'def refs{i} : List ThorBindings.Record := [{edges}]\n'
                    check += (f' && ThorBindings.checks raw{i} graph{i} refs{i}'
                              f' && ThorEffects.checks raw{i} graph{i} refs{i}')
                    if c.emitted is not None:
                        require(len(c.entries) == 1, 'expected one leaf')
                        source += f'def out{i} : List Nat := {list(c.emitted)}\n'
                        check += (f' && decide (ThorEffects.lowered out{i} item{i}_0.key = '
                                  f'some item{i}_0.body)')
                    if c.inferred:
                        check += f' && ThorTypes.infer raw{i} graph{i} == some true'
                checks.append(f'#eval {check}\n')
            else:
                # Isolated model controls can be tested without a Rust witness.
                source += f'def paths{i} : Routes := {c.term}\n'
                checks.append(f'#eval admitBody 4096 (normalize paths{i})\n')
        script.write_text(source+''.join(checks), encoding='utf-8')
        results = lean(str(script)).splitlines()
        if len(results) != len(cases) or set(results) - {'true', 'false'}:
            raise RuntimeError('unexpected fn replay results')
        for i, ok in enumerate(results):
            if ok == 'true' and cases[i].entries:
                source += (f'theorem verified{i} : Verified graph{i} := '
                           f'((graph_floor 4096 graph{i}).mp (by decide +kernel)).2.2\n'
                           f'theorem root{i} : ∀ c : Caller, item{i}_0.body.Pre c := '
                           f'(member_safe verified{i} (List.mem_cons_self ..)).1.2\n')
                if cases[i].raw is not None:
                    if cases[i].emitted is not None:
                        source += (f'theorem promoted{i} : ∃ r, ThorEffects.lowered out{i} item{i}_0.key '
                                   f'= some r ∧ ∀ c : Caller, r.Pre c := '
                                   f'ThorEffects.promoted_leaf (e := item{i}_0) verified{i} (by decide +kernel)\n')
                    if cases[i].inferred:
                        source += (f'theorem targets{i} : ThorTypes.infer raw{i} graph{i} = some true := '
                                   'by decide +kernel\n')
                    source += (f'theorem resolved{i} : ThorBindings.Resolved raw{i} graph{i} refs{i} := '
                               f'ThorBindings.complete (by decide +kernel)\n'
                               f'theorem effects{i} : ThorEffects.checks raw{i} graph{i} refs{i} = true := '
                               f'by decide +kernel\n'
                               f'theorem fromFn{i} (e : Entry) (h : e ∈ graph{i}) : '
                               f'∃ r, ThorEffects.readEntry raw{i} graph{i} refs{i} e.key = some r ∧ '
                               f'∀ c : Caller, r.Pre c := ThorEffects.replay effects{i} verified{i} e h\n'
                               f'theorem repeated{i} (e : Entry) (h : e ∈ graph{i}) (r : Routes) '
                               f'(steps : ThorRepeat.Unroll e.body r) (c : Caller) : r.Pre c := '
                               f'ThorRepeat.all_depths verified{i} e h r steps c\n')
            elif ok == 'true':
                source += (f'theorem verified{i} : ∀ c : Caller, paths{i}.Pre c := '
                           '((scoped_floor 4096 _).mp (by decide +kernel)).2\n')
        script.write_text(source, encoding='utf-8')
        lean(str(script))
        return source, [x == 'true' for x in results]


def prove(cases):
    """Check both representations, then replay each positive claim."""
    with kernel(OWNERSHIP) as (lean, script):
        if not cases:
            return '', []
        # Keep constructors from the two languages out of the same scope.
        # Overloaded nested scopes otherwise trigger exponential elaboration.
        source = 'import ThorSource\n'
        summaries = []
        for i, c in enumerate(cases):
            source += source_bytes(c, i)
            source += (f'def program{i} : VetReplay.Program := open VetReplay.Program in {c.expanded}\n'
                       f'def p{i} : VetSource.Code := VetReplay.bounds program{i}\n')
            if c.term != c.expanded:
                summaries.append(f'def summary{i} : Code := {c.term}\n')
        source += 'open VetSource\n' + ''.join(summaries)
        script.write_text(source + ''.join(f'#eval safe p{i}\n#eval clean p{i}\n'
                                            for i in range(len(cases))), encoding='utf-8')
        answers = lean(str(script)).splitlines()
        if len(answers) != 2 * len(cases) or set(answers) - {'true', 'false'}:
            raise RuntimeError('unexpected Lean results')
        checks = [(a == 'true', b == 'true') for a, b in zip(answers[::2], answers[1::2])]
        for i, (access, cleanup) in enumerate(checks):
            source += translation(i, f'program{i}')
            if access:
                source += f'theorem safe{i} : p{i}.Pre {{}} (fun _ _ => True) := safe_of_check _ (by decide +kernel)\n'
                source += f'theorem sourceSafe{i} : ThorSource.AccessSafe raw{i} := ⟨_,translation{i},safe{i}⟩\n'
            if cleanup:
                source += f'theorem clean{i} : p{i}.Pre {{}} (fun t _ => NoLeak t) := clean_of_check _ (by decide +kernel)\n'
                source += f'theorem sourceClean{i} : ThorSource.Clean raw{i} := ⟨_,translation{i},clean{i}⟩\n'
            if cases[i].expanded != cases[i].term:
                source += f'example : safe p{i} = safe summary{i} := by decide +kernel\n'
                source += f'example : clean p{i} = clean summary{i} := by decide +kernel\n'
        script.write_text(source, encoding='utf-8')
        lean(str(script))
        return source, checks


def bindings(items, multiple=False):
    result = {}
    for item in items:
        pair = item.split('=')
        require(len(pair) == 2 and all(pair), 'expected NAME=VALUE')
        key, value = pair
        if multiple:
            result.setdefault(key, []).append(value)
        else:
            require(key not in result, 'duplicate type assignment')
            result[key] = value
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    binary = 'thor-rust.exe' if os.name == 'nt' else 'thor-rust'
    parser.add_argument('--compiler', type=Path, default=ROOT/'rust/target/release'/binary)
    parser.add_argument('--check-odin', action='store_true', help='also validate emitted Odin for --ownership or a supported --fn leaf')
    parser.add_argument('--require-clean', action='store_true', help='also require normal-exit cleanup')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--fn', metavar='NAME', help='check a pure fn and its callees for all valid inputs')
    mode.add_argument('--ownership', action='store_true',
                      help='require a safe verdict, checked ownership, extents and normal-exit cleanup')
    parser.add_argument('--type', action='append', default=[], metavar='T=int',
                        help='select a checked generic substitution, repeat for each type parameter')
    parser.add_argument('--infer-callbacks', action='store_true', help='derive all direct callback arguments from the file')
    parser.add_argument('--callback', action='append', default=[], metavar='PARAM=TARGET',
                        help='restrict an input callback to this target, repeat for every alternative')
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--certificate', type=Path)
    output.add_argument('--verify', type=Path, help='compare an existing certificate with fresh kernel-checked output')
    opts = parser.parse_args()
    try:
        case = extract(opts.compiler.resolve(strict=True), opts.source.read_bytes(), function=opts.fn,
                       types=bindings(opts.type), callbacks=bindings(opts.callback, multiple=True),
                       ownership=opts.ownership, infer_callbacks=opts.infer_callbacks, check_odin=opts.check_odin)
        if opts.ownership:
            source, answers = prove_ownership([case])
            print('Vet', case.verdict['verdict'])
            if opts.check_odin:
                print('Odin ownership replay', 'passed' if answers[0] else 'inconclusive')
            print('Lean ownership, access and cleanup proof', 'passed' if answers[0] else 'inconclusive')
            if not answers[0]:
                raise SystemExit(1)
        elif opts.fn is not None:
            source, answers = prove_functions([case])
            if opts.callback:
                print('Conditional on callback targets:', ', '.join(opts.callback))
            print('Lean fn access and ownership proof', 'passed' if answers[0] else 'inconclusive')
            if not answers[0]:
                raise SystemExit(1)
        else:
            source, answers = prove([case])
            access, cleanup = answers[0]
            print('Vet', case.verdict['verdict'])
            if opts.check_odin:
                print('Odin ownership replay', 'passed' if answers[0] else 'inconclusive')
            print('Lean access proof', 'passed' if access else 'inconclusive')
            print('Lean normal-exit cleanup proof', 'passed' if cleanup else 'inconclusive')
            if not access or case.verdict['verdict'] != 'safe' or (opts.require_clean and not cleanup):
                raise SystemExit(1)
        if opts.verify:
            require(opts.verify.read_text(encoding='utf-8') == source, 'certificate differs from fresh replay')
            print('Certificate matches source and kernel replay')
        if opts.certificate:
            with opts.certificate.open('x', encoding='utf-8') as f:
                f.write(source)
    except (OutsideFloor, OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    import sys
    # The sibling fn adapter must use this same OutsideFloor class.
    sys.modules.setdefault('check_vet_source', sys.modules[__name__])
    main()
