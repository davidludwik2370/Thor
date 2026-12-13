"""Replay an ordinary-buffer Thor source file through vet and Lean.

Only fixed constructors and bounded decimal numerals reach Lean. Source
identifiers become slots. The input to the theorem is the printed Code term.
"""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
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

    def __init__(self, raw, packet):
        require(raw.isascii(), 'expected ASCII source')
        self.raw = raw.decode('ascii')
        require(not re.search(r'[#@"\x00]', self.raw), 'unsupported directive or literal')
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
        self.ids = 0
        self.procs = {}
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

    def program(self):
        require(self.kind(0) == 'File', 'expected file')
        items = self.children[0]
        require(items and re.fullmatch(r'\s*package\s+main[;\s]*',
                self.raw[:self.nodes[items[0]]['start']]), 'expected package main')
        end = self.nodes[items[0]]['start']
        for i in items:
            self.cover(end, self.nodes[i]['start'])
            require(self.kind(i) == 'Declaration' and len(self.children[i]) == 2,
                    'only procedures may appear at file scope')
            name, p = self.children[i]
            require(self.kind(p) == 'Procedure' and self.kind(name) == 'Ident', 'expected procedure')
            body = self.one(p, 'body')
            header = ''.join(self.raw[self.nodes[i]['start']:self.nodes[body]['start']].split())
            label = self.text(name)
            require(label not in self.procs, 'duplicate procedure')
            if label == 'main':
                require(header == 'main::proc()', 'expected plain main procedure')
                self.procs[label] = (body, None, None)
            else:
                self.name(label)
                m = re.fullmatch(r'\w+::proc\((\w+):\[\](?:int|u8)\)->'
                                 r'(?:\[\](?:int|u8)|\((\w+):\[\](?:int|u8)\))', header)
                require(m, 'expected helper with one slice input and one slice result')
                self.procs[label] = (body, self.name(m[1]), self.name(m[2]) if m[2] else None)
            self.cover(self.nodes[body]['end'], self.nodes[i]['end'])
            end = self.nodes[i]['end']
        self.cover(self.nodes[items[-1]]['end'], len(self.raw))
        require('main' in self.procs, 'missing main')
        return self.block(self.procs['main'][0])

    def helper(self, name, arg):
        self.calls += 1
        require(name in self.procs and name != 'main' and name not in self.active
                and name not in self.slots and self.calls <= 16, 'expected a direct nonrecursive call')
        body, param, named = self.procs[name]
        caller = self.slots, self.ids, self.result, self.indices
        self.slots, self.ids, self.indices = {}, 0, set()
        self.define(param)
        self.result = self.define(named) if named else None
        self.active.append(name)
        code = self.block(body)
        self.active.pop()
        self.slots, self.ids, self.result, self.indices = caller
        # This is exactly VetSource.projecting. The generic proof lets us
        # use the relative slice summary without replaying the callee.
        projection = re.fullmatch(r'\(seq \(act \(\.slice 1 0 (\d+) (none|\(some \d+\))\)\)'
                                  r' \(result 1\)\)', code)
        if projection:
            return lambda dst: f'(borrow {dst} {arg} {projection[1]} {projection[2]})'
        allocation = re.fullmatch(r'\(seq \(act \(\.make 1 (\d+)\)\) \(result 1\)\)', code)
        if allocation:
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
        if kind == 'Assignment':
            require(self.nodes[i]['op'] == '=', 'unsupported assignment operator')
            m = re.fullmatch(r'_=(\w+)\[(\w+)\]', text)
            if not m:
                m = re.fullmatch(r'(\w+)\[(\w+)\]=\d+', text)
            if m:
                if m[2] in self.indices:
                    return f'(indexed {self.find(m[1])})'
                return f'(act (.touch {self.find(m[1])} {number(m[2])}))'
        if kind in ('Declaration', 'Assignment'):
            m = re.fullmatch(r'(\w+)(~?:=|~?:>|=)(.+)', text)
            require(m and (m[2] == '=') == (kind == 'Assignment') and len(self.children[i]) == 2,
                    'expected one buffer binding')
            dst, rhs = m[1], m[3]
            require(self.text(self.children[i][0]) == dst, 'expected a local name')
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


@dataclass
class Result:
    term: str
    verdict: dict
    digest: str


def extract(exe, raw):
    with tempfile.TemporaryDirectory(prefix='thor-source-') as tmp:
        path = Path(tmp, 'main.thor')
        path.write_bytes(raw)

        def invoke(*args):
            return subprocess.run([exe, *args, str(path)], cwd=tmp, env=dict(os.environ, THOR_ROOT=str(ROOT)),
                                  capture_output=True, text=True, encoding='utf-8', timeout=90)

        parsed = invoke('ast')
        require(parsed.returncode == 0, parsed.stderr)
        term = Source(raw, json.loads(parsed.stdout)).program()
        run = invoke('vet', '--unverified', '--vet=lifetime,leak', '-thread-count:1', '-json-errors')
        require(run.returncode in (0, 3), run.stderr)
        packet = json.loads(run.stderr)
        require(not packet['error_count'], run.stderr)
        require(run.returncode == (3 if packet['memory_safety']['verdict'] == 'unsafe' else 0),
                'inconsistent project verdict and exit code')
        return Result(term, packet['memory_safety'], hashlib.sha256(raw).hexdigest())


def prove(cases):
    """Check the two models, then have the kernel replay each positive claim."""
    with tempfile.TemporaryDirectory(prefix='thor-lean-') as tmp:
        def lean(*args):
            run = subprocess.run(['lean', '-DwarningAsError=true', *args], cwd=ROOT,
                                 env=dict(os.environ, LEAN_PATH=tmp), text=True,
                                 stdout=subprocess.PIPE, timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout)
            return run.stdout

        for name in ('VetAccess', 'VetSource'):
            lean('-o', str(Path(tmp, name+'.olean')), f'proofs/{name}.lean')
        if not cases:
            return '', []
        source = 'import VetSource\nopen VetSource\n'
        for i, c in enumerate(cases):
            source += f'-- SHA256 {c.digest}\ndef p{i} : Code := {c.term}\n'
        script = Path(tmp, 'Replay.lean')
        script.write_text(source + ''.join(f'#eval safe p{i}\n#eval clean p{i}\n'
                                            for i in range(len(cases))), encoding='utf-8')
        answers = lean(str(script)).splitlines()
        if len(answers) != 2 * len(cases) or set(answers) - {'true', 'false'}:
            raise RuntimeError('unexpected Lean results')
        checks = [(a == 'true', b == 'true') for a, b in zip(answers[::2], answers[1::2])]
        for i, (access, cleanup) in enumerate(checks):
            if access:
                source += f'theorem safe{i} : p{i}.Pre {{}} (fun _ _ => True) := safe_of_check _ (by decide +kernel)\n'
            if cleanup:
                source += f'theorem clean{i} : p{i}.Pre {{}} (fun t _ => NoLeak t) := clean_of_check _ (by decide +kernel)\n'
        script.write_text(source, encoding='utf-8')
        lean(str(script))
        return source, checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    binary = 'thor-rust.exe' if os.name == 'nt' else 'thor-rust'
    parser.add_argument('--compiler', type=Path, default=ROOT/'rust/target/release'/binary)
    parser.add_argument('--require-clean', action='store_true', help='also require normal-exit cleanup')
    parser.add_argument('--certificate', type=Path)
    opts = parser.parse_args()
    try:
        case = extract(opts.compiler.resolve(strict=True), opts.source.read_bytes())
        source, answers = prove([case])
        access, cleanup = answers[0]
        print('Vet', case.verdict['verdict'])
        print('Lean access proof', 'passed' if access else 'inconclusive')
        print('Lean normal-exit cleanup proof', 'passed' if cleanup else 'inconclusive')
        if not access or case.verdict['verdict'] != 'safe' or (opts.require_clean and not cleanup):
            raise SystemExit(1)
        if opts.certificate:
            with opts.certificate.open('x', encoding='utf-8') as f:
                f.write(source)
    except (OutsideFloor, OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    main()
