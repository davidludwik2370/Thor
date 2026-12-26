"""8.13C1.5. File entry, nested comments and diagnostics from the shipped Odin frontend."""
from contextlib import ExitStack
from itertools import product
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest

from tests.test_translation_frontend import base, modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel

PROBE = r'''
package main
import tok "front:tokenizer"
import parser "front:parser"
import "core:os"
import "core:fmt"
import "core:strings"

main :: proc() {
    data, err := os.read_entire_file(os.args[1], context.allocator)
    if err != nil { panic("read failed") }
    defer delete(data)
    for raw in strings.split(string(data), "\x00") {
        lexer: tok.Tokenizer
        tok.init(&lexer, raw, "probe", nil)
        lexer.thor = strings.has_prefix(os.args[2], "thor")
        if !strings.has_suffix(os.args[2], "-raw") {
            lexer.flags = {.Insert_Semicolon}
        }
        for {
            t := tok.scan(&lexer)
            if t.kind == .EOF { break }
            end := parser.end_pos(t)
            fmt.print(t.pos.offset, t.pos.line, t.pos.column, end.offset, end.line, end.column,
                      int(t.kind == .Semicolon), int(t.kind == .Comment))
            for b in transmute([]u8)t.text { fmt.printf(" %d", b) }
            fmt.println()
            if os.args[2] == "first" { break }
        }
        fmt.println("end", lexer.error_count)
    }
}
'''


def location(raw, offset):
    return offset, raw.count(b'\n', 0, offset)+1, offset-raw.rfind(b'\n', 0, offset)


def comment_end(raw):
    # Independent stack evaluator. An opener and closer cannot share a byte.
    stack = [0]
    i = 2
    while i < len(raw):
        pair = raw[i:i+2]
        if pair == b'/*':
            stack.append(i)
        elif pair == b'*/':
            stack.pop()
            if not stack:
                return i+2, 0
        else:
            i += 1
            continue
        i += 2
    return len(raw), 1


def tokens(rows):
    return '['+','.join(f'⟨{[59] if semi else text},{start}⟩'
                        for start, _, _, _, _, _, semi, comment, *text in rows if not comment)+']'


class Scanner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        cls.audit = stack.enter_context(kernel(tuple(modules('ThorC1ScanBoundary'))))
        src = cls.root/'probe.odin'
        src.write_text(PROBE, encoding='utf8')
        cls.binaries = []
        for i, flags in enumerate(MODES):
            suffix = str(i)+('.exe' if os.name == 'nt' else '')
            probe, parser = cls.root/('scan'+suffix), cls.root/('parse'+suffix)
            for output, args in [(probe, [src, '-file', '-collection:front='+str(base.ROOT/'frontend')]),
                                 (parser, [base.ROOT/'frontend'])]:
                subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'build', *args, *flags,
                                '-custom-attribute:synchronizes', '-out:'+str(output)], check=True, timeout=180)
            cls.binaries.append((probe, parser))

    def scan(self, binary, raws, mode='thor'):
        src = self.root/'input'
        src.write_bytes(b'\0'.join(raws))
        result = subprocess.check_output([binary, src, mode], text=True, timeout=90)
        groups, lines = [], []
        for line in result.splitlines():
            if line.startswith('end '):
                groups.append((lines, int(line.split()[1])))
                lines = []
            else:
                lines.append(list(map(int, line.split())))
        self.assertEqual(len(groups), len(raws))
        self.assertEqual(lines, [])
        return groups

    def packets(self, binary, raws, odin=False, target=False, testing=False):
        args = b'case.odin\0--package\0--odin' if odin else b'case.thor\0--package'
        if target:
            args += b'\0--target-os=darwin\0--target-arch=arm64'
        if testing:
            args += b'\0--test'
        frames = b''.join(struct.pack('<QQ', len(args), len(src))+args+src for src in raws)
        reply = subprocess.check_output([binary, '--worker-v1'], input=frames, timeout=90)
        packets = []
        i = 0
        for raw in raws:
            n, failed = struct.unpack_from('<QQ', reply, i)
            i += 16
            packet = json.loads(reply[i:i+n])
            self.assertEqual(failed, int(bool(packet.get('errors'))), raw)
            packets.append(packet)
            i += n
        self.assertEqual(i, len(reply))
        return packets

    def verify(self, checks):
        lean, script = self.audit
        src = (base.ROOT/'tests/translation_c1_scanner.lean').read_text(encoding='utf8')
        script.write_text(src+'\n'+'\n'.join(checks)+'\n', encoding='utf8')
        result = lean(str(script))
        self.assertNotIn('sorryAx', result)
        self.assertIn('[propext, Classical.choice, Quot.sound]', result)

    def test_leading_bytes_and_dialect(self):
        checks = set()
        cases = [p+b'package main\nmain :: proc() {}\n' for p in (
            b'', b'\xef\xbb\xbf', b'#! /usr/bin/env thor\n', b'\xef\xbb\xbf#! thor\r\n',
            b'// hi\r\n', '/* 🐦 /*/ */ π */\n'.encode(), b'/* /*/ */ */',
            b'\xef\xbb\xbf/* abc */', b'// a\n/* b */\n')]
        for probe, parser in self.binaries:
            packets = self.packets(parser, cases)
            rows = self.scan(probe, cases)
            for raw, pkt, (stream, count) in zip(cases, packets, rows):
                self.assertEqual(count, 0)
                self.assertTrue(pkt.get('nodes'), (raw, pkt))
                self.assertEqual(next(r[0] for r in stream if not r[7]), raw.index(b'package'))
                checks.add(f'#guard ThorC1ScanBoundary.leading {list(raw)} == some {tokens(stream)}')
                checks.add(f'#guard (ThorC1ScanBoundary.packet {list(raw)}).isSome')
            for mode in ('thor','odin'):
                (row, count), (longer, n) = self.scan(probe, [b'++\n', b'left ++\nright\n'], mode)
                self.assertEqual((count, n), (0, 0))
                self.assertEqual([r[0] for r in row], [0] if mode == 'thor' else [0, 2])
                self.assertEqual([r[0] for r in longer], [0, 5, 8, 13] if mode == 'thor' else [0, 5, 7, 8, 13])
                checks.add('#guard ThorC1ScanBoundary.pair source ThorC15Scan.source '
                           f'{str(mode == "thor").lower()} false 0 == some {tokens(row)}')
        self.verify(sorted(checks))

    def test_mode_and_trivia_projection(self):
        # Compare the unmodified physical bytes. Explicit semicolons survive
        # disabling insertion. Whitespace inside a comment never terminates a line.
        cases = [b'++', b'++\n', b'++ \n', b'++ ;\n', b'++ /* \\ */', b'++ /* x\ny */b',
                 b'x ++ // trailing\r\nnext', b'a ++\r\nb', b'a ++ ++\n', b'++++\n',
                 b'x ++ \\\n y', b'a --\nb', b'a ---\n', b'a **= b\n', b'a **== b\n',
                 b'a ++ /* a /* x */ b */ \nnext', b'a ++ /* \n */ y', b'a; b;\n',
                 'π ++// α\rβ\r\r\nπ'.encode(), b'++// tail', b'++ /**/\n++ /*\n*/']
        checks = set()
        for scanner, _ in self.binaries:
            for thor, insert in product((False, True), repeat=2):
                mode = ('thor' if thor else 'odin') + ('' if insert else '-raw')
                for raw, (stream, n) in zip(cases, self.scan(scanner, cases, mode)):
                    self.assertEqual(n, 0, (raw, mode))
                    spans = [(r[0], r[3]) for r in stream if r[7]]
                    opts = f'{str(thor).lower()} {str(insert).lower()}'
                    checks.add(f'#guard (window {list(raw)} {opts}).any fun out => '
                               f'out.tokens == {tokens(stream)} && out.comments == {spans} && '
                               f'out.final == ⟨⟨{len(raw)},{raw.count(bytes([10]))+1},{raw.rfind(bytes([10]))+1}⟩,false⟩')
        self.verify(sorted(checks))

    def test_headers_and_physical_offsets(self):
        cases = [pre + b'package main\nmain :: proc() {}\n' for pre in (
            b'', b'\xef\xbb\xbf', b'#! test\r\n', b'#! first\n#! second\n', b' // abc\r\r\n',
            b'// a\rb\n', b'#!a\rb\r\n', b'#! run\n\n', b'\xef\xbb\xbf // one\n// two\n',
            b'\xef\xbb\xbf#! run\r\n#+build darwin\n', b'// docs\n#+build darwin\n',
            b'#! run\n#+build linux\n', b'#! x\n#+build darwin\n// before\n')]
        checks = set()
        for _, parser in self.binaries:
            for raw, packet in zip(cases, self.packets(parser, cases, target=True)):
                view = f'(view (demoEntry {list(raw)}))'
                if packet.get('excluded'):
                    self.assertIn(b'#+build linux', raw)
                    checks.add(f'#guard {view}.any fun v => !v.tags.active && v.pieces.isNone')
                    continue
                self.assertNotIn(b'#+build linux', raw)
                self.assertFalse(packet['diagnostics'], raw)
                spans = [tuple(pair) for pair in packet['comments']]
                nodes = [(r['start'], r['end']) for r in packet['nodes']]
                checks.add(f'#guard {view}.any fun v => v.tags.active && v.positions == some {spans} && '
                           f'(v.tree.bind Prod.snd).any fun p => p.input.raw.map (·.span) == {nodes}')
        self.verify(sorted(checks))

    def test_interleaved_selection_events(self):
        # Same byte count, same first tag. Only the second tag controls
        # inclusion. The legacy FileTags summary cannot distinguish them.
        headers = [b'#+build darwin\n// second\n#+'+tag+b'\n' for tag in [b'lazy', b'test']]
        headers.extend([
            b'/* pre */\n#+build darwin\n', b'/* pre */\n#+build linux\n',
            b'#+build darwin\n\n#+build arm64\n', b'#+build darwin\n\n#+build linux\n',
            b'#+build linux // why\n', b'#+build darwin // why\n',
            b'#+build darwin /* why */\n', b'#+build darwin /* why */\n#+test\n',
            b'\xef\xbb\xbf#! env\r\n#+build darwin\r\n// tag\r\n#+lazy\r\n',
            b'// #+test\n/* #+ignore */\n', b'#+lazy\n/* pre /* nested */ */\n#+test\n',
            b'/* pre */#+build darwin\n// tail\n', b'#+build darwin\n#+private file\n',
            b'#+test\n// still target dependent\n#+build linux\n',
            b'#+lazy\n// #+test\n#+lazy\n',
        ])
        cases = [p+b'package main\nmain :: proc() {}\n' for p in headers]
        self.assertEqual(len(cases[0]), len(cases[1]))
        checks = set()
        for (_, parser), testing in product(self.binaries, (False, True)):
            expected = [True, testing, True, False, True, False, False, True, True, testing,
                        True, True, testing, True, True, False, True]
            packets = self.packets(parser, cases, target=True, testing=testing)
            self.assertEqual([not p['excluded'] for p in packets], expected)
            for raw, packet in zip(cases, packets):
                result = f'(Prologue.read Prologue.target {str(testing).lower()} {list(raw)})'
                if packet['excluded']:
                    self.assertEqual(packet['nodes'], [])
                    checks.add(f'#guard {result}.any fun r => !r.2.active')
                    continue
                self.assertEqual(packet['test_mode'], testing)
                self.assertFalse(packet['diagnostics'], raw)
                spans = [tuple(x) for x in packet['comments']]
                lines = [list(x.encode()) for x in packet['file_tags']]
                if raw == cases[-1]:
                    self.assertEqual(packet['file_tags'], ['#+lazy', '#+lazy'])
                    checks.add(f'#guard {result}.any fun r => '
                               f'(r.1.tags.map (·.pos)) == [0,{raw.rindex(b"#+lazy")}]')
                checks.add(f'#guard {result}.any fun r => r.2.active && '
                           f'r.1.packageAt == {raw.index(b"package main")} && '
                           f'r.1.comments == {spans} && r.2.lines == {lines}')
        self.verify(sorted(checks))

    def test_nested_delimiters(self):
        cases = [b'/*'+bytes(seq)+b'*/x' for n in range(8) for seq in product(b'*/a', repeat=n)]
        cases += [b'/*'*depth+'\nλ🚀'.encode()+b'*/'*closes+b'x'
                  for depth in (1, 3, 33, 128) for closes in (depth, depth-1)]
        for probe, _ in self.binaries:
            groups = self.scan(probe, cases, 'first')
            for raw, (rows, count) in zip(cases, groups):
                end, errors = comment_end(raw)
                self.assertEqual(len(rows), 1)
                self.assertEqual((count, rows[0][7], bytes(rows[0][8:])), (errors, 1, raw[:end]), raw)
                self.assertEqual(tuple(rows[0][3:6]), location(raw, end), raw)

    def test_nested_in_both_dialects(self):
        cases = [b'package main\n'+body+b'\nmain :: proc() {}\n'
                 for body in [b'/* /*/ */', b'/* /*/ */ */', b'/*a/*/x*/y*/']]
        for _, parser in self.binaries:
            for odin in (False, True):
                bad, good, other = self.packets(parser, cases, odin)
                self.assertEqual([e['msgs'] for e in bad['errors']], [['comment not terminated']])
                self.assertTrue(good['nodes'])
                self.assertTrue(other['nodes'])

    def test_literal_and_comment_end_positions(self):
        cases = [b'  '+text+b'\n' for text in (b'"""ab\n\ncd"""', b'f`hi\n{1}\n`', b'"hi"',
                                                b'/* hi\nthere */', '`λ\r\nπ`'.encode())]
        for probe, _ in self.binaries:
            groups = self.scan(probe, cases)
            for raw, (rows, count) in zip(cases, groups):
                self.assertEqual(count, 0, raw)
                self.assertEqual(tuple(rows[0][:6]), location(raw, 2)+location(raw, len(raw)-1), raw)

    def test_delimiter_sites_after_utf8_and_line_breaks(self):
        cases = []
        for eol, lit in product([b'\n', b'\r\n'], [b'/*', b'x :: """', b'x :: `', b'x :: f`']):
            start = b'\xef\xbb\xbfpackage main'+eol+b'\t/* ' + 'π🦊'.encode()+b' */ '+lit
            raw = start+b'abc'+eol+eol+b'tail'+eol
            cases.append((raw, len(start)-len(lit.split()[-1])))
        for _, parser in self.binaries:
            packets = self.packets(parser, [r for r, _ in cases])
            for (raw, offset), pkt in zip(cases, packets):
                err = pkt['errors'][0]
                self.assertIn('not terminated', err['msgs'][0])
                self.assertEqual(tuple(err['pos'][k] for k in ('offset','line','column')), location(raw, offset), raw)

    def test_replays_and_speculation_do_not_republish_errors(self):
        cases = [b'// \0\npackage main\n', b'/*\0\0*/\npackage main\n']
        cases += [b'package main\nx :: '+expr+b'\n' for expr in (
            b'#xyz\0', b'#switch\0 {}', b'fn(\0) {}', b'set[\0]', b'f"a\0b\0c"',
            b'f"{1+\0}"', b'f"{f"{1+\0}"}"', b'f"{1:{2+\0}}"', b'f"\0{1}{2}{3}"')]
        for _, parser in self.binaries:
            packets = self.packets(parser, cases)
            for raw, pkt in zip(cases, packets):
                locations = [d['pos']['offset'] for d in pkt['errors'] if d['msgs'] == ['illegal character NUL']]
                self.assertEqual(locations, [i for i, b in enumerate(raw) if b == 0], raw)

    def test_nested_parser_still_reports_its_own_errors(self):
        cases = [b'package main\nx :: '+expr+b'\n' for expr in (b'f"{1+}"', b'f"{1:{}}"', b'f"bad', b'f"{1}"')]
        for _, parser in self.binaries:
            expr, width, newline, good = self.packets(parser, cases)
            self.assertEqual(expr['errors'][0]['msgs'], ['expected an operand'])
            self.assertEqual(width['errors'][0]['msgs'], ['Interpolation width requires an expression'])
            self.assertEqual([e['msgs'] for e in newline['errors']], [['Interpolated string literal not terminated']])
            self.assertTrue(good['nodes'])


class ShippedFrontend(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass()

    def test_valid_files_survive_discovery_and_reuse(self):
        for prefix in (b'', b'\xef\xbb\xbf', b'#! /usr/bin/env thor\n', b'/* /*/ */ */'):
            self.source.write_bytes(prefix+b'package main\nmain :: proc() {}\n')
            for attempt in range(2):
                with self.subTest(prefix=prefix, attempt=attempt):
                    result = self.invoke('rust', 'check', directory=True)
                    self.assertEqual(result.returncode, 0, result.stderr)

    def test_diagnostic_replay_and_split_concatenation(self):
        for flags in MODES:
            for src, pos, message in (
                (b'\t/* /*/ */', '(2:2)', 'comment not terminated'),
                (b'x :: f"bad', '(2:6)', 'Interpolated string literal not terminated'),
                (b'x :: f"{1+\0}"', '(2:11)', 'illegal character NUL'),
            ):
                self.source.write_bytes(b'package main\n'+src+b'\nmain :: proc() {}\n')
                for _ in range(2):
                    result = self.invoke('rust', 'build', flags, directory=True)
                    errors = result.stderr+result.stdout
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(pos, errors)
                    self.assertEqual(errors.count(message), 1, errors)
            self.source.write_bytes(b'package main\nimport "core:fmt"\n/* /*/ */ */\n'
                                    b'main :: proc() { x := [1]int{20} ++\n'
                                    b' [1]int{22}; fmt.println(x[0]+x[1]) }\n')
            result = self.invoke('rust', 'run', flags, directory=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), '42')
