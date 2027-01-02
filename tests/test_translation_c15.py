"""C1.5. Installed native source programs, their execution and deliberate changes."""
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests.test_translation_frontend import base, modules
from tests.test_translation_local_emission import MODES
from tools.check_vet_source import kernel

ODIN = r'''
package main
import tok "front:tokenizer"
import parse "front:parser"
import "core:fmt"
import "core:os"

failure :: proc(pos: tok.Pos, message: string, args: ..any) {
    fmt.print(pos.offset, message)
}
encoding_error :: proc(pos: tok.Pos, message: string, args: ..any) {
    fmt.println(pos.offset, pos.line, pos.column, message)
}
main :: proc() {
    if len(os.args) == 3 && (os.args[1] == "--cursor" || os.args[1] == "--trace" || os.args[1] == "--scan") {
        data, err := os.read_entire_file(os.args[2], context.allocator)
        if err != nil { panic("read failed") }
        defer delete(data)
        lexer: tok.Tokenizer
        tok.init(&lexer, string(data), "probe", encoding_error)
        if os.args[1] == "--scan" {
            lexer.thor = true
            for {
                token := tok.scan(&lexer)
                if token.kind == .EOF { break }
            }
            fmt.println("done",lexer.offset,lexer.error_count)
            return
        }
        trace := os.args[1] == "--trace"
        for lexer.ch >= 0 {
            if trace { fmt.println("read", int(lexer.ch), lexer.read_offset - lexer.offset) }
            before := lexer
            for distance in ([]int{0, 1, 2, 1, 0}) {
                next := tok.peek_rune(&lexer, distance)
                if trace { fmt.println("peek", int(next)) }
            }
            if before.ch != lexer.ch || before.offset != lexer.offset ||
               before.read_offset != lexer.read_offset || before.line_offset != lexer.line_offset ||
               before.line_count != lexer.line_count || before.error_count != lexer.error_count {
                panic("lookahead modified the cursor")
            }
            tok.advance_rune(&lexer)
        }
        fmt.println("done",lexer.offset,lexer.error_count)
        return
    }
    if len(os.args) > 1 {
        scalar_only := os.args[1] == "--fill"
        start := 2 if scalar_only else 1
        for raw in os.args[start:] {
            t: tok.Tokenizer
            tok.init(&t, raw, "escape", failure)
            ok := tok.scan_escape(&t, scalar_only=scalar_only)
            if ok {
                if t.error_count != 0 { panic("unexpected error") }
                fmt.println(t.offset, "ok")
            } else {
                if t.error_count != 1 { panic("missing or duplicate error") }
                fmt.println()
            }
        }
        return
    }
    kinds := []tok.Token_Kind{
        .Invalid, .Ident, .Comment, .Integer, .Return, .String, .Decrement, .Increment, .Or_Return,
        .Mul_Mul, .Question, .If, .When, .Or_Else, .Ellipsis, .Range_Half, .Range_Full, .Cmp_Or,
        .Cmp_And, .Cmp_Eq, .Not_Eq, .Lt, .Gt, .Lt_Eq, .Gt_Eq, .In, .Not_In, .Add, .Sub, .Or,
        .Xor, .Mul, .Quo, .Mod, .Mod_Mod, .And, .And_Not, .Shl, .Shr, .Close_Brace,
    }
    for mask in 0..<64 {
        p: parse.Parser
        p.thor = mask & 1 != 0
        p.allow_range = mask & 2 != 0
        p.allow_in_expr = mask & 4 != 0
        p.comprehension_filter = mask & 8 != 0
        p.comprehension_level = 0
        p.prev_tok.pos.line = 1
        stop := mask & 16 != 0
        later := mask & 32 != 0
        for level in -1..=1 {
            p.expr_level = level
            for kind in kinds {
                token := tok.Token{kind=kind}
                token.pos.line = later ? 2 : 1
                rank := parse.token_precedence(&p,kind)
                take := parse.binary_continues(&p,token,rank,stop)
                wrong := parse.binary_continues(&p,token,rank+1,stop)
                fmt.println(rank, take, wrong, tok.next_semicolon(kind,p.thor,false),
                            tok.next_semicolon(kind,p.thor,true))
            }
        }
    }
}
'''

CURSOR = r'''
import ThorC15Cursor
open ThorC15Cursor
def observe (raw : Raw) : IO Unit := do
  let some code := read source | throw (IO.userError "unreadable cursor")
  let xs := collect raw.length raw
  let actions : List Action := xs.flatMap fun _ => [none,some 0,some 1,some 2,some 1,some 0]
  let (results,errors) := replay code 0 raw actions
  for op in actions, pair in results do
    if op.isNone then IO.println s!"read {pair.1} {pair.2}"
    else IO.println s!"peek {pair.1}"
  for e in errors do IO.println s!"{e.1} {e.2}"
  IO.println s!"done {raw.length} {errors.length}"
'''

ESCAPES = r'''
import ThorC15Digits
open ThorC15Digits ThorC15Escape
def explain (result : Outcome) : String :=
  match result with
  | .ok n => s!"{n} ok"
  | .error (i,.short) => s!"{i} escape sequence was not terminated"
  | .error (i,.unknown) => s!"{i} unknown escape sequence"
  | .error (i,.illegal _) => s!"{i} illegal character %d in escape sequence"
  | .error (i,.codepoint) => s!"{i} escape sequence is an invalid Unicode code point"
def run (fill : Bool) (inputs : List (List Nat)) : IO Unit := do
  let some p := read source | throw (IO.userError "unreadable scanner")
  for bs in inputs do
    let result := executeIn fill p 0 bs
    if result.toOption != ThorFrontLex.escapeWidthIn fill bs then throw (IO.userError "width mismatch")
    IO.println (explain result)
'''

OPERATORS = r'''
import ThorC15Parse
import ThorC15Scan
open ThorC15Parse
def run (kinds : List String) : IO Unit := do
  let some p := read source | throw (IO.userError "unreadable precedence")
  for m in [:64] do
    for level in ([-1,0,1] : List Int) do
      let s : State := ⟨m.testBit 0,m.testBit 1,level,m.testBit 2,m.testBit 3,0,
        m.testBit 4,1,if m.testBit 5 then 2 else 1⟩
      for k in kinds do
        let n := precedence p (context s) k
        let take := (evaluate p s k n).2
        let wrong := (evaluate p s k (n+1)).2
        let semi := ThorFrontParser.nextSemi k s.thor
        IO.println s!"{n} {take} {wrong} {semi false} {semi true}"
'''


def samples():
    yield from ['', 'a', 'b', 'e', 'n', 't', 'v', 'r', 'f', "'", '"', '\\', 'q', 'π', '😄', '8', '9']
    for key, width, limit in [('', 3, 8), ('x', 2, 16), ('u', 4, 16), ('U', 8, 16)]:
        for i in range(width):
            yield key+'0'*i
            for digit in ['8', '9', 'g', '-', '\n', "'", 'λ']:
                yield key+'0'*i+digit+'0'*(width-i-1)
        for value in [0, 1, 127, 255, 256, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000,
                      limit**width - 1]:
            if value < limit**width:
                for spec in (['o'] if limit == 8 else ['x','X']):
                    yield key+format(value, f'0{width}{spec}')+'Z'


class NativeDecisions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        temp = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        f = temp/'native.odin'
        f.write_text(ODIN)
        cls.probes = []
        for i, flags in enumerate(MODES):
            out = temp / (f'decisions{i}.exe' if os.name == 'nt' else f'decisions{i}')
            subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'build', f, '-file',
                            '-collection:front='+str(base.ROOT/'frontend'),
                            '-custom-attribute:synchronizes', '-out:'+str(out), *flags],
                           check=True, timeout=180)
            cls.probes.append(out)
        cls.audit = stack.enter_context(kernel(tuple(modules('ThorC15Driver'))))

    def compare(self, script, args, size):
        lean, f = self.audit
        f.write_text(script)
        expected = lean(str(f)).splitlines()
        self.assertEqual(len(expected), size)
        for probe in self.probes:
            real = subprocess.check_output([probe, *args], text=True, timeout=60).splitlines()
            self.assertEqual(len(real), size)
            for n, (x, y) in enumerate(zip(real, expected)):
                self.assertEqual(x, y, (probe.name, args[n] if args else n))

    def test_lookahead_and_committed_diagnostics(self):
        mark = '\ufeff'.encode()
        invalid = [(b'\0', 'illegal character NUL'), (b'\xff', 'illegal UTF-8 encoding'),
                   (mark, 'illegal byte order mark')]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'cursor.txt'
            for raw in [b'', mark, mark + 'a\ufffd'.encode(), b'f!\n', '😀'.encode()]:
                path.write_bytes(raw)
                for exe in self.probes:
                    observed = subprocess.check_output([exe, '--cursor', path], text=True, timeout=20)
                    self.assertEqual(observed.splitlines(), [f'done {len(raw)} 0'])
            for lead in [b'f', b'f!', b'f!\r\n', 'π'.encode(), mark + b'f!']:
                for bad, message in invalid:
                    raw = lead + bad + b'\n' + bad
                    path.write_bytes(raw)
                    line = lead.count(b'\n') + 1
                    column = len(lead.split(b'\n')[-1]) + 1
                    expected = [f'{len(lead)} {line} {column} {message}',
                                f'{len(raw)-len(bad)} {line+1} 1 {message}', f'done {len(raw)} 2']
                    for exe in self.probes:
                        observed = subprocess.check_output([exe, '--cursor', path], text=True, timeout=20)
                        self.assertEqual(observed.splitlines(), expected, (exe.name, raw))

    def test_invalid_token_reports_its_own_start_once(self):
        generic = "illegal character '%r': %d"
        cases = [(b'\0', 'illegal character NUL'), (b'\xff', 'illegal UTF-8 encoding'),
                 ('\ufeff'.encode(), 'illegal byte order mark'), (b'\x01', generic),
                 ('\ufffd'.encode(), generic), ('😀'.encode(), generic)]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'input'
            for bad, message in cases:
                for tail in [b'', b'\n', b' + 1']:
                    raw = b'x\r\nf!' + bad + tail
                    path.write_bytes(raw)
                    for exe in self.probes:
                        observed = subprocess.check_output([exe, '--scan', path], text=True, timeout=20)
                        self.assertEqual(observed.splitlines(), [f'5 2 3 {message}', f'done {len(raw)} 1'],
                                         (exe.name, raw))

    def trace(self, data):
        # init skips a leading BOM. These probes start at the first rune.
        lean, file = self.audit
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'input'
            path.write_bytes(data)
            file.write_text(CURSOR + f'#eval do\n  let bs ← IO.FS.readBinFile {json.dumps(str(path), ensure_ascii=False)}\n'
                            '  observe (bs.data.toList.map UInt8.toNat)\n')
            expected = lean(str(file)).splitlines()
            for exe in self.probes:
                native = subprocess.check_output([exe, '--trace', path], text=True, timeout=20)
                *lines, done = native.splitlines()
                reads, errors = [], []
                for line in lines:
                    if line.startswith(('read ', 'peek ')):
                        reads.append(line)
                    else:
                        offset, _, _, msg = line.split(' ', 3)
                        errors.append(f'{offset} {msg}')
                self.assertEqual(reads + errors + [done], expected, exe.name)
            return expected

    def test_peek_results_match_the_decoded_loop(self):
        pieces = ['f', '!', 'π', '界', '\ufeff', '\ufffd', None, '\n', '\0', '😀', '\r']
        units = ['x'] + [x for pair in zip(pieces, reversed(pieces)) for x in pair]
        data = [c.encode() if c is not None else b'\xff' for c in units]
        raw = b''.join(data)
        expected = self.trace(raw)
        self.assertEqual(len(expected), 6*len(units) + 7)
        self.assertEqual(expected[-1], f'done {len(raw)} 6')
        self.assertEqual([s for s in expected if s.startswith('read ')],
                         [f'read {ord(c) if c is not None else 65533} {len(v)}' for c, v in zip(units, data)])

    def test_utf8_width_boundaries_and_truncation(self):
        # Every lead byte, then both sides of the shortest-form, surrogate
        # and maximum scalar boundaries. Separate probes end mid-scalar.
        data = bytearray(b'x')
        for b in range(256):
            data.extend([b, 128, 128, 128, 32])
        for b in (194, 223, 224, 237, 240, 244):
            for y in (127, 128, 143, 144, 159, 160, 191, 192):
                data.extend([b, y, 191, 191, 32])
        self.trace(data)
        for tail in [b'\xc2', b'\xe0\xa0', b'\xf0\x90\x80']:
            self.trace(b'x'+tail)

    def test_escape_width_and_first_error(self):
        args = list(dict.fromkeys(samples()))
        values = [list(t.encode()) for t in args]
        for fill, prefix in [('true', ['--fill']), ('false', [])]:
            with self.subTest(scalar_only=fill):
                self.compare(ESCAPES + f'#eval run {fill} {values}\n', prefix + args, len(values))

    def test_precedence_filter_and_semicolon(self):
        kinds = ODIN.split('kinds := []tok.Token_Kind{',1)[1].split('}',1)[0]
        labels = [s.strip()[1:] for s in kinds.split(',') if s.strip()]
        self.assertEqual(len(set(labels)), 40)
        self.compare(OPERATORS + f'#eval run {json.dumps(labels)}\n', [], 64*3*len(labels))

    def test_changed_implementations(self):
        lean, f = self.audit
        f.write_text(Path(__file__).with_name('translation_c15.lean').read_text())
        result = lean(str(f))
        self.assertNotIn('sorryAx', result)
