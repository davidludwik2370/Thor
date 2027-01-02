"""8.12c. Cross the native scanner, overlays, cached arena and the Lean reader."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from tests import test_rust_compiler as base
from tests import test_rust_syntax_cache as cache
from tests.test_translation_frontend import modules
from tests.test_translation_parser import packet_literal
from tests.test_translation_frames import observations
from tools.check_vet_source import kernel

AUDIT = base.ROOT / 'docs/validation/grammar-audit/cases.json'
SHARED = {'control', 'record', 'enum-base', 'soa', 'simd', 'by-ptr', 'type-assert-flag',
          'reverse', 'label', 'fallthrough', 'unroll', 'union', 'named-return', 'variadic',
          'type-assert', 'matrix'}
COMBINATIONS = {
    "lane": 'outer: #unroll(2, tail=.Unrolled) for v,i,l in values { _ = i }',
    "counted": '#unroll(1) for i := 0; i < 2; i+=1 { _=i }',
    "named_count": '#unroll(width) for x in values { _=x }',
    "nested": 's := f"{(proc() -> int { z :> 1; z = 2; return z })()}"\ndefer delete(s)',
    "width": 's := f"{2:{(proc() -> int { z :> 3; return z })()}d}"\ndefer delete(s)',
    "innerdo": 's := f"{(proc() -> int { if true do return 1; return 0 })()}"\ndefer delete(s)',
    "do": 'if true do _ = 7',
    "marked": '@(unused) z :> 2',
    "marked_scope": '@(unused) z ~:> make([]int,2)',
    "labelCase": 'switch 1 { case 1: outer: for { break outer } }',
    "labelRange": 'outer: for i in 0..<3 { continue outer }',
    "labelIf": 'outer: if true { break outer }',
    "labelSwitch": 'outer: switch 3 { case 3: break outer }',
    "labelBlock": 'outer: { break outer }',
    "innerParams": 's := f"{(proc(#ro input: []int) -> int { return len(input) })(nil)}"\ndefer delete(s)',
    "innerScoped": 's := f"{(proc() -> int { z ~:> make([]int,2); return len(z) })()}"\ndefer delete(s)',
    "simple": 's := f"{(proc() -> int { z := 2; return z })()}"\ndefer delete(s)',
    "switch": ["f :: fn(x: int) -> int { switch x { case: return 3 } }","_ = f(1)"],
    "multi": ["A, B :: 1, 2","_ = A+B"],
}

GOOD = '''package main
main :: proc() {
    s := f"{(proc() -> int { z :> 7; if true do return z; return 0 })()}"
    defer delete(s)
    if s != "7" { panic("field") }
    switch 1 {
    case 1:
        outer: for { break outer }
    }
}
'''

POSITIONS = ('comments', 'do_tokens', 'immutables', 'scoped', 'auto_parameters',
             'mut_parameters', 'ro_parameters')


def positions(packet):
    return '⟨' + ','.join(
        '[' + ','.join(f"({','.join(map(str, row))})" for row in packet[key]) + ']'
        for key in POSITIONS) + '⟩'


def script_for(cases):
    lines = ['''import ThorSyntaxInput
open ThorInput ThorFrontParse
set_option maxRecDepth 16000
def agreesWith (odin : Bool) (src : Bytes) (expected : Packet) (d : ThorFrontGrammar.Details)
    (tables : List ThorFrontResolve.Observation) : Bool := Id.run do
  let some p := forFile "main.thor" odin src | return false
  return p == expected && ThorFrontGrammar.details src p == some d &&
    ThorFrontResolve.observe p.input == tables
''']
    for raw, packet, odin, table in cases:
        lines.append(f'#eval agreesWith {str(odin).lower()} {list(raw)} ({packet_literal(packet)}) '
                     f'{positions(packet)} {observations(table)}')
    return '\n'.join(lines) + '\n'


def build_parser(directory, flags=()):
    exe = directory / ('parser.exe' if os.name == 'nt' else 'parser')
    subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'build', base.ROOT/'frontend',
                    '-custom-attribute:synchronizes', '-out:'+str(exe), *flags],
                   check=True, cwd=base.ROOT, timeout=180)
    return exe


def parse(exe, source, odin=False):
    flags = ['--odin'] if odin else []
    data = subprocess.check_output([exe, 'main.thor', '--stdin', *flags], input=source, timeout=60)
    return json.loads(data)


class Syntax(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(['cargo', 'build', '--quiet', '--locked', '--release', '--offline',
                        '--manifest-path', base.ROOT/'rust/Cargo.toml', '--example', 'frontend_observer'],
                       cwd=base.ROOT, check=True, timeout=600)
        cls.observer = base.rust_binary('frontend_observer', example=True)

    def test_projected_packet_and_positions(self):
        # Freeze the complete previous audit as release cases. Ask both
        # implementations to derive their answers anew on every run.
        items = {}
        with tempfile.TemporaryDirectory() as scratch:
            exe = build_parser(Path(scratch))
            dump = Path(scratch)/'packet.json'
            for key, odin, raw in self.inputs():
                packet = parse(exe, raw, odin)
                self.assertFalse(packet['diagnostics'], key)
                # Check the actual normalized row identities, not only the
                # raw spans. A wrapper and its operand may share an extent.
                path = Path(scratch)/('main.odin' if odin else 'main.thor')
                path.write_bytes(raw)
                dump.write_text(json.dumps(packet), encoding='utf8')
                rows = subprocess.check_output([self.observer, '--table', path, dump], timeout=60)
                table = json.loads(rows)
                self.assertEqual(len(table), len(packet['nodes']), key)
                items[(key, odin)] = (raw, packet, odin, table)
        with kernel(modules('ThorSyntaxPacking')) as (run, script):
            run('tests/translation_syntax.lean')
            script.write_text(script_for(items.values()), encoding='utf8')
            results = run(str(script)).splitlines()
        self.assertEqual(len(results), len(items))
        wrong = [k for k, v in zip(items, results) if v != 'true']
        self.assertEqual(wrong, [])

    def inputs(self):
        for key, line in [('lf',b'\n'), ('crlf',b' \t\r\n')]:
            for odin in [False,True]:
                marker = b':=' if odin else b':>'
                raw = (b'package main\nmain :: proc() {\n  n '+marker+b' 1 '+bytes([92])+line+
                       b'    + 2 '+bytes([92])+line+b'    + 3\n  _ = n\n}\n')
                yield 'join_'+key, odin, raw
        cases = json.loads(AUDIT.read_bytes())
        self.assertEqual(len(cases), 100)
        self.assertTrue(SHARED <= cases.keys())
        self.assertTrue(cases.keys().isdisjoint(COMBINATIONS))
        for key, pair in {**cases, **COMBINATIONS}.items():
            head, body = ('', pair) if isinstance(pair, str) else pair
            raw = f'package main\n{head}\nmain :: proc() {{\n{body}\n}}\n'.encode()
            for odin in ([False, True] if key in SHARED or key in ("lane", "counted", "named_count") else [False]):
                yield key, odin, raw

    def test_raw_and_normalized_native_reuse(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            parser = build_parser(root)
            paths = []
            for name, odin, raw in self.inputs():
                path = root/(name + ('.odin' if odin else '.thor'))
                path.write_bytes(raw)
                paths.append(path)
            counts = subprocess.check_output([self.observer, '--syntax-cache', parser, root/'cache', *paths],
                                             text=True, timeout=180).splitlines()
            self.assertEqual(len(counts), len(paths))
            self.assertTrue(all(int(n) > 1 for n in counts))

    def test_every_wire_column_has_a_reviewed_destination(self):
        # Adding a new semantic distinction must force a review of the
        # projection even if the existing corpus only emits its default.
        def check(path, record, *columns):
            source = (base.ROOT/'frontend'/path).read_text()
            body = source.split(record+' :: struct {', 1)[1].split('}', 1)[0]
            names = re.compile(r'(?:^|,)\s*((?:\w+\s*,\s*)*\w+)\s*:')
            fields = [name.strip() for line in body.splitlines()
                      for group in names.findall(line.split('`')[0].split('//')[0])
                      for name in group.split(',')]
            self.assertCountEqual(fields, ' '.join(columns).split(), record)

        check('main.odin', 'Output',
              'nodes features edits selections declaration_separators', ' '.join(POSITIONS),
              # Selection and host context, diagnostic and source-tool metadata.
              'odin_root private private_file target_specific test_mode excluded selection_tags file_tags',
              'diagnostics optional_semicolons migration_identifiers migration_file_tags')
        check('main.odin', 'Info',
              'kind start end parent name op bounds_check roles lists mutable using_field',
              'calling_convention field_tag struct_flags variadic diverging optional_ok',
              'optional_allocator_error by_ptr subtype_field partial type_assert_check')
        check('parser/thor_expressions.odin', 'Feature',
              'kind start end selector cases parts manual_lifetime partial',
              'container_type loop output key condition spread')
        check('parser/thor_expressions.odin', 'Feature_Case', 'start end matches result statements')
        check('tokenizer/interpolation.odin', 'Interpolation_Part',
              'literal start end format_start format_end format_exprs')
        check('parser/parser.odin', 'Selection', 'start end wildcard package_name path names positions')
        check('parser/parser.odin', 'Edit', 'start end text')

    def test_every_exported_operand_list_is_strict(self):
        emitter = (base.ROOT/'frontend/main.odin').read_text()
        decoder = (base.ROOT/'rust/src/ast.rs').read_text()
        emitted = set(re.findall(r'\.lists\["(\w+)"\]', emitter))
        check = decoder.split('fn operand_list(', 1)[1].split('\n}', 1)[0]
        strict = set(re.findall(r'"(\w+)"', check))
        self.assertIn("args", emitted)
        self.assertEqual(emitted, strict)

    def test_all_parser_columns_merged_and_rewound(self):
        root = base.ROOT/'frontend/parser'
        body = (root/'parser.odin').read_text().split('Parser :: struct {', 1)[1].split('\n}', 1)[0]
        columns = re.findall(r'^\s*(\w+):\s*\[dynamic\]', body, re.M)
        self.assertEqual(len(columns), 11)
        code = (root/'events.odin').read_text()
        merge = re.findall(r'append\(&p\.(\w+), \.\.nested\.\1\[:\]\)', code)
        rewind = re.findall(r'restored\.(\w+) = thor_fn_rewind_list\(p\.\1, len\(restored\.\1\)\)', code)
        self.assertCountEqual(merge, columns)
        self.assertCountEqual(rewind, columns)

    def test_nested_stream_and_speculation_in_all_frontend_profiles(self):
        # The result-bearing switch first tries the tail-expression parser.
        # Fallback must restore nested comments, do tokens and permission edits.
        raw = b'''package main
f :: fn(n: int) -> int {
    switch n {
    case 1:
        s := f"{(proc(#ro xs: []int) -> int { /*inside*/ z :> 4; if true do return z; return 0 })(nil)}"
        return 1
    case: return 2
    }
}
'''
        original = None
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with tempfile.TemporaryDirectory() as scratch:
                exe = build_parser(Path(scratch), flags)
                packet = parse(exe, raw)
                self.assertFalse(packet['diagnostics'])
                if original is None:
                    original = packet
                self.assertEqual(original, packet)
                for key, needle in [('comments', b'/*inside*/'), ('do_tokens', b'do'),
                                    ('immutables', b'z :> 4')]:
                    lo = raw.index(needle)
                    self.assertEqual(packet[key], [[lo, lo+len(needle)]])
                lo = raw.index(b'#ro')
                self.assertEqual(packet['ro_parameters'], [[raw.index(b'xs:'), lo, lo+3]])
                off = raw.index(b'z :>')
                self.assertEqual([s for s in packet['declaration_separators'] if s[0] == off],
                                 [[off, off+3, off+4]])

    def test_all_labelled_case_children_have_matching_spans(self):
        with tempfile.TemporaryDirectory() as scratch:
            exe = build_parser(Path(scratch))
            for body in ('for { break outer }', 'for i in 0..<3 { continue outer }',
                         'if true { break outer }', 'switch 3 { case 3: break outer }',
                         '{ break outer }'):
                raw = f'package main\nmain :: proc() {{ switch 1 {{ case 1: outer: {body} }} }}\n'.encode()
                packet = parse(exe, raw)
                self.assertFalse(packet['diagnostics'])
                rows = packet['nodes']
                case = next(i for i, r in enumerate(rows) if r['kind'] == 'Case')
                children = [[r['start'], r['end']] for r in rows if r['parent'] == case]
                spans = rows[case]['lists']['body']
                self.assertEqual(len(spans), 1)
                self.assertIn(spans[0], children)
                self.assertEqual(raw[slice(*spans[0])], b'outer: '+body.encode())


class Ordinary(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    profile = cache.RustSyntaxCacheTests.profile

    def test_nested_writes_in_fields_and_widths(self):
        for expr in ['{(proc() -> int { z :> 1; z = 2; return z })()}',
                     '{2:{(proc() -> int { z :> 3; z = 2; return z })()}d}']:
            source = f'package main\nmain :: proc() {{\n    s := f"{expr}"\n    defer delete(s)\n}}\n'
            self.source.write_text(source)
            column = source.splitlines()[2].index('z = 2') + 1
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                result = self.invoke('rust', 'build', flags=flags)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Cannot write immutable storage 'z'", result.stderr)
                self.assertIn(f'main.thor(3:{column})', result.stderr)

    def test_cached_metadata_and_checked_execution(self):
        self.source.write_text(GOOD)
        cold, _ = self.profile()
        warm, stats = self.profile()
        uncached, _ = self.profile(['--no-cache'])
        self.assertEqual(cold.stdout, warm.stdout)
        self.assertEqual(cold.stdout, uncached.stdout)
        self.assertGreater(stats['counters'].get('parser.syntax_cache_hits', 0), 0)
        self.assertEqual(stats['counters'].get('parser.processes', 0), 0)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            result = self.invoke('rust', flags=flags)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
