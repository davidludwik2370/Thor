"""Raw Thor bytes, the production Odin parser, and the native Rust observer."""
from contextlib import ExitStack
from copy import deepcopy
import itertools
import json
import os
import subprocess
import unittest

from tests import test_translation_frames as frames
from tools import translation_scope as scope
from tools.check_vet_source import kernel

PROGRAM = '''package main
Box :: struct { x: int }
main :: proc() {
    n := 3
    yes := n in Box{2}.x..<5
    no := n not_in Box{2}.x+1..=3
    named := n in Box{x=2}.x+1..<Box{4}.x
    low := n in [2]int{1, 2}[1]..<4
    if !yes || no || !named || !low { panic("bounds") }
    keys := make(map[int]bool)
    defer delete(keys)
    keys[n] = true
    if n in keys {
        hit := n in 1..<5
        if !hit { panic("inner range") }
    } else { panic("map membership") }
    both := true if n in keys else n in 6..=7
    if !both { panic("conditional") }
}
'''

# Independent of the emitted switches. Exercise the compiler's actual enum
# (including non-operators) and both lexer modes, with assertions disabled.
NATIVE = '''package main
import p "front:parser"
import t "front:tokenizer"
import "core:fmt"
main :: proc() {
    for k in t.Token_Kind {
        for level in -1..=1 {
            for mask in 0..<64 {
                s: p.Parser
                s.expr_level = level
                s.thor = mask & 1 != 0
                s.allow_range = mask & 2 != 0
                s.allow_in_expr = mask & 4 != 0
                s.comprehension_filter = true
                s.comprehension_level = level if mask & 8 != 0 else level+1
                op: t.Token
                op.kind = k
                op.pos.line = 1 if mask & 32 != 0 else 0
                prec := p.token_precedence(&s,k)
                accept := p.binary_continues(&s,op,prec,mask & 16 != 0)
                other := p.binary_continues(&s,op,prec+1,mask & 16 != 0)
                semi := t.next_semicolon(k,s.thor,mask & 2 != 0)
                fmt.println(k,level,mask,prec,accept,other,semi)
            }
        }
    }
}
'''

def binary_pairs():
    ops = [op for op,p in scope.PREC.items() if p >= 3 or op == 'or_else']
    return list(itertools.product(ops,repeat=2))


def pair_source(pairs):
    return 'package main\n' + ''.join(f'z{i} :: a {a} b {b} c\n' for i,(a,b) in enumerate(pairs))


def packet_extras(packet):
    # Feature events use parser order, rows use preorder. Match the feature
    # to its wrapper by source span before comparing per-node metadata.
    flags = {(f['start'], f['end']): f for f in packet['features']
             if f['kind'] in {'Interpolation','SwitchExpr','CompileSwitchExpr','CompileSwitch','Comprehension'}}
    # The import's span ends at the path, before any selected members.
    # A wildcard, in contrast, occurs between the keyword and the path.
    imports = [n for n in packet['nodes'] if n['kind'] == 'Import']
    selections = {}
    for event in packet.get('selections', []):
        owner = max(n['start'] for n in imports if n['start'] <= event['start'])
        if owner in selections:
            raise ValueError('duplicate selection on one import')
        selections[owner] = event
    for node in packet['nodes']:
        extent = [node['start'], node['end']]
        if node['kind'] == 'Import' and node['start'] in selections:
            event = selections[node['start']]
            key = 'wildcard' if event['wildcard'] else 'selection'
            yield [extent,[key,str(event['start'])]]
            for name, pos in zip(event['names'], event['positions'], strict=True):
                yield [extent,['member',name]]
                yield [extent,['offset',str(pos['offset'])]]
        # Preserve non-default flags even when the independent grammar cannot
        # yet produce them. Dropping them can make a changed packet agree.
        for key in ['calling_convention','field_tag','struct_flags','variadic','diverging',
                    'optional_ok','optional_allocator_error','by_ptr','subtype_field','partial']:
            if node.get(key):
                yield [extent,[key,'true' if node[key] is True else node[key]]]
        if node.get('type_assert_check'):
            yield [extent,['type_assert_check',str(node['type_assert_check'])]]
        if node['kind'] in ('Call','Switch'):
            feature = flags.get(tuple(extent), {})
            for key in ['manual_lifetime','partial']:
                if feature.get(key):
                    yield [extent,[key,'true']]
            def located(key, lo, hi):
                return [extent,[key,f'{lo}:{hi}']]

            if feature.get('kind') == 'Comprehension':
                yield located('loop',*feature['loop'])
                if feature['spread']:
                    yield [extent,['spread','true']]
            for part in feature.get('parts', []):
                if part['literal']:
                    yield located('literal',part['start'],part['end'])
                else:
                    yield located('field',part['start'],part['end'])
                    for span in part['format_exprs']:
                        yield located('width',*span)
                    yield located('format',part['format_start'],part['format_end'])
            for case in feature.get('cases', []):
                yield located('case',case['start'],case['end'])
                for match in case['matches']:
                    yield located('match',*match)
                if feature['kind'] == 'CompileSwitch':
                    for statement in case['statements']:
                        yield located('statement',*statement)
                else:
                    yield located('result',*case['result'])


def packet_literal(packet):
    separators = frames.seq(f'({a},{b},{c})' for a,b,c in packet['declaration_separators'])
    edits = frames.seq(f'({x["start"]},{x["end"]},{json.dumps(x["text"])})' for x in packet['edits'])
    extras = frames.seq(f'(({a},{b}),{json.dumps(k)},{json.dumps(v,ensure_ascii=False)})'
                        for (a,b),(k,v) in packet_extras(packet))
    return f'⟨{frames.project(packet)},{separators},{edits},{extras}⟩'


class Native(unittest.TestCase):
    setUp = frames.Frames.setUp
    invoke = frames.Frames.invoke
    setUpClass = classmethod(frames.Frames.setUpClass.__func__)

    def parse(self, source, parser=None):
        self.source.write_bytes(source.encode())
        proc = subprocess.run([parser or self.parser,self.source],capture_output=True,timeout=60)
        data = json.loads(proc.stdout)
        self.assertEqual(proc.returncode,1 if data.get("errors") else 0,proc.stderr)
        return data

    def test_active_metadata_reaches_packet_comparison(self):
        # Even when these inputs lie outside the Lean grammar, preserve the
        # distinctions in the projection of the native parser's actual rows.
        for statement, field, value in [
            ('f :: proc(#by_ptr x: [32]int) {}', 'by_ptr', 'true'),
            ('R :: struct { #subtype t: T }', 'subtype_field', 'true'),
            ('f :: proc(x: any) { #type_assert v := x.(int) }', 'type_assert_check', '1'),
            ('f :: proc(x: any) { #no_type_assert v := x.(int) }', 'type_assert_check', '-1'),
            ('f :: proc(x: int) { #partial switch x { case 0: return } }', 'partial', 'true'),
        ]:
            with self.subTest(field=field, value=value):
                data = self.parse('package main\nT :: struct { v: int }\n'+statement+'\n')
                self.assertFalse(data['diagnostics'])
                present = [pair for _, pair in packet_extras(data)]
                self.assertIn([field, value], present)
                changed = deepcopy(data)
                for node in changed['nodes']:
                    node.pop(field, None)
                self.assertNotEqual(packet_literal(data), packet_literal(changed))

    def test_scoped_declaration_requires_local_context(self):
        for marker in ('~:=', '~:>'):
            packet = self.parse(f'package main\nx {marker} make([]int, 3)\n')
            self.assertIn("only allowed on local declarations", str(packet))

    def test_decisions(self):
        manifest = json.loads(scope.BASE.read_text(encoding='utf8'))
        tokens = manifest['sdk']['tokens']
        terminal = set('Ident Context Typeid Break Continue Fallthrough Return Integer Float Imag Rune '
                       'String Undef Question Pointer Close_Paren Close_Bracket Close_Brace Decrement Not '
                       'Or_Return Or_Break Or_Continue'.split())
        path = self.root/'decisions.odin'
        path.write_text(NATIVE)
        output = subprocess.check_output([os.environ.get('THOR_ODIN','odin'),'run',path,'-file','-disable-assert',
            '-custom-attribute:synchronizes','-collection:front='+str(scope.ROOT/'frontend')], cwd=self.root, timeout=90)
        observed = set()
        for line in output.decode().splitlines():
            kind, level, mask, prec, go, other, semi = line.split()
            level, mask = int(level), int(mask)
            observed.add((kind,level,mask))
            op = tokens.get(kind)
            expected = scope.PREC.get(op,0)
            if ((op in ('++','**') and not mask & 1) or
                    (op in ('..','..<','..=') and not mask & 2) or
                    (op in ('in','not_in') and level < 0 and not mask & 4)):
                expected = 0
            allowed = not ((op == 'if' and mask & 8) or (op in ('in','not_in') and mask & 16) or
                           (op in ('if','when') and mask & 32 and level <= 0))
            ending = (bool(mask & 2) if kind in ('Invalid','Comment') else
                      not mask & 1 if kind == 'Increment' else kind in terminal)
            self.assertEqual((int(prec),go,other,semi),
                             (expected,str(allowed).lower(),'false',str(ending).lower()),line)
        self.assertFalse(set(itertools.product(tokens,range(-1,2),range(64))) - observed)

    def test_operator_pairs(self):
        pairs = binary_pairs()
        src = pair_source(pairs)
        packet = self.parse(src)
        self.assertNotIn('errors',packet)
        self.assertFalse(packet['diagnostics'])
        nodes = packet['nodes']
        self.assertEqual(len(nodes),1+7*len(pairs))
        for i,(a,b) in enumerate(pairs):
            right = scope.PREC[a] < scope.PREC[b] or (a == b and a in ('**','or_else'))
            index = 3 + i*7
            top, inner = nodes[index], nodes[index+1+int(right)]
            def operator(node):
                return 'or_else' if node['kind'] == 'OrElse' else node['op']
            self.assertEqual((operator(top),operator(inner),inner['parent']),
                             (a,b,index) if right else (b,a,index),(a,b))

    def test_membership_boundaries(self):
        for kw, member, dots in itertools.product(('if','when'),('in','not_in'),('..<','..=','..')):
            src = f'package main\nf :: proc() {{ switch n {{ case a {kw} b {member} m else c {dots} 5: }} }}'
            result = self.parse(src)
            self.assertNotIn('errors',result)
            binary = [n for n in result['nodes'] if n['kind']=='Binary']
            self.assertEqual([(n['op'],src[n['start']:n['end']]) for n in binary],
                             [(member,f'b {member} m'),(dots,f'c {dots} 5')])
        bad = self.parse('package main\nv :: a if b in m else c..<d\n')
        self.assertIn('errors',bad)
        self.assertNotIn("expected 'else'",str(bad['errors']))
        for text in ('a in', 'a in Box{2}.x..<', 'v ?\n 1 : 0', 'v -- 1'):
            result = self.parse('package main\nv :: '+text+'\n')
            self.assertTrue(result.get('errors') or result.get('diagnostics'),text)

    def test_runtime(self):
        self.source.write_text(PROGRAM)
        for flags in [(),('-disable-assert',),('-o:speed','-disable-assert','-no-bounds-check','-no-type-assert')]:
            with self.subTest(flags=flags):
                result = self.invoke('rust', flags=flags)
                self.assertEqual(result.returncode,0,result.stderr)
                self.assertEqual(result.stdout,'')

    def test_parser_profiles(self):
        expected = self.parse(PROGRAM)
        self.assertNotIn('errors',expected)
        tagged = '#+build darwin, linux, windows\r\n#+private file\r\n#+build darwin, linux, windows\r\npackage demo\n'
        def check_tags(parser):
            packet = self.parse(tagged, parser)
            lines = tagged.split('\n')[:3]
            last = tagged.rindex('#+build')
            self.assertEqual(packet['file_tags'], lines)
            self.assertEqual(packet['selection_tags'], [[0,len(lines[0])],[last,last+len(lines[2])]])
            self.assertTrue(packet['private_file'])
        check_tags(self.parser)
        for flags in [('-disable-assert',),('-o:speed','-disable-assert','-no-bounds-check','-no-type-assert')]:
            output = self.root/'release'
            subprocess.run([os.environ.get('THOR_ODIN','odin'),'build',scope.ROOT/'frontend','-custom-attribute:synchronizes',
                            '-out:'+str(output),*flags],check=True,timeout=180)
            self.assertEqual(self.parse(PROGRAM,output), expected)
            check_tags(output)


class Correspondence(unittest.TestCase):
    setUp = frames.Frames.setUp
    read = frames.Frames.read

    @classmethod
    def setUpClass(cls):
        frames.Frames.setUpClass.__func__(cls)
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.audit = stack.enter_context(kernel(frames.prior.modules('ThorLocalSource')))

    def check(self, source, *, mutations=(), corrupt=False):
        self.source.write_bytes(source.encode())
        packet, table = self.read(self.source)
        self.assertFalse(packet['diagnostics'])
        code = ['import ThorFrontParse','open ThorFrontParse ThorFrontResolve',
                'set_option maxRecDepth 16000','set_option maxHeartbeats 12000000',
                f'def src : List Nat := {list(source.encode())}',
                f'def packet : Packet := {packet_literal(packet)}',
                f'def obs : List Observation := {frames.observations(table)}',
                'example : checks src packet obs = true := by decide +kernel']
        for i,mutate in enumerate(mutations):
            bad = deepcopy(packet)
            mutate(bad)
            self.assertNotEqual(packet_literal(bad),packet_literal(packet))
            code.extend([f'def bad{i} : Packet := {packet_literal(bad)}',
                         f'example : agrees src bad{i} = false := by decide +kernel'])
        if corrupt:
            code += ['example : checks src packet obs.reverse = false := by decide +kernel',
                     'example : agrees (32::src) packet = false := by decide +kernel']
        run, script = self.audit
        script.write_text('\n'.join(code)+'\n',encoding='utf8')
        run(str(script))

    def test_native_labels(self):
        sdk = json.loads(scope.BASE.read_text(encoding='utf8'))['sdk']['tokens']
        pairs = [(name,s) for name,s in sdk.items() if s in scope.PREC]
        self.assertEqual(len(pairs),len(scope.PREC))
        names = list(sdk)
        keys = names[names.index('B_Keyword_Begin')+1:names.index('B_Keyword_End')]
        words = frames.seq(f'("{name}","{sdk[name]}")' for name in keys)
        code = ['import ThorFrontParser','open ThorFrontParser',
                'set_option maxRecDepth 10000','set_option maxHeartbeats 3000000',
                f'example : keywords = {words} := by decide +kernel',
                f'example : labels.length = {len(pairs)} := by decide +kernel']
        for kind,s in pairs:
            code.append(f'example : ("{kind}","{s}") ∈ labels := by decide +kernel')
            code.append(f'example : rank {{ranges := true}} "{s}" = {scope.PREC[s]} := by decide +kernel')
        run, script = self.audit
        script.write_text('\n'.join(code)+'\n',encoding='utf8')
        run(str(script))

    def test_pair_replay(self):
        # Differential sweep in the executable reader. The independent
        # reductions in check() also compare all roles and Rust observations.
        run, script = self.audit
        script.write_text('''import ThorFrontParse
def dumpPackets (paths : List String) : IO Unit := do
  for path in paths do
    let raw ← IO.FS.readBinFile path
    let some packet := ThorFrontParse.derive (raw.data.toList.map UInt8.toNat)
      | throw (IO.userError s!"unsupported input {path}")
    for r in packet.input.raw do
      let up := (r.parent.map toString).getD "-1"
      IO.println s!"{r.kind} {r.span.1} {r.span.2} {up} {r.name} {r.op}"
''', encoding='utf8')
        paths,expected = [],[]
        pairs = binary_pairs()
        for i in range(0,len(pairs),25):
            path = self.app/f'block{i}.thor'
            path.write_bytes(pair_source(pairs[i:i+25]).encode())
            paths.append(str(path))
            packet = json.loads(subprocess.check_output([self.parser,path],timeout=60))
            for n in packet['nodes']:
                expected.append(' '.join(str(n[key]) for key in ('kind','start','end','parent','name','op')))
        with script.open('a',encoding='utf8') as dst:
            dst.write('#eval dumpPackets '+json.dumps(paths,ensure_ascii=False)+'\n')
        actual = run(str(script))
        self.assertEqual(actual.splitlines(), expected)

    def test_expression_packets(self):
        for expression in [
                'f(a, x=2)[-i:]^ if a.b in 1..<5 else (3 + 2) ** -4',
                'a ? b + 1 : c ? a : b', 'a when test else b or_else c or_else d',
                '"one" ++\n "two" ++ "three"', 'a[lo:hi][0] + b[:][-2]',
                '-a ** -b ** c', '**xs', 'n in Box{2,3}.x + 1..<hi',
                'n not_in\n (lo..=hi)', 'x in 0..4', 'n in m + k',
                'n in Box{x=2}.x+1..<Box{4}.x', 'lo <= x && x != hi || n == k',
                'a < b || a >= c && c > b', 'a &~ b & c ~ d | e',
                'x << i + b >> j - 1', 'n % b %% m / d * z',
                'a /* α /* β */ */ + // γ\n b * c', 'a if\n b else\n c']:
            with self.subTest(expression=expression):
                self.check('package main\nv :: '+expression+'\n')

    def test_identifier_alphabet(self):
        from tools import translation_alphabet as alphabet
        # Visit every code point in both implementations. Check the generated
        # interval spelling as well as the Lean lookup over the compiled table.
        native = alphabet.intervals()
        self.assertEqual(alphabet.TABLE.read_text(encoding='utf8'), alphabet.render(native))
        run, script = self.audit
        script.write_text("""import ThorFrontLex
open ThorFrontAlphabet ThorFrontLex
#eval show IO Unit from do
  let mut start := 0
  let mut last := 0
  for c in [:0x110001] do
    let k := lookup c table
    if k != last then
      if last != 0 then IO.println s!"{start} {c-1} {last}"
      start := c
      last := k
""", encoding='utf8')
        actual = run(str(script))
        self.assertEqual([tuple(map(int, row.split())) for row in actual.splitlines()], native)

    def test_utf8_packets(self):
        # Span offsets index the original UTF-8, including the zero-width
        # synthesized name in a callback signature, not Unicode scalars.
        self.check('package main\nΔ :: int\napply :: proc(f: proc(Δ) -> Δ, x: Δ) -> Δ { return f(x) }\n',
                   mutations=[lambda d: d['nodes'][2].update(end=14),
                              lambda d: d['nodes'][2].update(name='Θ'),
                              lambda d: next(n for n in d['nodes'] if n['name']=='_').update(end=50)])
        self.check('package main\r\ncafé :: 1\r\nλ :: café\r\n变量 :: λ\r\n値2 :: 变量\r\nπ٢ :: 値2\r\n𐐀 :: π٢\r\n',
                   corrupt=True)

    def test_quoted_packets(self):
        for value in [r'"\uD800"', r"'\uDFFF'", r'"\U0000D800"', r'"test\t\"hi\"π"', r'"\\///*\x41\u03B1\U0001F332\377"',
                      '"🙂"', "'户'", "'🙂'", r"'\u0061'", r"'\''", r"'\\'",
                      '`raw\\n\n// Δ`', '```a`b\n```',
                      '"""a\n"b\\"""c\n"""']:
            with self.subTest(value=value):
                self.check('package main\nv :: '+value+'\nafter :: v\n',
                           mutations=[lambda d: d['nodes'][3].update(op='integer')])

    def test_invalid_literal_packets(self):
        literals = [r'"\q"', r'"\x1"', r'"\U00110000"', r'"\400"',
                    "''", "'ab'", "'Δμ'", '"unclosed', '"""unclosed', '`unclosed',
                    '"unfinished\\', '"line\nbreak"']
        data = [t.encode() for t in literals] + [b'"\x80"', b'"\xf0\x9f"', b'\xc0\x80',
                                                 b'\xce', b'\xed\xa0\x80', '🙂'.encode()]
        code = ['import ThorFrontParse', 'open ThorFrontParse', 'set_option maxRecDepth 10000']
        for text in data:
            raw = list(b'package main\nv :: '+text+b'\n')
            code.append(f'example : derive {raw} = none := by decide +kernel')
        run, script = self.audit
        script.write_text('\n'.join(code)+'\n', encoding='utf8')
        run(str(script))

    def test_number_packets(self):
        for expr in ('0b1010 + 0o17 + 0d42 + 0zAB + 0xC_AFE', '0x7E-1',
                     '0h3c00 + 0h3f80_0000 + 0h3ff0000000000000',
                     '0.25 + .75 + 3.', '1e-3 + 4.0E+5', '1i + 2.5j + 4e2k',
                     'n in 1..<4', 'n not_in 0..=3'):
            with self.subTest(expr=expr):
                self.check('package main\nv :: '+expr+'\n', mutations=[
                    lambda d: next(n for n in d['nodes'] if n['kind']=='Literal').update(op='rune')])

    def test_interpolation_packets(self):
        for value in ['f"{{hi}} {π:0{width}d}"', 'f!"{a[:]}"', 'f"{s[1:3]}"',
                      'f"{f"{x}"}"', 'f"{call("}")}"', 'f"{x:.{n}f}"',
                      'f"{{ {n /* } */ + 2} }}"', 'f`raw {Δ}`']:
            with self.subTest(value=value):
                self.check('package main\nv :: '+value+'\n', mutations=[
                    lambda d: d['features'].pop(), lambda d: d['nodes'][3]['lists']['args'].clear()])

    def test_syntax_boundaries(self):
        for source in [
            'v :: a ? b // keep the colon\n    : c',
            'v :: a ? b\n    : c ? d\n    : e',
            'f :: proc() {#switch {case true: k :: 2\ncase: k :: 3\n}\n}',
            'f :: proc() { b := new(map[typeid]fmt.Word); v := b->apply(1) }',
            'f :: proc() { for code in set[int]{1,2} { x := transmute(u64)code } }',
            'f :: proc() { x := [2][3]int{}; apply(proc(x:int)->int {return x}) }',
            'f :: proc() { x := [i*2 for i in 0..<4 if i > 1] }',
            'f :: proc() { x := #run g(2); y := #runtime h(x) }',
            '@(private="file")\nRow :: struct { x: int `Title`, y: int "other" }',
        ]:
            with self.subTest(source=source):
                self.check('package main\n'+source+'\n', corrupt=True)

    def test_using_parameter(self):
        for ptr in ['','^']:
            with self.subTest(ptr=ptr):
                self.check('package main\nR :: struct { value: int }\n'
                           'f :: proc(using r: '+ptr+'R) { n := value; { value := 7; n = value } }\n',
                           mutations=[lambda d: next(n for n in d['nodes'] if n.get('using_field'))
                                      .update(using_field=False)])

    def test_additional_types(self):
        for body in [
                'M :: #row_major matrix[2,3]f32\nf :: proc(m: M) { n := m[1,2] }',
                'N :: #column_major matrix[3,2]f64',
                'U :: union($T: typeid) { T, int }\nf :: proc(x: U) { i, ok := x.(int) }',
                'P :: [^]int\nf :: proc(xs: [^]int) { v := xs[1] }',
                'Flags :: bit_field u8 { first: bool | 1, rest: u8 | 7 }',
                'f :: proc(obj: Choice) { switch v in obj {\ncase int: use(v)\ncase:\n} }',
                'f :: proc() { using thing\n x: int = --- }',
                'foreign import lib "system:lib"\nforeign lib { f :: proc(n: int) -> int --- }',
                'foreign import lib {"a", "b"}']:
            with self.subTest(body=body):
                self.check('package main\n'+body+'\n', corrupt=True)

    def test_nonlocal_exits_and_overloads(self):
        for body in ['choose :: proc{left, right}',
                     'f :: proc() -> bool { x := g() or_return; return x }',
                     'f :: proc() { for { x := g() or_break; use(x) } }',
                     'f :: proc() { for { x := g() or_continue; use(x) } }']:
            with self.subTest(body=body):
                self.check('package main\n'+body+'\n', corrupt=True)

    def test_secondary_ranges(self):
        run, script = self.audit
        code = ['import ThorFrontGrammar', 'open ThorFrontGrammar',
                'set_option maxRecDepth 16000', 'set_option synthInstance.maxSize 256']
        for i,source in enumerate([
                '// lead\npackage main\n/* one /* two */ three */\n'
                'x :: "// string /* nested */"\ny :: `// raw`\n// tail',
                'package main\nf :: proc(#mut xs: []int, #ro ys: []int) {\n'
                '  view :> ys[:]; tmp ~:= make([]int, 4)\n'
                '  for x in view do use(x)\n}\n',
                'package main\nf :: proc() { a~, b~, c := pair(); d, e /*π*/ ~ :> f() }\n',
                'package main\nf :: proc(x: int, text :> #caller_expression(x)) {}\n',
                'package main\nx :: "do" /*do*/\n// do\nmain :: proc() {}\n']):
            self.source.write_bytes(source.encode())
            packet,_ = self.read(self.source)
            self.assertFalse(packet['diagnostics'])
            def encode(key):
                return '['+','.join('('+','.join(map(str,row))+')' for row in packet[key])+']'
            fields = [encode(k) for k in ('comments','do_tokens','immutables','scoped',
                                        'auto_parameters','mut_parameters','ro_parameters')]
            code.extend([f'def ds{i} : Details := ⟨{",".join(fields)}⟩',
                         f'def actual{i} := (detailed {list(source.encode())}).map Prod.snd',
                         f'#guard decide (actual{i} = some ds{i})',
                         f'#guard decide (actual{i} ≠ some {{ ds{i} with comments := [(0,0)] }})'])
        script.write_text('\n'.join(code)+'\n',encoding='utf8')
        run(str(script))

    def test_projected_metadata(self):
        self.check('package main\na : int\nb := 3\nT :: struct #packed { x: int "Count" }\n'
                   'f :: #force_inline fn(x: int) -> int { x }\n'
                   'g :: proc(a: ..int) { #no_bounds_check n := a[0] }\n', mutations=[
            lambda d: next(n for n in d['nodes'] if n.get('field_tag')).update(field_tag='"Wrong"'),
            lambda d: next(n for n in d['nodes'] if n.get('struct_flags')).pop('struct_flags'),
            lambda d: next(n for n in d['nodes'] if n['variadic']).update(variadic=False),
            lambda d: next(n for n in d['nodes'] if n['bounds_check']).update(bounds_check=0)])
        self.check('package main\nBox :: struct { x: int }\nf :: proc(a: int) { switch a { case: return } }\n',
                   mutations=[
            lambda d: next(n for n in d['nodes'] if n.get('kind') == 'Field').update(subtype_field=True),
            lambda d: next(n for n in reversed(d['nodes']) if n['kind'] == 'Field').update(by_ptr=True),
            lambda d: next(n for n in d['nodes'] if n['kind'] == 'Switch').update(partial=True),
            lambda d: next(n for n in d['nodes'] if n['kind'] == 'Block').update(type_assert_check=-1),
            lambda d: next(n for n in d['nodes'] if n['kind'] == 'Block').update(type_assert_check=1)])
        self.check('package main\nx :: f!"{v}"\ny :: #partial switch c { case 1: 2 }\n',
                   mutations=[lambda d: d['features'][0].update(manual_lifetime=False),
                              lambda d: d['features'][1].update(partial=False)])

    def test_grammar_derivation(self):
        # Build a lexical and syntactic derivation without assuming that
        # the scanner, declaration reader or file reader succeeded.
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
-- All older readers call this entry point, including at a nonzero
-- offset following header tags. The decimal token must stay whole.
example (bytes : Bytes) (pos : Nat) :
    scan bytes pos [] [] = ThorFrontLex.scan bytes pos := packetScan bytes pos
example : scan ([195,169,32] ++ word "1.25e-3 /* a /* b */ */\n") 8 [] [] =
    some [⟨[195,169],8⟩,tok "1.25e-3" 11,tok ";" 34] := by decide +kernel
def raw := word "package a\nx :: 3\n"
def codeTokens := [tok "x" 10, tok ":" 12, tok ":" 13, tok "3" 15, tok ";" 16]
def fileTokens := tok "package" 0 :: tok "a" 8 :: tok ";" 9 :: codeTokens
def decl := constant (tok "x" 10) [] (build "Literal" (15,16) (op := "integer")) 13
theorem spell : Lexical raw 0 [] [] .code fileTokens := by
  unfold raw word
  repeat first
    | apply Lexical.endCode
    | apply Lexical.newline
    | refine Lexical.whitespace (by decide) ?_
    | refine Lexical.wordByte (by simp [ordinary]) (by decide) ?_
    | refine Lexical.symbol (by simp [ordinary]) (by decide) (by decide) ?_
def pathToken := tok "\"lib\"" 7
def members := [tok "left" 15, tok "right" 21]
theorem selectedNames : Selection [tok "left" 15,tok "," 19,tok "right" 21] members (tok ";" 26) :=
  .more _ 19 _ _ _ (by decide) (.last _ 26 (by decide))
example (tail : Tokens) (ds : List Item) (rest : Body tail ds) :
    Body ([tok "import" 0,pathToken,tok "/" 13,tok "left" 15,tok "," 19,tok "right" 21] ++
      tok ";" 26::tail)
      (importTree (tok "import" 0) pathToken none (selection (tok "/" 13) members)::ds) :=
  .pick 26 (.plain 0 pathToken 13 _ members (by constructor <;> decide) ⟨26,selectedNames⟩) rest
theorem body : Body codeTokens [decl] := by
  exact Body.decl (x := tok "x" 10) (y := tok ":" 12) (xs := []) (more := []) (rhs := [tok "3" 15])
    13 16 (by unfold regular; decide) (by decide) (.one _ 12 (by decide))
    (.scalar (by constructor <;> decide) (.lit (by decide) (by decide) (by decide) (by decide))) .empty
example : derive raw = some (exportTree raw (fileTree raw 0 (tok "package" 0) (tok "a" 8) [decl])) :=
  source (by decide) rfl (by decide) spell rfl (by decide) body
example (tail : Tokens) (i : Nat) :
    let xs := [tok "#" 0,tok "force_inline" 1,tok "proc" 15,tok "(" 19,tok ")" 20,
               tok "{" 22,tok "}" 23] ++ tok ";" i::tail
    value xs.length xs =
      some (Item.mk (checkedMode (ThorFrontGrammar.procedure 15 20 22 23 []) "force_inline"),
        tok ";" i::tail) :=
  initializerRead (.mark 0 (tok "force_inline" 1) rfl (.procedure 15 19 20 22 23)) i tail
""", encoding='utf8')
        run(str(script))

    def test_typed_derivation(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def raw := word "package a\nid :: fn(x:int,y:int)->int{x}\n"
def p : Formal := ⟨tok "x" 19,20,tok "int" 21,by constructor <;> decide,by constructor <;> decide⟩
def q : Formal := ⟨tok "y" 25,26,tok "int" 27,by constructor <;> decide,by constructor <;> decide⟩
def result := ret 37 38 [nameTree (tok "x" 37)]
def rhs := [tok "fn" 16,tok "(" 18,tok "x" 19,tok ":" 20,tok "int" 21,tok "," 24,
  tok "y" 25,tok ":" 26,tok "int" 27,tok ")" 30,tok "->" 31,tok "int" 33,tok "{" 36,
  tok "x" 37,tok "}" 38]
def procTree := typedProcedure 16 30 p [(24,q)] (tok "int" 33) 36 38 result
def tokens := tok "id" 10::tok ":" 13::tok ":" 14::(rhs ++ [tok ";" 39])
def decl := constant (tok "id" 10) [] procTree 14
def scanned := [tok "package" 0,tok "a" 8,tok ";" 9,tok "id" 10,tok ":" 13,tok ":" 14] ++
  rhs.take 10 ++ [tok "-" 31,tok ">" 32] ++ rhs.drop 11 ++ [tok ";" 39]
theorem spelling : Lexical raw 0 [] [] .code scanned := by
  unfold raw word
  repeat first
    | apply Lexical.endCode
    | apply Lexical.newline
    | refine Lexical.whitespace (by decide) ?_
    | refine Lexical.wordByte (by simp [ordinary]) (by decide) ?_
    | refine Lexical.symbol (by simp [ordinary]) (by decide) (by decide) ?_
theorem implicitBody : Body tokens [decl] := by
  have val : TailWord (tok "x" 37) (nameTree (tok "x" 37)) :=
    ⟨⟨by constructor <;> decide,.ref (by decide),by decide⟩,by decide⟩
  exact Body.decl (x := tok "id" 10) (y := tok ":" 13) (xs := []) (more := []) (rhs := rhs)
    14 39 (by unfold regular; decide) (by decide) (.one _ 13 (by decide))
    (.typed 16 18 p [(24,q)] 30 31 36 (t := tok "int" 33) (by constructor <;> decide)
      (.implicit val (.direct 38))) .empty
example : derive raw = some (exportTree raw (fileTree raw 0 (tok "package" 0) (tok "a" 8) [decl])) :=
  sourceGrammar (by decide) ⟨Nat.le_refl 0,.done rfl⟩ spelling (groupedAll scanned)
    (kw := tok "package" 0) (pkg := tok "a" 8) (semi := tok ";" 9)
    (linesAll raw 0 _) (by decide) implicitBody

-- The next declaration's tokens are arbitrary. This includes nested
-- directives and a semicolon before the closing brace.
example (tail : Tokens) (s : Nat) :
    let ts := [tok "#" 0,tok "force_inline" 1,tok "proc" 14,tok "(" 18,tok "x" 19,tok ":" 20,
      tok "int" 21,tok ")" 24,tok "->" 25,tok "int" 27,tok "{" 30,tok "return" 31,tok "x" 38,
      tok ";" 39,tok "}" 40] ++ tok ";" s::tail
    value ts.length ts = some (Item.mk (checkedMode
      (typedProcedure 14 24 p [] (tok "int" 27) 30 40 (ret 31 39 [nameTree (tok "x" 38)]))
      "force_inline"),tok ";" s::tail) :=
  initializerRead (.mark 0 (tok "force_inline" 1) rfl
    (.typed 14 18 p [] 24 25 30 (t := tok "int" 27) (by constructor <;> decide)
      (.explicit false 31 (t := tok "x" 38) ⟨by constructor <;> decide,.ref (by decide),by decide⟩
        (.separated 39 40)))) s tail
""", encoding='utf8')
        run(str(script))

    def test_signature_boundaries(self):
        self.check('package main\nf :: proc "c" (x: int) -> int --- // no body\n'
                   'g :: proc(x: int) -> ! { panic("oops") }\n'
                   'h :: proc "c" (x: int) -> ! ---', mutations=[
            lambda d: next(n for n in d['nodes'] if n['diverging']).update(diverging=False),
            lambda d: next(n for n in d['nodes'] if n['kind']=='ProcedureType').update(diverging=True),
            lambda d: next(n for n in d['nodes'] if n['kind']=='Procedure').update(end=22)])
        self.check('package main\nf :: proc() {\n x: int = ---\n y := 3\n }\n')
        self.check('package main\nid :: fn(x:int,y:int)->int{x}\n'
                   'copy :: #force_inline proc(x:int)->int{return x;}\n', mutations=[
            lambda d: next(n for n in d['nodes'] if n['kind']=='Return').update(start=36),
            lambda d: next(n for n in d['nodes'] if n['name']=='y').update(name='x'),
            lambda d: next(n for n in d['nodes'] if n['kind']=='ProcedureType')['roles'].pop('results')])

    def test_formal_matrix(self):
        # Differential coverage beyond the inductive fragment. Keep the
        # generated source beside each failure. Small kernel reductions
        # above independently check explicit and implicit return shapes.
        groups = ['x: int', 'x,y: int', 'x: int, y: int', 'x: int,', 'using x: int',
                  '#any_int x: int', '#ro x: int', '#mut x: int', 'x := 1', 'x :> 2',
                  'x: int = 3', 'x: ..int', 'x: $T', '_: int', 'x: proc(y:int)->int',
                  'x: ^int', 'x: []int', 'x: [2]int']
        # These fixtures exercise syntax only, including names that the
        # type checker would reject. No generated program is executed.
        cases = [f'f :: {kw}({params}) -> int {{ {body} }}'
                 for params in groups for kw, body in [('fn','x'),('proc','return x')]]
        cases.extend(f'f :: proc(x:int) -> {result} {{ {body} }}'
                     for result, body in [('(a:int,b:int)','return'), ('(int,int)','return x,x'),
                                          ('(int,)','return x'), ('!','panic("oops")'), ('T','return x')])
        cases.extend('f :: '+value for value in [
            'proc "c" (x: int) -> int ---', 'proc(x: int) -> int { return x; }',
            'fn(x:int) -> int { y:=x; y }', 'fn(x:int) -> int { x; }',
            'proc(x:int) -> int where x>0 { return x }', 'fn(x:int) -> int { return x }',
            'proc(x:int) -> int { if x==2 {return x}; return x+1 }',
            'proc(x:int) -> int { defer g(x); return x }'])
        cases.extend(f'f :: {keyword}({args}) -> T {{ {prefix}x0{end} }}\nnext :: 1'
                     for n, (keyword, prefix), end in itertools.product(
                         (1, 3, 8), [('proc','return '), ('fn','return '), ('fn','')], ['', ';'])
                     for args in [', '.join(f'x{i}: T' for i in range(n))])
        # Cross the iteration syntax with arm termination, body lengths,
        # selectors and nesting. In a numeric range the value may be typed.
        loops = ['n in 0..<3', 'n: int in 1..=4', '(n: int) in 0..<4',
                 '_, n in xs', 'x, (n: int) in xs', '&x, (n: int) in xs']
        switches = ['switch n { case 0: case: break }',
                    'switch n { case < 1, 2: continue; case: }',
                    'switch { case n == 0: use(n); break; case: continue }',
                    'switch n { case: if n > 0 { use(n) } }']
        cases.extend(f'f :: proc() {{ for {head} {{ {branch} }} }}'
                     for head, branch in itertools.product(loops, switches))
        self.compare_declarations(cases)

    def test_preparation_and_control_derivations(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontGrammar ThorFrontParse
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def cfg : ThorPackage.Config := ⟨[],word "app",word "darwin",word "arm64"⟩
def sourceBytes := word "#+build darwin\r\npackage main\n/* a /* b */ c */ x :: f\"{y}\"\n"
def ts := [tok "package" 16,tok "main" 24,tok ";" 28,tok "x" 47,tok ":" 49,tok ":" 50,
           tok "f\"{y}\"" 52,tok ";" 58]
def tags : ThorPackage.FileTags :=
  {offset := 16, lines := [word "#+build darwin\r"],selection := [(0,15)]}
example : Prepared cfg false sourceBytes tags (some ts) :=
  prepareExact.mp (by decide +kernel)
example : ∀ info tokens, ¬Prepared cfg false (word "#+build darwin") info tokens :=
  prepareRejected.mp (by decide +kernel)
example : ∀ info tokens, ¬Prepared cfg false (word "/* missing close") info tokens :=
  prepareRejected.mp (by decide +kernel)
example : ∀ info tokens, ¬Prepared cfg false (word "f\"{missing}\" + \"") info tokens :=
  prepareRejected.mp (by decide +kernel)
example : ¬Lexical (word "`abc") 5 [] [] .code [] := by
  rw [← scanExact]
  decide +kernel
example : ¬Lexical (word "x") 5 [] [] .code [tok "x" 4,tok ";" 6] := by
  rw [← scanExact]
  decide +kernel

def lhs := tok "i" 4
def zeroName := tok "start" 9
def testName := tok "ready" 16
def delta := tok "step" 28
def first := binding lhs 7 [nameTree zeroName] (nameTree zeroName)
def bump := assignClause (tok "i" 23) (tok "+=" 25) [nameTree (tok "i" 23)] [nameTree delta] (nameTree delta)
def update := [tok "i" 23,tok "+=" 25,delta]
def clauses := [lhs,tok ":" 6,tok "=" 7,zeroName,tok ";" 14,testName,tok ";" 21] ++ update
theorem parts : ForClauses clauses (some first) [nameTree testName] [bump] := by
  refine .clauses (test := [testName]) (after := update) 21 ?_ rfl ?_ ?_
  · refine .stmt (ts := [lhs,tok ":" 6,tok "=" 7,zeroName]) 14 ?_ rfl
    refine .bind (.mk (xs := []) (y := tok ":" 6) (rhs := [tok "=" 7,zeroName])
      (by constructor; decide) (.one _ 6 (by decide)) (.inferred 7 "=" (.inl rfl) ?_ (by decide) rfl))
    exact .last (d := 1) (by decide) ⟨_,_,_,_,.scalar (by constructor <;> decide)
      (by decide) (.ref (by decide)),.done,.done⟩ rfl
  · exact .test ⟨rfl,1,⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide)
      (.ref (by decide)),.done,.done⟩,by decide⟩ (by decide)
  · refine .step (.change (right := [delta]) (tok "+=" 25) (by decide)
      (by constructor; constructor; decide; decide) ?_ ?_ (by decide) rfl)
    · exact .last (d := 1) (by decide) ⟨_,_,_,_,.scalar (by constructor <;> decide)
        (by decide) (.ref (by decide)),.stop (by constructor <;> decide),.stop (by decide)⟩ rfl
    · exact .last (d := 1) (by decide) ⟨_,_,_,_,.scalar (by constructor <;> decide)
        (by decide) (.ref (by decide)),.done,.done⟩ rfl
example : statement 1 false (tok "for" 0::(clauses ++ [tok "{" 34,tok "}" 35,tok ";" 36])) =
    some (countedLoop 0 (some first) [nameTree testName] [bump] (blockItem 34 35 []),[tok ";" 36]) :=
  commandRead (Command.count (hd := clauses) 0 34 rfl parts (.endBlock 35))

def x := tok "x" 1
def genVar := tok "x" 7
def sourceName := tok "xs" 12
def output := comprehensionTree none (tok "[" 0) (tok "for" 3) (tok "]" 14) false
  (nameTree x) [] (nameTree x) (nameTree genVar) (extent genVar) none [] [] none (nameTree sourceName) none
example : Term 2 {} 1 [tok "[" 0,x,tok "for" 3,genVar,tok "in" 9,sourceName,tok "]" 14] output [] := by
  refine ⟨output,[],output,[],.primary (.comprehension 0 ?_),.done,.done⟩
  refine .loop (hd := [x]) (vars := [genVar,tok "in" 9,sourceName,tok "]" 14])
    (ys := [sourceName,tok "]" 14]) 3 14 rfl (.plain rfl ?_)
    (.one 9 (.plain (by decide) (by decide) (by decide) rfl)) ?_
  · exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),.done,.done⟩
  · refine .unfiltered (ts := [sourceName]) rfl ?_ rfl rfl
    exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),.done,.done⟩

example : Term 1 {} 1 [x,tok "or_return" 3] (propagated (nameTree x) .returnValue 3) [] :=
  ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
    .propagate .returnValue 3 .done,.done⟩
example : Term 1 {} 1 [x,tok "." 2,tok "(" 3,tok "T" 4,tok ")" 5]
    (build "TypeAssertion" (1,6) [nameTree x,nameTree (tok "T" 4)]
      [("expr",(1,2)),("type",(4,5))]) [] := by
  refine ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),?_,.done⟩
  exact .assertType (ty := nameTree (tok "T" 4)) (d := 1) (rest := []) 2 3 5
    (.name (by decide) (by decide) (by decide) (by decide) rfl) (by decide) (by decide) .done

def defaultArm := [tok "case" 10,tok ":" 14,tok "x" 16,tok "}" 18]
example : Term 2 {} 1 (tok "#" 0::tok "switch" 1::tok "{" 8::defaultArm)
    (valueChoice (.compileTime 0 1) 18 none [nameTree (tok "x" 16)] []
      (casePayload 10 [] (nameTree (tok "x" 16)))) [] := by
  refine ⟨_,[],_,[],Head.switchForm (hd := []) (ts := defaultArm) (pick := none)
    (v := nameTree (tok "x" 16)) (vs := []) (xs := []) (r := 18)
    (propsList := casePayload 10 [] (nameTree (tok "x" 16))) (.compileTime 0 1) 8 rfl .none ?_,.done,.done⟩
  refine .arm (t := tok "x" 16) (tests := []) (rhs := [tok "}" 18]) (rest := [tok "}" 18])
    (next := [tok "}" 18]) 10 14 (.fallback 14) (by decide) ?_ (.close 18) (by decide) (.done 18)
  exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
    .stop (by constructor <;> decide),.stop (by decide)⟩

example : ∃ props, Interpolated (tok "f!\"{x:0{n}d}\"" 8) [(12,13),(16,17)] props :=
  interpolationExact.mp (by decide +kernel)
example : ¬∃ props, Interpolated (tok "f!\"{x:0{n}d}\"" 8) [(12,13)] props := by
  rw [← interpolationExact]
  decide +kernel
example : ¬ ∃ props, Interpolated (tok "f\"{x\"" 4) [] props := by
  rw [← interpolationExact]
  decide +kernel
""", encoding="utf8")
        run(str(script))

    def test_declaration_sequence(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontGrammar ThorFrontParse
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def cfg : ThorPackage.Config := ⟨[],word "app",word "darwin",word "arm64"⟩
def emptyTags : ThorPackage.FileTags := {}
def raw := word "package a\nx :: u\ny :: v\n"
def t0 := [tok "x" 10,tok ":" 12,tok ":" 13,tok "u" 15,tok ";" 16]
def t1 := [tok "y" 17,tok ":" 19,tok ":" 20,tok "v" 22,tok ";" 23]
def a := constant (tok "x" 10) [] (nameTree (tok "u" 15)) 13
def b := constant (tok "y" 17) [] (nameTree (tok "v" 22)) 20
def headTokens := [tok "package" 0,tok "a" 8,tok ";" 9]
def packetFor (ds : List Item) :=
  exportTree raw (fileTree raw 0 (tok "package" 0) (tok "a" 8) ds)

-- Derive the file in order, without calling topLevel or decls.
theorem partitioned : Entries Piece (t0++t1) [a,b] := by
  have e1 : Entry (tok "x" 10) [tok ":" 12,tok ":" 13,tok "u" 15] a :=
    .decl (x := tok "x" 10) (y := tok ":" 12) (xs := []) (rhs := [tok "u" 15])
      13 (by unfold regular; decide) (by decide) (.one _ 12 (by decide))
      (.scalar (by constructor <;> decide) (.ref (by decide)))
  have e2 : Entry (tok "y" 17) [tok ":" 19,tok ":" 20,tok "v" 22] b :=
    .decl (x := tok "y" 17) (y := tok ":" 19) (xs := []) (rhs := [tok "v" 22])
      20 (by unfold regular; decide) (by decide) (.one _ 19 (by decide))
      (.scalar (by constructor <;> decide) (.ref (by decide)))
  exact .add (rest := tok ";" 16::t1) (tail := t1) (by decide)
    ⟨⟨tok "x" 10,t0.tail.take 3,rfl⟩,4,Phrase.decl 16 e1 (by decide)⟩ (.semi rfl)
    (.add (rest := [tok ";" 23]) (tail := []) (by decide)
      ⟨⟨tok "y" 17,t1.tail.take 3,rfl⟩,32,Phrase.decl 23 e2 (by decide)⟩ (.semi rfl) .done)

theorem sharedDecls : ∀ d ∈ [a,b], Shared raw false d.tree := by
  simp [Shared, SharedList, a,b,constant,nameTree,ordinaryRow,sharedRow,build]

def originalTokens := headTokens ++ t0 ++ t1
example : selectedFile cfg false false "f.odin" raw =
      some (emptyTags,some {packetFor [a,b] with separators := []}) ∧
    detailed raw = some (packetFor [a,b],finishDetails (initialDetails originalTokens [])) := by
  have h := sharedFileFromSource (raw := raw) (name := "f.odin") (forced := false) (cfg := cfg)
    (testing := false) (tags := emptyTags) (kw := tok "package" 0) (pkg := tok "a" 8)
    (semi := tok ";" 9) (ts := t0++t1) (scanned := originalTokens) (docs := []) (first := []) (by decide)
    (.done rfl) rfl (scanExact.mp (by decide +kernel)) (groupedAll originalTokens)
    (linesAll raw 0 (join originalTokens)) rfl (by decide) rfl partitioned sharedDecls
    (prefixDocsExact.mp (by decide +kernel)) (gapsExact.mp (by decide +kernel))
  simp only [show thorMode "f.odin" false = false from by decide +kernel, Bool.false_eq_true, ite_false] at h
  exact h

theorem ordered : Entries SourceEntry (t0++t1) [a,b] := (pieceBudget partitioned).1
theorem prepared : Prepared cfg false raw emptyTags (some (headTokens++t0++t1)) :=
  prepareExact.mp (by decide +kernel)
theorem syntaxFile : FileSyntax SourceEntry raw 0 (headTokens++t0++t1) (packetFor [a,b]) :=
  .packageFile (kw := tok "package" 0) (pkg := tok "a" 8) (semi := tok ";" 9)
    (by decide) rfl (by decide) rfl ordered (by decide)
theorem observed : selectedFile cfg false false "f.thor" raw = some (emptyTags,some (packetFor [a,b])) :=
  selectionFromGrammar (.active prepared syntaxFile (.thor (by decide +kernel)))
example : FileEvidence LocalRead cfg false false "f.thor" raw emptyTags (some (packetFor [a,b])) :=
  selectionExact.mp observed
example : selectedFile cfg false false "f.odin" raw =
    some (emptyTags,some {packetFor [a,b] with separators := []}) :=
  selectionFromGrammar (.active prepared syntaxFile (.odin (by decide +kernel) (by decide +kernel)))
example : ¬FileEvidence LocalRead cfg false false "f.thor" raw emptyTags (some (packetFor [b,a])) := by
  rw [←selectionExact,observed]
  decide +kernel
example : ¬FileEvidence LocalRead cfg false false "f.thor" raw emptyTags (some (packetFor [a])) := by
  rw [←selectionExact,observed]
  decide +kernel
example : decls 1 (t0++t1) ≠ some [a,b] := by
  intro h
  have := (entriesComplete h).2
  simp at this
example : decls 2 (t0++t1) = some [a,b] :=
  entriesExact.mpr ⟨entriesMap (fun {_ _ _} d => regionRead d) ordered,by decide⟩
example : Terminates [tok "->" 0,tok "!" 2,tok "x" 4] [tok "x" 4] [tok "x" 4] :=
  .diverging (bang := tok "!" 2) (arrow := tok "->" 0) (left:=[]) rfl rfl rfl rfl
example : ¬Terminates [tok "!" 0] [] [] := by
  intro h
  cases h with
  | diverging _ eq _ _ => simp at eq
example : ¬Terminates [tok "->" 0,tok "!" 2,tok ";" 3] [tok ";" 3] [tok ";" 3] := by
  intro h
  cases h with
  | diverging no _ _ _ => exact Bool.noConfusion no

-- Diverging callback signatures can be followed immediately by another
-- declaration. The grammar cannot silently stop before a body or tags.
def diverges := annotated (build "ProcedureType" (5,16)
  [build "Fields" (10,10)] [("params",(10,10))]) [("diverging","true")]
def leading := [tok "F" 0,tok ":" 2,tok ":" 3,tok "proc" 5,tok "(" 9,tok ")" 10,
  tok "->" 12,tok "!" 15]
def fnType := constant (tok "F" 0) [] diverges 3
theorem deriveFnType (tail : Tokens) (stop : bareTail tail) :
    SourceEntry (leading++tail) fnType tail := by
  have sig : Signature (callable false 5) 0
      (tok "(" 9::tok ")" 10::tok "->" 12::tok "!" 15::tail) diverges tail :=
    .diverging (ts := tok ")" 10::tok "->" 12::tok "!" 15::tail) (fs := []) (named := false)
      9 10 12 15 (.anon (.punctuation (t := tok ")" 10)
        (rest := tok "->" 12::tok "!" 15::tail) rfl (by decide) rfl (by decide))) (.empty 10)
  exact Phrase.signature (x := tok "F" 0) (y := tok ":" 2) (xs := []) (more := []) 3
    (by unfold regular; decide) (by decide) (.one _ 2 (by decide)) sig (Nat.zero_le _) stop rfl
example : decls 1 leading = some [fnType] :=
  entriesRead (.add (rest := []) (tail := []) (by decide)
    (regionRead (deriveFnType [] (by unfold bareTail; decide)))
    (.diverging (bang := tok "!" 15) (arrow := tok "->" 12)
      (left := (leading.take 6).reverse) rfl rfl rfl rfl) .done) (by decide)
example : Entries SourceEntry (leading++(t0++t1)) [fnType,a,b] :=
  .add (by decide) (deriveFnType _ (by unfold bareTail; decide))
    (.diverging (bang := tok "!" 15) (arrow := tok "->" 12)
      (left := (leading.take 6).reverse) rfl rfl rfl rfl) ordered
example : ¬ bareTail [tok "{" 17] := by unfold bareTail; decide
example : ¬ bareTail [tok "#" 17] := by unfold bareTail; decide
example : ¬ bareTail [tok "where" 17] := by unfold bareTail; decide

def noMarks : ThorFrontGrammar.Details := ⟨[],[],[],[],[],[],[]⟩
example : detailed raw = some (packetFor [a,b],noMarks) :=
  detailedFromGrammar (d := noMarks) prepared syntaxFile (positionsExact.mp (by decide +kernel))

-- Depth witnesses 4 and 32 are both resized to the available token budget.
example : selectedFile cfg false false "f.thor" raw = some (emptyTags,some (packetFor [a,b])) ∧
    detailed raw = some (packetFor [a,b],noMarks) :=
  fileFromPieces (kw := tok "package" 0) (pkg := tok "a" 8) (semi := tok ";" 9)
    (ts := t0++t1) (by decide) prepared rfl (by decide) rfl partitioned
    (.thor (by decide +kernel)) (positionsExact.mp (by decide +kernel))
example : ¬ Piece t1 b t1 := by
  rintro ⟨⟨x,xs,eq⟩,_⟩
  have sz := congrArg List.length eq
  simp at sz
  omega
""", encoding="utf8")
        run(str(script))

    def test_position_derivation(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def doc := word "/*a/*b*/c*/ //d\r\n"
example : TriviaBytes 24 doc [(7,18),(19,22)] :=
  (triviaExact (Nat.le_refl _)).mp (by decide +kernel)
example : ¬TriviaBytes 24 doc [(7,18),(19,23)] := by
  rw [←triviaExact (Nat.le_refl _)]
  decide +kernel
example : ∀ spans, ¬TriviaBytes 6 (word "/*/**/") spans := by
  intro spans
  rw [←triviaExact (Nat.le_refl _)]
  have fail : trivia 6 6 (word "/*/**/") = none := by decide +kernel
  rw [show (word "/*/**/").length = 6 from rfl,fail]
  exact nofun
example : TokenGaps 3 (word ";\n/*x*/") [tok ";" 3, tok ";" 4] [(5,10)] :=
  gapsExact.mp (by decide +kernel)
example : ¬ TokenGaps 5 (word "x") [tok "x" 3] [] := by
  rw [←gapsExact]
  decide +kernel

def bytes := word "package m\nf :: proc(#mut x: int, #ro y: int) { d :> x; k ~:= y }\n"
def packet := (ThorFrontParse.derive bytes).get (by decide +kernel)
def wanted : Details := ⟨[],[],[(47,53)],[(55,57,58)],[],[(25,20,24)],[(37,33,36)]⟩
example : PositionEvidence bytes packet wanted :=
  positionsExact.mp (by decide +kernel)
example : ¬ PositionEvidence bytes packet {wanted with scopeMarks := [(10,57,58)]} := by
  rw [←positionsExact]
  decide +kernel
example : ¬ PositionEvidence bytes packet {wanted with muts := [(37,20,24)]} := by
  rw [←positionsExact]
  decide +kernel
example : ¬ PositionEvidence bytes {packet with separators := []} wanted := by
  rw [←positionsExact]
  decide +kernel
example : ¬ PositionEvidence bytes packet {wanted with immutables := []} := by
  rw [←positionsExact]
  decide +kernel

-- When two fields enclose the same edit, only the innermost qualifies.
def emptyMarks : Details := ⟨[],[],[],[],[],[],[]⟩
def baseRow := packet.input.raw.head (by decide +kernel)
def pair := {packet with input := {packet.input with raw :=
  [{baseRow with kind := "Field", span := (0,24)}, {baseRow with kind := "Field", span := (4,16)}]}}
example : Marked pair [] 8 10 emptyMarks {emptyMarks with auto := [(4,8,10)]} .automatic :=
  markExact.mp (by decide +kernel)
example : ¬Marked pair [] 8 10 emptyMarks {emptyMarks with auto := [(0,8,10)]} .automatic := by
  rw [←markExact]
  decide +kernel
example : ¬Marked pair [] 8 10 emptyMarks emptyMarks .mutableParam := by
  rw [←markExact]
  decide +kernel
example : ¬Marked pair [] 8 10 emptyMarks emptyMarks .readOnlyParam := by
  rw [←markExact]
  decide +kernel
""", encoding="utf8")
        run(str(script))

    def test_compound_types(self):
        self.compare_declarations([
            'R :: struct { v: #column_major matrix[R,C]f32, seen: set[lib.Key] }',
            'R :: struct { field: lib.Box(T), other: ^Pair(int, string) }',
            'Flags :: bit_set[0..<8; u8]',
            'Flags :: bit_set[Color]',
            'Flags :: bit_field u16 { lo: u8 | N, hi: u8 | 8, }',
            'visit :: proc(xs: []lib.Box(int), t: set[int]) -> lib.Box(int) { return xs[0] }',
        ])
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

-- Dimensions, bit widths and type arguments end at distinct delimiters.
def dims := [tok "matrix" 11,tok "[" 17,tok "R" 18,tok "," 19,tok "C" 20,tok "]" 21,
             tok "T" 22,tok ";" 23]
def matrixNode := build "MatrixType" (11,23)
  [nameTree (tok "R" 18),nameTree (tok "C" 20),nameTree (tok "T" 22)]
  [("columns",(20,21)),("elem",(22,23)),("rows",(18,19))]
theorem matrixRule : Ty 2 dims matrixNode [tok ";" 23] := by
  refine Ty.matrix (n := 1) (d := 1) (q := 1) (ts := dims.drop 2) (more := dims.drop 4)
    (xs := dims.drop 6) 11 17 19 21 ?_ (by decide) ?_ (by decide)
    (.name (by constructor <;> decide) (by decide) (by decide))
  all_goals
    exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .stop (by constructor <;> decide),.stop (by decide)⟩
example : typeTree 3 (tok "#" 0::tok "row_major" 1::dims) =
    some (tagged (build "HelperType" (0,23) [matrixNode] [("expr",(11,23))] [] "row_major")
      "MatrixRowMajor",[tok ";" 23]) :=
  typeRead (Ty.layout 0 1 true matrixRule) (by decide)
example : typeTree 2 dims ≠ some (build "MatrixType" (11,23)
    [nameTree (tok "C" 20),nameTree (tok "R" 18),nameTree (tok "T" 22)]
    [("columns",(20,21)),("elem",(22,23)),("rows",(18,19))],[tok ";" 23]) := by
  rw [typeRead matrixRule (Nat.le_refl 2)]
  intro h
  have bad := congrArg (fun t => match t with | Tree.node _ cs _ _ => cs.map Tree.span)
    (Prod.mk.inj (Option.some.inj h)).1
  exact (by decide +kernel : ¬ [(18,19),(20,21),(22,23)] = ([(20,21),(18,19),(22,23)] : List (Nat × Nat))) bad

def qual := typeSelector (tok "lib" 4) (tok "Box" 8)
def instanceNode := build "Call" (4,14) [qual,nameTree (tok "T" 12)]
  [("callee",(4,11))] [("args",[(12,13)])]
def values := [tok "set" 0,tok "[" 3,tok "lib" 4,tok "." 7,tok "Box" 8,tok "(" 11,
               tok "T" 12,tok ")" 13,tok "]" 14]
example : Ty 2 values (featureTree "SetType" "__thor_set_type" 0 15 [instanceNode]) [] := by
  refine Ty.set (d := 1) 0 3 14 (.qualified 7 (by constructor <;> decide) (by decide)
    (.apply (xs := values.drop 6) (d := 1) 11 13 (.last (by decide) (by decide) ?_) (by decide)))
  exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
    .stop (by constructor <;> decide),.stop (by decide)⟩

def flags := [tok "bit_set" 0,tok "[" 7,tok "E" 8,tok ";" 9,tok "u8" 10,tok "]" 12]
example : Ty 2 flags (build "BitSetType" (0,13) [nameTree (tok "E" 8),nameTree (tok "u8" 10)]
    [("elem",(8,9)),("underlying",(10,12))]) [] := by
  refine Ty.bitsAs (d := 1) (n := 1) (ts := flags.drop 2) (xs := flags.drop 4)
    0 7 9 12 ?_ (by decide) (.name (by constructor <;> decide) (by decide) (by decide))
  exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
    .stop (by constructor <;> decide),.stop (by decide)⟩

def fieldsIn := [tok "bit_field" 0,tok "u8" 10,tok "{" 13,tok "x" 15,tok ":" 16,
                 tok "u8" 18,tok "|" 21,tok "N" 23,tok "}" 25]
def bitRow := build "Field" (15,24)
  [nameTree (tok "x" 15),nameTree (tok "u8" 18),nameTree (tok "N" 23)]
  [("bit_size",(23,24)),("type",(18,20))] [("names",[(15,16)])]
example : Ty 2 fieldsIn (build "BitFieldType" (0,26) [nameTree (tok "u8" 10),bitRow]
    [("base",(10,12))] [("fields",[(15,24)])]) [] := by
  refine Ty.bitField (d := 1) (q := 1) (fieldsIn := fieldsIn.drop 3) (i := 25) 0 13
    (.name (by constructor <;> decide) (by decide) (by decide)) (.last ?_)
  refine BitMember.mk (width := nameTree (tok "N" 23)) (tail := [tok "}" 25])
    (x := tok "x" 15) (xs := fieldsIn.drop 5) (more := fieldsIn.drop 7) (k := 1) 16 21 (by decide) (by decide)
    (.name (by constructor <;> decide) (by decide) (by decide)) ?_ (by decide)
  exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
    .stop (by constructor <;> decide),.stop (by decide)⟩
""", encoding="utf8")
        run(str(script))

    def test_aggregate_derivation(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def unitSig (p r : Nat) :=
  let empty := build "Fields" (r,r)
  build "ProcedureType" (p,r+1) [empty] [("params",empty.span)]
theorem emptyArgs (p l r : Nat) (ts : Tokens) (no : starts "->" ts = false) :
    Signature (callable false p) 0 (tok "(" l::tok ")" r::ts) (unitSig p r) ts := by
  exact Signature.none (ts := tok ")" r::ts) (fs := []) (named := false) l r
    (.anon (.punctuation (t := tok ")" r) (rest := ts) (by cases ts <;> rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl)))
    (.empty r) no

def recordTokens := [tok "cb" 12,tok ":" 14,tok "proc" 16,tok "(" 20,tok ")" 21,tok "}" 22]
def cbField := recordEntry [tok "cb" 12,tok ":" 14] [nameTree (tok "cb" 12)] (unitSig 16 21) none
def row := recordTree 5 [] 12 22 [cbField] []
example : Initializer (tok "struct" 5::tok "{" 11::recordTokens) row := by
  refine .definition (d := 2) (by decide) (by decide) (by decide) rfl ?_ (by decide)
  intro i tail
  let rest := tok "}" 22::tok ";" i::tail
  refine .record (d := 0) (q := 1) (x := tok "cb" 12) (xs := tok ":" 14::tok "proc" 16::
    tok "(" 20::tok ")" 21::rest) (labels := tok "{" 11::(recordTokens ++ tok ";" i::tail))
    5 11 (.bare rfl) (.stop 11) (.last ?_)
  exact RecordField.mk (pre := [tok "cb" 12,tok ":" 14]) (ts := tok "proc" 16::tok "(" 20::
    tok ")" 21::rest) (.single 14 (by constructor <;> decide)) rfl rfl rfl rfl
    (.callback false 16 (emptyArgs 16 20 21 rest rfl)) (.close 22)

def funTokens := [tok "proc" 6,tok "(" 10,tok ")" 11,tok "{" 13,tok "}" 14,tok ";" 15]
def fnValue := routineTree 6 (unitSig 6 11) (blockItem 13 14 [])
example : statement 1 false (tok "f" 0::tok ":" 2::tok "=" 3::funTokens) =
    some (binding (tok "f" 0) 3 [fnValue] fnValue,[tok ";" 15]) := by
  refine commandRead (Command.localBinding (.mk (xs := []) (y := tok ":" 2)
    (rhs := tok "=" 3::funTokens) (by constructor; decide) (.one _ 2 (by decide))
    (.inferred 3 "=" (.inl rfl) (.last (d := 1) (by decide) ?_ rfl) (by decide) rfl)))
  refine ⟨fnValue,[tok ";" 15],_,_,.procedure false 6 10 ?_,
    .stop (by constructor <;> decide),.stop (by decide)⟩
  exact InlineRoutine.literal (args := [tok ")" 11,tok "{" 13,tok "}" 14,tok ";" 15])
    false 6 10 13 14 (emptyArgs _ _ _ _ rfl) (by decide) (.endBlock 14)

def value := nameTree (tok "y" 9)
example : Term 2 {} 1 [tok "R" 0,tok "{" 1,tok "cb" 2,tok "=" 5,tok "y" 9,tok "}" 10]
    (construct (nameTree (tok "R" 0)) 1 10 [keyed (nameTree (tok "cb" 2)) value]) [] := by
  refine ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),?_,.done⟩
  refine .compound (i := 10) (rest := []) 1 rfl rfl (.named (rhs := [tok "y" 9,tok "}" 10])
    5 (by decide) (by decide) ?_ ?_) (by decide) .done
  all_goals exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
    .stop (by constructor <;> decide),.stop (by decide)⟩
""", encoding='utf8')
        run(str(script))

    def test_aggregate_declarations(self):
        # Parse and compare without running type checking on the fixture
        # names. Exercise combinations rather than only isolated features.
        cases = [
            'R :: struct {}', 'R :: struct #packed #all_or_none {x,y: int, z: []T,}',
            'R :: struct {x: int `json:"point"`, y: ^V}',
            'R :: struct($T: typeid) {value: T, next: ^R(T)}',
            'Item :: union {int, string, []byte,}', 'Color :: enum { Red, Blue = 4, Black, }',
            'Callback :: #type proc(x: int) -> int',
            'f :: proc() { cb := fn(x:int) -> int { x+1 }; use(cb) }',
            'f :: proc() { use(proc(x:int) { sink(x) }) }',
            'f :: fn() -> int { cb := proc() -> int {return 2}; cb() }',
            'f :: proc() -> proc() -> int { return proc() -> int { return 1 } }',
            'f :: proc() { cb := proc() { inner := fn() -> int { 3 }; use(inner()) }; cb() }',
            'f :: proc() { xs := []R{{x=1}, {x=2},}; use(xs[0].x) }',
            'f :: proc() { p := P{a = {x=1}, b = {y=2}}; use(p.a) }',
            'v :: Pair(int){left = 3, right = 4}.left',
            'v :: pkg.Pair{1,2,}', 'v :: [3]int{1,2,3}', 'a :: [N+2]int',
            'v :: [2][2]int{{1,2},{3,4}}', 'v :: []int{1,2}[0]',
        ]
        types = ['^T','[]int','[N+2]int','map[string][]V','proc(x:int)->int',
                 'proc(x:proc()->int)->(n:int,ok:bool)','struct {x:int}', 'union {int, string}']
        cases.extend(f'R :: struct {{ value: {ty}, tag: int }}' for ty in types)
        cases.extend(f'run :: proc(arg: {ty}) -> {ty} {{ return arg }}' for ty in types)
        self.compare_declarations(cases)

    def test_contextual_forms(self):
        # Grammar coverage includes expressions the type checker handles later.
        forms = [
            'for {}', 'for ;; {}', 'for ; ready; {}', 'for ;; i += 1 {}',
            'for i := 0; i < n; i += 1 { visit(i) }',
            'for i = 0; i < n; i = i + 1 do visit(i)',
            'for n in 1..<4 do visit(n)',
            'if i := find(); i >= 0 { use(i) }',
            'if x { a() } else if y { b() } else { c() }',
            'switch v in obj {case int: use(v); case string: log(v); case: }',
            'switch x := read(); x {case 0: stop(); case: next() }',
            '#switch {case ready: run(); case: wait() }',
            '#switch mode {case 1: run(); case: wait() }',
            '#bounds_check { p := xs[i] }', '#no_bounds_check use(xs[0])',
        ]
        self.compare_declarations(['f :: proc() { '+item+' }' for item in forms])

    def test_contextual_terms(self):
        exprs = ['x in ys', 'x not_in [a,b]', 'x in lo..<hi', 'x not_in lo..=hi',
                 'get() or_else x', 'get() or_else (x)', 'get() or_else (x,y)',
                 'f"before {x} after"', 'f!"{f"{n}"}"',
                 'f"{value:{width}d}"', 'f`{n} {m}`', '[x for x in xs]',
                 '[x*x for x in 1..<5 if x>1]', '[..x for x in xs]',
                 '[x for x, (i: int) in xs if i>0]', '[x for x: int in 1..<5]',
                 '[]int{x for x in xs}', 'map[int]int{x = x*x for x in xs}',
                 'foo([x for x in xs])[0]', 'f"{(get() or_else x)}"']
        self.compare_declarations(['f :: proc() { y := '+item+' }' for item in exprs])

    def test_postfix_and_directive_forms(self):
        exprs = ['lookup() '+op for op in ('or_return','or_panic','or_continue','or_break')]
        exprs += ['obj.(T)','obj.([]T)[0]', 'node->visit(x)', 'cast(int) value', 'transmute(u32) value',
                  '&value', '!ready', '~bits', '+n', 'context', 'context.allocator',
                  '[dynamic]int{1,2}', '[?]int{1,2}', 'set[int]{1,2}', '#defined(Name)',
                  '#switch mode { case 0: 4; case: 5 }',
                  '#switch { case true: 4; case: 5 }',
                  '#partial switch mode { case 0: 4 }', 'switch { case ok: 4; case: 5 }']
        self.compare_declarations(['f :: proc() { y := '+item+' }' for item in exprs])

    def compare_declarations(self, cases):
        code = ['import ThorFrontGrammar', 'open ThorFrontParse', 'set_option maxRecDepth 16000']
        for i, decl in enumerate(cases):
            src = ('package main\n'+decl+'\n').encode()
            self.source.write_bytes(src)
            result = subprocess.run([self.parser, self.source], capture_output=True, timeout=60)
            self.assertEqual(result.returncode, 0, (decl, result.stdout[:400]))
            raw = result.stdout
            packet = json.loads(raw)
            self.assertFalse(packet['diagnostics'], decl)
            code.append(f'#eval if agrees {list(src)} ({packet_literal(packet)}) '
                        f'then IO.println "ok" else IO.println "{i}"')
        run, script = self.audit
        script.write_text('\n'.join(code)+'\n', encoding='utf8')
        results = run(str(script)).splitlines()
        self.assertEqual(len(results), len(cases))
        for case, status in zip(cases, results):
            with self.subTest(source=case):
                self.assertEqual(status, 'ok')

    def test_procedure_derivation(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
def unitSig (p r : Nat) :=
  let empty := build "Fields" (r,r)
  build "ProcedureType" (p,r+1) [empty] [("params",empty.span)]
theorem emptyArgs (p l r : Nat) (ts : Tokens) (no : starts "->" ts = false) :
    Signature (callable false p) 0 (tok "(" l::tok ")" r::ts) (unitSig p r) ts := by
  exact Signature.none (ts := tok ")" r::ts) (fs := []) (named := false) l r
    (.anon (.punctuation (t := tok ")" r) (rest := ts) (by cases ts <;> rfl) (of_decide_eq_true rfl) rfl (of_decide_eq_true rfl)))
    (.empty r) no


def abi := tok "\"c\"" 10
def tag := [tok "#" 26,tok "optional_ok" 27]
def blockTokens := [tok "{" 39,tok "}" 40,tok ";" 41]
def after := tok "where" 17::tok "ok" 23::(tag ++ blockTokens)
def headTokens := [tok "proc" 5,abi,tok "(" 14,tok ")" 15] ++ after
def sig := conventionTree abi (unitSig 5 15)
def actual := resultModes sig ["optional_ok"]
def chosen := procedureTree 5 actual [nameTree (tok "ok" 23)] (blockItem 39 40 [])

theorem annotatedProc (inner : Bool → Element) :
    Procedure inner headTokens chosen [tok ";" 41] := by
  refine .define (ts := abi::tok "(" 14::tok ")" 15::after) (head := sig)
    (middle := after) (more := tag ++ blockTokens) (body := [tok "}" 40,tok ";" 41]) false 5 39 40
    (.quoted 14 rfl (by decide) (emptyArgs 5 14 15 after rfl) (by decide)) ?_ ?_ (.endBlock 40)
  · refine .present (prefixTokens := [tok "ok" 23]) (extra := tag) 17 rfl (by decide)
      (.last (d := 1) (by decide) ?_ rfl) rfl
    exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .stop (by constructor <;> decide),.stop (by decide)⟩
  · exact .present rfl (.tag rfl (by decide) (.stop (by decide))) rfl

example : topLevel 1 ([tok "f" 0,tok ":" 2,tok ":" 3] ++ headTokens) =
    some (constant (tok "f" 0) [] chosen 3,[tok ";" 41]) :=
  regionRead (n := 1) (Phrase.composed (xs := []) (y := tok ":" 2) (rhs := headTokens)
    3 (by unfold regular; decide) (by decide) (.one _ 2 (by decide)) (annotatedProc _) rfl)

example : procedureTags sig [tok "#" 0,tok "bounds_check" 1,tok "#" 14,tok "no_bounds_check" 15]
    = none := by rfl
""", encoding="utf-8")
        run(str(script))

    def test_local_binding_derivation(self):
        # The old impossibility witness is now a constructive proof for
        # either tail mode and any suffix. Run it in the release selection.
        run, _ = self.audit
        run(str(scope.ROOT/'docs/validation/grammar-audit/Gap.lean'))

    def test_local_source_derivations(self):
        run, _ = self.audit
        run(str(scope.ROOT/'tests/translation_local_source.lean'))

    def test_local_source_boundaries(self):
        # Check the whole native packet, including the siblings. A UTF-8
        # identifier and comment distinguish bytes from Unicode characters.
        def first(packet):
            return next(n for n in packet['nodes'] if n['kind'] == 'Declaration'
                        and len(n['lists']['names']) == 3)

        def move_end(packet):
            row = first(packet)
            row['end'] += 1

        def shift_marker(packet):
            packet['edits'][0]['start'] -= 1

        for separator in ['; ', '\n', '\r\n']:
            with self.subTest(separator=separator):
                self.check('package a\nk::1\nf::proc(){ α /* π */ ~, _, c~ :> pair()'
                           + separator + 'z: []int }\ng::4', mutations=[
                    move_end, shift_marker, lambda p: first(p)['lists']['names'].pop(1),
                    lambda p: first(p)['lists']['values'].clear(),
                    lambda p: p['declaration_separators'].reverse()])

    def test_local_source_nested(self):
        for decl in ['x: map[int][]^lib.T', 'x: [2][dynamic]int',
                     'x, y: int > f(xs[n]), a + -b', 'x:=(((f(x[1]))))',
                     'x, y := f(1, 2), g(3, 4)', 'x: int = (1 + 2) * 3']:
            with self.subTest(decl=decl):
                self.check(f'package a\nf :: proc() {{ n:=1; {decl}; z:=4 }}\n')
        self.check('package a\nf::proc(){ if x :> f(a[2]); x > 0 { y: int = x } }\n')

    def test_local_source_weighted_initializers(self):
        # The second initializer has just one outer token. Even the
        # shortest field here needs more depth than the token-only bound.
        for depth, op in itertools.product([4, 12], ['=', '>']):
            field = '(' * depth + 'x' + ')' * depth
            with self.subTest(depth=depth, op=op):
                self.check('package a\nf::proc(){ x, y :' + op + ' 0, f"{' + field + '}" }\n')

    def test_local_binding_packets(self):
        # Grammar only. Cover both scopes, a following declaration, group
        # arity, nested expression lists and either procedure tail mode.
        forms = ['x: int', 'x, y: int', 'x: [2]int = [2]int{1,2}']
        for op in ('=', '>'):
            forms.extend([f'x :{op} 3', f'x: int {op} 3', f'x, y :{op} pair(1,2)',
                          f'x, y: int {op} 1, 2', f'_, y :{op} pair()'])
        for decl in forms:
            with self.subTest(decl=decl):
                self.check(f'package main\n{decl}\nz := 4\n')
                self.check(f'package main\nf :: proc() {{ {decl}; z := 4 }}\n')
                self.check(f'package main\nf :: fn() -> int {{ {decl}; 4 }}\n')

        for names, op in itertools.product(('a ~', 'a~', 'a~, b', 'a, b~', 'a~, b~', 'a~, _, c~'),
                                           ('=', '>')):
            with self.subTest(names=names, op=op):
                self.check(f'package main\nf :: proc() {{ {names} :{op} pair() }}\n')

        def local(packet):
            return next(node for node in packet['nodes']
                        if node['kind'] == 'Declaration' and len(node['lists']['names']) == 2)

        self.check('package main\nf :: proc() { a, b: int > 1, 2 }\n', mutations=[
            lambda p: local(p)['lists']['names'].reverse(),
            lambda p: local(p)['lists']['values'].reverse(),
            lambda p: local(p)['roles'].update(type=[-1, -1]),
            lambda p: p['edits'].clear(),
            lambda p: p['declaration_separators'].pop()])
        self.check('package main\nf :: proc() { a~, b~ :> pair() }\n', mutations=[
            lambda p: p['edits'].reverse(),
            lambda p: p['edits'].pop(1),
            lambda p: p['edits'][0].update(text='=')])

    def test_variable_derivation(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def rhsTokens := [tok "v" 9,tok ";" 10]
def val := nameTree (tok "v" 9)
theorem valRead (p : Extensions) : ExprValues p rhsTokens [val] [tok ";" 10] := by
  exact .last (d := 1) (by decide) ⟨_,_,_,_,.scalar (by constructor <;> decide)
    (by decide) (.ref (by decide)),.stop (by constructor <;> decide),.stop (by decide)⟩ rfl

example : topLevel 1 ([tok "x" 0,tok ":" 2,tok ">" 3] ++ rhsTokens) =
    some (variableItem (tok "x" 0) [] none (some (tok ">" 3)) [val] val,[tok ";" 10]) :=
  regionRead (n := 1) (Phrase.fileBinding (xs := []) (y := tok ":" 2) (rhs := tok ">" 3::rhsTokens)
    (by unfold regular; decide) (by constructor; decide) (.one _ 2 (by decide))
    (.inferred 3 ">" (by decide) (valRead _) (by decide) rfl))

example : topLevel 2 ([tok "x" 0,tok "," 1,tok "y" 2,tok ":" 3,tok "T" 5,tok "=" 7] ++ rhsTokens) =
    some (variableItem (tok "x" 0) [tok "y" 2] (some (nameTree (tok "T" 5))) (some (tok "=" 7))
      [val] val,[tok ";" 10]) :=
  variableRead (xs := [tok "y" 2,tok ":" 3]) (y := tok "," 1) (rhs := tok "T" 5::tok "=" 7::rhsTokens)
    1 (by unfold regular; decide) (by constructor; decide)
    (.many _ 1 (by decide) (.one _ 3 (by decide)))
    (.typed 7 "=" (.inl rfl) rfl rfl rfl (.name (by constructor <;> decide) (by decide) (by decide)) (by decide)
      (valRead _) (by decide) rfl)

example : topLevel 1 [tok "x" 0,tok ":" 1,tok "T" 2,tok ";" 3] =
    some (variableItem (tok "x" 0) [] (some (nameTree (tok "T" 2))) none [] (nameTree (tok "T" 2)),
      [tok ";" 3]) :=
  variableRead (xs := []) (y := tok ":" 1) (rhs := [tok "T" 2,tok ";" 3]) 0
    (by unfold regular; decide) (by constructor; decide) (.one _ 1 (by decide))
    (.bare rfl rfl rfl (.name (by constructor <;> decide) (by decide) (by decide)) (by decide) rfl)

example (auto : Bool) :
    Slot true 0 ([tok "x" 0,tok ":" 2] ++ tok (if auto then ">" else "=") 3::rhsTokens)
      (inferredField [tok "x" 0,tok ":" 2] (nameTree (tok "x" 0)) [] auto 3 val) [tok ";" 10] := by
  refine .inferred (ts := rhsTokens) auto 3 (.single 2 (by constructor <;> decide)) rfl ?_
  exact .ordinary (d := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .stop (by constructor <;> decide),.stop (by decide)⟩ (by decide)
""", encoding="utf-8")
        run(str(script))

    def test_shared_syntax_derivation(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def src := word "fn()"
def node (t : Tree) := build "Block" (0,4) [build "Declaration" (0,4) [t]]
def importNode (key : String) := annotated (build "Import" (0,4)) [(key,"x")]
def typed := build "ProcedureType" (0,4)
def implicitRet := build "Return" (0,4) [] [] [("values",[(0,4)])]
def edited : Tree := .node ⟨"Declaration",(0,4),none,"","",0,⟨[],[]⟩⟩ [] [] {edits := [(0,1,"=")]}
def feature : Tree := .node ⟨"Other",(0,4),none,"","",0,⟨[],[]⟩⟩ []
  [⟨"ImplicitReturn",(0,4),some (0,0)⟩] {}

-- The first argument is an independently constructed tree, not a packet.
example (t : Tree) : Shared src false (node t) ↔ Shared src false t := by
  simp [node,build,Shared,SharedList,ordinaryRow,sharedRow]

example : ¬ Shared src false typed := by
  simp [typed,build,Shared,ordinaryRow,src,show (word "fn()").take 2 = word "fn" from rfl]
example : Shared src true typed := by
  simp [typed,build,Shared,SharedList,ordinaryRow,sharedRow]
example : ¬ Shared src false (build "Procedure" (0,4) [typed]) := by
  simp [build,Shared,ordinaryRow,src,show (word "fn()").take 2 = word "fn" from rfl]

def excluded := [typed,implicitRet,edited,feature,importNode "wildcard",importNode "selection",
  build "OrPanic" (0,4),build "CaseComparison" (0,4),build "Unary" (0,4) [] [] [] "++",
  build "Binary" (0,4) [] [] [] "**",build "Assignment" (0,4) [] [] [] "**="]

example : ∀ t ∈ excluded, ¬ Shared src false (node t) := by
  have h : (excluded.all fun t => !(common (exportTree src (node t)))) = true := by decide +kernel
  intro t ht bad
  have yes := List.all_eq_true.mp h t ht
  rw [(commonExact src (node t)).mpr bad] at yes
  contradiction

example (raw : ThorInput.Bytes) (lo hi) (t : Tree) :
    common (exportTree raw (withDocs raw lo hi t)) = true ↔ Shared raw false t := by
  rw [commonExact,sharedDocument]
""", encoding="utf-8")
        run(str(script))

    def test_decorated_procedure_matrix(self):
        cases = [
            f'choose :: proc {abi} (x: int) -> (int, bool) {where} {tags} {{ return x,true }}'
            for abi in ('', '"c"', '`c`', '"contextless"')
            for where in ('', 'where ok', 'where a > b, check(x)', 'where #defined(X)')
            for tags in ('', '#optional_ok', '#optional_allocator_error #bounds_check',
                         '#no_bounds_check')
        ]
        cases.extend([
            'x: int', 'x, y: int = 1, 2', 'x := 3', 'x :> f(2)',
            'f :: proc "c" () -> int #bounds_check ---', 'g :: fn(x:int) -> int where x>0 {x}',
            'f :: proc(x:proc "c" (v:int)->int) {}',
            'f :: proc() { x ~:= make([]int, 3) }',
        ])
        self.compare_declarations(cases)

    def test_default_and_conversion_matrix(self):
        defaults = [
            'n := k+1', 'n :> #caller_expression(x)', 'n := (#defined(X) ? 1 : 2)',
            'n := #defined(X)', 'n := #run f(42)', 'n := proc(x: int) -> int {return x}',
            'n := (f(x)+2)*4', 'n := -1', 'n := {1,2}', 'n := [3]int{1,2,3}',
            'n := []int{1,2}', 'n := f"{x}"', 'n := cast(int) x', 'n :> 2', 'n := .Yes',
            'n := set[int]{1,2}', 'n := 1 if ok else 0', 'n := get() or_else 1',
            'n := [x for x in xs]', 'n := #caller_location', 'n := #location()',
        ]
        cases = ['pick :: proc(x: int, '+arg+') {}' for arg in defaults]
        for typ in ['[dynamic]int', '[N]int', '[]lib.Point', 'lib.Pair(int)', '[3]lib.Key',
                    '^[]lib.Key', '[N+1]int', '[2][3]bool', 'map[int]int', '[^]u8',
                    'proc "c" (int) -> bool', 'proc(int) -> bool', '[?]int', 'matrix[2,3]f32']:
            cases.extend([f'test :: proc(x:any) {{ t := x.({typ}) }}',
                          f'test :: proc(x:any) {{ t := cast({typ}) x }}'])
        self.compare_declarations(cases)

    def test_value_context_matrix(self):
        # Each reader has a different terminating token or suffix. The
        # parser should preserve the type and children in all eight places.
        expressions = [
            'map[int]int{1=2}', 'map[int]int{x=x for x in xs}', 'cast(map[int]int) x',
            'x.(map[int]int)', 'cast(proc(int)->int) x', 'cast(lib.Box(int)) x',
            'get() or_else (x,y)', '[dynamic]int{1,2}', '[?]int{1,2}', '[]int{1,2}[0]',
            '[]lib.Box(int){{}}', 'x.(lib.Pair(int))', 'proc "c" () {}', 'f"{n}"',
            'fn(x:int)->int {x}', '#location()', '#caller_expression(x)', '#defined(X)',
            '[]lib.Key{{}}', '[]map[int]int{{1=2}}', '[]proc(x:int)->int{f}', '[]int(xs)',
            'map[lib.Box(int)]int{}', 'map[string]lib.Box(int){}', 'map[int][]T{1={}}',
            'map[int]int{}[2]', '[]Box(int){}', 'map[int]int{}', 'cast(^lib.Pair(int)) x',
            'f"{cast(map[int]int) x}"', 'cast([][N+1]int) x', 'x.(map[lib.Box(int)]bool)',
            'x.(proc "c" () -> bool)', 'use(fn(n:int)->int{n})', 'use(proc() {})',
            'pair(proc "c" () {}, 1)', 'switch x {case 1: 0; case: 2}',
            'x.(bit_set[0..<8;u8])', 'get() or_else map[int]int{}', '[dynamic; 4]int{1,2}',
        ]
        contexts = ['foo :: proc(x: int, y := %s) {}', 'foo :: proc(x: int, y :> %s, z: int = 1) {}',
                    'v :: %s', 'foo :: proc(){ v := %s }', 'x := %s', 'x :> %s',
                    'x: T = %s', 'x, y: T = %s, 1']
        for context in contexts:
            self.compare_declarations([context % expr for expr in expressions])

    def test_full_type_derivation(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def types := [tok "map" 8,tok "[" 11,tok "K" 12,tok "]" 13,tok "V" 14,tok ")" 15]
def tableType := build "MapType" (8,15) [nameTree (tok "K" 12),nameTree (tok "V" 14)]
  [("key",(12,13)),("value",(14,15))]
def operand := nameTree (tok "x" 1)

theorem full (tail : Tokens) (k : Nat) : ExplicitType ((types ++ tail).length+k+1) (types ++ tail) tableType
    (tok ")" 15::tail) := by
  refine .full (d := 2) 15 ?_ (by simp [types]) ?_
  · exact .map (ts := tok "K" 12::tok "]" 13::tok "V" 14::tok ")" 15::tail)
      (rest := tok "V" 14::tok ")" 15::tail) (k := 1) (d := 1) 8 11 13
      (.name (by constructor <;> decide) (by decide) (by decide))
      (.name (by constructor <;> decide) (by decide) (by decide))
  · simp only [types,List.cons_append,List.nil_append,List.length_cons,Nat.add_succ,Nat.add_zero]
    cases k <;> rfl

example :
    exprUsing (literalReader (block 5)) 2 {} 1
      (tok "cast" 0::tok "(" 4::(types ++ [tok "x" 17])) =
      some (build "Cast" (0,18) [tableType,nameTree (tok "x" 17)]
        [("expr",(17,18)),("type",(8,15))] [] "cast",[]) := by
  apply expressionRead (p := embedded (Commands 5)) (d := 2)
    (inlineRead (n := 5) (fun {_ _ _ _} h => commandRead h)) (by decide)
  refine ⟨_,[],_,_,.convertFull (ts := types ++ [tok "x" 17]) (rest := [tok "x" 17]) (v := nameTree (tok "x" 17))
    false 0 4 15 (full _ 0) ?_,.done,.done⟩
  exact ⟨_,[],_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),.done,.done⟩

example :
    exprUsing (literalReader (block 5)) 1 {} 1
      (tok "x" 1::tok "." 2::tok "(" 3::types) =
      some (build "TypeAssertion" (1,16) [operand,tableType]
        [("expr",(1,2)),("type",(8,15))],[]) := by
  apply expressionRead (p := embedded (Commands 5)) (d := 1)
    (inlineRead (n := 5) (fun {_ _ _ _} h => commandRead h)) (by decide)
  refine ⟨operand,tok "." 2::tok "(" 3::types,_,[],
    .scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
    .assertFull (ts := types) (rest := []) 2 3 15 ?_ (by decide) .done,.done⟩
  exact full [] 1
""", encoding="utf-8")
        run(str(script))

    def test_nested_binding_metadata(self):
        # The outer :> edits just the operator, the inferred parameter
        # rewrites the whole separator. Both locations must survive.
        src = 'package main\nf :> proc(x: int, y :> #location()) where ok #bounds_check {}\n'

        def default_field(packet):
            return next(node for node in packet['nodes']
                        if node['kind'] == 'Field' and node['roles']['default'][0] >= 0)

        self.check(src, mutations=[
            lambda d: d['edits'].reverse(),
            lambda d: d['edits'][0].update(text=':='),
            lambda d: d['edits'][1].update(text='='),
            lambda d: default_field(d)['roles'].update(default=[-1, -1]),
            lambda d: next(n for n in d['nodes'] if n['kind'] == 'Procedure')['lists']['where'].clear(),
            lambda d: next(n for n in d['nodes'] if n['kind'] == 'ProcedureType').update(bounds_check=-1),
        ])

    def test_proc_flags(self):
        self.check('package main\nx :: proc `c` () -> (int,bool) #optional_ok { return 1,true }\n'
                   'f :: proc() -> (int,bool) #optional_allocator_error #bounds_check ---\n'
                   'g :: proc() #no_bounds_check {}\n', mutations=[
            lambda d: next(n for n in d['nodes'] if n['optional_allocator_error']).update(optional_ok=False),
            lambda d: next(n for n in d['nodes'] if n['optional_allocator_error']).update(optional_allocator_error=False),
            lambda d: next(n for n in d['nodes'] if n['bounds_check']==1).update(bounds_check=0),
            lambda d: next(n for n in d['nodes'] if n['bounds_check']==-1).update(bounds_check=1),
            lambda d: next(n for n in d['nodes'] if n['calling_convention']).update(calling_convention='')])
        self.check('package main\nA :: proc() -> !\nx :: 2\nB :: proc() -> !')
        self.check('package main\nf :: proc() -> !\n { panic("stop") }\n'
                   'g :: proc(x:int) -> int where x>0 #bounds_check { return x }\n'
                   'h :: proc(x:int) -> int where #defined(X) #bounds_check {return x}\n')
        self.check('package main\nf :: fn() { other() }\n')

    def test_entry_boundaries(self):
        self.check('package main\nforeign import lib "system:lib"\n'
                   'foreign lib { f :: proc() ---\n g :: proc() ---\n }\n'
                   'when true do @unused x :: 3\n', mutations=[
            lambda d: next(n for n in d['nodes'] if n['kind']=='Attribute').update(start=0),
            lambda d: next(n for n in d['nodes'] if n['kind']=='Block').update(end=0),
            lambda d: next(n for n in d['nodes'] if n['kind']=='When')['roles'].pop('cond')])
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
def lit := build "Literal" (25,26) (op := "integer")
def decl := constant (tok "x" 20) [] lit 23
def marked := attach 12 (tok "unused" 13) decl
theorem scalarEntry : Entry (tok "x" 20) [tok ":" 22,tok ":" 23,tok "3" 25] decl :=
  .decl (xs := []) (y := tok ":" 22) (more := []) (rhs := [tok "3" 25])
    23 (by unfold regular; decide) (by decide) (.one _ 22 (by decide))
    (.scalar (by constructor <;> decide) (.lit (by decide) (by decide) (by decide) (by decide)))
example (tail : Tokens) (ds : List Item) (h : Body tail ds) :
    Body ([tok "when" 0,tok "true" 5,tok "do" 10,tok "@" 12,tok "unused" 13,
      tok "x" 20,tok ":" 22,tok ":" 23,tok "3" 25,tok ";" 26] ++ tail)
      (branch 0 true 5 marked::ds) :=
  .entry 26 (.guarded 0 true 5 10 (.marked 12 (name := tok "unused" 13) (by decide)
    (by decide) (by decide) rfl scalarEntry)) h
def lib := tok "lib" 15
def path := tok "\"system:lib\"" 19
def sig := build "Procedure" (51,61) [nullary 51 56] [("type",(nullary 51 56).span)] [("where",[])]
def method := constant (tok "f" 46) [] sig 49
example : Body
    [tok "foreign" 0,tok "import" 8,lib,path,tok ";" 31,tok "foreign" 32,tok "lib" 40,
     tok "{" 44,tok "f" 46,tok ":" 48,tok ":" 49,tok "proc" 51,tok "(" 55,tok ")" 56,
     tok "---" 58,tok ";" 61,tok "}" 63,tok ";" 64]
    [library 0 lib path,foreignTree 32 (tok "lib" 40) 44 63 method] :=
  .entry 31 (.lib 0 8 (by decide) (by constructor <;> decide))
    (.entry 64 (.external 32 44 61 63 (xs := [tok ":" 48,tok ":" 49,tok "proc" 51,
      tok "(" 55,tok ")" 56,tok "---" 58]) (by decide) (by decide) (by decide)
      (.decl (xs := []) (y := tok ":" 48) (more := []) 49 (by unfold regular; decide) (by decide)
        (.one _ 48 (by decide)) (.prototype 51 55 56 58))) .empty)
""", encoding='utf8')
        run(str(script))

    def test_token_boundaries(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontLex ThorFrontParse ThorFrontGrammar
example (xs : Bytes) : Preamble (word "#+a\r\n#+b\n" ++ xs)
    (4+5) ∨ (word "#+").isPrefixOf xs = true := by
  cases h : (word "#+").isPrefixOf xs with
  | true => exact Or.inr rfl
  | false => exact Or.inl (.tag [97,13] (by decide) (.tag [98] (by decide) (.done h)))
example (xs : Tokens) : join (tok "-" 0::tok "-" 1::tok "-" 2::xs) = tok "---" 0::join xs := by
  exact groupRead (.triple (by unfold Pair; decide) (by unfold Third; decide) (groupedAll xs))
example : join [tok "-" 0,tok "-" 2,tok "-" 4] = [tok "-" 0,tok "-" 2,tok "-" 4] := by decide
example : line 5 [tok "-" 4,tok "-" 2,tok "-" 0] = [tok "-" 4,tok "-" 2,tok "-" 0] := by decide
example : line 3 [tok "-" 2,tok "-" 1,tok "-" 0] =
    [tok ";" 3,tok "-" 2,tok "-" 1,tok "-" 0] := by decide
example : continuationsAt (word "\n:") 7 [tok ";" 7,tok ":" 8] = [tok ":" 8] := by decide
example : continuationsAt (word ";:") 7 [tok ";" 7,tok ":" 8] = [tok ";" 7,tok ":" 8] := by decide
example : continuationsAt (word "\n:") 7 [tok ";" 6,tok ":" 7] = [tok ";" 6,tok ":" 7] := by decide
example : (procedureTags (nullary 0 5) [tok "#" 7,tok "bounds_check" 8,
    tok "#" 21,tok "no_bounds_check" 22]).isNone = true := by decide +kernel
""", encoding='utf8')
        run(str(script))

    def test_configured_bindings(self):
        run, script = self.audit
        code = ['import ThorFrontGrammar', 'open ThorFrontParse ThorFrontGrammar',
                'set_option synthInstance.maxSize 256',
                'set_option maxRecDepth 16000', 'set_option maxHeartbeats 12000000']
        for i, (config, test) in enumerate([(2, 'LEVEL == 1'), (1, 'LEVEL == 1'),
                                            (4, 'LEVEL != 4'), (3, 'false'), (7, 'true')]):
            src = (f'package main\nLEVEL :: #config(LEVEL, {config})\nmain :: proc() {{\n'
                   f'when {test} {{ selected :: 3 }} else when LEVEL == 2 {{ selected :: 4 }} '
                   'else { selected :: 5 }\nwhen false { dead :: 2 }\ny := selected\n}\n')
            self.source.write_text(src, encoding='utf8')
            packet, table = self.read(self.source)
            self.assertFalse(packet['diagnostics'])
            code.extend([f'def raw{i} : List Nat := {list(src.encode())}',
                         f'def obs{i} : List ThorFrontResolve.Observation := {frames.observations(table)}',
                         f'#guard decide (((derive raw{i}).bind fun p => configured raw{i} p.input) = '
                         f'some obs{i})'])
        inactive = list(b'package main\nmain :: proc() { when false { when unknown { x :: 1 } } }\n')
        code.append(f'#guard ((derive {inactive}).bind fun p => configured {inactive} p.input).isSome')
        for source in ['when unknown { x :: 1 }', 'when level == 3 { x :: 2 }',
                       'when true { when unknown { hidden :: 1 } }']:
            raw = list(('package main\nmain :: proc() { '+source+' }\n').encode())
            # Unknown conditions must stop the check, even if no use of the
            # affected binding happens to require a target in the packet.
            code.append(f'example : (derive {raw}).isSome = true := by decide +kernel')
            code.append(f'example : ((derive {raw}).bind fun p => configured {raw} p.input) = '
                        'none := by decide +kernel')
        script.write_text('\n'.join(code)+'\n',encoding='utf8')
        run(str(script))

    def test_import_and_convention_metadata(self):
        self.check('package main\nimport "core:fmt" / print, println\n'
                   'import * "core:strings"\nimport _ "core:math" / sqrt\n',mutations=[
            lambda p: p['selections'][0]['names'].reverse(),
            lambda p: p['selections'][1].update(wildcard=False),
            lambda p: p['selections'][2]['positions'][0].update(offset=1),
            lambda p: p['selections'].pop()])
        self.check('package main\nA :: proc "c" ()\nB :: proc "contextless" (n:int) -> int\n',
                   mutations=[lambda d: next(n for n in d['nodes'] if n.get('calling_convention'))
                              .update(calling_convention="std")])

        self.check('package main\nforeign import lib "system:lib"\n'
                   'foreign lib { f :: proc "std"(x:proc()->int)->int --- }\n'
                   'g :: proc()\n', mutations=[
            lambda p: next(n for n in p['nodes'] if n['kind']=='ForeignBlock').update(calling_convention=''),
            lambda p: next(n for n in p['nodes'] if n.get('calling_convention')=='foreign')
                      .update(calling_convention='c')])

    def test_range_and_switch_derivation(self):
        run, script = self.audit
        script.write_text(r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def subject := nameTree (tok "xs" 20)
def iterator := unary (tok "&" 5) (nameTree (tok "x" 6))
def first := loopField (4,11) iterator (nameTree (tok "T" 9))
def second := nameTree (tok "i" 13)
def rangeHeader := [tok "(" 4,tok "&" 5,tok "x" 6,tok ":" 7,tok "T" 9,tok ")" 10,
                    tok "," 11,tok "i" 13,tok "in" 15,tok "xs" 20]
theorem bindVars : Iterates rangeHeader [first,⟨second,second.span,none⟩] subject := by
  refine .two (d := 1) (next := [tok "i" 13,tok "in" 15,tok "xs" 20])
    (rhs := [tok "xs" 20]) 11 15 ?_ ?_ ?_ (by decide)
  · refine .grouped (d := 1) (rhs := [tok "T" 9,tok ")" 10,tok "," 11,tok "i" 13,tok "in" 15,tok "xs" 20])
      4 7 10 (.address 5 (by decide)) ?_ (by decide)
    exact .name (by constructor <;> decide) (by decide) (by decide)
  · exact .plain (.value (by decide) (by decide) (by decide)) rfl
  · exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),.done,.done⟩
def stopHere := Item.mk (build "Other" (24,29) (op := "break"))
example : statement 2 false (tok "for" 0::(rangeHeader ++ [tok "{" 22,tok "break" 24,tok "}" 30])) =
    some (collectionLoop 0 [first,⟨second,second.span,none⟩] subject (blockItem 22 30 [stopHere]),[]) :=
  commandRead (Command.each (hd := rangeHeader) 0 22 rfl rfl bindVars
    (.last (by decide) (Command.simple (.leave 24) (by decide))))

def blank := armItem 9 [nameTree (tok "p" 14)] 15 [] none
def finalCase := armItem 17 [] 21 [stopHere] (some 29)
def branches := [tok "case" 9,tok "p" 14,tok ":" 15,tok "case" 17,tok ":" 21,
                 tok "break" 24,tok "}" 30]
theorem branchTree : Branches (Commands 1 false) branches [blank,finalCase] 30 [] := by
  let rest := [tok "case" 17,tok ":" 21,tok "break" 24,tok "}" 30]
  refine .arm (d := 1) (rhs := rest) (rest := rest) 9 ?_ (by decide) (.empty rfl) (by decide) ?_
  · refine .last (.plain (by decide) (by decide) ?_)
    exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .stop (by constructor <;> decide),.stop (by decide)⟩
  · refine .arm (d := 0) (rest := [tok "}" 30]) 17 (.fallback 21) (by decide) ?_
      (by decide) (.done 30)
    exact .last 30 rfl (by decide) (Command.simple (.leave 24) (by decide))
example : statement 2 false (tok "switch" 0::tok "{" 7::branches) =
    some (statementSwitch 0 7 [] [blank,finalCase] 30,[]) :=
  commandRead (Command.select (hd := []) 0 7 rfl .none branchTree rfl)
""", encoding='utf8')
        run(str(script))

    def test_iteration_and_case_packets(self):
        source = """package main
visit :: proc(xs: []int) {
  for (&x: int), (i: int) in xs {
    switch i {
    case 0:
    case 1, 2: x = 4; continue
    case: break }
  }
  for n in 1..<3 { switch { case n == 2: break } }
}
"""
        def node(packet, kind):
            return next(n for n in packet['nodes'] if n['kind'] == kind)
        self.check(source, mutations=[
            lambda d: node(d,'Range')['lists']['bindings'].reverse(),
            lambda d: node(d,'Range')['lists'].update(names=[[48,49],[58,59]]),
            lambda d: node(d,'Range')['roles'].update(index_type=[51,54]),
            lambda d: node(d,'Case').update(end=101),
            lambda d: node(d,'Case')['lists']['body'].append([98,99])])
        self.check("package main\nf :: proc() { for n: int in 1..<4 { switch n { case 0: break; case: } } }\n")
        # The value type may be bare. An index type always needs parentheses.
        code = ['import ThorFrontParse', 'open ThorFrontParse', 'set_option maxRecDepth 16000',
                'set_option maxHeartbeats 12000000']
        for head in ('x, i: int', '(&x: int), i: int', 'x: int, &i: int'):
            raw = f'package main\nf :: proc() {{ for {head} in xs {{}} }}\n'.encode()
            self.source.write_bytes(raw)
            result = subprocess.run([self.parser, self.source], capture_output=True, timeout=60)
            self.assertEqual(result.returncode, 1)
            self.assertIn('An index type annotation must be parenthesized', result.stdout.decode())
            code.append(f'example : derive {list(raw)} = none := by decide +kernel')
        run, script = self.audit
        script.write_text('\n'.join(code)+'\n',encoding='utf8')
        run(str(script))

    def test_composed_body_derivation(self):
        # Derive the expression and declaration trees independently of both
        # readers. Only the last comparison uses the native parser packet.
        run, script = self.audit
        self.source.write_bytes(b"package a\nf :: fn(x:int)->int {y:=a[x]; g(y)+x}\n")
        packet, _ = self.read(self.source)
        self.assertFalse(packet['diagnostics'])
        expected = packet_literal(packet)
        code = r"""import ThorFrontGrammar
open ThorInput ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def raw := word "package a\nf :: fn(x:int)->int {y:=a[x]; g(y)+x}\n"
def paramToks := [tok "x" 18,tok ":" 19,tok "int" 20,tok ")" 23,tok "->" 24,tok "int" 26]
def lines := [tok "g" 40,tok "(" 41,tok "y" 42,tok ")" 43,tok "+" 44,tok "x" 45,tok "}" 46]
def bodyToks := [tok "y" 31,tok ":" 32,tok "=" 33,tok "a" 34,tok "[" 35,tok "x" 36,
  tok "]" 37,tok ";" 38] ++ lines
def sigArgs := [Item.mk (fieldNode [nameTree (tok "x" 18)] (nameTree (tok "int" 20)))]
def sig := resultSig 15 (paramTree paramToks sigArgs 23)
  (build "Fields" (26,29) [fieldNode [] (nameTree (tok "int" 26))]) 29
def ix := indexed (nameTree (tok "a" 34)) (nameTree (tok "x" 36)) 37
def call := invoked (nameTree (tok "g" 40)) [nameTree (tok "y" 42)] 43
def sum := binary "+" call (nameTree (tok "x" 45))
def output := [binding (tok "y" 31) 33 [ix] ix,Item.mk (ret 40 46 [sum])]
def tree := routineTree 15 sig (blockItem 30 46 output)
def rhs := tok "fn" 15::tok "(" 17::(paramToks ++ tok "{" 30::bodyToks)
def whole := tok "f" 10::tok ":" 12::tok ":" 13::(rhs ++ [tok ";" 47])

theorem typed (ts : Tokens) : Signature (callable true 15) 1 (tok "(" 17::(paramToks ++ tok "{" 30::ts)) sig (tok "{" 30::ts) := by
  let tail := tok "{" 30::ts
  refine Signature.single (out := tok "int" 26::tail) (d := 1) (k := 1)
    (fs := sigArgs) (named := true) (v := nameTree (tok "int" 26))
    17 23 24 ?_ ?_ rfl rfl ?_
  · exact ListMode.named (pre := [tok "x" 18,tok ":" 19])
      (rest := tok "int" 20::tok ")" 23::tok "->" 24::tok "int" 26::tail)
      (.single 19 (by constructor <;> decide))
  · exact Slots.last (.mk (pre := [tok "x" 18,tok ":" 19])
      (ts := tok "int" 20::tok ")" 23::tok "->" 24::tok "int" 26::tail)
      (.named (.single 19 (by constructor <;> decide))) rfl rfl rfl
      (.name (by constructor <;> decide) (by decide) (by decide)) (.absent rfl))
  · exact .name (by constructor <;> decide) (by decide) (by decide)

theorem compute (tail : Tokens) : Term 2 {} 1 (lines ++ tail) sum (tok "}" 46::tail) := by
  refine ⟨_,_,call,tok "+" 44::tok "x" 45::tok "}" 46::tail,
    .scalar (by constructor <;> decide) (by decide) (.ref (by decide)),?_,?_⟩
  · refine Post.call (vs := [nameTree (tok "y" 42)]) (i := 43)
      (rest := tok "+" 44::tok "x" 45::tok "}" 46::tail) 41
      (.last (by decide) (by decide) ?_) (by simp) (.stop (by constructor <;> decide))
    exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .stop (by constructor <;> decide),.stop (by decide)⟩
  · refine Operators.binaryOp (y := nameTree (tok "x" 45)) (rest := tok "}" 46::tail)
      (by decide) (by decide) (by decide) (by decide) ?_ (by simp) (.stop (by decide))
    exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .stop (by constructor <;> decide),.stop (by decide)⟩

theorem computeBody (tail : Tokens) :
    Rows 1 true (bodyToks ++ tail) output 46 tail := by
  let rest := tok ";" 38::(lines ++ tail)
  have access : Term 2 {} 1 ([tok "a" 34,tok "[" 35,tok "x" 36,tok "]" 37] ++ rest) ix rest := by
    refine ⟨_,_,ix,rest,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .index (rest := rest) (i := nameTree (tok "x" 36)) (j := 37) 35
        (by decide) ?_ (by simp) (.stop (by constructor <;> decide)),.stop (by decide)⟩
    exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .stop (by constructor <;> decide),.stop (by decide)⟩
  refine Rows.next (d := 1) (k := 1) (rest := lines ++ tail) 38 (by decide)
    (.localVar (.mk (xs := []) (y := tok ":" 32) (rhs := tok "=" 33::
      tok "a" 34::tok "[" 35::tok "x" 36::tok "]" 37::rest) (by constructor; decide)
      (.one _ 32 (by decide)) (.inferred 33 "=" (.inl rfl)
        (.last (by simp) access rfl) (by simp) rfl))) (by simp; omega) ?_
  exact Rows.last (by decide) (.implicit (v := sum) (b := 46) (tail := tail)
    (by constructor <;> first | decide | constructor; decide)
    (.last (by simp) (compute tail) rfl) (.direct 46 tail))

def decl := constant (tok "f" 10) [] tree 13
theorem parsed : Body whole [decl] := by
  have h : Routine rhs tree :=
    Routine.define (fields := paramToks) (body := bodyToks) (d := 1)
      (items := output) true 15 17 30 46 (fun tail => typed (bodyToks ++ tail)) (by decide)
      (fun tail _ _ => .flat (computeBody tail) (by omega))
  exact Body.decl (x := tok "f" 10) (y := tok ":" 12) (xs := []) (more := []) (rhs := rhs)
    13 47 (by unfold regular; decide) (by decide) (.one _ 12 (by decide)) (.routine h) .empty
def scanned := [tok "package" 0,tok "a" 8,tok ";" 9] ++ whole.take 9 ++
    [tok "-" 24,tok ">" 25] ++ whole.drop 10
theorem spelling : Lexical raw 0 [] [] .code scanned := by
  unfold raw word
  repeat first
    | apply Lexical.endCode
    | apply Lexical.newline
    | refine Lexical.whitespace (by decide) ?_
    | refine Lexical.wordByte (by simp [ordinary]) (by decide) ?_
    | refine Lexical.symbol (by simp [ordinary]) (by decide) (by decide) ?_
example : derive raw = some (exportTree raw (fileTree raw 0 (tok "package" 0) (tok "a" 8) [decl])) :=
  sourceGrammar (by decide) ⟨Nat.le_refl 0,.done rfl⟩ spelling (groupedAll scanned)
    (kw := tok "package" 0) (pkg := tok "a" 8) (semi := tok ";" 9)
    (linesAll raw 0 _) (by decide) parsed

-- Named groups, anonymous results and a dependent default.
def pairParams := [tok "p" 2,tok "," 3,tok "q" 4,tok ":" 5,tok "int" 6,tok "=" 9,tok "n" 10,tok ")" 11]
def pairOut := [tok "int" 15,tok "," 18,tok "[" 19,tok "]" 20,tok "$" 21,tok "T" 22,tok ")" 23]
def paramGroup := fieldEntry (pairParams.take 4) [nameTree (tok "p" 2),nameTree (tok "q" 4)] true
  (nameTree (tok "int" 6)) (some (nameTree (tok "n" 10))) false
def outputs := [fieldEntry [] [] false (nameTree (tok "int" 15)) none false,
  fieldEntry [] [] false (arrayNode 19 none (poly (tok "$" 21) (tok "T" 22))) none false]
example : Signature (tok "proc" 0) 2 (tok "(" 1::(pairParams ++ tok "->" 12::tok "(" 14::pairOut))
    (resultSig 0 (paramTree pairParams [paramGroup] 11) (resultsTree outputs 23) 24) [] := by
  let tail := tok ")" 11::tok "->" 12::tok "(" 14::pairOut
  have ns : Binders (pairParams.take 4) [nameTree (tok "p" 2),nameTree (tok "q" 4)] :=
    .more 3 (by constructor <;> decide) (.single 5 (by constructor <;> decide))
  let ts := tok "int" 6::tok "=" 9::tok "n" 10::tail
  have term : Term 1 {} 1 (tok "n" 10::tail) (nameTree (tok "n" 10)) tail :=
    ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
     .stop (by constructor <;> decide),.stop (by decide)⟩
  refine Signature.multiple (fs := [paramGroup]) (vs := outputs) (out := pairOut)
    (d := 1) (k := 2) (marked := false) (named := true) 1 11 12 14 23
    (.named (rest := ts) ns) ?_ ?_ ?_
  · exact .last (.mk (ts := ts) (more := tok "=" 9::tok "n" 10::tail)
      (.named ns) rfl rfl rfl (.name (by constructor <;> decide) (by decide) (by decide))
      (.present 9 (.term (by constructor <;> decide) term (by decide))))
  · exact .anon (.more _ 18 (by constructor <;> decide) (.punctuation rfl (by decide) rfl (by decide)))
  · exact .more (d := 1) (k := 2) (next := pairOut.drop 2) 18
      (.mk (ts := pairOut) .blank rfl rfl rfl
        (.name (by constructor <;> decide) (by decide) (by decide)) (.absent rfl))
      (by decide) (.last (.mk (ts := pairOut.drop 2) .blank rfl rfl rfl
        (.slice 19 20 (.generic 21 (by decide) rfl)) (.absent rfl)))

-- The entire branch has a terminating semicolon. Both siblings inside
-- the braces must be retained.
def firstEntry := [tok "u" 16,tok ":" 18,tok ":" 19,tok "x" 21]
def secondEntry := [tok "v" 24,tok ":" 26,tok ":" 27,tok "y" 29]
def both := firstEntry ++ tok ";" 22::(secondEntry ++ [tok ";" 30,tok "}" 32,tok ";" 33])
def firstDecl := constant (tok "u" 16) [] (nameTree (tok "x" 21)) 19
def secondDecl := constant (tok "v" 24) [] (nameTree (tok "y" 29)) 27
theorem siblings : Members (Region 10) both [firstDecl,secondDecl] 32 [tok ";" 33] := by
  have e1 : Entry (tok "u" 16) (firstEntry.drop 1) firstDecl :=
    .decl (x := tok "u" 16) (y := tok ":" 18) (xs := []) (rhs := [tok "x" 21])
      19 (by unfold regular; decide) (by decide) (.one _ 18 (by decide))
      (.scalar (by constructor <;> decide) (.ref (by decide)))
  have e2 : Entry (tok "v" 24) (secondEntry.drop 1) secondDecl :=
    .decl (x := tok "v" 24) (y := tok ":" 26) (xs := []) (rhs := [tok "y" 29])
      27 (by unfold regular; decide) (by decide) (.one _ 26 (by decide))
      (.scalar (by constructor <;> decide) (.ref (by decide)))
  exact .next (rest := secondEntry ++ [tok ";" 30,tok "}" 32,tok ";" 33]) 22 (by decide)
    (Phrase.decl 22 e1 (by decide)) (by decide)
    (.next (rest := [tok "}" 32,tok ";" 33]) 30 (by decide)
      (Phrase.decl 30 e2 (by decide)) (by decide) (.endBlock 32))
example : topLevel 16 (tok "foreign" 0::tok "lib" 8::tok "{" 12::both) =
    some (Item.mk (build "ForeignBlock" (0,33)
      [nameTree (tok "lib" 8),(blockItem 12 32 [firstDecl,secondDecl]).tree] []
      [("attributes",[])]),[tok ";" 33]) :=
  regionRead (regionBudget (depth := 11) (Phrase.external 0 12 (by decide) (by decide) siblings) (by decide))
example : topLevel 11 (tok "when" 0::tok "cond" 5::tok "{" 12::both) =
    some (conditional (tok "when" 0) none (nameTree (tok "cond" 5))
      (blockItem 12 32 [firstDecl,secondDecl]) none,[tok ";" 33]) :=
  regionRead (Phrase.conditional (depth := 1) (hd := [tok "cond" 5]) 0 12 rfl rfl
    ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),.done,.done⟩
    (by decide) siblings rfl)

def c := tok "ok" 3
theorem predicate : TestExpr [c] (nameTree c) :=
  ⟨rfl,1,⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),.done,.done⟩,
    by decide⟩
def br := Item.mk (build "Other" (7,12) (op := "break"))
def cont := Item.mk (build "Other" (19,27) (op := "continue"))
example : statement 2 false [tok "if" 0,c,tok "{" 6,tok "break" 7,tok "}" 12,tok "else" 13,
    tok "{" 18,tok "continue" 19,tok "}" 27] =
    some (conditional (tok "if" 0) none (nameTree c) (blockItem 6 12 [br])
      (some (blockItem 18 27 [cont])),[]) :=
  commandRead (Command.both (hd := [c]) false 0 6 13 18 rfl predicate
    (.last (by decide) (Command.simple (.leave 7) (by decide)))
    (.last (by decide) (Command.simple (.skip 19) (by decide))))
example : statement 2 false [tok "for" 0,c,tok "{" 6,tok "break" 7,tok "}" 12] =
    some (whileLoop 0 (nameTree c) (blockItem 6 12 [br]),[]) :=
  commandRead (Command.loop (hd := [c]) 0 6 rfl predicate rfl
    (.last (by decide) (Command.simple (.leave 7) (by decide))))
example : attributes 12 [tok "@" 0,tok "(" 1,tok "a" 2,tok "=" 3,tok "b" 4,tok ")" 5,
    tok ";" 6,tok "@" 7,tok "test" 8,tok "p" 13] =
    some ([attributeNode 0 6 [keyed (nameTree (tok "a" 2)) (nameTree (tok "b" 4))],
       attributeNode 7 12 [nameTree (tok "test" 8)]],[tok "p" 13]) :=
  decorationsRead (.separate (d := 1) (next := [tok "@" 7,tok "test" 8,tok "p" 13])
    0 1 6 (.named (rhs := [tok "b" 4,tok ")" 5,tok ";" 6,tok "@" 7,tok "test" 8,tok "p" 13])
      3 (by decide) (by decide)
      ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
        .stop (by constructor <;> decide),.stop (by decide)⟩
      ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
        .stop (by constructor <;> decide),.stop (by decide)⟩)
    (by decide) (by decide) (.label 7 (by decide) (by decide) rfl (.done rfl))) (by decide)

example (cfg : ThorPackage.Config) (testing : Bool) :
    selectedFile cfg testing false "demo.thor" raw =
      some ({offset := 0},some (exportTree raw (fileTree raw 0 (tok "package" 0) (tok "a" 8) [decl]))) :=
  by simpa only [show ThorFrontLex.initialOffset raw = 0 from rfl,
    show thorMode "demo.thor" false = true by decide +kernel,ite_true] using
    activeSource (raw := raw) (kw := tok "package" 0) (pkg := tok "a" 8) (semi := tok ";" 9)
      (cfg := cfg) (testing := testing) (.done rfl) rfl (by decide) spelling (groupedAll scanned)
      (linesAll raw 0 _) (by decide) parsed "demo.thor" false

-- A comparison and a fallback. The source order of match and result
-- spans differs from child order in the synthetic wrapper.
def one := tok "x" 42
def pivot := tok "n" 53
def lhs := tok "a" 56
def rhsName := tok "b" 65
def after := [tok "}" 69]
def secondArm := tok "case" 59::tok ":" 63::rhsName::tok "}" 67::after
def branches := tok "case" 46::tok "<" 51::pivot::tok ":" 54::lhs::tok ";" 57::secondArm
def sel := tok "switch" 35::one::tok "{" 44::branches
def cmp := build "CaseComparison" (51,54) [nameTree pivot] [("expr",(53,54))] [] "<"
def pickedTree := switchTree 35 67 (nameTree one) [nameTree lhs,nameTree rhsName] [cmp]
  [("case","46:57"),("match","51:54"),("result","56:57"),("case","59:66"),("result","65:66")]
theorem switchTerm : Term 2 {} 1 sel pickedTree after := by
  have last : Arms (Term 1) {} true secondArm [nameTree rhsName] []
      [("case","59:66"),("result","65:66")] 67 after :=
    .arm (tests := []) (rhs := tok "}" 67::after) (rest := tok "}" 67::after)
      (next := tok "}" 67::after) (vs := []) (matchesList := []) (propsList := [])
      59 63 (.fallback 63) (by decide)
      ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
        .stop (by constructor <;> decide),.stop (by decide)⟩
      (.close 67) (by decide) (.done 67)
  refine ⟨pickedTree,after,pickedTree,after,?_,.stop (by constructor <;> decide),.stop (by decide)⟩
  refine Head.choice (hd := [one]) (ts := branches) 35 44 rfl (by decide) ?_ ?_
  · exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),.done,.done⟩
  · refine Arms.arm (t := lhs) (tests := [cmp]) (rhs := tok ";" 57::secondArm)
      (rest := tok ";" 57::secondArm) (next := secondArm) 46 54
      (.last (.compare (x := nameTree pivot) (by decide) rfl (by decide) rfl ?_)) (by decide)
      ?_ (.semi 57) (by decide) last
    · exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
        .stop (by constructor <;> decide),.stop (by decide)⟩
    · exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
        .stop (by constructor <;> decide),.stop (by decide)⟩

example : Subscript (Term 1) {} (nameTree (tok "m" 31))
    [tok "a" 33,tok ":" 34,tok "b" 35,tok "]" 36,tok ";" 37]
    (sliced (nameTree (tok "m" 31)) (some (nameTree (tok "a" 33))) (some (nameTree (tok "b" 35))) 36)
    [tok ";" 37] := by
  refine .both (more := [tok "b" 35,tok "]" 36,tok ";" 37]) 34 36 rfl ?_ rfl ?_
  all_goals exact ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
    .stop (by constructor <;> decide),.stop (by decide)⟩

example : statement 1 true sel = some (Item.mk (ret 35 68 [pickedTree]),after) :=
  sentenceRead (Sentence.switchTail 35 (.last (by decide) switchTerm rfl) (.direct 69 [])) (by decide)
example (rt : Bool) :
    Term 2 {} 1 [tok "#" 0,evalKeyword rt 0,tok "x" 10,tok ";" 11]
      (evalTree rt 0 (nameTree (tok "x" 10))) [tok ";" 11] :=
  ⟨_,_,_,_,.directive rt 0
    ⟨_,_,_,_,.scalar (by constructor <;> decide) (by decide) (.ref (by decide)),
      .stop (by constructor <;> decide),.stop (by decide)⟩,
    .stop (by constructor <;> decide),.stop (by decide)⟩
"""
        script.write_text(code + f"def native : Packet := {expected}\n"
                          'example : exportTree raw (fileTree raw 0 (tok "package" 0) (tok "a" 8) [decl]) '
                          '= native := by decide +kernel\n', encoding='utf8')
        run(str(script))

    def test_selected_headers(self):
        run, script = self.audit
        lines = ["import ThorFrontGrammar", "open ThorInput ThorFrontGrammar",
                 "set_option maxRecDepth 16000", "set_option maxHeartbeats 10000000",
                 'def cfg : ThorPackage.Config := ⟨[],word "app",word "darwin",word "arm64"⟩']
        headers = [
            "", "#+private\n", "#+private file\n", "#+private package\r\n",
            "#+build darwin\r\n#+private file\r\n#+build darwin\r\n",
            "#+build linux, darwin arm64\n", "#+build darwin !arm64\n",
            "#+build !linux\n#+build !amd64\n", "#+build ignore\n", "#+test\n",
            "#+build-project-name app\n", "#+build-project-name other\n",
            "#+build-project-name other\n#+build-project-name app\n",
            "#+build-project-name !app\n", "#+lazy\n", "#+build\tarm64\n",
        ]
        for i, header in enumerate(headers):
            raw = (header+"package main\nx :: 3\n").encode()
            self.source.write_bytes(raw)
            lines.append(f'def src{i} : List Nat := {list(raw)}')
            for test in [False, True] if header == "#+test\n" else [False]:
                args = ["--target-os=darwin", "--target-arch=arm64", "--project-name=app"]
                if test:
                    args.append("--test")
                if i % 2:
                    args.append("--odin")
                result = subprocess.run([self.parser,self.source,*args],capture_output=True,timeout=30)
                self.assertEqual(result.returncode,0,(header,result.stdout))
                data = json.loads(result.stdout)
                expr = f'selectedFile cfg {str(test).lower()} {str(bool(i % 2)).lower()} "x.thor" src{i}'
                if data['excluded']:
                    lines.append(f'example : ({expr}).map (·.2.isSome) = some false := by decide +kernel')
                else:
                    privacy = ("some "+str(data['private_file']).lower()) if data['private'] else "none"
                    tags = [list(t.encode()) for t in data['file_tags']]
                    spans = [tuple(t) for t in data['selection_tags']]
                    lines.append(f'example : ({expr}).map (fun (t,p) => (t.lines,t.selection,'
                                 f't.visibility,t.offset,p.isSome)) = some ({tags},{spans},{privacy},'
                                 f'{len(header.encode())},true) := by decide +kernel')
        lines += [
            'example : selectedFile cfg false false "x.thor" (word "#+test\\ninvalid") = '
            'some ({enabled := false,lines := [word "#+test"],selection := [(0,6)],offset := 7},none) '
            ':= by\n  apply inactiveSource (tags := ThorPackage.prependTag 0 (word "#+test") '
            '{enabled := false, selected := true} {offset := 7}) <;> try rfl\n  exact Headers.tag (rest := word "invalid") '
            '(word "test") (by decide) (by rfl) (.done (by decide))',
        ]
        script.write_text("\n".join(lines)+"\n",encoding="utf8")
        run(str(script))

    def test_payload_mutations(self):
        self.check('package main\nf :: proc(x:int) {\n a := f"{{}} {x:08d} and {x:{x}.2f}"\n}\n',
                   mutations=[lambda d: d['features'][0]['parts'].pop(),
                              lambda d: d['features'][0]['parts'][1].update(format_start=0),
                              lambda d: d['features'][0]['parts'][3]['format_exprs'].pop(),
                              lambda d: d['features'][0]['parts'][2].update(end=5)])
        self.check('package main\nf :: proc(x:int) {\n y := switch x {case < 3, 4: 1; case: 2}\n}\n',
                   mutations=[lambda d: d['features'][0]['cases'].reverse(),
                              lambda d: d['features'][0]['cases'][0]['matches'].pop(),
                              lambda d: d['features'][0]['cases'][1].update(result=[3,4])])
        self.check('package main\nf :: proc() {#switch {case true: k :: 2\ncase: k :: 3\n}\n}\n',
                   mutations=[lambda d: d['features'][0]['cases'][0]['statements'].pop()])
        def loop(d):
            return next(f for f in d['features'] if f['kind'] == 'Comprehension')
        self.check('package main\ns :: [x*x for x in 0..<10 if x>1]\n',
                   mutations=[lambda d: loop(d).update(loop=[3,4]),
                              lambda d: loop(d).update(spread=not loop(d)['spread'])])

    def test_dialect(self):
        run, script = self.audit
        code = ['import ThorFrontParse','open ThorFrontParse','set_option maxRecDepth 16000']
        for i,body in enumerate(['square :: proc(n:int)->int { return n*n }',
                                 'square :: fn(n:int)->int { n*n }', 'value :: 2 ** 3',
                                 'msg :: f"hello {user}"', 'import * "core:fmt"',
                                 'import "core:fmt" / print, println',
                                 'import _ "core:math" / sqrt']):
            src = ('package main\n'+body+'\n').encode()
            self.source.write_bytes(src)
            code.append(f'def src{i} : List Nat := {list(src)}')
            for name,forced in [('demo.thor',False),('demo.odin',False),('demo.thor',True)]:
                opts = ['--odin'] if forced or name.endswith('.odin') else []
                result = subprocess.run([self.parser,self.source,*opts],capture_output=True,timeout=60)
                accepted = i == 0 or not opts
                if opts and body.startswith('msg'):
                    # Odin tokenizes f and the quoted text separately. The syntax
                    # pass can return a tree, but it cannot certify an interpolation.
                    parsed = json.loads(result.stdout)
                    self.assertEqual(result.returncode, 0)
                    self.assertEqual(parsed['features'], [])
                    self.assertEqual([n['kind'] for n in parsed['nodes'][3:]],
                                     ['Ident','ExpressionStatement','Literal'])
                else:
                    self.assertEqual(result.returncode,0 if accepted else 1, (body,opts,result.stdout[:180]))
                call = f'forFile "{name}" {str(forced).lower()} src{i}'
                if accepted:
                    expected = packet_literal(json.loads(result.stdout))
                    code.append(f'example : {call} = some {expected} := by decide +kernel')
                else:
                    code.append(f'example : {call} = none := by decide +kernel')
        script.write_text('\n'.join(code)+'\n',encoding='utf8')
        run(str(script))

    def test_documented_packets(self):
        # Compare all files, including the largest, without materializing a
        # Lean theorem with thousands of rows as nested constructor terms.
        examples = frames.base.ROOT/'examples'
        paths = sorted(p.relative_to(examples).as_posix() for p in examples.rglob('*.thor')
                       if not any(c.startswith('.') for c in p.relative_to(examples).parts))
        run, script = self.audit
        script.write_text("""import Lean.Data.Json
import ThorFrontGrammar
open Lean ThorFrontParse
def checkFiles (paths : List String) : IO Unit := do
  for path in paths do
    let buf ← IO.FS.readBinFile ("examples/" ++ path)
    let src := buf.data.toList.map UInt8.toNat
    let some (p,d) := ThorFrontGrammar.detailed src | throw (IO.userError ("reader rejected " ++ path))
    let metadata := [toJson d.comments, toJson d.dos, toJson d.immutables, toJson d.scopeMarks,
                     toJson d.auto, toJson d.muts, toJson d.ro]
    let rows := p.input.raw.map fun n =>
      [toJson n.kind,toJson n.span,toJson n.parent,toJson n.name,toJson n.op,toJson n.mode,
       toJson n.wire.roles,toJson n.wire.groups]
    let features := p.input.features.map fun f => [toJson f.tag,toJson f.span,toJson f.selector]
    let projection := [toJson rows,toJson features,toJson p.input.mutableRows,toJson p.input.parts,
                       toJson p.separators,toJson p.edits,toJson p.input.promoted,toJson p.extras]
    let some live := ThorFrontGrammar.configured src p.input |
      throw (IO.userError ("unresolved branch in " ++ path))
    let obs := toJson (live.map fun (k,sc,d,e) =>
        [toJson k,toJson sc,toJson d,toJson e.roles,toJson e.groups])
    IO.println (toJson [toJson projection,obs,toJson metadata]).compress
#eval checkFiles """+json.dumps(paths, ensure_ascii=False)+'\n', encoding='utf8')
        lines = run(str(script)).splitlines()
        self.assertEqual(len(lines), len(paths))
        for path,line in zip(paths,lines):
            with self.subTest(path=path):
                packet, table = self.read(examples/path)
                nodes = packet['nodes']
                projection, observed, metadata = json.loads(line)
                for key,values in zip(('comments', 'do_tokens', 'immutables', 'scoped',
                                       'auto_parameters', 'mut_parameters', 'ro_parameters'), metadata, strict=True):
                    if key not in ('comments', 'do_tokens', 'immutables'):
                        values = [[p,lo,hi] for p,(lo,hi) in values]
                    self.assertEqual(values,packet[key], f'{path} {key}')
                rows = [[n['kind'], [n['start'],n['end']], None if n['parent'] == -1 else n['parent'],
                         n['name'], n['op'], n['bounds_check'],
                         sorted([k,v] for k,v in n['roles'].items() if v != [-1,-1]),
                         sorted([k,v] for k,v in n['lists'].items())] for n in nodes]
                features = [[f['kind'], [f['start'],f['end']],
                             None if f['selector'] == [-1,-1] else f['selector']] for f in packet['features']]
                parts = [[ [f['start'],f['end']], [[k,f[n]] for k,n in (
                    ('type','container_type'),('key','key'),('output','output'),('cond','condition'))
                    if f[n] != [-1,-1]]] for f in packet['features'] if f['kind']=='Comprehension']
                self.assertEqual(len(projection[0]), len(rows))
                for i,row in enumerate(rows):
                    self.assertEqual(projection[0][i], row, f'{path} row {i}')
                self.assertEqual(projection[1:], [features,
                    [i for i,n in enumerate(nodes) if n['mutable']], parts,
                    [[a,[b,c]] for a,b,c in packet['declaration_separators']],
                    [[e['start'],[e['end'],e['text']]] for e in packet['edits']],
                    [i for i,n in enumerate(nodes) if n.get('using_field') and n['kind']=='Field'],
                    list(packet_extras(packet))])
                self.assertEqual(len(observed), len(table))
                for i,expected in enumerate(table):
                    self.assertEqual(observed[i], expected, f'{path} observation {i}')
        # Retain the original kernel reductions in addition to the differential run.
        for name in ['imports/demo.thor', 'imports/selected.thor', 'demo/guide/guide.thor',
                     'no_alloc_io/demo.thor', 'string-repetition/main.thor']:
            with self.subTest(name=name):
                self.check((examples/name).read_bytes().decode('utf8'))
        self.check('''/* outer /* nested */ end */
package main
// attached
x :: 1 // trailing
y :: 2
f :: proc(){
    /* first */
    n:=1 // test
    /* second */ z:=2
    // unrelated
    n+=z
}
''', mutations=[lambda d: d['nodes'].pop(1)])

    def test_signatures(self):
        self.check('package main\nf :: fn(x: int,b: int)->int { x + b }\ng :: f(1,2)\n')
        self.check('package main\r\nf :: proc(n: int) -> int {\r\n return n ** 2\r\n}\r\n')
        self.check('package main\nf :: fn(n: int)->int { return n + 1 }\n')

    def test_mutations(self):
        self.check('package main\nv :: a ? b : c\n', corrupt=True, mutations=[
            lambda d: d['nodes'][3].update(op='if'),
            lambda d: d['nodes'][4].update(parent=1),
            lambda d: d['nodes'][5].update(name='wrong'),
            lambda d: d['nodes'][4].update(start=18),
            lambda d: d['nodes'][3]['roles'].update(x=d['nodes'][3]['roles']['cond']),
            lambda d: d['nodes'][1]['lists']['values'].clear(),
            lambda d: d['nodes'].pop(),lambda d: d['nodes'].append(d['nodes'][-1]),
            lambda d: d['nodes'][3].update(bounds_check=-1),
            lambda d: d['declaration_separators'].clear()])
        self.check('package main\nf :: fn(n: int)->int { n }\n', mutations=[
            lambda d: d['features'].reverse(), lambda d: d['features'].pop(),
            lambda d: d['edits'][0].update(text='fn'),
            lambda d: d['edits'][0].update(start=0)])
        self.check('package main\nx :: a ** b ** c\n', mutations=[
            lambda d: d['nodes'][3]['roles'].update(left=[18,24], right=[28,29]),
            lambda d: d['nodes'][5].update(op='*'),
            lambda d: d['nodes'][6].update(parent=3)])

    def test_outside(self):
        examples = ['v ::', 'v :: a **', 'v :: a * * b', 'v :: n in 0..<', 'v :: a--b',
                    'v :: a ?\n b : c', 'v :: a if b', 'v :: a not_in x..<1 +',
                    'f :: proc(n:int)->int { n }', 'v :: f(x', 'v :: "unfinished',
                    'v :: x /*', 'v :: x\ntrailing', 'v :: a . . b', 'v :: a + b )', 'v :: a ? b; : c',
                    'v :: 1e-', 'v :: 0h123', 'v :: 0x', 'v :: 0b2', 'v :: 2e-3e5',
                    'v :: f"{x"', 'v :: f"{}"', 'v :: f"{x[1)}"', 'v :: f"unfinished']
        code = ['import ThorFrontParse','open ThorFrontParse','set_option maxRecDepth 10000']
        for text in examples:
            raw = list(('package main\n'+text+'\n').encode())
            code.append(f'example : derive {raw} = none := by decide +kernel')
        run, script = self.audit
        script.write_text('\n'.join(code)+'\n',encoding='utf8')
        run(str(script))
