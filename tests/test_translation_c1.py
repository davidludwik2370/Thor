"""C1. Compare one delivered frontend with the native tokenizer, parser and resolver."""
from contextlib import ExitStack
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests import test_translation_frames as frames, test_translation_syntax as syntax
from tests import test_translation_unified as unified, test_translation_composed as composed
from tests.test_translation_frontend import modules
from tests.test_translation_local_emission import MODES
from tests.test_translation_parser import packet_literal
from tools.check_vet_source import kernel

seq = unified.seq
entries = composed.graph.entries
# Read native token spellings before the parser changes the stream. The
# grammar handles comments in a separate column and normalizes ASI to ';'.
SCANNER = r'''
package main
import tok "front:tokenizer"
import "core:os"
import "core:fmt"
main :: proc() {
    data, err := os.read_entire_file(os.args[1], context.allocator)
    if err != nil { panic("missing source") }
    defer delete(data)
    lexer: tok.Tokenizer
    tok.init(&lexer, string(data), os.args[1])
    lexer.thor = os.args[2]=="thor"
    lexer.flags = {.Insert_Semicolon}
    for {
        t := tok.scan(&lexer)
        if t.kind == .EOF { break }
        if t.kind == .Comment { continue }
        fmt.print(t.pos.offset, int(t.kind == .Semicolon))
        for b in transmute([]u8)t.text { fmt.printf(" %d", b) }
        fmt.println()
    }
    if lexer.error_count != 0 { panic("lexical error") }
}
'''

PREAMBLE = """import ThorC15Driver
open ThorFrontDiscovery ThorFrontUnified ThorFrontCompose ThorFrontProject
open ThorParsedDelivery ThorC1Driver
set_option maxRecDepth 40000
set_option maxHeartbeats 65000000
set_option synthInstance.maxSize 2400
"""


class ProductionFrontend(unittest.TestCase):
    setUp = frames.Frames.setUp
    invoke = frames.Frames.invoke
    read = unified.Unified.read
    with_runtime = staticmethod(unified.Unified.with_runtime)

    @classmethod
    def setUpClass(cls):
        frames.Frames.setUpClass.__func__(cls)
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        cls.audit = stack.enter_context(kernel(tuple(modules('ThorC15Driver'))))
        temp = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        probe = temp/'scanner.odin'
        probe.write_text(SCANNER)
        cls.scanners = []
        for i, flags in enumerate(MODES):
            out = temp/(f'scan{i}.exe' if os.name == 'nt' else f'scan{i}')
            subprocess.run([os.environ.get('THOR_ODIN', 'odin'), 'build', probe, '-file',
                            '-collection:front='+str(syntax.base.ROOT/'frontend'), '-out:'+str(out),
                            *flags], check=True, timeout=180)
            cls.scanners.append(out)

    def verify(self, script):
        lean, file = self.audit
        file.write_text(script)
        output = lean(str(file))
        self.assertNotIn('sorryAx', output)
        return output

    def tokens(self, raw, odin, scanner):
        # Build lines are consumed by project selection before file parsing.
        offset = 0
        while raw.startswith(b'#+', offset):
            offset = raw.index(b'\n', offset)+1
        src = self.root/'probe.txt'
        src.write_bytes(raw[offset:])
        output = subprocess.check_output([scanner, src, 'odin' if odin else 'thor'], timeout=20)
        rows = [list(map(int, line.split())) for line in output.splitlines()]
        return seq(f'⟨{[59] if semi else text},{offset+start}⟩' for start, semi, *text in rows)

    def observe(self, disk, overlay=None, flags=()):
        overlay = overlay or {}
        paths, rows, packets, answers = self.read(disk, overlay, flags)
        disk, collections = self.with_runtime(disk, paths)
        columns = []
        files = []
        for (path, active), packet in zip(paths, packets):
            files.append(unified.literal(packet))
            raw = overlay.get(path, disk.get(path)).encode()
            odin = path.endswith('.odin')
            # Match the target used by the observer even on a different host.
            argv = [self.parser, path, '--stdin', '--package', '--target-os=darwin', '--target-arch=arm64',
                    '--project-name='+self.app.name]
            if odin:
                argv.append('--odin')
            direct = json.loads(subprocess.check_output(argv, input=raw, timeout=60))
            self.assertEqual(direct.get('excluded', False), not active)
            if not active:
                self.assertEqual(direct['nodes'], [])
                columns.append('none')
                continue
            self.assertFalse(direct['diagnostics'])
            self.assertEqual(syntax.positions(direct), syntax.positions(packet[1]))
            shapes = seq(f'({json.dumps(k)},{scopes},{frames.edges(roles, groups, str)})'
                         for k, scopes, roles, groups in packet[2])
            self.assertEqual(files[-1], f'some ⟨{list(raw)},{packet_literal(direct)},{shapes}⟩')
            tokens = self.tokens(raw, odin, self.scanners[0])
            columns.append(f'some ({tokens},{syntax.positions(direct)})')
        report = composed.report((paths, rows))
        argv = ['-target:darwin_arm64', *[f'-define:{k}={str(b).lower()}' for k, b in flags]]
        settings = seq(f'({json.dumps(k)},{str(v).lower()})' for k, v in flags)
        return f"""
def src : Image := ⟨{entries(disk)},{entries(overlay)},{collections},"darwin","arm64",false⟩
def cmd : ThorShipInput.Request := ⟨.check,("linux","amd64"),{json.dumps(argv)},src.collections,src.overlay⟩
def opts : ThorParsedJobs.Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{{}},[],{{limit := 2048}}⟩
def req : Request := ⟨"{self.app.name}",{settings},128,128,opts,"main"⟩
#guard (ThorC1Input.load cmd src.disk).any fun (i,f) =>
  i.disk == src.disk && i.overlay == src.overlay && i.collections == src.collections &&
  i.system == src.system && i.arch == src.arch && i.testing == src.testing && f == req.flags
def rep : Report := {report}
def filesRead : List (Option Export) := {seq(files)}
def actual : Answers := {unified.trace(answers)}
def native : ThorC1Bindings.Observation :=
  (⟨rep,rep,⟨filesRead,actual⟩⟩,{seq(columns)})
"""

    def compare(self, disk, extra='', **kwargs):
        if isinstance(disk, str):
            disk = {'input/main.thor': disk}
        observations = self.observe(disk, **kwargs)
        self.verify(PREAMBLE + observations + """
#guard matchesBoth req src native native
""" + extra)

    def test_native_frames_and_hits_before_graph(self):
        # Compare every native frame and use, including shadowing, lookup
        # misses and a callback project whose graph is outside the model.
        for text in ("""package main
f :: proc(n: int) -> int {
    total := n
    {
        n := n + 1
        total += n
    }
    return total + n
}
main :: proc(){}
""", """package main
f :: proc(n:int) -> int {
    total := 0
    for n in 0..<n { total += n }
    return total + n
}
main :: proc() {}
""", """package main
f :: proc(v: any) {
    switch v in v {
    case int: _ = v
    case: _ = v
    }
}
main :: proc() {}
""", unified.SHORT):
            native = self.observe({'input/main.thor': text})
            self.verify(PREAMBLE + native + """
#guard ThorC1Bindings.frontend src req.root req.flags == some (ThorC1Bindings.projectReport native)
#guard !actual.isEmpty
#guard (ThorC1Bindings.read src req.root req.flags).any fun (c,fs) =>
  let p := ThorSemanticScope.project fs
  (actual.all fun (k,a) => ThorC15Bind.resolveAt c p k == some a) &&
    (fetch p 0).any fun idx => (shape idx).zipIdx.all fun (s,i) =>
      ThorC15Driver.frames idx i == some s.2.1 &&
      ["n","total","v","absent"].all fun name =>
        (ThorC15Lookup.lookup c 0 idx.packet i name).any fun cand =>
          let key := fun (b : ThorFrontLookup.Candidate) => (b.declaration,b.slot)
          cand.map key == (nearest idx i name).map key
""")

    def test_delivered_native_witness(self):
        self.app = self.root/'in'
        observed = self.observe({'in/a.thor': 'package main\nmain::proc(){x:>2}'})
        result = self.invoke('rust', 'transpile', flags=['-target:darwin_arm64'], directory=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        directory = Path(result.stdout.strip())
        actual = {f.relative_to(directory.parent).as_posix(): f.read_bytes().decode()
                  for f in sorted(directory.rglob('*.odin'))}
        self.assertEqual(list(actual), ['in/a.odin'])
        observed += f'def nativeDisk : List Entry := {entries(actual)}\n'
        witness = Path(__file__).with_name('translation_parsed_witness.lean').read_text()
        self.verify(witness.replace('import ThorParsedTotal', PREAMBLE) + observed + """
open ThorParsedPublication (physical)
open ThorParsedHost (cold)
open DeliveryWitness (minimal request exampleDelivery)
#guard ThorC1Input.load cmd src.disk == some (minimal,request.flags)
example : src = minimal := by decide +kernel
theorem nativeReport : matchesBoth request minimal native native = true := by decide +kernel
theorem nativeDelivery : ∃ m, dispatch request minimal cold = .delivered m ∧
    Corresponds request minimal cold m native ∧
    (physical minimal m.2).disk = nativeDisk ∧
    ∀ rt lib, ThorParsedBehavior.Exact request minimal (physical minimal m.2) rt lib := by
  obtain ⟨m,d,eq,g⟩ := exampleDelivery
  exact ⟨m,d,((observed d native native).mp nativeReport).1,eq,g⟩
#print axioms nativeDelivery
""")

    def test_callback(self):
        self.compare(unified.SHORT.replace('panic("wrong")', '_ = v'))

    def test_bindings_without_graph(self):
        # An unmodeled operation in the caller must not prevent checking
        # the callback parameter and its real, zero-width name slot.
        native = self.observe({'input/main.thor': unified.SHORT})
        self.verify(PREAMBLE + native + """
#guard ThorC1Bindings.frontend src req.root req.flags ==
  some (ThorC1Bindings.projectReport native)
#guard (expected req src).isNone
#guard !matchesBoth req src native native
#guard match dispatch req src ThorParsedHost.cold with
  | .unsupported _ => true
  | _ => false
""")

    def test_same_width_overlay(self):
        text = 'package main\na :: fn(x:int)->int {x+1}\nb :: fn(x:int)->int {x+2}\nmain :: proc(){ t :> a(2); _=t }\n'
        self.compare(text, """
#guard !matchesBoth req {src with overlay := []} native native
""", overlay={'input/main.thor': text.replace('a(2)', 'b(2)')})

    def test_conditional_last_definition(self):
        self.compare("""package main
when #config(WIDE,true) {
    f :: proc(a: int)->int { return a+1 }
} else {
    f :: proc(a: int)->int { return a+2 }
}
main :: proc(){ _=f(3) }
""", """
#guard !matchesBoth {req with flags := req.flags.reverse} src native native
""", flags=[('WIDE', True), ('WIDE', False)])

    def test_multiple_slots_generic_default(self):
        self.compare("""package main
inc :: fn(x:$T, y:T = 1) -> T { x+y }
pair :: proc(n:int)->(a,b:int){a=n;b=n+1;return}
main :: proc() { a,b := pair(1); _ = inc(a,b) }
""")

    def test_scopes_and_utf8(self):
        self.compare("""package main
// café
f :: proc(n: int) -> int {
    total := n
    {
        n := n + 1
        total += n
    }
    return total + n
}
main :: proc(){}
""".replace('\n', '\r\n'))

    def test_mixed_project(self):
        self.compare({'input/main.thor': 'package main\nmain :: proc(){a:>twice(2); _=a}\n',
                      'input/twice.odin': 'package main\ntwice :: proc(n:int)->int {return n+n}\n',
                      'input/x_linux.thor': 'package main\nignored :: proc(){}\n'})

    def test_build_tags_and_visibility(self):
        self.compare({'input/main.thor': 'package main\nmain :: proc() { _=go(2) }\n',
                      'input/lib.thor': '#+build darwin\r\n#+private file\r\npackage main\n'
                                        'local :: fn(x:int)->int{x+1}\n',
                      'input/ops.thor': 'package main\ngo :: fn(x:int)->int{x+1}\n',
                      'input/test.thor': '#+test\npackage main\ngo :: fn(x:int)->int{x-1}\n'},
                     """
#guard !matchesBoth req {src with testing := true} native native
#guard !matchesBoth req {src with system := "linux"} native native
""")

    def test_nested_staging_overlays(self):
        self.compare('package main\ntwice :: fn(x:int) -> int { x * 2 }\n'
                     'main :: proc(){x := #run twice(#run twice(2))}\n')

    def test_selective_import(self):
        self.compare({'input/lib/ops.thor': 'package lib\nstep :: fn(x:int)->int { x+1 }\n',
                      'input/main.thor': '''package main
import "lib" / step
test :: proc(step:int) -> int { return lib.step(step) }
main :: proc() { x := step(2); _ = test(x) }
'''})

    def test_deliberately_changed_reports(self):
        self.compare("""#+build darwin
// header
package main
id :: proc(x:int,y:int=1)->int{return x+y}
main :: proc(){a:>id(3)}
""", """
open ThorC1Bindings (Observation)
def miss (b : Observation) :=
  !matchesBoth req src native b && !matchesBoth req src b native && !matchesBoth req src b b
def badColumn (f : ThorC1Files.Column → ThorC1Files.Column) :=
  miss (native.1,native.2.map (Option.map f))
def changed (data : Evidence) := miss ({native.1 with data},native.2)
#guard badColumn fun (ts,d) => (ts.reverse,d)
#guard badColumn fun (ts,d) => (ts.map (fun t => {t with pos := t.pos+1}),d)
#guard badColumn fun (ts,d) => (ts.map (fun t => {t with text := [42]}),d)
#guard badColumn fun (ts,d) => (ts,{d with comments := []})
#guard badColumn fun (ts,d) => (ts,{d with immutables := []})
#guard miss (native.1,[none]) && miss (native.1,[]) && miss (native.1,native.2 ++ [none])
#guard changed ⟨[none],actual⟩
#guard changed ⟨filesRead,actual.tail⟩
#guard changed ⟨filesRead,actual.map fun (p,_) => (p,none)⟩
#guard changed ⟨filesRead,actual.map fun (p,_) => (p,some (0,1,2))⟩
#guard miss ({native.1 with first := {rep with rows := rep.rows.reverse}},native.2)
#guard miss ({native.1 with again := {rep with paths := []}},native.2)
#guard !matchesBoth {req with fuel := 0} src native native
#guard !matchesBoth {req with root := "elsewhere"} src native native
#guard matchesBoth {req with fuel := 64, limit := 64} src native native
#guard match dispatch req src ThorParsedHost.cold with
  | .delivered _ => true
  | _ => false
""")

    def test_rejection_preserves_resolver_evidence(self):
        # Compare the exact use and origin from the native diagnostic with
        # the independently derived model decision. Vary graph support and
        # ensure that a disabled write cannot win source order.
        for line in ['main :: proc(){x:>2; x=3}', 'main :: proc(){x:>2; panic("x"); x=3}',
                     'main :: proc(){x:>2; when false {x=5};x=3}',
                     '@(unused) f :: proc(){x:>2; x=3}\nmain :: proc(){}']:
            with self.subTest(line=line):
                text = f'package main\n{line}\n'
                native = self.observe({'input/main.thor': text})
                check = self.invoke('rust', 'check', directory=True)
                self.assertEqual(check.returncode, 1, check.stderr)
                output = check.stdout + check.stderr
                self.assertIn(f'main.thor(2:{line.index("x=3")+1}):', output)
                self.assertIn(f'main.thor(2:{line.index("x:>")+1}): Note: Immutable storage', output)
                self.assertIn("Cannot write immutable storage 'x'", output)
                site, origin = text.index('x=3'), text.index('x:>')
                self.verify(PREAMBLE + native + f"""
#guard ThorC1Bindings.frontend src req.root req.flags ==
  some (ThorC1Bindings.projectReport native)
#guard match dispatch req src ThorParsedHost.cold with
  | .reject (.permission,e) =>
    e.site == ⟨0,{site},{site+1}⟩ && e.origin == ⟨0,{origin},{origin+1}⟩ && e.reason == .frozen
  | _ => false
""")

    def test_lookahead_does_not_report_at_the_previous_token(self):
        for prefix in ('f', 'f!', '""', '``'):
            for ch, error in [('\0', 'illegal character NUL'), ('\ufeff', 'illegal byte order mark')]:
                before = 'main :: proc() { ' + prefix
                self.source.write_bytes(('package main\r\n'+before+ch+' }\r\n').encode())
                for _ in range(2):
                    check = self.invoke('rust', 'check', directory=True)
                    text = check.stdout + check.stderr
                    self.assertEqual(check.returncode, 1, text)
                    self.assertEqual(text.count(error), 1, text)
                    self.assertNotIn("Error: illegal character '", text)
                    self.assertIn(f'main.thor(2:{len(before)+1}):\nError: {error}', text)

    def test_bad_syntax_never_counts_as_agreement(self):
        lines = [b'main :: proc(){x := }', b'main :: proc(){x := (1+2}', b'main :: proc(){ /*']
        script = [PREAMBLE]
        for data in lines:
            raw = b'package main\n'+data+b'\n'
            self.source.write_bytes(raw)
            fresh = self.invoke('rust', 'check', directory=True)
            again = self.invoke('rust', 'check', directory=True)
            self.assertEqual(fresh.returncode, 1, fresh.stderr)
            self.assertEqual(again.returncode, 1, again.stderr)
            self.assertEqual(again.stderr, fresh.stderr)
            self.assertIn('main.thor(2:', fresh.stdout + fresh.stderr)
            script.append(f'#guard (ThorFrontParse.forFile "main.thor" false {list(raw)}).isNone')
        self.verify('\n'.join(script))

    def test_formatted_string_before_graph(self):
        text = 'package main\nmain :: proc(){x := f"{42:04d}"}\n'
        native = self.observe({'input/main.thor': text})
        check = self.invoke('rust', 'check', directory=True)
        self.assertEqual(check.returncode, 0, check.stderr)
        self.verify(PREAMBLE + native + """
#guard ThorC1Bindings.frontend src req.root req.flags ==
  some (ThorC1Bindings.projectReport native)
#guard (expected req src).isNone
#guard !matchesBoth req src native native
""")

    def test_interpolation_overlay_is_checked_before_projection(self):
        text = 'package main\nmain :: proc(){x := f"{42:04d}"}\n'
        _, _, packets, _ = self.read({'input/main.thor': text}, {}, [])
        original = packets[0]
        altered = deepcopy(original)
        node = next(n for n in altered[1]['nodes'] if n['kind'] == 'Interpolation')
        node['parts'][1]['format_end'] -= 1
        with self.assertRaisesRegex(ValueError, 'incorrect interpolation'):
            unified.literal(altered)
        altered = deepcopy(original)
        altered[1]['features'].append(altered[1]['features'][0])
        with self.assertRaisesRegex(ValueError, 'duplicate feature'):
            unified.literal(altered)
        altered = deepcopy(original)
        altered[1]['features'].clear()
        with self.assertRaisesRegex(ValueError, 'incorrect interpolation'):
            unified.literal(altered)

    def test_graph_match_does_not_imply_delivery(self):
        self.compare('package main\nmain :: proc(){a:=[2]int{1,2};i:=1;x:=a[i]}\n', """
#guard match dispatch req src ThorParsedHost.cold with
  | .unsupported _ => true
  | _ => false
""")

    def test_physical_header_binding_positions(self):
        # Verify the Rust binding report too. A missing file comment shifts
        # every later node index even if the package byte offset looks right.
        for start in ('\ufeff', '#!/usr/bin/env thor\n', '\ufeff#! test\r\n',
                      '// docs\r\r\n', '// a\rb\n', '#! first\n#! second\n'):
            with self.subTest(start=start):
                self.compare(start+'package main\nmain :: proc() { n := 1; _ = n }\n')

    def test_embedded_hash_bang_comments(self):
        for raw in ('package main\n#! " unmatched quote\nmain :: proc() {}\n',
                    'package main\nmain :: proc() { n := 2 #! / * \r\n _ = n }\n'):
            with self.subTest(raw=raw):
                self.compare(raw)
        # Inside a string the marker remains literal text. Check the
        # complete frontend, independently of the supported call graph.
        for text in ('"#!"', '"ordinary"'):
            native = self.observe({'input/main.thor':
                                   f'package main\nmain :: proc() {{ s := {text}; _ = s }}\n'})
            self.verify(PREAMBLE + native + """
#guard ThorC1Bindings.frontend src req.root req.flags ==
    some (ThorC1Bindings.projectReport native)
#guard (expected req src).all (· == native)
""")

    def test_operators_and_profiles(self):
        raw = ('package main\r\n// α\r\nmain :: proc(){n:=2; '
               'for i in 0..<3 { n+=i }; if n>=3 && n!=5 { n=0 }}').encode()
        answers = [self.tokens(raw, False, scanner) for scanner in self.scanners]
        self.assertEqual(answers, [answers[0]]*len(self.scanners))
        self.compare(raw.decode())

    def test_request_and_reads(self):
        self.verify(Path(__file__).with_name('translation_c1.lean').read_text())
