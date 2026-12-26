"""Core 8.12f. Independent readback of Odin and UTF-8 source-map edits."""
from bisect import bisect_right
from dataclasses import dataclass
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

from tests import test_rust_compiler as base
from tests.test_translation_frontend import modules
from tools.check_vet_source import kernel


PROGRAM = '''package main
import "core:fmt"
// kept café 🦉
twice :: fn(value: int) -> int { value * 2 }
main :: proc() {
    total: int = (3 + 4) * 5
    steps := 32 / (8 / 2)
    data := [3]int{2,3,5}
    row ~:= make([]int, 1)
    row[0] = twice(data[-1])
    fmt.println(total, steps, row[0], "quoted\\" 🦉")
}
'''
PLAN = (base.ROOT/'rust/src/print_plan.rs').read_text()


def edit_pairs():
    for a, b, c, d in itertools.combinations_with_replacement(range(6), 4):
        for x, y in itertools.product((0, 1, 3), repeat=2):
            yield a, b, c, d, x, y


def oracle():
    """Each output byte has an input interval. Include a whole replacement on overlap."""
    for a, b, c, d, x, y in edit_pairs():
        emitted = ([(i, i+1) for i in range(a)] + [(a, b)]*x +
                   [(i, i+1) for i in range(b, c)] + [(c, d)]*y +
                   [(i, i+1) for i in range(d, 5)])
        for i, j in itertools.combinations_with_replacement(range(6), 2):
            start = sum(hi <= i for lo, hi in emitted)
            end = start if i == j else sum(lo < j for lo, hi in emitted)
            yield f'{start}:{end}'


def compiled(plan):
    with tempfile.TemporaryDirectory(prefix='thor-projection-') as td:
        p = Path(td)
        (p/'plan.rs').write_text(plan)
        (p/'main.rs').write_text('''
#[derive(Clone, Copy)]
struct Span { start: usize, end: usize }
impl Span { fn new(start:usize, end:usize) -> Self { Self{start, end} } }
mod plan;
fn main() {
    for line in include_str!("cases").lines() {
        let v: Vec<usize> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [a,b,c,d,x,y] = v[..] else { panic!("invalid input") };
        let pos = a+x+(c-b);
        let edits = [(Span::new(a,b),Span::new(a,a+x)), (Span::new(c,d),Span::new(pos,pos+y))];
        for i in 0..=5 {
            for j in i..=5 {
                let r = plan::remap(&edits,Span::new(i,j));
                println!("{}:{}",r.start,r.end);
            }
        }
    }
}''')
        (p/'cases').write_text('\n'.join(' '.join(map(str, case)) for case in edit_pairs()))
        subprocess.run(['rustc', '--edition=2021', 'main.rs', '-o', 'probe'], cwd=p,
                       check=True, capture_output=True, timeout=90)
        return subprocess.run([p/'probe'], cwd=p, check=True, capture_output=True,
                              timeout=60, text=True).stdout.splitlines()


# Test the current UTF-8 map format independently of the frozen Python compiler.
@dataclass(frozen=True)
class Origin:
    file: str
    start: int
    end: int
    kind: str = "generated"
    exact: bool = False


class SourceMap:
    def __init__(self, segments, expansions=(), regions=()):
        self.segments = segments
        self.expansions = expansions
        self.regions = regions
        self.starts = [s[0] for s in segments]

    def lookup(self, offset, length=1):
        if not self.segments or offset < 0 or offset > self.segments[-1][1]:
            return None
        s = self.segments[max(0, min(bisect_right(self.starts, offset) - 1, len(self.segments) - 1))]
        a, b, file, start, end, kind, exact = s
        if exact:
            start += min(max(offset - a, 0), b - a)
            end = min(end, start + max(length, 1))
        return Origin(file, start, end, kind, exact)

    def rewrite(self, raw, edits):
        """Edit emitted source while retaining existing debug regions."""
        edits = sorted(edits, key=lambda item: (item[0], item[1]))
        ends, timeline = [], []
        segments, chunks = [], []
        cursor = output_offset = 0

        def copied(start, end):
            nonlocal output_offset
            chunks.append(raw[start:end])
            for a, b, file, first, last, kind, exact in self.segments:
                low, high = max(a, start), min(b, end)
                if low >= high:
                    continue
                origin_start = first + low-a if exact else first
                origin_end = origin_start + high-low if exact else last
                segments.append([output_offset+low-start, output_offset+high-start,
                                 file, origin_start, origin_end, kind, exact])
            output_offset += end-start

        for start, end, text, origin in edits:
            if (start < cursor or end < start or end > len(raw)
                    or any(i < len(raw) and raw[i] & 0xc0 == 0x80 for i in (start, end))):
                raise ValueError('Overlapping or invalid generated-source edits')
            copied(cursor, start)
            encoded = text.encode('utf-8')
            chunks.append(encoded)
            if encoded:
                segments.append([output_offset, output_offset+len(encoded), origin.file,
                                 origin.start, origin.end, origin.kind, False])
            ends.append((end, start == end))
            timeline.append((start, output_offset, output_offset + len(encoded)))
            output_offset += len(encoded)
            cursor = end
        copied(cursor, len(raw))

        def shifted(offset, opening):
            # Same half-open convention as the native emitter. Between
            # replacements the unchanged run has a constant displacement.
            i = bisect_right(ends, (offset, opening))
            if i < len(timeline) and timeline[i][0] < offset:
                return timeline[i][1 if opening else 2]
            return timeline[i-1][2] + offset - ends[i-1][0] if i else offset

        def regions(rows):
            return [[shifted(row[0], True), shifted(row[1], row[0] == row[1]), *row[2:]] for row in rows]

        return b''.join(chunks), SourceMap(segments, regions(self.expansions), regions(self.regions))

    def json(self, generated, sources):
        referenced = {s[2] for s in self.segments}
        referenced.update(s[2] for s in self.expansions)
        referenced.update(s[3] for s in self.regions)
        return {"version": 1, "encoding": "utf-8", "generated": str(generated),
                "sources": {str(p): s.raw.decode("utf-8") for p, s in sources.items() if str(p) in referenced},
                "segments": self.segments, "expansions": self.expansions,
                "regions": self.regions}


class Projection(unittest.TestCase):
    def test_native_projections_and_incorrect_edits(self):
        expected = list(oracle())
        self.assertEqual(len(expected), 23814)
        actual = compiled(PLAN)
        self.assertEqual(actual, expected)
        for old, new in [('old.end == point && opening', 'old.end == point && !opening'),
                         ('if opening { new.start }', 'if !opening { new.start }'),
                         ('range.start == range.end', 'false'),
                         ('old.start < point', 'old.start <= point')]:
            with self.subTest(replacement=new):
                bad = PLAN.replace(old, new)
                self.assertNotEqual(bad, PLAN)
                changed = compiled(bad)
                self.assertNotEqual(changed, expected)

    def test_consumer_projection_and_offsets(self):
        annotations = [[i,j,'b',1,2] for i,j in itertools.combinations_with_replacement(range(6),2)]
        original = SourceMap([[0,5,'a',0,5,'source',True]], annotations)
        inserted = Origin('helper', 10, 14)
        actual = []
        for a,b,c,d,x,y in edit_pairs():
            raw, output = original.rewrite(b'abcde', [(a,b,'x'*x,inserted),(c,d,'y'*y,inserted)])
            self.assertEqual(raw, b'abcde'[:a]+b'x'*x+b'abcde'[b:c]+b'y'*y+b'abcde'[d:])
            actual.extend(f'{i}:{j}' for i,j,*_ in output.expansions)
            for at, char in enumerate(raw):
                loc = output.lookup(at)
                if char in b'xy':
                    self.assertEqual(loc,inserted)
                else:
                    self.assertEqual(loc,Origin('a',char-97,char-96,'source',True))
        self.assertEqual(actual,list(oracle()))

    def test_annotation_only_files_and_utf8_boundaries(self):
        source = SourceMap([[0,6,'a',0,6,'source',True]], [[1,5,'b',0,1]],
                           [[5,5,'debug-capture','c',0,1]])
        raw = 'a😀z'.encode()
        files = {key:SimpleNamespace(raw=raw) for key in 'abcd'}
        packet = source.json('out',files)
        self.assertEqual(set(packet['sources']),set('abc'))
        origin = Origin('a',1,5)
        for a,b in [(-1,0),(0,7),(5,1),(1,2),(4,5),(2,2)]:
            with self.subTest(a=a,b=b), self.assertRaises(ValueError):
                source.rewrite(raw, [(a,b,'',origin)])
        with self.assertRaises(ValueError):
            source.rewrite(raw, [(0,5,'',origin),(1,6,'',origin)])
        emitted, output = source.rewrite(raw, [(1,5,'x',origin),(1,1,'α',origin),
                                               (1,1,'β',origin),(5,5,'!',origin)])
        self.assertEqual(emitted, 'aαβx!z'.encode())
        self.assertEqual(output.expansions[0][:2],[5,6])
        self.assertEqual(output.regions[0][:2],[7,7])
        self.assertIsNone(output.lookup(-1))
        self.assertIsNone(output.lookup(len(emitted)+1))
        self.assertEqual(output.lookup(len(emitted)),Origin('a',6,6,'source',True))


def verify_map(test, path):
    raw = path.read_bytes()
    packet = json.loads(Path(str(path)+'.map.json').read_bytes())
    test.assertEqual(packet['generated_sha256'], hashlib.sha256(raw).hexdigest())
    files = {key:value.encode() for key,value in packet['sources'].items()}
    used = set()
    cursor = 0
    consumer = SourceMap(packet['segments'],packet['expansions'],packet['regions'])
    for a,b,f,i,j,kind,exact in packet['segments']:
        test.assertEqual(a,cursor)
        test.assertGreater(b,a)
        used.add(f)
        test.assertTrue(0 <= i <= j <= len(files[f]))
        raw[a:b].decode()
        files[f][i:j].decode()
        if exact:
            test.assertEqual(raw[a:b],files[f][i:j])
        for at in range(a,b):
            origin = consumer.lookup(at,1)
            test.assertEqual(origin.file,f)
            test.assertEqual((origin.start,origin.end),(i+at-a,i+at-a+1) if exact else (i,j))
        cursor = b
    test.assertEqual(cursor,len(raw))
    for table,slot in [('expansions',2),('regions',3)]:
        for row in packet[table]:
            a,b = row[:2]
            f,i,j = row[slot:slot+3]
            used.add(f)
            test.assertTrue(0 <= a <= b <= len(raw))
            test.assertTrue(0 <= i <= j <= len(files[f]))
            raw[a:b].decode()
            files[f][i:j].decode()
    test.assertEqual(set(files),used)
    return raw


class Ordinary(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    def emitted(self, body, flags=()):
        self.source.write_bytes(body.encode())
        result = self.invoke('rust','transpile',flags=flags)
        self.assertEqual(result.returncode,0,result.stderr)
        return verify_map(self,Path(result.stdout.strip()))

    def test_checked_and_unchecked_source_maps(self):
        for flags in ([],['-disable-assert'],base.UNCHECKED):
            with self.subTest(flags=flags):
                body = PROGRAM.replace('\n','\r\n')
                raw = self.emitted(body,flags)
                self.assertIn('// kept café 🦉\r\n'.encode(),raw)
                self.assertIn(r'"quoted\" 🦉"'.encode(),raw)
                result = self.invoke('rust','run',flags=flags)
                self.assertEqual(result.returncode,0,result.stderr)
                self.assertEqual(result.stdout.strip(),'35 8 10 quoted" 🦉')

    def test_user_spelling_displaces_private_prefix_on_cached_rebuild(self):
        raw = self.emitted(PROGRAM)
        prefix = '__thor_' + hashlib.sha256(str(self.source).encode()).hexdigest()[:12] + '_'
        self.assertIn((prefix+'pure_validate_').encode(),raw)
        body = PROGRAM.replace('total: int',prefix+'x_keep := 11\n    _ = '+prefix+'x_keep\n    total: int')
        shifted = self.emitted(body)
        self.assertIn((prefix+'x_x_pure_validate_').encode(),shifted)
        self.assertNotIn((prefix+'pure_validate_').encode(),shifted)
        again = self.emitted(PROGRAM)
        self.assertEqual(again,raw)

    def test_independent_diagnostic_next_to_unused_declaration(self):
        self.source.write_text('package main\nmain :: proc() {\n'
                               '    if true do unused := "🌱"\n    fmt_missing("🥕")\n}\n')
        result = self.invoke('rust','build',flags=['-debug'])
        self.assertNotEqual(result.returncode,0)
        self.assertIn('main.thor(4:5)',result.stderr)
        self.assertIn('fmt_missing',result.stderr)


    def test_debug_map_after_do_block_rewrite(self):
        body = ('package main\nmain :: proc() {\n'
                '    if true do first, second := "🌱", "🥕"\n'
                '    z := 2; _ = z\n}\n')
        self.source.write_text(body)
        result = self.invoke('rust','run',flags=['-debug','-thread-count:1'])
        self.assertEqual(result.returncode,0,result.stderr)
        self.assertIn('main.thor(3:16)',result.stderr)
        self.assertIn('main.thor(3:23)',result.stderr)
        path, = (self.root/'rust').rglob('main.odin')
        raw = verify_map(self,path)
        self.assertIn(b'_ = 0',raw)
        self.assertNotIn(b'if true do',raw)
        packet = json.loads(Path(str(path)+'.map.json').read_bytes())
        mapper = SourceMap(packet['segments'],packet['expansions'],packet['regions'])
        offset = raw.index(b'z :=')
        loc = mapper.lookup(offset)
        self.assertEqual(loc.start,body.encode().index(b'z :='))
        self.assertEqual(loc.file,str(self.source))

    def emitted_files(self):
        first = 'package main\nPoint :: struct { x: i32, y: int }\ninc :: proc()->int{return 3+1}\n'
        second = ('package main\n@(private="file") helper :: proc()->int{return inc()}\n'
                  'main :: proc(){ answer :> helper(); _ = answer }\n')
        (self.app/'a.thor').write_bytes(first.encode())
        self.source.write_bytes(second.encode())
        result = self.invoke('rust','transpile',directory=True,flags=['--track-allocations=off'])
        self.assertEqual(result.returncode,0,result.stderr)
        out = Path(result.stdout.strip())
        left = verify_map(self,out/'a.odin')
        right = verify_map(self,out/'main.odin')
        self.assertEqual(left, first.encode())
        self.assertEqual(right, second.replace(':>',':=').encode())
        return left,right

    def test_lean_cross_check(self):
        raw = self.emitted(PROGRAM)
        lines = [line.strip() for line in raw.splitlines()
                 if line.strip().startswith((b'total:', b'steps :='))]
        self.assertEqual(len(lines),2)
        left,right = self.emitted_files()
        with kernel(modules('ThorPrintBoundary')) as (run, script):
            result = run(str(base.ROOT/'tests/translation_serialization.lean'))
            self.assertEqual(result.strip(),'checked')
            script.write_text('''import ThorPrintBoundary
open ThorPrintSyntax
def total : Expr := .binary "*" (.binary "+" (.atom "3") (.atom "4")) (.atom "5")
def steps : Expr := .binary "/" (.atom "32") (.binary "/" (.atom "8") (.atom "2"))
''' + '\n'.join(f'#eval declaration {list(line)} == some {expected}'
                for line,expected in [(lines[0],'("total",some "int",total)'),
                                      (lines[1],'("steps",none,steps)'),
                                      (lines[0].replace(b'int',b'i32'),'("total",some "int",total)'),
                                      (lines[1].replace(b'(',b'').replace(b')',b''),'("steps",none,steps)')]))
            decoded = run(str(script))
            self.assertEqual(decoded.splitlines(),['true','true','false','false'])
            script.write_text('''import ThorPrintBoundary
open ThorPrintNames ThorPrintBoundary
def sample (a b : List Nat) : List Output :=
  [("input","a.odin",.generated "a" 0 0 a),("input","main.odin",.generated "b" 0 0 b)]
def read (a b : List Nat) :=
  observe (project ⟨[],[],[],"darwin","arm64",false⟩ (fun _ => []) (sample a b)) "input" [] 80 32 12
''' + f"def left : List Nat := {list(left)}\ndef right : List Nat := {list(right)}\n" +
                '''def summary := read left right
#eval summary.any fun v => v.offsets.map (fun x => x.2.2.map (·.byte)) == [[0,8]] &&
  v.names.contains ("input",some 1,"helper") && v.results.length == 3 &&
  v.links.any (fun (site,answer) => site.1 == 1 && answer.any (fun d => d.1 == 0))
''' + '\n'.join(f'#eval read {list(a)} {list(b)} != summary' for a,b in [
                    (left.replace(b'i32', b'i64'), right),
                    (left, right.replace(b'helper();',b'inc();')),
                    (left, right.replace(b'@(private="file") ', b'')),
                    (left, right.replace(b'answer :=',b'answer :>'))]))
            linked = run(str(script))
            self.assertEqual(linked.splitlines(),['true']*5)
            script.write_text('''import ThorPrintCuts
#eval show IO Unit from do
  for a in [:6] do
    for b in [a:6] do
      for c in [b:6] do
        for d in [c:6] do
          for x in [0,1,3] do
            for y in [0,1,3] do
              for i in [:6] do
                for j in [i:6] do
                  let (s,t) := ThorPrintCuts.interval [(a,b,x),(c,d,y)] i j
                  IO.println (toString s ++ ":" ++ toString t)
''')
            cuts = run(str(script))
            self.assertEqual(cuts.splitlines(),list(oracle()))
