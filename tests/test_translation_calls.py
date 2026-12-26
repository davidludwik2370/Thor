"""Stage 5. Replay actual declarations, exercise the graph and change one fact at a time."""
import unittest

from tests import test_rust_compiler as base
from tests import test_translation_input as inputs, test_translation_package as packages
from tools import translation_input as reader, verify_translation as driver
from tools.translation_sites import Mismatch, Outside


def program(*parts):
    return 'package main\n' + '\n'.join(parts) + '\nmain :: proc() {}\n'


ID = 'identity :: proc(x: $T) -> T { return x }'
BOTH = 'work :: proc(a: int, b: i32) -> int { return identity(a) + int(identity(b)) }'
GUARD = ID.replace(' {', ' where T in [int, i32] {')
PAIR = 'pair :: proc(a: int, b: i32) -> (first: int, last: i32) { return identity(a), identity(b) }'
PLUS = 'plus :: proc(x: int) -> int { return x + 1 }'
MINUS = 'minus :: proc(x: int) -> int { return x - 1 }'
APPLY = 'apply :: proc(x: int, f: proc(int) -> int) -> int { return f(x) }'
RELAY = 'relay :: proc(y: int, g: proc(int) -> int) -> int { return apply(y, g) }'
INLINE = 'apply :: proc(x: $T, f := proc(a: T) -> T { return a }) -> T { return f(x) }'
PURE = 'apply :: fn(x: int, f: fn(int) -> int) -> int { return f(x) }'
CALL = 'work :: proc(a: int) -> int { return apply(a, plus) }'
LOC = 'report :: proc(x: int, site :> #caller_location) -> int { return x }'
META = 'report :: proc(x: int, expr :> #caller_expression(x)) -> int { return x }'
RECURSE = ('sum :: proc(n: int) -> int { if n == 0 { return n }\n'
           '    return n + sum(n - 1) }')
IMPORT = 'import ti "thor:intrinsics"'
DEP = ('apply :: proc(x: int, f: proc(int) -> int, $R: typeid = ti.result_type_of(f(x)))'
       ' -> R { return f(x) }')
OVERLOADS = ['wide :: proc(x: int) -> int { return x }',
             'small :: proc(x: i32) -> i32 { return x }',
             'choose :: proc{wide, small}', PAIR.replace('identity', 'choose')]

MODEL = '''
import ThorCallInput
open ThorInput (word Bytes)
open ThorCalls ThorFrames
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def graph (raw : Bytes) := ((ThorCallParse.read raw).map (·.2.2)).getD []
def inspect (raw : Bytes) (name : String) (args : List Int) (native : Bool)
    (steps : Nat := 200) : Option (Result × List Nat) := do
  let (_,p,g) ← ThorCallParse.read raw
  let d ← p.defs.find? (·.name == word name)
  let [k] := keys p d | none
  let l := if native then target (compile g) else source g
  let q := advance l ⟨⟨k,args,← l k,[]⟩,[],[],.running⟩ steps
  return (q.status,q.trace.reverse.map fun s => s.selected.elim 0 Key.id)
def returns (raw : Bytes) (n : String) (args xs : List Int) (calls : List Nat) :=
  [true,false].all fun t => inspect raw n args t == some (.returned xs,calls)
'''


class Calls(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    compare = base.RustCompilerTests.compare
    emit = inputs.Operands.emit
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)
        cm = driver.kernel(reader.EVALUATION_MODELS)
        cls.engine = cm.__enter__()
        cls.addClassCleanup(cm.__exit__, None, None, None)

    def replay(self, src, *changes):
        target = self.emit(src)

        def check(text):
            return reader.replay(src.encode(), text.encode(), self.source, *self.engine, evaluation=True)

        result = check(target)
        self.assertEqual(result['theorem'], 'ThorCallInput.checked')
        for before, after in changes:
            with self.subTest(before=before):
                changed = target.replace(before, after, 1)
                self.assertNotEqual(changed, target)
                # Each candidate supplies its own freshly extracted hints.
                with self.assertRaises(Mismatch):
                    check(changed)

    def model(self, data, proofs):
        lean, script = self.engine
        defs = ''.join(f'def {k} : Bytes := {list(v.encode())}\n' for k,v in data.items())
        script.write_text(MODEL + defs + proofs)
        lean(str(script))

    def test_native_grid(self):
        # The same lexical body is called on different scalar types. Each
        # row combines overload resolution, recursion and callback forwarding.
        bodies = [GUARD, PLUS, MINUS, APPLY, RELAY, RECURSE,
                  'tiny :: proc(x: i32) -> i32 { return x - 1 }',
                  'choose :: proc{plus, tiny}',
                  'mix :: proc(a: int, b: i32) -> int { return choose(identity(a)) + int(choose(identity(b))) }',
                  'up :: proc(n: int) -> int { return relay(sum(n), plus) }',
                  'down :: proc(n: int) -> int { return relay(sum(n), minus) }']
        raw = program(*bodies)
        self.replay(raw, ('relay(sum(n), plus)', 'relay(sum(n), minus)'))
        domain = [(x,y) for x in range(12) for y in (-2147483648,-5,0,1,2147483647)]
        expected = []
        for x,y in domain:
            triangle = x*(x+1)//2
            pred = (y-1+2**31) % 2**32 - 2**31
            expected.append([x+1+pred, triangle+1, triangle-1])
        self.model(dict(raw=raw), '''
def samples (data : Bytes) (rows : List ((Int × Int) × List Int)) : Bool :=
  match ThorCallParse.read data with
  | none => false
  | some (_,p,g) =>
    let checkOne := fun (l : Lookup) (name : String) (xs : List Int) (out : Int) => Id.run do
      let some d := p.defs.find? (·.name == word name) | return false
      let [k] := keys p d | return false
      let some code := l k | return false
      let q := advance l ⟨⟨k,xs,code,[]⟩,[],[],.running⟩ 200
      return q.status == .returned [out] && q.saved.isEmpty
    [source g,target (compile g)].all fun l => rows.all fun ((x,y),results) =>
      match results with
      | [a,b,c] => checkOne l "mix" [x,y] a && checkOne l "up" [x] b && checkOne l "down" [x] c
      | _ => false
''' + f'#guard samples raw (List.zip {domain} {expected})\n')
        src = 'package main\nimport "core:fmt"\n' + '\n'.join(bodies) + '''
main :: proc() {
    samples := [5]i32{-2147483648,-5,0,1,2147483647}
    for x in 0..<12 {
        for y in samples {
            fmt.println(mix(x,y), up(x), down(x))
        }
    }
}
'''
        lines = '\n'.join(' '.join(map(str,row)) for row in expected)
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare(src, flags=flags, expected=lines)

    def test_specialization(self):
        self.replay(program(ID, BOTH), ('int(identity(b))', 'identity(a)'),
                    ('-> T', '-> int'), ('identity(a)', 'identity(int(b))'))

    def test_constraints(self):
        self.replay(program(GUARD, PAIR), ('||', '&&'), ('== (int)', '!= (int)'),
                    ('last: i32', 'other: i32'), ('identity(a), identity(b)', 'identity(b), identity(a)'))

    def test_overload(self):
        self.replay(program(*OVERLOADS), ('choose(a)', 'wide(a)'),
                    ('wide, small', 'wide, wide'), ('choose(b)', 'wide(int(b))'))

    def test_callbacks(self):
        self.replay(program(PLUS, MINUS, APPLY, RELAY, CALL.replace('apply', 'relay')),
                    ('relay(a, plus)', 'relay(a, minus)'), ('apply(y, g)', 'apply(y, plus)'),
                    ('f(x)', 'minus(x)'))

    def test_lift(self):
        src = program(INLINE, PLUS, MINUS, CALL.replace('apply(a, plus)', 'apply(apply(a), f=plus)'))
        self.replay(src, ('f=plus', 'f=minus'), ('a: $T', 'a: int'),
                    ('{ return a }', '{ return a + 1 }'), ('f=__thor_', 'f=__other_'))

    def test_pure(self):
        self.replay(program(PURE, PLUS.replace('proc', 'fn'), MINUS.replace('proc', 'fn'),
                            CALL.replace('proc','fn')),
                    ('checked_callback(f)', 'checked_callback(plus)'),
                    ('a, plus', 'a, minus'), ('type_of(f)', 'type_of(x)'),
                    ('false,true,false', 'true,true,false'))

    def test_nil(self):
        self.replay(program(PURE, CALL.replace('plus', 'nil')),
                    ('checked_callback(f)(x)', 'checked_callback(nil)(x)'))

    def test_metadata(self):
        self.replay(program(META, 'work :: proc(a: int) -> int { return report(report(a + 1)) }'),
                    ('expr="a + 1"', 'expr="a"'), ('expr="report(a + 1)"', 'expr="a + 1"'),
                    ('#caller_expression(x)', '#caller_expression'))
        self.replay(program(META.replace('expression(x)', 'expression'),
                            'work :: proc(a: int) -> int { return report(a) }'),
                    ('expr="report(a)"', 'expr="a"'))

    def test_original_spelling(self):
        # Source identity means normalized AST spelling. The new arguments
        # go before trailing trivia and must not appear in the outer text.
        self.replay(program(META, 'work :: proc(a: int) -> int { return report( report( (a+1) ) ) }'),
                    ('expr="(a + 1)"', 'expr="a + 1"'),
                    ('expr="report((a + 1))"', 'expr="report( (a+1) )"'))
        compact = INLINE.replace('proc(a: T) -> T { return a }','proc(a:T)->T{return a}')
        self.replay(program(compact, 'work :: proc(a: int) -> int { return apply( a ) }'),
                    ('proc(a:$T)', 'proc(a:T)'))
        self.replay(program(IMPORT, ID, 'Result :: ti.result_type_of( identity( 3 ) )'),
                    ('identity( 3 )', 'identity( 1 )'))

    def test_location(self):
        self.replay(program(LOC,'work :: proc(a: int) -> int { return report(a) }'),
                    ('3, 38', '3, 39'), ('"work"', '"report"'), ('main.thor', 'other.thor'))

    def test_query(self):
        for fields, key in [('left: int, right: int', 'right'), ('int, int', 'v1')]:
            self.replay(program(IMPORT, f'calc :: proc(x: int) -> ({fields}) {{ return x, x }}',
                                'Result :: ti.result_type_of(calc(3))'),
                        ('calc(3)', 'calc(4)'), (key+': __thor_', 'wrong: __thor_'), ('),1)', '),0)'))
        self.replay(program(IMPORT, PLUS, 'Result :: ti.result_type_of(plus(3))'),
                    ('procedure_of(plus', 'procedure_of(other'), ('runtime/intrinsics','runtime/basic'))

    def test_type_default(self):
        for call in (CALL, CALL.replace('plus)', 'plus, R=int)')):
            self.replay(program(IMPORT, PLUS, MINUS, DEP, call),
                        ('a, plus,', 'a, minus,'), ('apply(a,plus,', 'apply(a,minus,'),
                        ('_arg_1,', '_arg_0,'), ('_Output_0)', '_Output_1)'))

    def test_recursion(self):
        self.replay(program(RECURSE), ('n - 1', 'n + 1'), ('return n +', 'return 1 +'),
                    ('== 0', '== 1'))
        left = RECURSE.replace('sum ::','left ::').replace('sum(', 'right(')
        right = RECURSE.replace('sum ::','right ::').replace('sum(', 'left(')
        self.replay(program(left, right), ('right(n - 1)', 'left(n - 1)'))

    def test_package(self):
        pkg = packages.Packages.emit(self, program(GUARD,BOTH))
        result = pkg.replay(*self.engine, evaluation=True)
        self.assertEqual(result['theorem'], 'ThorCallInput.package_checked')
        pkg.output[self.source] = pkg.output[self.source].replace(b'== (i32)', b'== (int)')
        with self.assertRaises(Mismatch):
            pkg.replay(*self.engine, evaluation=True)

    def test_outside(self):
        for src in [program(ID.replace("return x", "return x + 1"), BOTH),
                    program(ID, ID, BOTH), program(GUARD.replace(', i32',''), BOTH),
                    program(PLUS, MINUS, 'amb :: proc{plus, minus}',
                            'work :: proc(y: int) -> int { return amb(y) }'),
                    program(PURE, PLUS, CALL), program(APPLY, CALL.replace('plus','nil')),
                    program(META, CALL.replace('apply','report')), program(APPLY, CALL),
                    program(IMPORT, DEP, PLUS, CALL.replace('plus)', 'plus, R=i32)')),
                    program(IMPORT, DEP.replace('f(x)', 'f(R)'), PLUS, CALL),
                    program(IMPORT, DEP, PLUS, CALL.replace('a, plus', 'a + 1, plus')),
                    program(IMPORT, ID, 'Result :: ti.result_type_of(missing(3))'),
                    program(ID, BOTH.replace('a: int','identity: int')),
                    program(ID, BOTH.replace('identity(b)','identity(a, b)'))]:
            with self.subTest(src=src), self.assertRaises(Outside):
                reader.replay(src.encode(),src.encode(),self.source,*self.engine,evaluation=True)

    def test_frames(self):
        rec = program(RECURSE)
        pair = program(ID,PAIR)
        ov = program(*OVERLOADS)
        flow = program(PLUS, MINUS, APPLY, RELAY, CALL.replace('apply','relay'))
        nil = program(PURE, CALL.replace('plus','nil'))
        self.model(dict(recursive=rec, paired=pair, group=ov, via=flow, unavailable=nil), f'''
#guard returns recursive "sum" [9] [45] {9 * [rec.index("sum ::")]}
#guard returns paired "pair" [4,7] [4,7] {2 * [pair.index("identity ::")]}
#guard returns group "pair" [4,7] [4,7] {[ov.index(n+' ::') for n in ['wide','small']]}
#guard returns via "work" [11] [12] {[flow.index(n+' ::') for n in ['relay','apply','plus']]}
#guard inspect unavailable "work" [3] true == some (.trapped,[{nil.index("apply ::")},0])
#guard inspect recursive "sum" [500] true 201 |>.any (fun (result,_) => result == .running)
#guard inspect recursive "sum" [500] true 201 == inspect recursive "sum" [500] false 201
''')

    def test_specialized_evidence(self):
        # Both calls inside outer have one lexical address and two different
        # enclosing substitutions. Forge a coherent old instance at the new site.
        inner = 'outer :: proc(x: $T) -> T { return identity(x) }'
        calls = program(ID, inner, BOTH.replace('identity','outer'))
        trace = [calls.index("outer ::"), calls.index("identity ::")] * 2
        self.model(dict(raw=calls), '''
def g := graph raw
def es := evidence g
def corrupt : Bool := Id.run do
  let [a,b,c,d] := es | return false
  return a.span == b.span && a.owner.input != b.owner.input &&
    a.selected != b.selected && a.results != b.results && c.selected == some a.owner &&
    d.selected == some b.owner && replay g es &&
    !replay g [a,a,c,d] && !replay g [a,b,d,c] &&
    !replay g [a,{b with selected := a.selected},c,d] &&
    !replay g [a,{b with results := a.results},c,d] &&
    !replay g [a,b,c] && !replay g (es ++ es) &&
    check g (compile g) && !check g (compile g).reverse &&
    !check g ((compile g).map fun (k,_) => (k,[.push 7]))
#guard corrupt
''' + f'#guard returns raw "work" [7,8] [15] {trace}\n')

    def test_callback_identity(self):
        data = program(PLUS, MINUS, APPLY, CALL)
        self.model(dict(raw=data), '''
def graphA := graph raw
def variants := (evidence graphA).filter (·.indirect)
def swap : Bool := Id.run do
  let a::b::_ := variants | return false
  let forged := { a with selected := b.selected }
  return a.span == b.span && a.results == b.results &&
    a.owner.callback != b.owner.callback && bound a && bound b &&
    !bound forged && !replay graphA (forged :: (evidence graphA).tail)
#guard swap
''')

    def test_constraints_model(self):
        self.model({}, '''
#guard holds .wide 0 (.types [.wide])
#guard !holds .wide 0 (.types [.narrow])
#guard holds .narrow (-2) (.values [-2,5])
#guard !holds .narrow 0 (.values [-2,5])
#guard (List.range 12).all fun n => (List.range 12).all fun h =>
  (List.range 12).all fun l => [true,false].all fun incl =>
    let c := Constraint.interval l h incl
    comparisons .wide n c == (l <= n && (if incl then n <= h else n < h))
''')

    def test_checked_specializations(self):
        # The graph also models pure polymorphic functions whose generated
        # storage wrappers are beyond the current scalar file reader.
        self.model({}, '''
def ident : Decl := { id := 1, name := word "id", param := word "x", input := .param,
                       results := [([],.param)], pureFn := true, body := .localVar (word "x") }
def use : Decl := { ident with
                    id := 2, name := word "use", extra := .handler (word "f") true none,
                    body := .invoke ⟨12,14,15,15⟩ (word "f") (.localVar (word "x")) .omitted }
def p : Program := ⟨[ident,use],[]⟩
#guard (elaborate p).any fun g => closed g && (keys p use).length == 4 &&
  (evidence g).length == 4 && (evidence g).all bound
#guard (elaborate ⟨[{ident with pureFn := false},use],[]⟩).any fun g =>
  (evidence g).all fun s => s.selected.isNone
#guard (elaborate ⟨[ident,{use with body := .localVar (word "unknown")}],[]⟩).isNone
''')


class Observations(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    compare = base.RustCompilerTests.compare

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)

    def test_native(self):
        body = '\n'.join([GUARD, BOTH, PAIR, PLUS, MINUS, INLINE, RECURSE])
        src = ('package main\nimport "core:fmt"\n' + body + '''
map_fn :: fn(x: int, f: fn(int) -> int) -> int { f(x) }
twice :: fn(n: int) -> int { n + n }
main :: proc() {
    a, b := pair(3, i32(5))
    fmt.println(a, b, work(a, b))
    fmt.println(apply(7), apply(7, plus), apply(7, f=minus), map_fn(6, twice))
    fmt.println(sum(64))
}
''')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare(src, flags=flags, expected='3 5 8\n7 8 6 12\n2080')

    def test_unevaluated(self):
        src = '''package main
import "core:fmt"
import ti "thor:intrinsics"
hits: int
tick :: proc(x: int) -> int { hits += 1; return x }
run :: proc(x: int, f: proc(int) -> int, $R: typeid = ti.result_type_of(f(x))) -> R { return f(x) }
Result :: ti.result_type_of(tick(tick(4)))
main :: proc() {
    fmt.println(hits)
    entry: Result = run(tick(7), tick)
    fmt.println(entry, hits)
}
'''
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                self.compare(src, flags=flags, expected='0\n7 2')
