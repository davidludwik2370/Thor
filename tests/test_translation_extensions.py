"""Core 4. Selection, composition and extension boundaries."""
import copy
import json
import unittest
from itertools import product

from tests import test_rust_compiler as base
from tests.test_translation_frontend import modules
from tools import check_semantics as spec, translation_boundary as boundary
from tools import translation_coverage as coverage, translation_extensions as extensions
from tools.check_vet_source import kernel


CASES = r'''
import ThorExtension
open ThorTyped ThorExtension
namespace Suite
def c : Config := {}
def small : Config := {word := .w32}
def leanMode : Config := {assertions := false, checked := false, typeAssertions := false}
def p : Site := ⟨2,5,6⟩
def q : Site := ⟨3,8,12⟩
def x : Key := ⟨6,8,0⟩
def y : Key := ⟨6,8,1⟩
def a : Key := ⟨7,3,1⟩
def b : Key := ⟨7,3,2⟩
def api : Interface := ⟨⟨3,1,0⟩,[],[a],.int,⟨8,8⟩,⟨true,true,true⟩⟩
def inp : Input := ⟨[],{},fun _ n _ => .returns n⟩
def alloc : Storage.Policy := fun _ _ _ => .fresh
def valid (e : Surface) (cfg := c) := (build cfg ⟨api,.thor e⟩).isSome
def run (e : Surface) (cfg := c) (pol := alloc) :=
  let cmd := ((build cfg ⟨api,.thor e⟩).map Flow.Program.code).getD .nop
  Flow.path (Flow.targetStep cfg pol) (Flow.start cmd inp) 120
def value (s : Flow.Sample) := match s.final with
  | some (.result (.returned (.num n))) => some n
  | _ => none
def msg (s : Flow.Sample) := match s.final with
  | some (.result (.stopped atSite why)) => some (atSite,why)
  | _ => none
def answer (n : Int) := Surface.tail (.integer n)
def bad := Surface.require q (.unused x [y,x]) (answer 1)
def output (n : Int) := Flow.Instr.snapshot (.word n)

-- The native case preserves the actual instruction. An invalid identity
-- cannot sneak through by skipping target validation.
#guard accepts c api inp
#guard match build c ⟨api,.native (output 44)⟩ with
  | some ⟨_,.snapshot (.word 44)⟩ => true
  | _ => false
#guard (build c ⟨api,.native .nop⟩).isNone
#guard (build c ⟨api,.native (.snapshot (.constant false))⟩).isNone
#guard !valid (.core .skip) && !valid (.tail (.flag true))
#guard !valid (answer 8) small -- incompatible interface layout
#guard valid (.whenEq 7 7 (answer 8) bad) && !valid (.whenEq 7 8 (answer 8) bad)
#guard !valid (.branch (.flag true) (answer 8) bad)
#guard !valid (.fallback (.flag false) bad (answer 8))
#guard !valid (.deferAt p bad (answer 1))
#guard !valid (.loop 1 (.flag false) bad (.core .skip))
#guard !valid (.sequence (answer 2) bad)
#guard !valid (.borrow p 7 y false bad)
#guard !valid (.orPanic p (.flag false) bad)
#guard !valid (.withOwner p 3 (.operate .pow [[2],[-1]]) bad)
#guard diagnose c (.whenEq 1 1 (answer 3) bad) == []
#guard diagnose c (.branch (.flag true) bad (.require p (.immutable x [x]) bad)) ==
  [(q,.unused),(p,.immutable),(q,.unused)]
#guard valid (.require p (.unused x [y]) (.require q (.immutable x [y]) (answer 8)))
#guard diagnose c (.require p (.loopIndex 257 255) (answer 8)) == [(p,.index)]
#guard gate c (.loopIndex 0 0) && gate c (.loopIndex 256 255)
#guard gate c (.oneOf (word c) [word c,word small]) && !gate c (.oneOf (word c) [word small])
def costs (s : ThorChecks.Site) : Gate :=
  .noAlloc [⟨[],[(.required,1)]⟩,⟨[s],[(.required,0)]⟩] [0,1] 0
#guard !gate c (costs .assertion) && gate leanMode (costs .assertion)
#guard gate c (costs .typeOnly) && !gate leanMode (costs .required)
#guard !gate c (.noAlloc [⟨[],[(.required,1)]⟩] [0] 0)
#guard !gate c (.noAlloc [] [0] 0)
#guard gate c (.checkedFn (.alloc (.use (.owned 0) true (.give (.owned 0)))))
#guard !gate c (.checkedFn (.give (.input 0)))
#guard !gate c (.checkedFn (.alloc (.branch (.give (.owned 0)) .scalar)))
#guard !gate leanMode (.checkedFn (.use (.part (.input 0)) true .scalar))
def job := ThorChecks.Task.start 1 7 false false false false
#guard gate c (.contract { tasks := [job,.access 7 false,.wait 1] })
#guard !gate c (.contract { tasks := [job,.access 7 true,.wait 1] })
#guard !gate c (.contract { tasks := [job] })
#guard !gate c (.contract { shared := some [.close ⟨123,.read⟩] })
#guard diagnose c (.require p (.contract {tasks := [job]}) bad) == [(p,.ownership),(q,.unused)]

def generic (cfg : Config) : ThorDispatch.Instance :=
  ⟨⟨"id",[⟨"x",.variable "T",none,false⟩],.variable "T"⟩,[("T",word cfg)],[],[],false⟩
def mono (arg ret : ThorIdentity.TypeTerm) : ThorDispatch.Instance :=
  ⟨⟨"second",[⟨"y",arg,none,false⟩],ret⟩,[],[],[],false⟩
def first : Decl := ⟨x,b,generic c,.returnVal (.use b)⟩
def second : Decl := ⟨y,b,mono (word c) (word c),.returnVal (.neg (.use b))⟩
def other := {second with signature := mono (word small) (word c)}
def wrong := {second with signature := mono (word c) (word small)}
def forgery := {first with signature := generic small}
def cb (k : Option Key) := Request.callback k x
def choose (ds : List Decl) (r := Request.overload) := (dispatch c r ds).map Decl.key
#guard choose [other,first] == some x && choose [first,other] == some x
#guard choose [first,second] == none && choose [second,first] == none
#guard choose [first,wrong] == none && choose [wrong] == none
#guard choose [forgery,second] == none && choose [forgery,second] (cb (some y)) == none
#guard choose [other] == none && choose [] == none
#guard choose [first,{other with key := x}] == none
#guard choose [first,second] (cb none) == some x
#guard choose [first,second] (cb (some y)) == some y
#guard choose [first,second] (cb (some b)) == none
#guard choose [first,other] (cb (some y)) == none
#guard ((dispatch small .overload [forgery]).map Decl.key) == some x

def invoke (r : Request) (k : Surface) :=
  Surface.invoke p r [first,second] (.call q a (.integer 9)) b k
def call (provided : Option Key) := invoke (cb provided) (.tail (.use b))
#guard !valid (invoke (cb none) bad)
#guard !valid (invoke .overload (answer 1))
#guard !valid (.invoke p .overload [{first with body := .skip}] (.integer 7) b (answer 2))
#guard value (run (call none)) == some 9
#guard value (run (call (some y))) == some (-9)
#guard (run (call (some y))).state.events ==
  [.call q a 9,.reply a 9,.enter p y [9],.leave p y (some (-9))]
#guard !valid (call (some b))
#guard value (run (.fallback (.flag true) (call none) (call (some y)))) == some 9
#guard (run (.fallback (.flag false) (call none) (call (some y)))).state.events ==
  (run (call (some y))).state.events

-- Mutations that leave the target well typed can still change what runs.
def changed := Flow.Instr.test (.constant false) (output 9) (output (-9))
def observe (t : Flow.Instr) := Flow.path (Flow.targetStep c alloc) (Flow.start t inp) 120
#guard Flow.admissible c ⟨api,changed⟩ && value (observe changed) == some (-9)
#guard value (run (.branch (.flag true) (answer 9) (answer (-9)))) != value (observe changed)
def trap := Surface.deferAt q (.core .skip) (.orPanic p (.flag false) (answer 7))
#guard msg (run trap) == some (p,.panic) && msg (run trap leanMode) == some (p,.panic)
#guard (run trap leanMode).state.events == []
#guard value (run (.orPanic p (.flag true) (answer 10))) == some 10
def weakened := Surface.sequence (.core (.perform (.check p (.flag false)))) (answer 7)
#guard value (run weakened leanMode) == some 7 && value (run trap leanMode) == none

def op (o : ThorExpr.Op) (xs : List (List Int)) := produce c (.operate o xs)
#guard op .array [[2],[2],[-3]] == .data [2,2,-3]
#guard op .concat [[3],[2,3]] == .data [3,2,3] && op .concat [[1]] == .invalid
#guard op (.member true) [[4],[3,2]] == .data [1]
#guard op (.extreme false true) [[]] == .data [0,0]
#guard op (.extreme false false) [[]] == .invalid
#guard op (.repeatBytes 3) [[65,0]] == .data [65,0,65,0,65,0]
#guard op .pow [[2],[63]] == .data [-(2^63)]
#guard op .pow [[3],[-1]] == .trap
#guard produce small (.operate .pow [[2],[31]]) == .data [-(2^31)]
#guard produce c (.fields .plus [("a",⟨7,true⟩),("b",⟨7,false⟩)] [127,255] [1,2]) ==
  .data [-128,1]
#guard produce c (.format [[65],[],[0],[195,169]]) == .data [65,0,195,169]
#guard produce c (.sorted [3,1,-7,1]) == .data [-7,1,1,3]
#guard digest 0 [[104,101],[],[108,108,111]] == 0xa430d84680aabd0b
#guard produce c (.transform .negate [1,0,-9]) == .data [-1,0,9]
#guard produce c (.select 1 3 (.affine 2 7) [3,1,2,2,0]) == .data [9,11,11]
#guard produce c (.contains .difference [1,2,2] [2,3] 2) == .data [0]
#guard produce c (.contains .symmetric [1,2,2] [2,3] 3) == .data [1]
#guard produce c (.reduce 9 [1,2,4]) == .data [16]
#guard produce c (.zipCount [3,2,1] [7]) == .data [1]
#guard produce c (.exact (.pow (.lit 7) (.lit 3))) == .data [343]
def runtimeReq : ThorSemantics.Request := ⟨.required,.optional,true,true,false,false⟩
def runReq : ThorSemantics.Request := {runtimeReq with demand := .explicitRun}
def wide (high : Nat) := Helper.fields .plus [("wide",⟨high,false⟩)] [2^high-1] [1]
#guard produce small (wide 31) == .data [2^31]
#guard produce c (wide 63) == .data [2^63]
#guard !valid (.scalarResult p runtimeReq (wide 63))
#guard !valid (.withOwner p 3 (wide 63) (answer 1))
#guard !valid (.scalarResult p runReq (.operate .pow [[3],[-1]]))
#guard !valid (.scalarResult p {runReq with barrier := true} (.reduce 0 [1]))
#guard value (run (.scalarResult p {runReq with barrier := true, mode := .override}
  (.reduce 0 [1]))) == some 1
#guard !valid (.scalarResult p {runtimeReq with mode := .aggressive}
  (.operate .pow [[3],[-1]]))
#guard !valid (.scalarResult p runtimeReq (.exact (.pow (.lit 2) (.lit 63))))
#guard !valid (.scalarResult p runtimeReq (.transform .identity [1,2]))
#guard !valid (.withOwner p 3 (.operate .concat [[]]) (answer 2))
#guard msg (run (.scalarResult p runtimeReq (.operate .pow [[3],[-1]])) leanMode) == some (p,.panic)
#guard value (run (.scalarResult p runtimeReq (.operate .pow [[3],[2]]))) == some 9
#guard !valid (.invoke p .overload [{first with param := a, body := .returnVal (.use a)}]
  (.integer 4) b (answer 1))

def readLast := Surface.borrow q 3 b false (.tail (.index q false (.use b) (.integer (-1))))
def mapped := Helper.parallel {requested := 4,cores := 3,unavailable := [0,2]} (.affine 3 (-1)) [4,2,8]
def owned := Surface.withOwner p 3 mapped readLast
#guard value (run owned) == some 23
#guard (run owned).state.events == [.acquire p 3 0 3,.cleanup p,.retire p 0]
#guard (run owned c (fun _ _ _ => .refuse)).state.events == [.refused p 3]
def moved := Surface.withOwner p 3 mapped
  (.sequence (.core (.heap q (.give 3 4))) (.deferAt q (.core (.heap q (.release 4 false))) (call none)))
#guard value (run moved) == some 9
#guard (run moved).state.events == [.acquire p 3 0 3,.transfer q 3 4 0 0,.call q a 9,.reply a 9,
  .enter p x [9],.leave p x (some 9),.cleanup q,.retire q 0,.cleanup p]
def mixed := Surface.withOwner p 3 mapped (.sequence
  (.loop 7 (.flag true) (.deferAt q (.core .skip) (.core (.jump false 7))) (.core .skip))
  (.require p (.checkedFn .scalar) (.whenEq 2 2 (.branch (.flag false) (call none) readLast) bad)))
#guard value (run mixed) == some 23
#guard (run mixed).state.events == [.acquire p 3 0 3,.cleanup q,.cleanup p,.retire p 0]
def omitted := Flow.Instr.block (.mutate p (.create 3 [11,5,23]))
  (.pin q 3 b false (.snapshot (lower c (.index q false (.use b) (.integer (-1))))))
#guard Flow.admissible c ⟨api,omitted⟩ && value (observe omitted) == value (run owned)
#guard (observe omitted).state.events != (run owned).state.events

def bits := [false,true]
def modes : List ThorSemantics.Mode := [.required,.normal,.aggressive,.override]
def demands : List ThorSemantics.Demand := [.explicitRun,.constant,.optional]
def branch := ThorPhase.Input.branch 1 3 12 17
def phases : List (List Int) :=
  modes.flatMap fun m => demands.flatMap fun d =>
  bits.flatMap fun f => bits.flatMap fun eligible => bits.flatMap fun barrier => bits.map fun debug =>
    let r : ThorSemantics.Request := ⟨m,d,f,eligible,barrier,debug⟩
    let e := Surface.compute r branch
    let code : Int := match emit c e with
      | none => 0
      | some (.snapshot (.word _)) => 1
      | some (.snapshot (.branch ..)) => 2
      | _ => -1
    [code,(value (run e)).getD (-1)]
#guard value (run (.compute ⟨.required,.explicitRun,false,true,false,true⟩ (.literal 34))) == some 34

def counts : List Int := [-1,0,1,3,12]
def pools : List (List Int) :=
  [0,1,4,7].flatMap fun n => counts.flatMap fun k => ([0,3] : List Int).flatMap fun cores =>
  bits.flatMap fun threads => bits.flatMap fun nested =>
  bits.flatMap fun work => bits.map fun tasks =>
    let q : Pool := ⟨k,cores,threads,nested,work,tasks,[1,3]⟩
    let xs := (List.range n).map Int.ofNat
    let out := produce c (.parallel q (.affine 3 (-1)) xs)
    let w := ((q.size n).map Int.ofNat).getD (-1)
    match out with
    | .invalid => [-9]
    | .trap => [w,-2]
    | .data vs => w :: vs
#eval [phases,pools]
end Suite
'''


class ExtensionProofs(unittest.TestCase):
    def test_checked_programs_and_reference_matrices(self):
        with kernel(modules('ThorExtension')) as (run, script):
            script.write_text(CASES, encoding='utf8')
            output = run(str(script))
        phases, pools = json.loads(output)
        self.assertEqual(len(phases), 192)
        inputs = product(range(4), range(3), *([range(2)]*4))
        for args, row in zip(inputs, phases):
            mode, demand, pure, eligible, barrier, debug = args
            allowed = eligible and (mode == 3 or not barrier)
            if demand == 0:
                selected = allowed
            elif demand == 1:
                selected = allowed and (pure or mode >= 2)
            else:
                selected = allowed and (mode >= 2 or (pure and mode == 1 and not debug))
            expected = 1 if selected else (2 if demand == 2 else 0)
            self.assertEqual(row, [expected, 17 if expected else -1], args)
        self.assertEqual(len(pools), 640)
        inputs = product([0,1,4,7], [-1,0,1,3,12], [0,3], *([range(2)]*4))
        for args, row in zip(inputs, pools):
            n, requested, cores, threads, nested, work, _ = args
            if requested < 0:
                expected = [-1,-2]
            else:
                count = max(1, requested or cores) if threads and not nested and work else 1
                expected = [min(n, count)] + [3*i-1 for i in range(n)]
            self.assertEqual(row, expected, args)


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rules, review = spec.read(), coverage.load_review()
        cls.report = coverage.inventory(rules, review=review)
        boundary.attach(cls.report, rules, review)
        cls.contracts = boundary.load(boundary.CASES)['contracts']
        extensions.attach(cls.report)

    def test_all_edges_and_reversible_inventory(self):
        rules, cases = self.report['rules'], self.report['extensions']['cases']
        self.assertEqual(len(rules), 94)
        self.assertEqual(set(cases), set(self.contracts))
        self.assertEqual(len(cases), 333)
        self.assertEqual(set(cases['native/zip']['projections']),
                         {'call-type','basic-zip','eval-order','program-odin'})
        self.assertEqual(set(cases['native/pack']['projections']), {'program-odin','eval-order'})
        self.assertEqual(sum(len(item['projections']) for item in cases.values()), 618)
        self.assertEqual(list(cases['render/runtime']['projections']),
                         ['phase-policy', 'binding-slice', 'tool-errors'])
        self.assertIn('printing', rules['tool-errors']['boundary']['review'])
        for case, contract in self.contracts.items():
            row = cases[case]
            self.assertEqual(list(row['projections']), contract['rules'])
            self.assertEqual(row['meaning'], contract['meaning'])
            for key, link in row['projections'].items():
                self.assertEqual(link['operation'], rules[key]['extensions']['operation'])
                self.assertEqual(link['obligations'], [o for o in contract['obligations']
                                                       if o.startswith(key+'/')])
        text = extensions.DOC.read_text(encoding='utf8')
        self.assertEqual(extensions.render(self.report, text), text)

    def test_no_credit_or_boundary_promotion(self):
        for name, restriction in boundary.SPECIAL.items():
            self.assertEqual(self.report['extensions']['cases'][name]['restriction'], restriction)
        self.assertEqual(self.report['extensions']['cases']['basic/random']['restriction'], 'library-contract')
        for key in ('basic-arena','basic-hash','basic-clone','emit-tracing'):
            self.assertEqual(self.report['rules'][key]['extensions']['kind'], 'fragment')
        for name, row in self.report['theorems'].items():
            if name.startswith('ThorExtension.'):
                self.assertEqual(row['obligations'], [])
        self.assertEqual(self.report['rules']['phase-cache']['extensions']['kind'], 'delivery')
        self.assertEqual(self.report['rules']['vet-verdict']['extensions']['kind'], 'companion')

    def test_missing_doubled_and_false_links(self):
        entries = extensions.ROUTES
        for mutated in (entries[:-1], entries+entries[:1],
                        ((*entries[0][:3], 'ThorExtension.nonexistent', entries[0][-1]),)+entries[1:],
                        ((*entries[0][:3], '', entries[0][-1]),)+entries[1:],
                        ((*entries[0][:-1], ''),)+entries[1:]):
            with self.assertRaises(ValueError):
                extensions.attach(self.report, self.contracts, mutated)
        for edit in ('drop', 'swap', 'repeat', 'duplicate-obligation', 'missing-proof'):
            contracts = copy.deepcopy(self.contracts)
            item = contracts['module/temporary']
            if edit == 'drop':
                del contracts['module/temporary']
            elif edit == 'swap':
                item.update(contracts['module/pure'])
            elif edit == 'repeat':
                item['rules'].append('format-life')
            elif edit == 'duplicate-obligation':
                item['obligations'].append(item['obligations'][0])
            else:
                item['obligations'].append('format-life/unknown')
            with self.assertRaises(ValueError):
                extensions.attach(self.report, contracts)


NATIVE = '''package main
import "core:fmt"
import "thor:basic"

twice :: fn(v: int) -> int { v * 2 }
adjust :: proc(v: $T) -> T { return v + 3 }
fetch :: proc(calls: ^int) -> (int, bool) {
    calls^ += 1
    return 7, true
}
main :: proc() {
    calls := 0
    n := fetch(&calls) or_panic
    seed :> #run twice(3)
    numbers := [n, seed, n, 1]
    kept ~:= [adjust(v) for v in numbers if v in 6..=7]
    doubled ~:= basic.pmap(kept, twice, workers=2)
    result ~:= f"{calls} {doubled[0]} {doubled[1]} {doubled[-1]}"
    defer fmt.println("done")
    fmt.println(result)
}
'''
EXPECTED = ['1 20 18 20', 'done']


class ExtensionNative(unittest.TestCase):
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke

    @classmethod
    def setUpClass(cls):
        base.RustCompilerTests.setUpClass.__func__(cls)

    def check_modes(self, source, expected):
        self.source.write_text(source, encoding='utf8')
        for flags in ([], ['-disable-assert'], base.UNCHECKED):
            with self.subTest(flags=flags):
                result = self.invoke('rust', directory=True, flags=flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), expected)

    def test_composed(self):
        self.check_modes(NATIVE, EXPECTED)

    def test_unsigned_field_values_cross_signed_high_bit(self):
        self.check_modes('''package main
import "core:fmt"
Pair :: struct { narrow: u32, wide: u64 }
main :: proc() {
    x := Pair{2147483647, 9223372036854775807}
    y := Pair{1,1}
    total := x + y
    fmt.println(total.narrow, total.wide)
}
''', ['2147483648 9223372036854775808'])

    def test_active_check_at_original_site(self):
        for enabled in ('false', 'true'):
            text = f'''package main
main :: proc() {{
    when {enabled} {{
        value :> 1
        value = 2
    }}
}}
'''
            self.source.write_text(text, encoding='utf8')
            for flags in ([], ['-disable-assert'], base.UNCHECKED):
                with self.subTest(enabled=enabled, flags=flags):
                    result = self.invoke('rust', command='build', directory=True, flags=flags)
                    if enabled == 'true':
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn('main.thor(5:', result.stderr)
                        self.assertIn('immutable', result.stderr.lower())
                    else:
                        self.assertEqual(result.returncode, 0, result.stderr)
