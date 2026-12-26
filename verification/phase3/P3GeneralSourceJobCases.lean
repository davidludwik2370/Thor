import P3GeneralSourceCompiled
import P3GeneralSourceResponseCases

namespace Production.Standard.General.Source.Raw.Tests.Jobs
open PartC RequestTests Process Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

def sample (x : Input) (n := 800) := Compile.trial host x 4 n

def out (x : Input) : Option (List (List Value)) := do
  let z ← sample x
  let .executable r := z.leaf | none
  guard z.log.isEmpty
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  guard (Flow.finish 700 q == success)
  return z.calls.map Prod.snd

def value (n : Nat) := Pilot.encode (BitVec.ofNat 64 n)
def expected (ns : List Nat) := some (ns.map fun n => [value n])
def error (x : Input) : Option Cause := do
  let .invalid c [] := (← sample x).leaf | none
  return c

def helpers := "spin :: proc() { spin() }
twice :: fn(x:int) -> int { 2*x }
plus :: proc(x:int, y:int=1) -> int {return x+y}
"
def app (expr : String) (want := "42") (flags : List String := []) (action := "build") :=
  files (helpers ++ "main :: proc() {
  z := " ++ expr ++ "
  if z != " ++ want ++ " {spin()}
}") action "" "" flags

#guard out (files Request.simple) == expected []
#guard out (app "#run plus(41)") == expected [42]
#guard out (app "twice(21)") == expected [42]
#guard out (app "#runtime twice(21)") == expected []
#guard out (app "#run twice(21)") == expected [42]
#guard out (app "#run plus(x=40,y=2)") == expected [42]

def required := ["--comptime=required"]
def aggressive := ["--comptime=aggressive"]
def over := ["--comptime=override"]

#guard out (app "twice(21)" "42" required) == expected []
#guard out (app "#run plus(41)" "42" required) == expected [42]
#guard out (app "#run plus(41)" "42" ["-debug"]) == expected [42]
#guard out (app "twice(21)" "42" ["-debug"]) == expected []
#guard out (app "twice(21)" "42" ("-debug" :: aggressive)) == expected [42]
#guard out (app "plus(41)" "42" aggressive) == expected [42]
#guard out (app "#runtime plus(41)" "42" aggressive) == expected []
#guard out (app "#runtime plus(41)" "42" over) == expected [42]
#guard out (app "twice(plus(20))") == expected []
#guard out (app "twice(plus(20))" "42" aggressive) == expected [21,42]
#guard out (app "twice(#run plus(20))") == expected [21,42]
#guard out (app "#run twice(plus(20))" "42" required) == expected [42]
#guard out (app "#run twice(#run plus(20))" "42" required) == expected [21,42]
#guard out (app "#runtime twice(#run plus(20))") == expected [21]
#guard out (app "3 + #run plus(38)") == expected [39]
#guard out (app "#run plus(20) + #run plus(20)") == expected [21,21]
#guard out (app "twice(21)" "42" [] "vet") == expected [42]
#guard out (app "twice(21)" "42" [] "run") == expected [42]
#guard (sample (app "#run plus(41)") 0).isNone
#guard out (app "#run plus(41)" "42" ["--run-timeout=0.5"]) == expected [42]

def body (lines : String) (flags : List String := []) :=
  files (helpers ++ "main :: proc() { " ++ lines ++ " }") "build" "" "" flags

#guard out (body "x := 21; if twice(x) != 42 { spin() }") == expected []
#guard out (body "x :: 21; y := twice(x); if y != 42 { spin() }") == expected [42]
#guard out (body "if false { #run plus(1) }") == expected []
#guard out (body "if true { #run plus(1) }") == expected [2]
#guard out (body "x := false; if x { twice(1) }") == expected []
#guard out (body "x := false; if x { #run twice(1) }") == expected [2]
#guard out (body "if #run plus(1) == 2 { twice(3) } else { twice(5) }") == expected [2,6]
#guard out (body "if #run plus(1) != 2 { twice(3) } else { twice(5) }") == expected [2,10]
#guard out (body "for false { #run plus(1) }") == expected []
#guard out (body "when false { #run absent() }") == expected []
#guard out (app "false ? #run plus(1) : twice(21)") == expected [42]
#guard out (app "true ? #run plus(41) : twice(1)") == expected [42]
#guard out (body "if false && #run plus(1) == 2 { spin() }") == expected []
#guard out (body "if true || #run plus(1) == 2 { twice(3) }") == expected [6]
#guard out (body "if false || #run plus(1) == 2 { twice(3) }") == expected [2,6]
#guard (error (body "x := 21; y := #run twice(x)")).any (·.rule == "phase-run")
#guard (error (body "x := 21; #run twice(x)" over)).isSome
#guard (error (body "#run spin()")).isSome
#guard (sample (files "spin :: fn() -> int { spin() }
main :: proc() { z := #run spin() }") 30).isNone


def program (extra expr : String) (want := "42") (flags : List String := []) :=
  files (helpers ++ extra ++ "
main :: proc() { result := " ++ expr ++ "; if result != " ++ want ++ " { spin() } }")
    "build" "" "" flags

def bars := "held :: fn(n:int) -> int { #runtime (n+1) }
carry :: fn(n:int) -> int { held(n) }"
#guard out (program bars "carry(41)") == expected []
#guard out (program bars "twice(carry(20))") == expected []
#guard (error (program bars "#run carry(41)")).isSome
#guard (error (program bars "#run twice(carry(20))")).isSome
#guard out (program bars "#run carry(41)" "42" over) == expected [42]
#guard out (program bars "twice(carry(20))" "42" over) == expected [21,42]

#guard out (program "step :: proc(n:int) -> int {v:=n; v+=1; return v}" "#run step(41)") == expected [42]
-- In the scalar rule the named return is captured before the defer.
#guard out (program "step :: proc(n:int) -> (v:int) {defer v+=1; v=n; return}" "#run step(41)" "41") == expected [41]
#guard out (program "fact :: fn(n:int) -> int {
  if n < 2 { return 1 }
  return n * fact(n - 1)
}" "fact(5)" "120") == expected [120]
#guard out (program "a :: fn(x:int) -> int { b(x) }
b :: fn(x:int) -> int { x + (#run plus(1)) }" "a(40)") == expected [2,42]
#guard out (program "a :: fn(x:int) -> int { b(x) + 1 }
b :: fn(x:int) -> int { twice(10) + x }" "a(21)") == expected [20,42]
#guard (error (files "pair :: proc() -> (int,int) {return 1,2}
main :: proc() { x,y := #run pair() }")).isSome
#guard out (files "import p \"calc\"
main :: proc() { x := #run p.next(41) }" "run"
    "package calc\nnext :: proc(n:int) -> int {return n+1}") == expected [42]
#guard out (files "main :: proc() { x := #run square(6) }
square :: fn(y:int) -> int { y*y }") == expected [36]
#guard out (files "main :: proc() { x := #run square(6) }
square :: fn(y:int) -> int { y + (#run plus(1)) }
plus :: proc(x:int) -> int { return x+1 }") == expected [2,8]
#guard (sample (files "cycle :: fn() -> int { #run cycle() }
main :: proc() { x := cycle() }")).isNone
#guard out (program "x :: fn(n:int) -> int { n+1 }" "#run x(-2)" "-1") ==
    expected [18446744073709551615]

def boolApp := files "test :: fn(x:int) -> bool { x == 42 }
spin :: proc() { spin() }
main :: proc() { if !(#run test(42)) { spin() } }"
#guard (out boolApp).any fun xs => xs == [(Calls.encode (.flag true)).toList]

def floatApp := files "half :: fn(x:f64) -> f64 { x * 0.5 }
spin :: proc() { spin() }
main :: proc() { if #run half(84.0) != 42.0 { spin() } }"
#guard (out floatApp).any (·.length == 1)


-- An unsupported operand under #run must never fall through as an
-- ordinary local read. Nor can a similarly named user function opt in.
#guard (sample (body "n := 41; y := #run n")).isNone
#guard (sample (body "y := #run 41")).isNone
#guard (sample (body "y := #run (40+2)")).isNone
#guard out (body "x := 42; y := #runtime x; if y != x { spin() }") == expected []
#guard out (files "__thor_run :: proc(x:int)->int{return x}
main :: proc(){x:=__thor_run(4)}") == expected []
#guard out (body "defer { if #run plus(1) != 2 {spin()} }") == expected [2]
#guard out (body "if false { #run spin() }") == expected []
#guard out (body "x:=false; if x {if false { #run spin() }}") == expected []
#guard out (body "for i:=0; i<2; i+=1 {x:=#run plus(41); if x!=42 {spin()} }") == expected [42]
#guard (error (body "x:=1; y:=#run twice(x)")).any (fun c =>
    c.rule == "phase-run" && c.phase == "check" && c.location.1 == "/p/main.thor")
#guard (sample (files "import \"core:fmt\"\nmain::proc(){x:=#run fmt.absent()}")).isNone
#guard out (files "f :: proc(x:int, y:int=1)->int{return x-y}
main :: proc() { z := #run f(y=2,x=44) }") == expected [42]
#guard out (program "cube :: fn(i:int)->int { i*i*i }" "#run plus(#run cube(3),15)") ==
   expected [27,42]


end Production.Standard.General.Source.Raw.Tests.Jobs
