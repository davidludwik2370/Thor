import P3GeneralSourceJobCases

namespace Production.Standard.General.Source.Raw.Tests.Initial
open PartC RequestTests Process Request Jobs
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

def program (decls : String) (cmd := "build") (flags : List String := []) :=
  files (helpers ++ decls ++ "
main :: proc() { if answer != 42 {spin()} }") cmd "" "" flags

#guard out (program "answer :: #run plus(41)") == Jobs.expected [42]
#guard out (program "answer :: twice(21)" "run" required) == Jobs.expected [42]
#guard out (program "answer :: twice(21)" "vet" ["-debug"]) == Jobs.expected [42]
#guard out (program "answer :: plus(41)" "build" aggressive) == Jobs.expected [42]
#guard out (program "answer :: 1 + #run plus(40)") == Jobs.expected [41]
#guard out (program "answer :: #run plus(N)
N :: twice(20) + 1") == Jobs.expected [40,42]
#guard out (program "answer :: twice(#run plus(20))") == Jobs.expected [21,42]
#guard out (program "answer :: #run twice(plus(20))") == Jobs.expected [42]
#guard out (program "answer :: #run twice(#run plus(20))") == Jobs.expected [21,42]

def select (test : String) (yes := Request.simple) (no := "impossible :: missing()") :=
  files (helpers ++ "when " ++ test ++ " { " ++ yes ++ " } else { " ++ no ++ " }")

#guard out (select "#run plus(41) == 42") == Jobs.expected [42]
#guard out (select "twice(4) != 8" "dead :: #run spin()" Request.simple) == Jobs.expected [8]
#guard out (select "false" "dead :: #run plus(1)" Request.simple) == Jobs.expected []
#guard out (files (helpers ++ "answer :: twice(21)
when answer == 42 { main :: proc() {} }")) == Jobs.expected [42]
#guard out (files (helpers ++ "answer :: twice(21)
when answer == 42 { x :: #run plus(answer) }
main :: proc() { if x != 43 {spin()} }")) == Jobs.expected [42,43]
#guard out (files (helpers ++ "#assert(#run plus(41) == 42)
main :: proc() {}")) == Jobs.expected [42]
#guard (Jobs.error (files (helpers ++ "#assert(#run plus(40) == 42)
main :: proc() {}"))).isSome

def defaultArg (term : String) :=
  files (helpers ++ "inc :: proc(x:int=" ++ term ++ ") -> int {return x+1}
main :: proc() { if inc() != 42 {spin()} }")
#guard out (defaultArg "#run plus(40)") == Jobs.expected [41]
#guard out (defaultArg "twice(20) + 1") == Jobs.expected [40]

#guard out (files "import c \"calc\"
answer :: #run c.plus(41)
#assert(answer == 42)
main :: proc() {}" "build" ("package calc\n" ++ helpers)) == Jobs.expected [42]

-- The two static roots and runtime share one written #run in the helper.
def shared := files (helpers ++ "inc :: proc(y:int)->int {return y + #run plus(0)}
a :: #run inc(40)
b :: #run inc(a)
main :: proc() {if inc(b) != 43 {spin()} }")
#guard out shared == Jobs.expected [1,41,42]

#guard (Jobs.sample (program "answer :: twice(answer)")).isNone
#guard (Jobs.sample (program "answer :: #run plus(x)
x :: twice(answer)")).isNone
#guard (Jobs.sample (program "answer :: #run missing(41)")).isNone
#guard (Jobs.sample (program "answer :: #runtime twice(21)")).isNone
#guard (Jobs.error (program "answer :: plus(41)" "run" required)).isSome
#guard (Jobs.sample (files (helpers ++ "a :: #run plus(41)
wrong :: proc(x:f32=a) {}
main :: proc() {}"))).isNone

def shadowing (term : String) := files ("test :: fn() -> bool { true }
outer :: fn() -> bool { test() }
when " ++ term ++ " { true :: false }
main :: proc() {}")
#guard (Jobs.sample (shadowing "#run test()")).isNone
#guard (Jobs.sample (shadowing "#run outer()")).isNone
#guard (Jobs.sample (shadowing "outer()")).isNone

#guard out (program "answer :: #runtime twice(21)" "build" over) == Jobs.expected [42]
#guard out (program "answer :: (#run plus(8) - 3) * 7") == Jobs.expected [9]
#guard out (program "answer :: -(#run plus(-43))") == Jobs.expected [18446744073709551574]
#guard out (program "answer :: #run plus(20) + #run plus(20)") == Jobs.expected [21,21]
#guard out (files (helpers ++ "f :: fn() -> bool {true}
when f() { main :: proc() {} }")) == some [(Calls.encode (.flag true)).toList]
#guard out (select "true || #run plus(0) == 0") == Jobs.expected []
#guard out (select "false && #run plus(1) == 2" "bad :: missing()" Request.simple) == Jobs.expected []
#guard out (select "true || #run plus(0) == 0" Request.simple "dead :: #run spin()") == Jobs.expected []
#guard out (program "answer :: true ? twice(21) : twice(4)") == Jobs.expected [42]
#guard out (program "answer :: twice(21) when true else missing()") == Jobs.expected [42]
#guard (Jobs.sample (files "@(unused) inc :: proc() -> int {return 1}
N :: #run inc()
main :: proc() {}")).isNone

#guard out (program "answer :: twice(10) == 20 ? twice(21) : twice(5)") == Jobs.expected [20,42]
#guard out (program "answer :: twice(10) == 0 ? twice(5) : twice(21)") == Jobs.expected [20,42]
#guard (Jobs.sample (program "answer :: true ? twice(21) : false")).isNone
#guard (Jobs.sample (select "true || #run plus(0)")).isNone
#guard out (program "answer :: false ? 1 : 42") == Jobs.expected []
#guard out (program "answer :: 42 when true else missing()") == Jobs.expected []
#guard out (program "a :: twice(10)
answer :: a + 22.0") == Jobs.expected [20]

-- Observe the computed dimension before building a public interface.
-- The assertion here concerns structural typing only.
open Packages.Tests Sequence.Fold
def sizeOfArray (src : String) (n : Nat) := do
  let s ← exampleOf (helpers ++ "Row :: [" ++ src ++ "]int")
  let rs ← Raw.Initial.roots s
  let points := (rs.flatMap Raw.Initial.sites).eraseDups
  let want := Ground.fixed n (.native "int")
  let script := Raw.Initial.refine (Requests.project input.command) rs (fun final _ =>
    let hit := do
      let a := Question.answers (← Question.solve final)
      let d ← resolve final a ⟨("/p/s.thor",0,0),"Row",none,[]⟩
      Types.types final a d.site
    if hit == some want then .finish (.invalid ⟨"test","match",("",0,0),[]⟩ [])
    else .gap) (points.length + rs.length) s [] []
  let result ← script.sample 500 [] []
  return result.calls.map Prod.snd

#guard sizeOfArray "#run plus(2)" 3 == Jobs.expected [3]
#guard sizeOfArray "twice(2)+1" 5 == Jobs.expected [4]
#guard (sizeOfArray "-twice(2)" 0).isNone
#guard (sizeOfArray "#run plus(2)" 2).isNone

end Production.Standard.General.Source.Raw.Tests.Initial
