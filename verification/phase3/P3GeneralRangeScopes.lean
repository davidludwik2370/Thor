import P3GeneralNoticeCases
import P3GeneralReplayChecks

namespace Production.Standard.General.Reference.Surface
open PartC
set_option autoImplicit false

-- Both endpoints are elaborated before the binder enters the scope.
-- Explicit machine-int syntax is observationally redundant on this
-- domain, including unsuccessful elaboration of either endpoint.
theorem rangeSpelling (s : Scope) (p a b : Site) (name : Calls.Node) (lo hi : Terms)
    (closed : Bool) :
    interval s p [name,.mk ":" a [],.mk "int" b []] lo hi closed =
    interval s p [name] lo hi closed := by rfl

-- The independent step reader resolves an untyped range the same way,
-- even if the enclosing scope already has a name with that spelling.
theorem rangeStepsSpelling (c : Calls.Check) (head : Calls.Node)
    (name : String) (x a b sep : Site) (rhs : Terms) (ordinary : name ≠ "in") :
    Calls.Iteration.parse c head
      (.mk name x [] :: .mk ":" a [] :: .mk "int" b [] :: .mk "in" sep [] :: rhs) =
    Calls.Iteration.parse c head (.mk name x [] :: .mk "in" sep [] :: rhs) := by
  have keep : (name != "in") = true := by simp [ordinary]
  simp only [Calls.Iteration.parse,List.takeWhile,Calls.Node.text,keep]
  rfl

namespace Tests
open Packages.Replay
set_option maxRecDepth 160000
set_option maxHeartbeats 320000000

def loopBody (body : String) : Files :=
  [("main.thor","package main\nimport \"core:fmt\"\nmain :: proc() { " ++ body ++ " }\n")]

def rangeAgreement (files : Files) (lines : List String) :=
  Compare.same (Compare.priorReplay files) (some (printed lines)) &&
  Compare.same (Compare.fresh files) (some (printed lines))

-- Treating 'in' as a membership test on the outer value used to
-- produce just "3". A mutated, skipped body must never count as a hit.
theorem readBothRanges :
    rangeAgreement an_scloop ["1","2","3"] ∧
    Compare.priorReplay an_scloop ≠ some (printed ["3"]) ∧
    Compare.fresh an_scloop ≠ some (printed ["3"]) := by decide +kernel

theorem rangeScopes :
    [("i:=2;for i in i..=4 {fmt.println(i)};fmt.println(i)",["2","3","4","2"]),
     ("i:=2;for i in i..<i+2 {fmt.println(i)};fmt.println(i)",["2","3","2"]),
     ("i:=3;for i in 1..<i {for i in 0..<i {fmt.println(i)};fmt.println(i)};fmt.println(i)",
       ["0","1","0","1","2","3"]),
     ("for _ in 1..<3 {fmt.println(1)}",["1","1"])].all
      (fun (body,lines) => rangeAgreement (loopBody body) lines) := by decide +kernel

theorem rangeActions :
    [("m:=3;for m in 0..<m {if m==1 {continue};fmt.println(m)};fmt.println(m)",["0","2","3"]),
     ("hi:=4;for i in 0..<hi {fmt.println(i);hi=hi-1};fmt.println(hi)",["0","1","2"]),
     ("i:=3;for i:int in 1..<i {fmt.println(i)};fmt.println(i)",["1","2","3"]),
     ("k:=3;for k in 1..<k do fmt.println(k)\nfmt.println(k)",["1","2","3"]),
     ("v:=1;for v in 1..<3 {fmt.println(v);break};fmt.println(v)",["1","1"])].all
      (fun (body,lines) => rangeAgreement (loopBody body) lines) := by decide +kernel

end Tests
end Production.Standard.General.Reference.Surface
