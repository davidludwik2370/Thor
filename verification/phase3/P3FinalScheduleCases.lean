import P3FinalSchedule
import P3FinalSyntaxCases

namespace Production.Standard.Final.Phase.Controls
open General General.Source Scopes Written Written.Controls
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000

def lastCall (v : Place) : Nat → Option Place
  | 0 => some v
  | i+1 => do
    let [arg] ← args v.node | none
    lastCall (v.down arg v.frames) i

def how (src : String) (depth : Nat) (req := false) :=
  (value src).bind fun v => (lastCall v depth).map (demand req)
#guard how "f()" 0 == some (.automatic false)
#guard how "f()" 0 true == some (.automatic true)
#guard how "#run f()" 1 == some (.forced false)
#guard how "#run f()" 1 true == some (.forced true)
#guard how "#run f(g())" 2 == some (.operand false)
#guard how "#run f(#run g())" 3 == some (.operand true)
#guard how "#runtime f(g())" 2 == some (.automatic false)
#guard how "#runtime f(#run g())" 3 == some (.forced false)
def standalone := do
  let v ← first "main::proc(){#run f()}"
  let x ← Raw.child v.node "expr"
  let c ← lastCall (v.down x []) 1
  return demand false c
#guard standalone == some .statement

def bits (src : String) : Option (List Bool) := do
  let v ← value src
  let shape ← switchShape v.node
  let get := fun t => (Raw.numeral v.unit t).map Raw.Constant.literal
  return (← select v.unit get shape).map Prod.snd
def casesText := "#switch 2 {case 1:0;case 2:42;case:3}"
#guard bits casesText == some [false,true,false]
#guard bits "#switch 2 {case:1;case < 3:2;case 2:3}" == some [false,true,false]
#guard bits "#switch 2 {case 1:0;case:42}" == some [false,true]
#guard bits "#switch 2 {case unknown:1;case:2}" == none
#guard bits "#switch 2 {case 2:0;case unknown:1;case:2}" == some [true,false,false]

def picked (as : List (Option Bool)) := do
  let v ← value casesText
  let shape ← switchShape v.node
  let table : List (PartC.Callee × Option Bool) := (shape.rows.map fun (z : Raw.Body.Switch.Arm) => (Raw.site v.unit z.body,[])).zip as
  let (_,x) ← whenChild v.unit [] (fun k => (table.lookup k).join) v.node
  Raw.spelling v.unit x
#guard picked [some false,some true,some false] == some "42"
#guard picked [some true,some true,some false] == none
#guard picked [some false,some false,some false] == none
#guard picked [none,some true,some false] == none

-- Removing an assertion from the runtime statement list must retain
-- the test and original directive in the compile-time agenda.
def splitTest (text : String) := do
  let v ← Scopes.Controls.member ("main :: proc() { " ++ text ++ " }")
  let body ← Raw.child v.node "body"
  let [stmt] := Raw.children body | none
  let call ← Raw.child stmt "expr"
  let retained ← statements v.unit [] (fun _ => none) body
  let marker := (Written.assertion v.unit call).bind fun (k,cond) =>
    (Raw.spelling v.unit cond).map (fun x => (k.2.2-k.2.1,x))
  return (retained.length,marker)

#guard splitTest "#assert(false)" == some (0,some (7,"false"))
#guard splitTest "#assert(true, \"example\")" == some (0,some (7,"true"))
#guard splitTest "assert(true)" == some (1,none)
#guard splitTest "assertion(false)" == some (1,none)
#guard splitTest "#assert(true, 2)" == some (1,none)
#guard splitTest "#assert(true, \"x\", \"y\")" == some (1,none)
#guard (Job.test ("file",5,12)).assertion == some ("file",5,12)
#guard Job.condition.assertion.isNone
#guard Job.condition.isGuard && !(Job.test ("file",5,12)).isGuard

end Production.Standard.Final.Phase.Controls
