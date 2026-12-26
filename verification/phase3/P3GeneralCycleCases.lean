import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface
open PartC
open Resolved.Core (Expr)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

-- The lvalue is captured before evaluating the right side. Neither
-- the load nor the final store contains a second evaluation of it.
theorem captureOnce (p : Site) (op : Calls.Op) (target rhs : Expr) :
    let k : Callee := (p,[("place",⟨"compound",[],[]⟩)])
    let r : Callee := (p,[("rhs",⟨"compound",[],[]⟩)])
    update p op target rhs =
      .local [k,r] (.list [target,rhs]) (.assign p [.name k]
        [.primitive p (.binary op) [.primitive p .load [.name k],.name r]]) := rfl

namespace Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

def captures : Files := [("main.thor",include_str "fixtures/loop-captures/main.thor")]
def effects : Files := [("main.thor",include_str "fixtures/loop-control/main.thor")]
def limits : Files := [("main.thor",include_str "fixtures/loop-range/main.thor")]
def guards : Files := [("main.thor",include_str "fixtures/loop-tests/main.thor")]

def captureOut := printed ["1","5","3","[1, 5, 3]","60","1","42","2","3","1","8","3"]
def effectsOut := printed ["0","4","[6, 3]","13","23","1","2","2","1","2","3","0"]
def guardsOut := printed ["0","3","10","3","11","3","12","3","20","1","2","31","2","32"]

theorem loopCommands :
    Obligations loopFiles (printed ["6"]) ∧ Obligations captures captureOut ∧
    Obligations effects effectsOut := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem rangeCommands :
    Obligations limits (printed ["10"]) ∧ Obligations guards guardsOut := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem boundsAndExits :
    execution (withBody
      "for i in 9223372036854775807..=9223372036854775807 { fmt.println(i); continue }") =
      some (printed ["9223372036854775807"]) ∧
    execution (withBody "for i in 1..<4 { if i == 2 { break }; fmt.println(i) }") =
      some (printed ["1"]) ∧
    execution (withBody "for i in 2..<1 { fmt.println(i) }") = some (printed []) ∧
    (openMain (withBody "for i in [0]int{} { fmt.println(i) }")).isSome = false ∧
    (openMain (withBody "for i in 0..<false { fmt.println(i) }")).isSome = false ∧
    (openMain (withBody "for x,i in [1,2] { fmt.println(x) }; fmt.println(i)")).isSome = false ∧
    (openMain (withBody "for x,x in [1,2] { fmt.println(x) }")).isSome = false ∧
    (openMain (withBody "a :> [1,2]; a[0] += 1")).isSome = false ∧
    (openMain (withBody "break")).isSome = false ∧
    (openMain (withBody "continue")).isSome = false := by
  decide +kernel
end Tests
end Production.Standard.General.Reference.Surface
