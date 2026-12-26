import P3GeneralMixedChoiceCases
import P3GeneralMixedJoinedSource
namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Packages.Replay General.Reference.Surface.Tests
open RequestTests (host)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open General.Reference.ClosedTests (api requested)

-- Keep the computation up to the second actual return. Change
-- just its alternatives, including a candidate with the *correct*
-- second response but the wrong first response.
def atSecond : Option (Suspended × Site × Site × Site) := do
  let prog ← Mixed.read host (input guards .build)
  let script::_ := prog.plans | none
  let pts := positions prog 500 (beginAt prog script)
  let observed := pts.filterMap fun z => do
    let .active s st := (show Mode from z.1.2) | none
    let (.finish (.normal [.flag b]),[]) := (st.current,st.stack) | none
    let some (.flag k p) := s.pending | none
    return (s,k,p,b)
  let [(_,_,first,false),(s,k,p,true)] := observed | none
  guard (s.plan.outcomes.lookup p == some false)
  return (s,k,p,first)

def alteredBranches : Option (List Bool) := do
  let (s,k,p,first) ← atSecond
  let someOne ← follow s.plan p true
  let later ← s.plan.alternatives.find? fun sc =>
    sc.outcomes.lookup p == some true && sc.outcomes.lookup first == some true
  let withOnly := fun sc => {s with plan := {s.plan with alternatives := [sc]}}
  let fails := fun sc => (resumeFlag (withOnly sc) k p true).isNone
  let old := someOne.saved
  let skip := someOne.code.filter (· != .visit p)
  let badTodo := {s with cursor := {s.cursor with todo := [.visit p] ++ s.cursor.todo}}
  return [
    (resumeFlag (withOnly someOne) k p true).isSome,
    fails later,
    fails {someOne with outcomes := (first,true)::someOne.outcomes},
    fails {someOne with saved := (p,[])::old},
    fails {someOne with saved := (first,[(k,false)])::old},
    fails {someOne with calls := someOne.calls.filter (·.1 != p)},
    fails {someOne with code := .visit p :: someOne.code},
    fails {someOne with code := skip},
    fails {someOne with code := someOne.code ++ [.visit p]},
    fails {someOne with outcomes := [(first,true)]},
    (resumeFlag s first p true).isNone,
    (resumeFlag badTodo k p true).isNone,
    (publish s [.flag true,.flag false]).isNone,
    (publish s []).isNone]

theorem samePrefix : alteredBranches = some (List.replicate 14 true) := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Tests
