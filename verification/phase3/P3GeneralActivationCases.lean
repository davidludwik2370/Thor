import P3GeneralActivation
import P3GeneralJointExecution

namespace Production.Standard.General.Agreement.Activation.Tests
open PartC Control Control.Cases Lifetime History Agreement.Executed
open Resolved.Core.Transfer.Tests JointTests
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def invocation : Key := ⟨site 10,4⟩
def nested : Key := ⟨site 10,5⟩

abbrev machine : Flow.Machine where
  Control := Nat
  pointerBytes := 8
  positive := by decide
  start _ := some 0
  next n _ := match n with
    | 0 => .transfer (site 9) start.1 (fun _ => 1)
    | 1 => .store (site 10) part 0 bytes 2
    | _ => .stop (.returned [])

def beginAt : Flow.Config machine := (box.2,0)
def inside : Flow.Config machine := (reissued,1)
def exitAt : Flow.Config machine := (last,2)

def labels : Scope machine where
  paths a _ := if a.2 = 0 then [given] else [borrowed]
  starts a := a = beginAt
  entered a := if a.2 = 0 then some invocation else none
  returned a := if a.2 = 1 then some nested else if a.2 = 2 then some invocation else none
  inputs _ _ := [src,dst]
  outputs _ := []
  flag _ := some (key 5,"ok",0,true)

def move : Flow.Move machine := ⟨site 9,some (.transfer start.1),none,inside⟩
def write : Flow.Move machine := ⟨site 10,some (.write part 0 16),none,exitAt⟩

theorem actual : Run labels invocation beginAt exitAt exitAt [send,store] [] := by
  refine ⟨⟨[],.start rfl⟩,rfl,?_,.done _⟩
  exact .step (e := move) (by decide +kernel) ⟨0,rfl⟩
    (by intro a ha; cases ha; exact Flow.endableIff.mp (by decide +kernel))
    (.step (e := write) (by decide +kernel) ⟨0,rfl⟩
      (by intro a ha; cases ha; exact ⟨rfl,⟨storage,8⟩,rfl⟩) (.stop rfl))

theorem paid :
    instanceOf labels frame ∧ Holds clauses frame ∧ accounts clauses frame [Executed.row] ∧
      ¬accounts clauses frame [] :=
  ⟨⟨_,_,_,_,_,_,actual,rfl⟩,holds,responsibility.2,responsibility.1⟩

theorem distinct :
    ¬Run labels invocation beginAt inside inside [send] [] ∧
    ¬Run labels nested beginAt exitAt exitAt [send,store] [] := by
  constructor
  · intro bad
    have eq := (endpoints bad).1
    exact (by decide +kernel : labels.returned inside ≠ some invocation) eq
  · intro bad
    exact (by decide +kernel : labels.entered beginAt ≠ some nested) bad.entry

theorem first {x xs t} :
    ¬Until labels.paths (fun c => labels.returned c = some invocation)
      exitAt (x::xs) t := cannotSkip rfl

theorem wrongOutcome :
    ¬evidence Cases.answerFlag (Outcome.mk invocation.call nested.serial
      (slot (key 5) false nested.serial) "ok" 0 true) Cases.test :=
  stale (.inr (.inl (by decide +kernel))) _

-- A self-consistent row can still be absent from the transition relation.
def extra : History.Row := ⟨none,last,none,last,[]⟩

theorem terminal {x xs t} : ¬Segment labels.paths exitAt (x::xs) t := by
  intro run
  cases run with
  | more step =>
    obtain ⟨n,eq⟩ := step
    change (Sum.inl (.returned []) : Stop ⊕ Flow.Move machine) = Sum.inr _ at eq
    contradiction

theorem noSplice :
    connected last [extra] ∧ ¬Run labels invocation beginAt exitAt exitAt [send,store] [extra] := by
  exact ⟨⟨rfl,(by intro a ha; cases ha),trivial⟩,fun bad => terminal bad.later⟩

end Production.Standard.General.Agreement.Activation.Tests
