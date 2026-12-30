import MsFinite
import CallExampleChecks

namespace Practical.Memory.StackChecks
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Practical.Cleanup Program Publication Practical.Calls
open Cases Practical.Memory.Stack
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5400000

-- The leaf allocates once. Each caller forwards the actual child result.
-- One slot has two generic targets, both able to call back into the cycle.
def key := Example.key
def actual : Activation.Input := ⟨empty,[]⟩
def use : Graph.Use := Example.use
def site (u : Graph.Use) : Call := ⟨u,[],fun _ => first,1⟩
def base : Block := ⟨seq [one first,publish [first]],none,false⟩
def recurse (u : Graph.Use) : Block := ⟨.skip,some (site u),false⟩
def forward := seq [touch first,publish [first]]
def system (u : Graph.Use) (resume : Cmd) : Stack.Source where
  family _ := some 1
  block _ pc i :=
    if pc == 0 then (if i == 0 then base else recurse u) else ⟨resume,none,false⟩
def program := system use forward
def owned := claim empty 2 0 (payload 8)
def reply : Proposal := ⟨[⟨[0,0],⟨owned.1,owned.1⟩⟩],owned.2,
  [value (.allocation (issued owned.1 2))]⟩
def initial (i : Nat) := entry (key i) actual
def resumed (i : Nat) := back (initial i) (site use) (start (initial i) (recurse use)) [] reply
def states := [initial 1,initial 2,resumed 1,resumed 2]
def table : Finite.Table := ⟨states,fun _ _ => [reply],40⟩
def passes (p : Stack.Source) (t : Finite.Table) := Finite.verify p t [0,1]

theorem accepted : passes program table := by decide +kernel

theorem closure : Closed program (Finite.cert table) := by
  apply Finite.closed accepted
  intro f _ i
  by_cases h : i = 0
  · exact ⟨0,by decide,by rw [h]⟩
  · exact ⟨1,by decide,by simp [program,system,h]⟩

theorem arbitraryDepth {q} (seen : Visit program (initial 1) q) :
    Practical.CheckedFn.Whole.safe empty q :=
  Stack.safe closure seen (by decide +kernel)

theorem forwarded {xs out} (ran : Returns program (initial 1) xs out) :
    out = reply ∧ Functions.ReturnFrame empty (deliver out) :=
  ⟨by simpa [Finite.cert,table] using (summary closure ran (by decide +kernel)).1,
    (Debt.exit closure ran (by decide +kernel)).1⟩

-- omitted
#guard !passes program {table with states := [initial 1,resumed 1]} &&
  !passes program {table with states := [initial 1,initial 2,resumed 1]} &&
  !passes program {table with outputs := fun _ _ => []} &&
  !passes program {table with fuel := 1} &&
  !passes {program with family := fun k => if k == key 2 then none else some 1} table &&
  !passes {program with family := fun _ => some 3} table

-- resumedCleanup
#guard !passes (system use .skip) table &&
  !passes (system use (seq [free first,touch first,.trap])) table &&
  !passes (system use (seq [later first,publish [first]])) table &&
  !passes (system use (seq [free first,free first])) table &&
  passes (system use .trap) table

def maybe := {use with expr := .choose use.expr (.literal none)}
-- callbacks
#guard passes (system maybe forward) table &&
  !passes (system {maybe with guarded := false} forward) table &&
  !passes (system {use with expr := .unknown} forward) table &&
  !passes (system {use with expr := .literal none} forward) table &&
  !passes (system {use with expr := .slot 8} forward) table

end Practical.Memory.StackChecks
