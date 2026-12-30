import FnReader
import FnProject
import FnEntries
import CallExampleChecks

namespace Practical.CheckedFn.ProofChecks
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Practical.Cleanup Cases Program Practical.Calls Example
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def policy : Profile.Mode := ⟨fun _ => some .thor,false,true,false⟩

-- Bind one real reader in a graph, with arbitrary well-formed caller
-- memory. The catalog uses one read-only input and no owned output.
def book : Graph.Catalog Nat :=
  ⟨fun _ => {helper with outputs := []},
    [{key := key 1,family := 1,code := 0}],both.facts⟩
def project (h : Heap) : Project.Project :=
  ⟨book,fun _ _ => ⟨Reader.loop,Handle × Nat,Reader.reader h⟩,policy,key 1⟩

theorem accepted {h v} (objects : Fresh h) (tickets : Reader.prior h h.shared.owners)
    (legal : Reader.admissible h v) : Project.Accepted (project h) := by
  refine ⟨rfl,?_,?_,fun _ _ => Reader.universal objects tickets legal⟩
  · intro r inside u call
    have same : r = {key := key 1,family := 1,code := 0} := List.mem_singleton.mp inside
    subst r
    contradiction
  · rfl

theorem wholeGraph {h v} (objects : Fresh h) (tickets : Reader.prior h h.shared.owners)
    (legal : Reader.admissible h v) : Functions.obligations (Project.model (project h)) (key 1) :=
  Project.allBodies (accepted objects tickets legal)

def held := issued allocated.1 42
def entry := Reader.reader args.heap
theorem real : Functions.PureBody (Coverage.body entry) := by
  have objects : Fresh args.heap := by
    intro item inside
    simp [args,allocated,claim,empty] at inside
    subst item
    decide
  have tickets : Reader.prior args.heap args.heap.shared.owners := by
    intro item inside
    simp [args,allocated,claim,empty] at inside
    subst item
    decide
  have legal : Reader.admissible args.heap held := by
    refine ⟨rfl,rfl,Program.payload 8,rfl,by decide⟩
  exact Coverage.whole (Reader.universal objects tickets legal)

def starts (b : Bool) : Config machine :=
  beginAt empty {} (if b then .trap else shared)
def spec : Coverage.Source machine Bool := ⟨{p := plan empty false},fun _ => True,starts⟩

theorem bothEntries : Functions.PureBody (Coverage.body spec) := by
  apply Coverage.whole
  apply Coverage.finiteInputs (xs := [true,false]) (n := 96)
  · decide +kernel
  · intro x; cases x <;> simp [spec]

theorem emptyDomain : ¬Coverage.accept {spec with valid := fun _ => False} := by
  rintro ⟨⟨_,h⟩,_⟩
  exact h

def onlyOne (x : Bool) := x ∈ [true]
-- sampleOnly
#guard Coverage.verify spec.rules starts [true] 96 &&
  !(Coverage.verify spec.rules starts [] 96) && !(Coverage.verify spec.rules starts [false] 1)
theorem insufficient : ¬∀ x, spec.valid x ↔ onlyOne x :=
  fun h => (by simp [onlyOne] : ¬onlyOne false) ((h false).mp trivial)

def unsafeArm := seq [one first,bind second first,free first,touch second]
def withEnding (last : Cmd) := beginAt empty {} (.choose shared (.thenDo unsafeArm last))
def policyFor (h : Heap) : Kernel.Rules machine := {p := plan h false}
-- unsafeIntermediate
#guard !(Kernel.finite (policyFor empty) (withEnding .skip) 96) &&
  !(Kernel.finite (policyFor empty) (withEnding .trap) 96) &&
  !(Kernel.finite (policyFor empty) (withEnding (.loop 2 .skip .skip)) 96)

-- Earlier failure, a blank witness and an incorrect gate remain distinct.
-- incomplete
#guard !(Kernel.finite (policyFor empty) (beginAt empty {} (.jump (.stop 3))) 10) &&
  !(Kernel.finite {policyFor empty with gate := fun _ _ => false} (starts true) 10) &&
  !(Kernel.finite (policyFor empty) (starts true) 0) &&
  Kernel.finite (policyFor empty) (starts true) 1

end Practical.CheckedFn.ProofChecks
