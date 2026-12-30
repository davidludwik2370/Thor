import MsDebt

namespace Practical.Memory.Finite
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Practical.Cleanup Program Publication Practical.Calls
open Practical.Memory.Stack
set_option autoImplicit false

deriving instance DecidableEq for Pure.Delivery
deriving instance DecidableEq for Publication.Link
deriving instance DecidableEq for Publication.Proposal
deriving instance DecidableEq for Program.Operand
deriving instance DecidableEq for Program.Delivery
deriving instance DecidableEq for Program.Store
deriving instance DecidableEq for Activation.Input
deriving instance DecidableEq for Stack.Frame

-- A finite certificate for a possibly unbounded call stack. No unrolling
-- bound is used for recursive depth. A missing reply fails at the callee's
-- publication. A missing successor fails at the caller's actual cut.
structure Table where
  states : List Stack.Frame
  outputs : Callee → Activation.Input → List Proposal
  fuel : Nat

def cert (t : Table) : Certificate where
  region f := decide (f ∈ t.states)
  post k x out := decide (out ∈ t.outputs k x)
  fuel _ := t.fuel
  gate f a q ds k x := (t.outputs k x).all fun out =>
    decide ((out.links.map fun l => a.dest l.path).Nodup) &&
    decide (back f a q ds out ∈ t.states)

def verify (s : Stack.Source) (t : Table) (choices : List Nat) :=
  t.states.all fun f => choices.all fun i => check s (cert t) f (s.block f.key f.pc i)

variable {s : Stack.Source} {t : Table} {choices : List Nat}

theorem closed (yes : verify s t choices)
    (cover : ∀ f ∈ t.states, ∀ i, ∃ j ∈ choices, s.block f.key f.pc i = s.block f.key f.pc j) :
    Closed s (cert t) := by
  have test : ∀ f, (cert t).region f → ∀ i, check s (cert t) f (s.block f.key f.pc i) := by
    intro f inside i
    have listed : f ∈ t.states := of_decide_eq_true inside
    obtain ⟨j,member,same⟩ := cover f listed i
    rw [same]
    exact List.all_eq_true.mp (List.all_eq_true.mp yes _ listed) j member
  refine ⟨test,?_⟩
  intro f inside a q xs x k pause out allowed
  obtain ⟨b,vs,ran,site⟩ := pause.cut
  obtain ⟨i,rfl⟩ := ran.chosen
  obtain ⟨_,_,_,_,arg,found,ok⟩ := dispatchWith (test _ inside i) ran site
  cases found.symm.trans pause.bound
  have decision := Targets.invoke ok pause.selected
  have gate := (Bool.and_eq_true_iff.mp decision).2
  have got := List.all_eq_true.mp gate out (of_decide_eq_true allowed)
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp got).1,(Bool.and_eq_true_iff.mp got).2⟩

end Practical.Memory.Finite
