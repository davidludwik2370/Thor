import CallStack
import StorageEffects

namespace Practical.Calls.Cycle
open PartC Production Production.Standard Production.Standard.General.Lifetime
open Stack
set_option autoImplicit false

-- A concrete recursive ownership protocol. At arbitrary depth the next
-- handler can consume, delegate with a new ticket, or hit a nil guard.
-- Every return unwinds through the forwarded, already settled state.
structure Ticket where
  heap : Heap
  owner : Window
  openNow : Bool

def rotate (s : Ticket) : Ticket :=
  let t := s.owner.owner.getD 0
  ⟨Flow.reissue s.heap s.owner.base t,Flow.successor s.owner t,true⟩

def close (s : Ticket) : Ticket :=
  ⟨retire s.heap s.owner.base,s.owner,false⟩

def ready (s : Ticket) := s.openNow ∧ Authority.CanEnd s.heap s.owner
def ended (s : Ticket) := s.openNow = false ∧ ¬live s.heap.shared s.owner.base
def contract : Spec Callee Ticket where
  enter _ := ready
  post _ e r := r.owner.base = e.owner.base ∧ ended r
  here _ e s := s.owner.base = e.owner.base ∧ (ready s ∨ ended s)

abbrev Dispatch := Callee → Nat → Option Callee

def code (select : Dispatch) : Stack.Code Callee Ticket where
  next k s i :=
    if !s.openNow then .done
    else if i = 0 then .step (close s)
    else match select k i with
      | none => .trap
      | some j => .invoke j (rotate s) id
  legal _ s m := match m with
    | .step _ => Vetting.legal s.heap (.release s.owner)
    | .invoke .. => Vetting.legal s.heap (.transfer s.owner)
    | .done => ended s
    | .trap => True
    | .gap => False

theorem successor {s} (ok : ready s) :
    ready (rotate s) ∧ ∀ a : AccessPath, sameAllocation a.allocation.base s.owner.base →
      a.current s.heap → ∀ i n, ¬a.read (rotate s).heap i n := by
  obtain ⟨t,h,_⟩ := ok.2.1.2.2.1
  have step := Practical.Storage.handed ok.2 h
  simp only [rotate,h,Option.getD_some]
  exact ⟨⟨rfl,step.1⟩,fun a same held => (step.2.2 a same held).2⟩

theorem retired (s : Ticket) : ended (close s) := by
  refine ⟨rfl,?_⟩
  intro mem
  exact ((releasedViews ..).mp mem).2 ⟨rfl,rfl⟩

theorem inductiveStep (f : Dispatch) : Closed (code f) contract := by
  refine ⟨fun _ _ pre => ⟨rfl,.inl pre⟩,?_⟩
  intro k e s ih i
  obtain ⟨same,liveOrDead⟩ := ih
  cases liveOrDead with
  | inl r =>
    simp only [code,r.1,Bool.not_true,Bool.false_eq_true,ite_false]
    by_cases z : i = 0
    · simp only [ite_eq_left z]
      exact ⟨r.2,⟨same,Or.inr (retired s)⟩,fun impossible => nomatch impossible⟩
    · simp only [ite_eq_right z]
      cases f k i with
      | none => exact ⟨trivial,trivial,fun impossible => nomatch impossible⟩
      | some j =>
        exact ⟨r.2,⟨(successor r).1,fun _ result =>
          ⟨result.1.trans same,Or.inr result.2⟩⟩,fun impossible => nomatch impossible⟩
  | inr r =>
    simp only [code,r.1,Bool.not_false,ite_true]
    exact ⟨r,trivial,fun _ => ⟨same,r⟩⟩

theorem noOldAlias {f root initial q} (ok : ready initial)
    (ran : Prefix (code f) root initial q) (active : q.now.openNow)
    (a : AccessPath) (same : sameAllocation a.allocation.base q.now.owner.base)
    (held : a.current q.now.heap) : ∀ i n, ¬a.read (rotate q.now).heap i n := by
  have activeOrEnded := (invariant (inductiveStep f) ok ran).1.2
  have r := activeOrEnded.resolve_right (fun stop => Bool.noConfusion (active.symm.trans stop.1))
  exact (successor r).2 a same held

theorem consumed {f root initial q i} (ok : ready initial)
    (ran : Prefix (code f) root initial q) (bottom : q.stack = [])
    (finish : (code f).next q.key q.now i = .done) :
    ¬live q.now.heap.shared initial.owner.base := by
  obtain ⟨same,_,gone⟩ := returns (inductiveStep f) ok ran bottom finish
  rw [← same]
  exact gone

end Practical.Calls.Cycle
