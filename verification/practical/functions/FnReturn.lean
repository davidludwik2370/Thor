import FnSplice

namespace Practical.CheckedFn.Returning
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Flow History Safety Practical.Cleanup Program Publication Practical.Calls Splice
set_option autoImplicit false

variable {f : Script} {x arg : Activation.Input} {k : Resume.Caller} {xs : Safety.Trace}
    {q t : Config machine} {i : Nat} {vs : List Value} {key : Callee}
    {r : Graph.Node Activation.Code} {ys : Safety.Trace} {c : Proposal}

structure Invoked (f : Script) (x : Activation.Input) (xs : Safety.Trace) (q : Config machine)
    (arg : Activation.Input) (k : Resume.Caller) (key : Callee)
    (r : Graph.Node Activation.Code) : Prop where
  link : Bound f x xs q arg k
  chosen : selected f (some key)
  lookup : Graph.find f.cat key = some r

theorem verified (start : Invoked f x xs q arg k key r) :
    Resume.verify arg r.code k false := by
  obtain ⟨_,hit,_,_,_,_,ok,_⟩ := target start.link start.chosen
  cases hit.symm.trans start.lookup
  exact ok

theorem child (start : Invoked f x xs q arg k key r) :
    Segment.run (Activation.review arg r.code) arg.heap
      (Segment.leaf (Activation.review arg r.code) arg.heap)
      r.code.fuel (Activation.start arg r.code) [] := by
  rw [Segment.same]
  exact Activation.checked (Bool.and_eq_true_iff.mp (verified start)).1

theorem intermediate (start : Invoked f x xs q arg k key r)
    (atChild : Segment.Raw (Activation.review arg r.code) (Activation.start arg r.code) ys t) :
    Functions.preserves arg.heap t.1 ∧
    (∀ e, Tried machine t e → Segment.permission (Activation.review arg r.code) arg.heap t e) ∧
    ∀ j a, perform machine t.1 (machine.next t.2 j) = .inl a →
      (∃ vals, a = .returned vals) ∨ (∃ p why, a = .trapped p why) :=
  Segment.prefixSafe (child start) atChild

-- Witness the delivered object and all its subobjects before starting
-- execution of the caller again, with both sets of names still charged.
theorem handoff (start : Invoked f x xs q arg k key r)
    (atChild : Segment.Raw (Activation.review arg r.code) (Activation.start arg r.code) ys t)
    (done : perform machine t.1 (machine.next t.2 i) = .inl (.returned vs)) :
    Dispatch.outputs (Graph.head f.cat r) vs ∧
    ∃ sent, (Activation.review arg r.code).output t vs = some sent ∧
      Functions.ReturnFrame arg.heap (deliver sent) ∧
      Safety.correct labels (Activation.start arg r.code) t ys vs (deliver sent) ∧
      Resume.settle k sent ∧
      (∀ d ∈ k.pending, d ∈ Resume.charges k sent) ∧
      ∀ p ref, At sent.caller sent.results p ref →
        ∃ d ∈ Resume.charges k sent, d.generation = origin ref := by
  have ran := (Segment.reached (child start) atChild).1
  have shape := Dispatch.resultShape start.link.passed start.link.active
    ((alternatives start.link _).mp start.chosen) start.lookup ran done
  obtain ⟨out,hit,frame,paid,settle⟩ := Resume.resumed (verified start) ran done
  exact ⟨shape,out,hit,frame,paid,settle,fun _ mem => Resume.retained _ _ mem,
    fun _ _ atRef => Resume.imported k out paid.2.2 atRef⟩

theorem continuation (accepted : Resume.settle k c) :
    Segment.run (Resume.policy k) k.entry (Segment.leaf (Resume.policy k) k.entry)
      k.fuel (Resume.resume k c) (Resume.charges k c) := by
  rw [Segment.same]
  exact (Bool.and_eq_true_iff.mp accepted).2

theorem after (accepted : Resume.settle k c)
    (ran : Segment.Raw (Resume.policy k) (Resume.resume k c) ys t) :
    Functions.preserves k.entry t.1 ∧
    (∀ e, Tried machine t e → Segment.permission (Resume.policy k) k.entry t e) ∧
    ∀ j a, perform machine t.1 (machine.next t.2 j) = .inl a →
      (∃ vals, a = .returned vals) ∨ (∃ p why, a = .trapped p why) :=
  Segment.prefixSafe (continuation accepted) ran

theorem paid (accepted : Resume.settle k c)
    (ran : Segment.Raw (Resume.policy k) (Resume.resume k c) ys t)
    (done : perform machine t.1 (machine.next t.2 i) = .inl (.returned vs)) :
    ∃ out, (Resume.policy k).output t vs = some out ∧
      Functions.ReturnFrame k.entry (deliver out) ∧
      ∀ d ∈ Resume.charges k c,
        Spec.Custody.owed c.caller (ys.map Prod.fst) (Custody.escaping out) d.generation := by
  have recorded := (Segment.reached (continuation accepted) ran).1
  obtain ⟨out,hit,pay⟩ := Resume.remaining accepted recorded done
  obtain ⟨_,_,_,test⟩ := Review.activation (Bool.and_eq_true_iff.mp accepted).2 recorded
  obtain ⟨_,found,yes⟩ := Review.exit test done
  cases found.symm.trans hit
  exact ⟨out,hit,(ready yes).restored,pay⟩

end Practical.CheckedFn.Returning
