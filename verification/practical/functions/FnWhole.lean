import FnReturn

namespace Practical.CheckedFn.Whole
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Flow History Safety Practical.Cleanup Program Publication Practical.Calls Splice Returning
set_option autoImplicit false

-- Operational paths below contain neither a successful review nor
-- a legality premise. The handoff itself uses the entry heap and the
-- actual trace. Agreement with the review follows from determinacy.
abbrev Point := Config machine
def ends (q : Point) (vs : List Value) :=
  ∃ i, perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)

structure Into (f : Script) (x : Activation.Input) (arg : Activation.Input)
    (k : Resume.Caller) (r : Graph.Node Activation.Code) : Prop where
  ran : ∃ xs q vs key, reaches f x xs q ∧ ends q vs ∧
    Ledger.prepare x.heap xs q f.site = some (arg,k) ∧
    Targets.Eval f.use.env f.use.expr (some key) ∧ Graph.find f.cat key = some r

structure Back (f : Script) (x : Activation.Input) (k : Resume.Caller) (c : Proposal) : Prop where
  ran : ∃ arg r log q vs, Into f x arg k r ∧
    Segment.Raw (Activation.review arg r.code) (Activation.start arg r.code) log q ∧
    ends q vs ∧ (Activation.review arg r.code).output q vs = some c

inductive Visit (f : Script) (x : Activation.Input) : Point → Prop where
  | preparing {xs q} : reaches f x xs q → Visit f x q
  | executing {a k r xs q} : Into f x a k r →
      Segment.Raw (Activation.review a r.code) (Activation.start a r.code) xs q → Visit f x q
  | resuming {k c xs q} : Back f x k c →
      Segment.Raw (Resume.policy k) (Resume.resume k c) xs q → Visit f x q

variable {f : Script} {x arg : Activation.Input} {k : Resume.Caller}
    {r : Graph.Node Activation.Code} {c : Proposal} {q : Point}

theorem dispatching (ok : check f x) (seen : Into f x arg k r) :
    k.entry = x.heap ∧ Functions.preserves x.heap arg.heap ∧
      ∃ xs t targetKey, Invoked f x xs t arg k targetKey r := by
  obtain ⟨xs,t,_,key,ran,⟨_,done⟩,prepared,selected,hit⟩ := seen.ran
  obtain ⟨a,cont,bound⟩ := linked ok ran done
  cases bound.prepared.symm.trans prepared
  obtain ⟨heap,entry,_⟩ := Splice.exact bound
  exact ⟨entry,heap.symm ▸ (Splice.before ok ran).1,
    xs,t,key,bound,(alternatives bound _).mpr selected,hit⟩

theorem resuming (ok : check f x) (seen : Back f x k c) :
    k.entry = x.heap ∧ Resume.settle k c := by
  obtain ⟨_,_,_,_,_,into,ran,⟨_,done⟩,sent⟩ := seen.ran
  obtain ⟨entry,_,_,_,_,start⟩ := dispatching ok into
  obtain ⟨_,_,hit,_,_,settle,_⟩ := handoff start ran done
  cases hit.symm.trans sent
  exact ⟨entry,settle⟩

theorem frames {a b d} (prev : Functions.preserves a b) (later : Functions.preserves b d) :
    Functions.preserves a d := by
  refine ⟨Nat.le_trans prev.1 later.1,later.2.1.trans prev.2.1,?_⟩
  intro key earlier
  have kept := later.2.2 key (Nat.lt_of_lt_of_le earlier prev.1)
  have first := prev.2.2 key earlier
  exact ⟨kept.1.trans first.1,kept.2.trans first.2⟩

def safe (h : Heap) (q : Point) :=
  Functions.preserves h q.1 ∧
  (∀ e, Tried machine q e →
    (∀ op, e.access = some op → Vetting.legal q.1 op) ∧
    current (row labels.paths q e) ∧ Functions.privateStep h (row labels.paths q e)) ∧
  ∀ i a, perform machine q.1 (machine.next q.2 i) = .inl a →
    (∃ vs, a = .returned vs) ∨ (∃ p why, a = .trapped p why)

theorem checked (ok : check f x) (seen : Visit f x q) : safe x.heap q := by
  cases seen with
  | preparing ran => exact Segment.prefixSafe (Bool.and_eq_true_iff.mp ok).2 ran
  | executing into ran =>
    obtain ⟨_,prior,_,_,_,start⟩ := dispatching ok into
    obtain ⟨later,steps,exit⟩ := intermediate start ran
    refine ⟨frames prior later,?_,exit⟩
    intro e hit
    obtain ⟨legal,current,privateStep⟩ := steps e hit
    exact ⟨legal,current,fun effect w used => Nat.le_trans prior.1 (privateStep effect w used)⟩
  | resuming back ran =>
    obtain ⟨entry,settle⟩ := resuming ok back
    rw [← entry]
    exact after settle ran

theorem normal (ok : check f x) (back : Back f x k c) {xs vs}
    (ran : Segment.Raw (Resume.policy k) (Resume.resume k c) xs q)
    (done : ends q vs) :
    ∃ out, (Resume.policy k).output q vs = some out ∧
      Functions.ReturnFrame x.heap (deliver out) ∧
      ∀ d ∈ Resume.charges k c,
        Spec.Custody.owed c.caller (xs.map Prod.fst) (Custody.escaping out) d.generation := by
  obtain ⟨entry,settle⟩ := resuming ok back
  obtain ⟨_,finished⟩ := done
  simpa only [entry] using paid settle ran finished

end Practical.CheckedFn.Whole
