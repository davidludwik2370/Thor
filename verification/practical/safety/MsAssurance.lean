import MsChain

namespace Practical.Memory.Assurance
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Stack Publication Practical.CheckedFn
variable {s : Stack.Source} {cert : Certificate} {key : Callee}
    {shape : Entry.Domain} {i : Entry.Instance} {xs : Safety.Trace} {out : Proposal}
    (family : Checked.Family s cert key shape) (initial : Fresh i.heap)
    (typed : shape i.data) (valid : Image.validate i.heap i.data)

include family initial typed valid

-- Includes the last attempted access of any finite prefix, whether or
-- not the containing activation ever returns to its caller.
theorem prefixSafe {q} (seen : Chain.Seen s (entry key (Entry.input i)) q) :
    (∀ n e, Target.step q n = .inr e →
      passes q.1 e.access ∧ History.current (row labels.paths q e) ∧ Functions.privateStep i.heap (row labels.paths q e)) ∧
    (∀ n status, Target.step q n = .inl status →
      (∃ vs, status = .returned vs) ∨ (∃ p why, status = .trapped p why)) ∧
    ∀ v, Image.Member i.data v → Image.usable q.1 v := by
  obtain ⟨ok,untouched⟩ := (Checked.safety family initial typed valid).1 _ (Chain.attempts.mp seen)
  refine ⟨?_,fun n status hit => ok.2.2 n status ((Target.one _ n).symm.trans hit),untouched⟩
  intro n e attempt
  have yes := ok.2.1 e ⟨n,(Target.one _ n).symm.trans attempt⟩
  exact ⟨passesIff.mpr yes.1,yes.2⟩

theorem exitSafe (returned : Chain.Run s (entry key (Entry.input i)) xs out) :
    Functions.ReturnFrame i.heap (deliver out) ∧ Debt.Settled [] xs out ∧
    (∀ v, Image.Member i.data v → Image.usable out.caller v) ∧
    ∀ r : Ref, i.heap.next ≤ r.generation → (∀ p, ¬ At out.caller out.results p r) →
      r ∉ out.caller.shared.objects.map Prod.fst ∧ r ∉ out.caller.shared.owners.map Prod.fst := by
  obtain ⟨frame,paid,held,survives⟩ :=
    (Checked.safety family initial typed valid).2 _ _ (Chain.results.mp returned)
  refine ⟨frame,paid,held,?_⟩
  intro r later absent
  apply not_or.mp
  intro present
  obtain ⟨p,visible⟩ := survives r later present
  exact absent p visible

open Staging.Publication

-- Reusing a staged value twice does not share a returned allocation,
-- even along different paths or if both allocators use the same slots.
theorem stagedTwice (returned : Chain.Run s (entry key (Entry.input i)) xs out)
    {root} (one : out.results = [root]) {h} (fresh : Fresh h) (left right : Nat → Nat) :
    ∃ cs k final x y,
      Serial.cells out.caller (deliver out).owners = some cs ∧
      Staged.restore h left ⟨root,cs⟩ = some (k,x) ∧
      Staged.restore k right ⟨root,cs⟩ = some (final,y) ∧ Fresh final ∧
      (∀ p a, At k [x] p a → ∃ w : Window, w.base = a ∧ w.owns k.shared ∧ h.next ≤ a.generation) ∧
      (∀ p q a b, At k [x] p a → At final [y] q b → ¬sameAllocation a b) := by
  have accepted := (Stack.summary family.closed (Chain.results.mp returned)
    (family.admitted i initial typed valid)).2
  obtain ⟨_,_,packed⟩ := Staged.packed accepted one
  obtain ⟨cs,k,_,x,got,ok,a⟩ := Staged.build packed left fresh
  obtain ⟨ds,final,_,y,got',ok',b⟩ := Staged.build packed right a.frame.2.1
  cases Option.some.inj (got'.symm.trans got)
  exact ⟨_,_,_,_,_,got,ok,ok',b.frame.2.1,fun _ _ => Staging.Publication.owner a,
    fun _ _ _ _ => repeatUse a b⟩

end Practical.Memory.Assurance
