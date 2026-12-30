import CallDispatch
import StorageViews
import CleanupValues
import P3GeneralAllocationProofs

namespace Practical.Calls.Rules
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Lifetime History Safety Flow Practical.Cleanup Program
set_option autoImplicit false

-- Match direct edges of the extracted effect graph against the actual
-- alternatives, including generated helpers. Resolve keys before pruning.
abbrev Effects := Resolved.Core.Allocation.Graph
def listed (g : Effects) (caller : Callee) (u : Graph.Use) :=
  Targets.verify u.active u.guarded u.env u.expr fun j =>
    (Resolved.Core.Allocation.effects g caller).any fun op => op.action == .target j

inductive CallsTo (g : Effects) (root : Callee) : Callee → Prop where
  | rootKey : CallsTo g root root
  | child {k j u} : CallsTo g root k → listed g k u → u.active →
    Targets.Eval u.env u.expr (some j) → CallsTo g root j

theorem uncharged {g : Effects} {roots k root}
    (valid : Resolved.Core.Allocation.check g roots)
    (start : root ∈ roots) (path : CallsTo g root k) :
    (g.lookup k).isSome ∧ Policy.noAllocation (Resolved.Core.Allocation.effects g) k := by
  suffices no : Policy.noAllocation (Resolved.Core.Allocation.effects g) k from
    ⟨Resolved.Core.Allocation.defined no,no⟩
  induction path with
  | rootKey => exact Resolved.Core.Allocation.sound valid start
  | child _ link active actual ih =>
    unfold listed at link
    rw [active] at link
    have recorded := Targets.invoke link actual
    obtain ⟨op,member,chosen⟩ := List.any_eq_true.mp recorded
    exact Policy.callee ih member (beq_iff_eq.mp chosen)

-- Validity at entry for a nested slice comes from the original owner,
-- even when a reborrow crosses more than one activation.
theorem borrowed {a b} (chain : Own.Source.Forward a b) {h}
    (current : a.current h) (present : a.allocation.present h.shared) :
    b.descends a.localSlot ∧ b.current h ∧ b.allocation.present h.shared ∧ ¬b.release h := by
  obtain ⟨ancestor,epoch,i,shape⟩ := Practical.Storage.Views.flatten chain
  obtain ⟨same,no,_,_,fits⟩ := cannotAmplify shape
  have key : origin b.allocation.base = origin a.allocation.base := by simp [origin,same.1,same.2]
  obtain ⟨v,lookup,len⟩ := present
  refine ⟨ancestor,?_,⟨v,by rw [key]; exact lookup,Nat.le_trans fits len⟩,?_⟩
  · unfold AccessPath.current
    rw [key,epoch]
    exact current
  · exact fun release => viewNotOwner shape _ release.2.1

-- An allocating formatting helper has to deliver the actual bytes,
-- while its caller keeps the ticket of the published generation.
theorem formatted {x f k ban log last i vs} (ok : Resume.verify x f k ban)
    (ran : Safety.Recorded labels (Activation.start x f) log last)
    (done : perform machine last.1 (machine.next last.2 i) = .inl (.returned vs))
    {c} (sent : (Activation.review x f).output last vs = some c)
    {l} (mem : l ∈ c.links) {data}
    (bytes : Formatting.Delivery.owned last.1 data (some l.sent.original)) :
    Formatting.Delivery.published x.heap c.caller data (some l.sent.published) ∧
    Resume.settle k c := by
  obtain ⟨_,chosen,_,_,settle⟩ := Resume.resumed ok ran done
  cases chosen.symm.trans sent
  obtain ⟨_,_,_,seen⟩ := Review.activation (Activation.checked (Bool.and_eq_true_iff.mp ok).1) ran
  obtain ⟨_,found,proof⟩ := Review.exit seen done
  cases found.symm.trans sent
  exact ⟨Values.bytes proof mem bytes,settle⟩

end Practical.Calls.Rules
