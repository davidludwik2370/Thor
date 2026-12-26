import GenCall
import FlowPack
import P3GeneralSpecContracts

namespace Practical.Generic
open PartC Production Production.Standard.General Spec
set_option autoImplicit false

-- Two consecutive publications, including nested components and remapped
-- addresses. Reordering or dropping an output cannot be hidden by a
-- witness about just the total number of returned allocations.
theorem owned_pack {entry outer inside middle caller xs ys zs os ps debts other}
    (a : Safety.Inventory inside xs ⟨middle,os,ys⟩)
    (b : Safety.Inventory middle ys ⟨caller,ps,zs⟩)
    (first : Pure.Valid entry inside middle debts os)
    (last : Pure.Valid outer middle caller other ps)
    (source : Safety.published inside middle os xs ys)
    (target : Safety.published middle caller ps ys zs) :
    xs.map (fun v => (v.ty,v.bits)) = zs.map (fun v => (v.ty,v.bits)) ∧
    (∀ path ref, Safety.At inside xs path ref → ∃ d ∈ os, ∃ e ∈ ps,
      d.original.base = ref ∧ d.published.base = e.original.base ∧
      d.published.owns middle.shared ∧ e.published.owns caller.shared ∧
      Safety.At caller zs path e.published.base) ∧
    (∀ path ref, Safety.At caller zs path ref → ∃ r, Safety.At inside xs path r) := by
  refine ⟨(Safety.equalBits source).trans (Safety.equalBits target),?_,?_⟩
  · intro path ref atSource
    obtain ⟨d,mem,eq,_,own,tr⟩ := Exits.survives a first atSource
    obtain ⟨e,used,same,_,out,seen⟩ := Exits.survives b last tr
    exact ⟨d,mem,e,used,eq,same.symm,own,out,seen⟩
  · intro path ref atTarget
    obtain ⟨_,_,_,mid⟩ := b.target _ _ atTarget
    obtain ⟨_,_,_,pre⟩ := a.target _ _ mid
    exact ⟨_,pre⟩

-- No demand at a borrowed leaf can take it or transfer into it.
open Source.Sequence.Fold Incoming Agreement Activation History Lifetime

theorem borrowed {c h api s store vs args}
    (call : Contract.beforeCall c h api s store vs args) :
    ∃ xs, Contract.unpack c store (h.inputs.map Ports.input) vs xs ∧
      ∀ d ∈ s.demands, ∃ x ∈ args, x.component = d.input ∧
      ∀ (y : Agreement.Argument), y ∈ args → ∀ (i : Nat) f v b,
        h.inputs[i]? = some f → f.binder = y.component.binder → xs[i]? = some v →
        v.backing b → b.path ∈ Agreement.parts y → v.grants b.relative ≠ none →
          (x = y → d.clause.kind = .read) ∧ d.destination ≠ some y.component := by
  obtain ⟨xs,ok,_,_,each⟩ := call
  refine ⟨xs,ok,?_⟩
  intro d mem
  obtain ⟨x,used,eq,_,writes,targets⟩ := each d mem
  refine ⟨x,used,eq,?_⟩
  intro y seen i f v b input binder get backed part loan
  constructor
  · rintro rfl
    exact Classical.byContradiction fun bad => loan (writes bad i f v input binder get b backed part)
  · exact fun same => loan (targets y seen same i f v input binder get b backed part)

end Practical.Generic

