import P3GeneralListBindingCases

/- Both outcomes of the real push body meet the new caller rule.
   The existence of a successful append needs an available grant.
   A false result uses an actual allocator refusal on a full list. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor.Tests
open PartC Control Contracts.Rows Transfer.Tests Lists.Tests
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def source (b : Bool) := do
  let p ← Packages.RowExample.atName "push"
  let [] ← Contracts.Rows.audit p | none
  let [d] := p.obligations | none
  let dst ← d.destination
  let [no,yes] ← exits p | none
  let x := if b then yes else no
  guard (d.clause.test == some (Contracts.Condition.mk "ok" true) && x.value == some b && d.active (outcome x) == b &&
    x.actions d.input.binder == [Contracts.Rows.Event.append dst.binder b])
  return (p,d,dst,x)

theorem fixture (b : Bool) :
    ∃ p d dst x, Packages.RowExample.atName "push" = some p ∧
      Contracts.Rows.Checked p x d ∧ d.destination = some dst ∧
      d.clause.test = some (Contracts.Condition.mk "ok" true) ∧ x.value = some b ∧ d.active (outcome x) = b ∧
      x.actions d.input.binder = [Contracts.Rows.Event.append dst.binder b] ∧
      prepare p d [] 4 [refArg,payload] = some ⟨start.1,here⟩ := by
  have ok : ((source b).bind fun (p,d,_,_) => prepare p d [] 4 [refArg,payload]) =
      some ⟨start.1,here⟩ := by cases b <;> decide +kernel
  obtain ⟨⟨p,d,dst,x⟩,found,call⟩ := Option.bind_eq_some_iff.mp ok
  unfold source at found
  obtain ⟨p',look,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨issues,clean,found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try contradiction
  split at found <;> try contradiction
  obtain ⟨dst',target,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨paths,ran,found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try contradiction
  obtain ⟨_,facts,found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  simp [guard,failure] at facts
  subst_vars
  refine ⟨_,_,_,_,look,⟨clean,(Descriptor.prepared call).2.1,_,ran,?_⟩,target,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2,call⟩
  split <;> simp

theorem actual (b : Bool) :
    ∃ k : State, read k.heap (put cells here k) here = some k ∧
      (if b then Accepted blank start.1 k else
        k.heap = blank.heap ∧ put cells here k = cells ∧ Authority.CanEnd k.heap start.1) := by
  obtain ⟨p,d,dst,x,_,checked,target,_,_,flag,events,call⟩ := fixture b
  have good : blank.valid := initial _
  obtain ⟨incoming,allow⟩ := Lists.Tests.prepared
  have steps : ∃ k, Sequence dst.binder start.1 blank (x.actions d.input.binder) k := by
    rw [events]
    cases b with
    | false =>
      exact ⟨blank,.next (r := none) ⟨allow.1,by simp⟩ (refused good rfl _) (.nil _)⟩
    | true =>
      obtain ⟨k,step,_⟩ := proceed good incoming allow (.inr rfl)
      exact ⟨k,.next allow step (.nil _)⟩
  obtain ⟨k,steps⟩ := steps
  have fact := (returned checked call target scope.1 good incoming steps).2
  rw [flag] at fact
  exact ⟨k,fact⟩

end Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor.Tests
