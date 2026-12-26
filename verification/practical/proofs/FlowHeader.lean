import FlowPack
import P3FinalHeaders

namespace Practical.Exits.Header
open PartC Production.Standard Production.Standard.General General.Spec General.Spec.Calculus
open General.Source.Raw.Types Final.Signatures Final.Scopes Final.Written
set_option autoImplicit false

-- Keep shadowing, erase the actual argument. This property would fail
-- if we read a specialization to decide how the generic body returns.
theorem before_substitution (r : Reader) (outs : List SlotText) (a b : Prefix)
    (same : a.map Bound.entry = b.map Bound.entry) :
    unresolvedAtDeclaration r a outs = unresolvedAtDeclaration r b outs := by
  have erase : ∀ xs : Prefix, xs.map (fun x => {x with meaning := Part.predicate}) =
      (xs.map Bound.entry).map (fun e => Bound.mk e Part.predicate) := by
    intro xs
    simp [List.map_map,Function.comp_def]
  unfold unresolvedAtDeclaration
  rw [erase a,erase b,same]

theorem from_header {s m d} (active : activeHeader s m d) :
    ∃ v h original types supplied scope,
      atSource s m v ∧ v.enters d ∧ read v = some h ∧
      typed s m h original types supplied scope ∧
      ∀ other : Prefix, other.map Bound.entry = scope.map Bound.entry →
        d.unresolvedResults = unresolvedAtDeclaration (reader s m h) other h.outs := by
  obtain ⟨v,h,orig,ty,args,scope,src,ins,raw,_,formed,fixed,_⟩ := active
  exact ⟨v,h,orig,ty,args,scope,src,ins,raw,formed,
    fun _ eq => fixed.trans (before_substitution _ _ _ _ eq.symm)⟩

end Practical.Exits.Header
