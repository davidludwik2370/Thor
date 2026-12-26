import P3GeneralHostScalar

namespace Production.Standard.General.Resolved.Core.Early
open PartC Control
set_option autoImplicit false

-- The result records exactly the elements delivered, in order. No
-- pointer to host storage or host side effect survives the boundary.
theorem materialized {ds e pureFn forced n items}
    (found : fixedResult ds e pureFn forced n = some items) :
    ∃ v, Observed (Flow.motion (host ds).machine) (start ds e)
        (.finite [] (.returned [v]) Literal.initial) ∧ v.references = [] ∧
      v.ty = "int-array" ∧ v.bits.length % 8 = 0 ∧ items = Fixed.unpack v.bits ∧
      v.bits.length = 8 * items.length := by
  unfold fixedResult at found
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨shape,_,next⟩ := Option.bind_eq_some_iff.mp next
  split at next
  · dsimp only at next
    split at next <;> try contradiction
    all_goals
      obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨v,done,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,tag,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp next
      cases eq
      have hit := witnessed done
      simp [guard,failure] at tag
      refine ⟨v,hit.1,hit.2,tag.1,tag.2,rfl,?_⟩
      simp only [Fixed.unpack,List.length_map,List.length_range]
      omega
  · contradiction

theorem finishConstant (p : Site) (items xs : List Item)
    (ok : Spread.combine none items = some xs) :
    materialize.finishRows p none items = values [.array xs] := by
  simp [materialize,ok]

end Production.Standard.General.Resolved.Core.Early
