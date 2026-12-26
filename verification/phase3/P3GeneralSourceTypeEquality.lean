import P3GeneralWiring

namespace Production.Standard.General
set_option autoImplicit false

-- Structural type identity includes permissions, call conventions,
-- origin keys and substitutions. There is no spelling-based fallback.
namespace Ground

private def conjunction {p q : Prop} (l : Decidable p) (r : Decidable q) : Decidable (p ∧ q) := by
  letI := l; letI := r; infer_instance

mutual
  def same : DecidableEq Ground := by
    intro left right
    cases left <;> cases right <;> try exact isFalse (by intro e; contradiction)
    · rw [native.injEq]; infer_instance
    · rw [declared.injEq]; infer_instance
    · rw [fixed.injEq]; exact conjunction inferInstance (same _ _)
    · rw [slice.injEq]; exact same _ _
    · rw [dynamic.injEq]; exact same _ _
    · rw [map.injEq]; exact conjunction (same _ _) (same _ _)
    · rw [set.injEq]; exact same _ _
    · rw [pointer.injEq]; exact conjunction inferInstance (same _ _)
    · rw [aggregate.injEq]; exact conjunction inferInstance (fields _ _)
    · rw [callable.injEq]
      exact conjunction inferInstance (conjunction inferInstance (conjunction (params _ _) (results _ _)))

  private def fields : DecidableEq (List (String × Ground))
    | [],[] => isTrue rfl
    | (a,x)::xs,(b,y)::ys => by
      rw [List.cons.injEq,Prod.mk.injEq]
      exact conjunction (conjunction inferInstance (same x y)) (fields xs ys)
    | [],_::_ | _::_,[] => isFalse (by intro h; contradiction)

  private def params : DecidableEq (List (Parameter Ground))
    | [],[] => isTrue rfl
    | ⟨x,a,b,_⟩::xs,⟨y,c,d,_⟩::ys => by
      rw [List.cons.injEq,Parameter.mk.injEq]
      exact conjunction (conjunction (same x y) inferInstance) (params xs ys)
    | [],_::_ | _::_,[] => isFalse (by intro h; contradiction)

  private def results : DecidableEq (List Ground)
    | [],[] => isTrue rfl
    | x::xs,y::ys => by rw [List.cons.injEq]; exact conjunction (same x y) (results xs ys)
    | [],_::_ | _::_,[] => isFalse (by intro h; contradiction)
end

end Ground

instance : DecidableEq Ground := Ground.same
deriving instance DecidableEq for Source.Wiring.Role

end Production.Standard.General
