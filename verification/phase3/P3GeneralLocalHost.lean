import P3GeneralSurface
import P3GeneralMaterialized

namespace Production.Standard.General.Resolved.Core.Early
open PartC Control
set_option autoImplicit false

-- A host result used on the target has a finite, effect-free witness
-- under the closed environment. Bytes with a pointer cannot cross.
theorem evaluation {ds e pureFn forced n value}
    (hit : evaluate ds e pureFn forced n = some value) :
    ∃ ty v, resultType ds e = some ty ∧ restore ty v = some value ∧
      Observed (Flow.motion (host ds).machine) (start ds e)
        (.finite [] (.returned [v]) Literal.initial) ∧ v.references = [] := by
  unfold evaluate at hit
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ty,typed,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp next
  exact ⟨ty,v,typed,rest,witnessed h⟩

-- Canonical sign, denominator and complete byte sequence, not just a
-- parseable prefix. An accepted number is independent of its host slot.
theorem canonical {k v y} (ok : recover k v = some y) :
    ∃ x, y = .big x ∧ x.kind = k ∧ v = image x ∧ v.references = [] := by
  unfold recover at ok
  obtain ⟨_,typed,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,same,ret⟩ := Option.bind_eq_some_iff.mp next
  cases ret
  simp [guard,failure] at same typed
  refine ⟨x,rfl,?_,same.symm,typed.2⟩
  have h := typed.1
  rw [← same] at h
  change x.kind.name = k.name at h
  cases x <;> cases k
  · rfl
  · exact False.elim ((by decide : "Integer" ≠ "Rational") h)
  · exact False.elim ((by decide : "Rational" ≠ "Integer") h)
  · rfl

theorem unique {k v w y} (a : recover k v = some y) (b : recover k w = some y) :
    v = w := by
  obtain ⟨u,rfl,_,rfl,_⟩ := canonical a
  obtain ⟨x,same,_,rfl,_⟩ := canonical b
  cases same
  rfl

theorem invalidImages :
    recover .integer (image (.fraction 5)) = none ∧
    recover .integer ⟨"Integer",[48,49],[]⟩ = none ∧
    recover .integer ⟨"Integer",[49],[(0,⟨0,0,0⟩)]⟩ = none ∧
    recover .rational ⟨"Rational",[50,47,52],[]⟩ = none ∧
    recover .rational ⟨"Rational",[49,47,48],[]⟩ = none ∧
    (recover .rational (image (.fraction (-5/3)))).any (fun item => match item with
      | .big n => n == .fraction (-5/3)
      | _ => false) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  decide +kernel

end Production.Standard.General.Resolved.Core.Early

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core Control
set_option autoImplicit false

-- Discharge after following the actual call edges. This requires an
-- independent execution of the closed argument expression, including
-- the chosen body. There is no dynamic fallback at a mandatory site.
theorem localWitness {hs n e value} (scalar : Early.bare e = false)
    (ok : stageCall n hs e = some value) :
    ∃ left ds pureFn ty v, n = left + 1 ∧
      hostGraph hs (stageCall left) e = some (ds,pureFn) ∧
      Early.resultType ds e = some ty ∧ Early.restore ty v = some value ∧
      Observed (Flow.motion (Early.host ds).machine) (Early.start ds e)
        (.finite [] (.returned [v]) Literal.initial) ∧ v.references = [] := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [stageCall] at ok
    obtain ⟨⟨ds,pureFn⟩,found,run⟩ := Option.bind_eq_some_iff.mp ok
    simp only [scalar,Bool.false_eq_true,ite_false] at run
    obtain ⟨ty,v,proof⟩ := Early.evaluation run
    exact ⟨n,ds,pureFn,ty,v,rfl,found,proof⟩

-- A direct collection is the other staging case. The host result
-- determines the extent, including when every visit is filtered out.
theorem localCollection {hs n e value} (collection : Early.bare e)
    (ok : stageCall n hs e = some value) :
    ∃ left ds pureFn xs v, n = left + 1 ∧
      hostGraph hs (stageCall left) e = some (ds,pureFn) ∧
      value = .array xs ∧ xs = Fixed.unpack v.bits ∧ v.bits.length = 8 * xs.length ∧
      Observed (Flow.motion (Early.host ds).machine) (Early.start ds e)
        (.finite [] (.returned [v]) Literal.initial) ∧ v.references = [] := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [stageCall] at ok
    obtain ⟨⟨ds,pureFn⟩,found,run⟩ := Option.bind_eq_some_iff.mp ok
    simp only [collection,ite_true] at run
    obtain ⟨xs,done,out⟩ := Option.bind_eq_some_iff.mp run
    cases out
    obtain ⟨v,proof,refs,_,_,bytes,size⟩ := Early.materialized done
    exact ⟨n,ds,pureFn,xs,v,rfl,found,rfl,bytes,size,proof,refs⟩

theorem discardHidden (xs : Locals) :
    ∀ x ∈ visibleIterations xs, x.1 ≠ "_" := by
  intro x ok
  simpa using (List.mem_filter.mp ok).2

end Production.Standard.General.Reference.Surface
