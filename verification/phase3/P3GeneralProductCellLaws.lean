import P3GeneralProductCells

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

variable {a : Address} {c : Catalogue} {s next writes : Cells} {k : Slot}

-- Replacement is pointwise. It cannot introduce a new slot and a
-- write to another leaf cannot undo an earlier update of this one.
theorem replaceAt (s writes : Cells) (k : Slot) :
    (replace s writes).lookup k = (s.lookup k).map (fun v => (writes.lookup k).getD v) := by
  induction s with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨key,value⟩ := pair
    change List.lookup k ((key,(writes.lookup key).getD value)::replace tail writes) = _
    rw [List.lookup_cons,List.lookup_cons]
    cases eq : k == key
    · exact ih
    · cases beq_iff_eq.mp eq
      rfl

theorem updated {vs obligations} (ok : a.write c vs s = some (next,obligations))
    (prepared : a.prepare c vs = some writes) :
    obligations = writes.filterMap Prod.snd ∧
    (∀ key, (next.lookup key).isSome = (s.lookup key).isSome) ∧
    (∀ key, writes.lookup key = none → next.lookup key = s.lookup key) ∧
    ∀ key v, writes.lookup key = some v → next.lookup key = some v := by
  obtain ⟨_,same,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [prepared] at same
  cases same
  obtain ⟨_,present,out⟩ := Option.bind_eq_some_iff.mp ok
  cases out
  refine ⟨rfl,?_,?_,?_⟩
  · intro key
    rw [replaceAt]
    simp
  · intro key missed
    rw [replaceAt,missed]
    simp
  · intro key v chosen
    have mem : (key,v) ∈ writes := by
      obtain ⟨l,r,shape,_⟩ := List.lookup_eq_some_iff.mp chosen
      rw [shape]
      simp
    have all : writes.all (fun row => (s.lookup row.1).isSome) := by
      simpa [guard,failure] using present
    obtain ⟨old,was⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ mem)
    rw [replaceAt,chosen,was]
    rfl

theorem boundLeaf {vs key col v keys} {i : Nat}
    (prepared : a.prepare c vs = some writes) (layoutAt : a.keys c = some keys)
    (decl : keys[i]? = some (key,col)) (valueAt : vs[i]? = some (some v)) :
    writes[i]? = some (key,some (rebind key (col.type == .protectedSlice) v)) := by
  obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp prepared
  rw [layoutAt] at same
  cases same
  obtain ⟨_,_,computed⟩ := Option.bind_eq_some_iff.mp rest
  have atIndex := (Origins.position computed).2 i
  rw [show (keys.zip vs)[i]? = some ((key,col),some v) from
    List.getElem?_zip_eq_some.mpr ⟨decl,valueAt⟩,Option.bind_some] at atIndex
  have lt := (List.getElem?_eq_some_iff.mp
    (show (keys.zip vs)[i]? = some ((key,col),some v) from
      List.getElem?_zip_eq_some.mpr ⟨decl,valueAt⟩)).choose
  rw [(Origins.position computed).1] at lt
  rw [List.getElem?_eq_getElem lt] at atIndex ⊢
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp atIndex
  exact out.symm

end Production.Standard.General.History.SourcePlace.Calls.Products
