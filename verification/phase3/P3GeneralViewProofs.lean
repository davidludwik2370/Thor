import P3GeneralGeneric

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

-- A generated access tag always names an actual inferred slice port.
-- Neither explicit #mut nor a similarly named parameter is sufficient.
theorem taggedPort {h : Header} {locked x} (mem : x ∈ viewTags h locked) :
    ∃ f ∈ h.head.inputs, f.param.type = .base .slice ∧ f.param.permission = .inferred ∧
      f.name ∈ locked ∧ x = ("#ro." ++ f.name,⟨"[]int",[],[]⟩) := by
  obtain ⟨f,inside,hit⟩ := List.mem_filterMap.mp mem
  refine ⟨f,inside,?_⟩
  split at hit <;> simp_all [and_assoc]

theorem tagOrder (h : Header) {xs ys : List String}
    (same : ∀ n, n ∈ xs ↔ n ∈ ys) : viewTags h xs = viewTags h ys := by
  have tests : ∀ n, xs.contains n = ys.contains n := by
    intro n
    apply Bool.eq_iff_iff.mpr
    exact (List.contains_iff_mem.trans (same n)).trans List.contains_iff_mem.symm
  simp only [viewTags,tests]

theorem accessIdentity {h g : Header} {key : Callee} (made : h.viewInstance key = some g) :
    g.head.key = key ∧ g.head.key.1 = h.head.key.1 ∧
    g.head.inputs.map Linking.Formal.binder = h.head.inputs.map Linking.Formal.binder ∧
    g.head.inputs.map Linking.Formal.name = h.head.inputs.map Linking.Formal.name ∧
    (∃ protectedNames, key.2 = viewTags h protectedNames) ∧
    g.head.outputs.length = h.head.outputs.length := by
  unfold Header.viewInstance at made
  obtain ⟨_,ok,h'⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,same,hit⟩ := Option.bind_eq_some_iff.mp h'
  cases hit
  simp [guard,failure] at ok same
  refine ⟨rfl,?_,?_,?_,⟨_,same⟩,?_⟩
  · exact ok.2.2.2.1.symm
  · rw [List.map_map]
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_apply]
    split <;> rfl
  · rw [List.map_map]
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_apply]
    split <;> rfl
  · split
    · rfl
    · simp only [viewResults]
      split <;> simp

end Production.Standard.General.Reference.Surface
