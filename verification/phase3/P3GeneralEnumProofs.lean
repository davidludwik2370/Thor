import P3GeneralSurface

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

-- Exhaustiveness refers to declared codes, including aliases and gaps.
-- A label whose value is only available at runtime cannot prove coverage.
theorem enumEach {fields : EnumLayout.Fields} {labels : List EnumTest} :
    enumCovered fields labels = true ↔
    ∀ f ∈ fields, ∃ l ∈ labels, ∃ pat, l.pat = some pat ∧
      General.Choice.covers enumDomain f.2 pat = true := by
  simp [enumCovered,List.all_eq_true,List.any_eq_true,Option.any_eq_true]

-- Renaming, reordering or adding aliases leaves exhaustiveness intact.
theorem enumCodes {a b : EnumLayout.Fields} (labels : List EnumTest)
    (same : ∀ n, n ∈ a.map Prod.snd ↔ n ∈ b.map Prod.snd) :
    enumCovered a labels = true ↔ enumCovered b labels = true := by
  rw [enumEach, enumEach]
  constructor
  · intro checked f member
    obtain ⟨g,h,eq⟩ := List.mem_map.mp ((same f.2).mpr (List.mem_map_of_mem member))
    rw [←eq]
    exact checked g h
  · intro checked f member
    obtain ⟨g,h,eq⟩ := List.mem_map.mp ((same f.2).mp (List.mem_map_of_mem member))
    rw [←eq]
    exact checked g h

-- Changing either the semantic type or the stored descriptor prevents
-- the scalar projection from using that layout.
theorem projectedType {c : SourceTypes} {p : Site} {f : Calls.Field} {t : Abi} {root : Expr}
    (ok : fieldLocation c p f root =
      .primitive p (.slotField t) [.primitive p (.fieldPlace f) [root]]) :
    c.slots.lookup f.ty.name = some t ∧ InlineScalar.carrier t = some f.ty ∧
    ∀ locks, fieldValue c p f locks root =
      .primitive p (.readField t) [.primitive p (.field f (Records.readPart locks f == .protectedSlice)) [root]] := by
  unfold fieldLocation at ok
  cases h : InlineScalar.resolve c.slots f.ty with
  | none => simp [h] at ok
  | some v =>
    simp [h] at ok
    subst v
    obtain ⟨left,right⟩ := InlineScalar.agreement h
    exact ⟨left,right,by simp [fieldValue,h]⟩

end Production.Standard.General.Reference.Surface
