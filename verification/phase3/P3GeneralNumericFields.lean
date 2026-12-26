import P3GeneralTyped

namespace Production.Standard.General
open PartC Control Interpolation
set_option autoImplicit false

namespace Formatting

-- Static compatibility depends on the type and the specifier only.
-- Once they agree, every mathematical input has a conversion.
theorem convertAll (s : Spec) (n : Nat) (x : Numbers.Number) :
    (exact s n x).isSome = exactAllowed x.kind s := by
  by_cases ok : exactAllowed x.kind s
  · simp only [exact,exactField,ok,guard,↓reduceIte,pure]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    cases x <;> simp
    split <;> rfl
  · simp [exact,exactField,ok,guard,failure]

theorem rationalGeneral (s : Spec) (verb : s.verb = 'g' ∨ s.verb = 'G')
    (ok : exactAllowed .rational s) : s.precision.isSome := by
  rcases verb with h|h <;> simp [exactAllowed,h] at ok <;> exact ok

-- The exact string verb uses text padding even for negative operands.
theorem asString (x : Numbers.Number) (n : Nat) (s : Spec)
    (v : s.verb = 's') (g : s.flags.grouping = false) :
    exact s n x = some (ThorHelperText.layout
      {s.flags with numericZero := false, integerPrecision := false}
      n ⟨[],x.display.toList,[]⟩) := by
  cases x <;> simp [exact,exactField,exactAllowed,v,g,Numbers.Number.kind,guard]

end Formatting

namespace Resolved.Core.Text
theorem widthTrap (p q : Site) (s : Spec) (x w : Item) (i : Int)
    (value : widthValue w = some i) (bad : i < 0 ∨ 2^63 ≤ i) :
    withWidth p q s x w = trap q "width" := by
  have invalid : Formatting.width (2^63-1) i = none := by
    unfold Formatting.width
    split <;> first | rfl | omega
  simp [withWidth,value,invalid]

theorem widthEdges :
    widthValue (.nativeWord ⟨false,128⟩ (2^100)) = some (2^100) ∧
    Formatting.width (2^63-1) (2^100) = none ∧
    Formatting.width (2^63-1) (2^63-1) = some (2^63-1) ∧
    Formatting.width (2^63-1) (2^63) = none ∧
    Formatting.width (2^63-1) (-1) = none ∧
    widthValue (.big (.whole 7)) = none := by decide +kernel

theorem formed (k : Numbers.Kind) (w : Abi) (q : Site) (s : Spec) :
    primShape (.renderField q s) [.value (.big k),.value w] =
        some [.value (.base (.info .text))] ↔
      Formatting.exactAllowed k s ∧ canSize w := by
  -- Reduce just this operation. Unfolding the full shape table here
  -- scales with every unrelated primitive in the language.
  change (do
    guard (accepts (.big k) s && canSize w)
    pure [.value (.base (.info .text))] : Option Returns) = _ ↔ _
  simp [accepts,guard,failure]
  split <;> simp_all
end Resolved.Core.Text
end Production.Standard.General
