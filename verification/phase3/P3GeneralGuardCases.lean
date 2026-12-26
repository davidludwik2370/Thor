import P3GeneralGuards

namespace Production.Standard.General.Source.Sequence.Fold.Guards.Tests
open PartC
set_option autoImplicit false
variable {α β : Type} {cfg : Settings} {c : Context}

-- Comma labels share a body. The first hit suppresses the later host
-- job even when that job would fail, diverge, or select another body.
theorem comma (d : Choice.Domain β) (q : Call cfg c) (next)
    (body other fallback : Steps α) :
    Guards.choose d (.known (d.bit true))
      [(.known (.condition true),body),(.ask q next,body),(.known (.condition true),other)]
      fallback = body := rfl

theorem range (cfg : Settings) (c : Context) (d : Choice.Domain β) (v : β)
    (le : d.test .le v v = true) (lt : d.test .lt v v = false)
    (early body fallback : Steps α) :
    Guards.choose (cfg := cfg) (c := c) d (.known v)
      [(.known (.range false v v),early),(.known (.range true v v),body)] fallback = body := by
  simp [Guards.choose,labels,plug,hit,Choice.between,le,lt]

theorem unreached (cfg : Settings) (c : Context) (d : Choice.Domain β)
    (p : Site) (body fallback : Steps α) :
    Guards.choose (cfg := cfg) (c := c) d (.known (d.bit true))
      [(condition p .yes,body),(condition p .maybe,fallback)] fallback = body ∧
    Guards.choose (cfg := cfg) (c := c) d (.known (d.bit true))
      [(condition p .no,body),(condition p .maybe,fallback),(condition p .yes,body)] fallback =
      .invalid ⟨"check","phase-switch",p,[]⟩ [] := ⟨rfl,rfl⟩

theorem miss (d : Choice.Domain β) (v x : β) (ne : d.test .eq v x = false)
    (p : Site) (cfg : Settings) (c : Context) (fallback : Steps α) :
    Guards.choose (cfg := cfg) (c := c) d (.known v)
      [(.known (.against .eq x),.invalid ⟨"check","phase-switch",p,[]⟩ [])] fallback =
      fallback := by
  simp [Guards.choose,labels,plug,hit,ne]

theorem beforeLabels (cfg : Settings) (c : Context) (d : Choice.Domain β)
    (why : Cause) (more : List Cause) (rows : List (Label cfg c α β)) (fallback : Steps α) :
    Guards.choose d (.invalid why more) rows fallback = .invalid why more := rfl

end Production.Standard.General.Source.Sequence.Fold.Guards.Tests

