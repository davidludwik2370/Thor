import CallBinding
import P3GeneralSourceGraph

namespace Practical.Calls.SourceLink
open PartC Production.Standard.General
open Source.Raw
set_option autoImplicit false

variable {B : Type} {cat : Graph.Catalog B} {use : Graph.Use}

-- Check the independently enumerated targets against both tables.
-- The source linkage below applies only to assembled routine rows.
def covers (written : List Callee) (site : Graph.Use) :=
  Targets.verify site.active site.guarded site.env site.expr (fun k => written.contains k)

theorem source {s a cmd root ds} (built : Body.assembleAt s a cmd root = some ds)
    {caller} (row : caller ∈ ds) (seen : covers caller.calls use)
    (ready : Graph.checked cat use) (active : use.active) {j}
    (actual : Targets.Eval use.env use.expr (some j)) :
    represents s a (Body.bodies ds) j ∧
    ∃ child, Graph.find cat j = some child ∧ child.key = j ∧ child.family = use.family := by
  unfold covers at seen
  rw [active] at seen
  exact ⟨Body.edge built row (List.contains_iff_mem.mp (Targets.invoke seen actual)),
    Graph.selection ready active actual⟩

-- Generic instance selection uses the concrete source substitution,
-- independently of the stored graph and any recorded effect list.
theorem generic {s a u t g ps call}
    (selected : Types.execution s a u t g ps = some call)
    (ready : Graph.checked cat use) (active : use.active)
    (actual : Targets.Eval use.env use.expr (some call.head.key)) :
    ∃ child v, Graph.find cat call.head.key = some child ∧ child.family = use.family ∧
      child.key = call.head.key ∧ call.selection = some v ∧
      v.substitution = some child.key.2 := by
  obtain ⟨child,found,key,tag⟩ := Graph.selection ready active actual
  obtain ⟨_,_,v,_,_,spec,sub,_⟩ := Binding.substitution selected
  exact ⟨child,v,found,tag,key,spec,key.symm ▸ sub⟩

-- Capture is by value. A later write to the original name (slot zero)
-- cannot change either half of the saved callee key (slot one).
def snapshot (k : Callee) (replacement : Option Callee) : Targets.Expr Callee :=
  .bind (.literal (some k)) (.bind (.literal replacement) (.slot 1))

theorem frozen (k other) {v} : Targets.Eval [] (snapshot k other) v ↔ v = some k := by
  constructor
  · intro ev
    have ok : Targets.walk [] (snapshot k other) (fun w => decide (w = some k)) := by
      simp [snapshot,Targets.walk]
    exact of_decide_eq_true (Targets.every ev ok)
  · rintro rfl
    exact .save .value (.save .value (.read rfl))

end Practical.Calls.SourceLink
