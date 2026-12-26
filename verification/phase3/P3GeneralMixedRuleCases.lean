import P3GeneralMixedRule
import P3GeneralWiringCases
import P3GeneralRequestKeyCases

namespace Production.Standard.General.Source.Mixed.Tests
open PartC Control.Cases Source.Cases Wiring.Tests Requests.Tests
set_option autoImplicit false

def useBounds (file : Dialect.Source) (k : Dialect.Subject) : Occurrence :=
  ⟨site 2,file,.bounds k,[],[]⟩

theorem dialects :
    route build (useBounds .thor .sequence) = some (.subscript .sequence .relative) ∧
    route vet (useBounds .migrated .bytes) = some (.subscript .bytes .native) ∧
    route Requests.Tests.run (useBounds .odin .sequence) = some (.subscript .sequence .native) ∧
    route {Requests.Tests.run with options := [⟨"--odin-compatible",none⟩]}
      (useBounds .thor .bytes) = some (.subscript .bytes .native) ∧
    route build (useBounds .thor .enumerated) = some (.subscript .enumerated .inherited) ∧
    route build (useBounds .thor .mapKey) = some (.subscript .mapKey .inherited) ∧
    route build (useBounds .thor .pointer) = some (.subscript .pointer .inherited) := by decide

theorem noShortcut :
    route build {form with source := .odin} = none ∧
    route build {form with rule := .extension "phase-cache"} = none ∧
    route build {form with rule := .extension "emit-policy"} = none ∧
    route build {form with rule := .extension "vet-verdict"} = none ∧
    route build {form with rule := .extension "index-view"} = none ∧
    route build {form with rule := .extension "index-sequence"} = none ∧
    route build {form with rule := .extension "missing"} = none := by decide

-- A Thor parent with two Odin operations at the same lexical location
-- under different substitutions. The right arm is never executed.
def pieces (second : Bool) : Basis W
  | .extension "expr-ternary",_ => some ⟨[scalar,scalar],scalar,decision⟩
  | .inherited .operation,o =>
    if o.instances = (literal 4).instances then some ⟨[],scalar,leaf 4⟩
    else if second && o.instances == (literal 5).instances then some ⟨[],scalar,leaf 5⟩ else none
  | _,_ => none

theorem selectedPaths :
    positioned Wiring.Tests.selection = true := by
  simp [positioned,position,branches,Wiring.Tests.selection,Wiring.Tests.input,literal,form,List.range_succ]

variable {active : List Frontend.Unit}

theorem retained (parent : FileRules.atSite active form.atSource = some .thor)
    (child : FileRules.atSite active (literal 4).atSource = some .thor) :
    Formed active build (pieces true) selection body := by
  have at4 : FileRules.atSite active (literal 4).atSource = some (literal 4).source := child
  have at5 : FileRules.atSite active (literal 5).atSource = some (literal 5).source := child
  have at0 : FileRules.atSite active form.atSource = some form.source := parent
  refine ⟨selectedPaths,?_⟩
  apply NameRules.CheckedForm.node [(input 4, .apply (literal 4) (leaf 4) []),
    (input 5, .apply (literal 5) (leaf 5) [])]
  · exact ⟨⟨[scalar,scalar],scalar,decision⟩,rfl,rfl,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
  · refine ⟨rfl,decision,?_,fun _ _ => Iff.rfl,fun _ => rfl⟩
    simp only [dictionary,FileRules.restrict,at0,ite_true]
    rfl
  · exact ⟨rfl,rfl⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl|next
  · refine .node [] ⟨⟨[],scalar,leaf 4⟩,rfl,rfl,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
      ⟨rfl,leaf 4,?_,fun _ _ => Iff.rfl,fun _ => rfl⟩ ⟨rfl,rfl⟩ (by simp)
    simp only [dictionary,FileRules.restrict,at4,ite_true]
    rfl
  · obtain rfl := List.mem_singleton.mp next
    refine .node [] ⟨⟨[],scalar,leaf 5⟩,rfl,rfl,rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
      ⟨rfl,leaf 5,?_,fun _ _ => Iff.rfl,fun _ => rfl⟩ ⟨rfl,rfl⟩ (by simp)
    simp only [dictionary,FileRules.restrict,at5,ite_true]
    rfl

theorem skipped : ¬ Formed active Requests.Tests.run (pieces false) selection body := by
  intro ok
  obtain ⟨_,k,d,owner,_,hit⟩ := each ok cold
  change some (Owner.inherited .operation) = some k at owner
  cases owner
  have bad : none = some d := hit
  cases bad

theorem wrongPermission :
    ¬ Formed active vet (pieces true)
      (.atUse (literal 4) [] [(num,.place true true)] []) (.apply (literal 4) (leaf 4) []) := by
  intro ok
  obtain ⟨d,hit,_,changed,_⟩ := exactPacks ok
  have only : some (Local.mk [] scalar (leaf 4)) = some d := hit
  cases only
  cases changed

end Production.Standard.General.Source.Mixed.Tests
