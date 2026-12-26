import P3GeneralSourceAccess
import P3GeneralSourceCursorCases
import P3GeneralSourceEquationCases

namespace Production.Standard.General.Source.Equations.Tests
open Control.Cases Source.Cases Wiring.Tests Requests.Tests Mixed.Tests
set_option autoImplicit false

-- Derive a fresh operation dictionary for the mixed tree. Neither
-- sibling can replace the other even though they share a byte span.
theorem independent {active}
    (parent : FileRules.atSite active form.atSource = some .thor)
    (child : FileRules.atSite active (literal 4).atSource = some .thor) :
    ∃ tree, Specified active build (source (some 5))
      (derive (source (some 5)) selection) selection tree ∧
      evaluate tree = evaluate body := by
  have first := formedExample parent child
  obtain ⟨atRoot,done⟩ := exactDomain.mp ⟨_,_,first⟩
  obtain ⟨tree,ok⟩ := assemble atRoot done
  exact ⟨tree,ok,replace ok first⟩

theorem noOmission (active) :
    ¬Covered active build (source none) selection := by
  intro h
  obtain ⟨term,computed,_⟩ := determined selectedPaths h
  rw [(unselected (active := active)).1] at computed
  contradiction

-- A rule matching the example's actual terms but unable to handle a
-- substitution is not adequate. Equality of one evaluation is too weak.
def sampleOnly : Rule W := fun k o ins out args =>
  match k,args with
  | .extension "expr-ternary",[.finish _,_] => none
  | _,_ => source (some 5) k o ins out args

private theorem rootDefined {files cmd} {r : Rule W} {o ins out cs k}
    (h : Covered files cmd r (.atUse o ins out cs)) (eq : Mixed.route cmd o = some k) :
    Defined r k o ins out := by
  cases h with
  | node _ _ _ owner defined _ =>
    cases Option.some.inj (owner.symm.trans eq)
    exact defined

theorem noSample (active) :
    sampleOnly (.extension "expr-ternary") form [scalar,scalar] scalar [mark 4,mark 5] =
      source (some 5) (.extension "expr-ternary") form [scalar,scalar] scalar [mark 4,mark 5] ∧
    ¬Covered active build sampleOnly selection := by
  refine ⟨rfl,fun h => ?_⟩
  have typed := rootDefined (k := .extension "expr-ternary") h rfl
  have miss := typed [Control.values [4],mark 5] rfl
  cases miss

end Production.Standard.General.Source.Equations.Tests

namespace Production.Standard.General.Source.Raw.Tests
set_option autoImplicit false

def first (atByte : Nat) : NameRules.Cell :=
  ⟨(("/p/s.thor",atByte,atByte+1),[]),.native "int",true,true⟩

def selectKey (pos : List Nat) (cells : List NameRules.Cell) :=
  (sample.bind fun s => access s ordinary cells "/p/s.thor" pos []).map (·.cell.key.1.2.1)

#guard selectKey [1,1,1,0,2] [first 54,first 13] == some 13
#guard selectKey [1,1,1,3,1] [first 13,first 54] == some 54
#guard (selectKey [1,1,1,3,1] [first 13]).isNone

end Production.Standard.General.Source.Raw.Tests
