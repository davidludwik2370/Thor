import P3GeneralConditions
import P3GeneralCallableCases

namespace Production.Standard.General.Application.Conditions.Tests
open PartC Callable Callable.Examples Control.Cases Functions.Cases
set_option autoImplicit false

def names : Lexical Ground :=
  [[("T",.native "int"),("Alias",.native "int")],
   [("T",.declared (key 3)),("New",.declared (key 9))]]
def env : Env := ⟨names,[.procedure atEnd.declared],instanceKey 4⟩

theorem sameAlias :
    test env (.member (.name "T") [.name "Alias",.name "Alias"]) = some true ∧
    test env (.member (.name "T") [.name "New"]) = some false ∧
    test env (.negate (.member (.name "T") [])) = some true := by
  refine ⟨?_,?_,?_⟩
  · exact (exactType (.native "int") [.native "int",.native "int"] true).mpr (by simp)
  · exact (exactType (.native "int") [.declared (key 9)] false).mpr (by simp)
  · change (contains (.typeId (.native "int")) []).map (!·) = _
    rw [(show contains (.typeId (.native "int")) [] = some false from
      (exactType _ [] false).mpr (by simp))]
    rfl

theorem queryAfterChange :
    test env (.member (.typeExpr (.resultOf 0 [])) [.typeExpr (.literal Application.Tests.recordType)]) =
      some true :=
  (exactType Application.Tests.recordType [Application.Tests.recordType] true).mpr (by simp)

theorem malformed :
    test env (.member (.name "T") [.name "T",.integer 0]) = none ∧
    test env (.member (.name "T") [.name "Missing"]) = none ∧
    test env (.member (.typeExpr (.parameter 1)) []) = none ∧
    fromKey (site 23,[("N",Pilot.encode 4),("N",Pilot.encode 5)]) "N" = none ∧
    fromKey (site 23,[("N",⟨"int",[4],[]⟩)]) "N" = none :=
  ⟨mixed (a := .typeId (.native "int")) (xs := [.typeId (.native "int"),.number 0])
    (b := .number 0) (by simp) rfl,rfl,rfl,rfl,rfl⟩

def proposal (n rank : Nat) : Proposal :=
  ⟨rank,body n,names,[],rfl,.both (.member (.parameter "N") [.integer 4])
    (.negate (.member (.name "T") [.name "New"]))⟩

theorem four : allowed (proposal 4 9) = some true := by
  change (do
    let a ← contains (.number 4) [.number 4]
    let b ← (contains (.typeId (.native "int")) [.typeId (.declared (key 9))]).map (!·)
    return and a b) = _
  classical
  simp [contains,compatible]

theorem five : allowed (proposal 5 0) = some false := by
  change (do
    let a ← contains (.number 5) [.number 4]
    let b ← (contains (.typeId (.native "int")) [.typeId (.declared (key 9))]).map (!·)
    return and a b) = _
  classical
  simp [contains,compatible]

-- Better nominal rank cannot rescue a rejected specialization.
theorem ranked :
    select table [proposal 5 0,proposal 4 9] = some ⟨body 4,some (instanceKey 4)⟩ ∧
    select table [proposal 4 9,proposal 5 0] = some ⟨body 4,some (instanceKey 4)⟩ := by
  simp only [select,collect,four,five]
  have chosen : choose table [candidate (proposal 4 9)] = some ⟨body 4,some (instanceKey 4)⟩ :=
    exactly.mpr ⟨body 4,rfl,rfl,rfl⟩
  exact ⟨chosen,chosen⟩

theorem cannotDrop :
    select table [proposal 4 9,{proposal 5 0 with requirement := .member (.parameter "Missing") []}] = none := by
  unfold select
  rw [blocked (p := {proposal 5 0 with requirement := .member (.parameter "Missing") []})
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl]
  rfl

-- A table keyed correctly but carrying different result names is
-- inconsistent even when it describes the same calling convention.
def renamed : Header := {body 4 with outputs := atStart.declared.outputs}

theorem inconsistent :
    renamed.key = (body 4).key ∧ renamed.signature = (body 4).signature ∧
    choose (fun _ => some renamed) [optionAt 4 7] = none := by
  refine ⟨rfl,rfl,?_⟩
  cases found : choose (fun _ => some renamed) [optionAt 4 7] with
  | none => rfl
  | some c =>
    obtain ⟨h,got,same,_⟩ := exactly.mp found
    have selected : some (body 4) = some h := got
    cases selected
    have diff := congrArg (fun x => x.outputs.map Result.binder)
      (show renamed = body 4 from Option.some.inj same)
    contradiction

end Production.Standard.General.Application.Conditions.Tests

