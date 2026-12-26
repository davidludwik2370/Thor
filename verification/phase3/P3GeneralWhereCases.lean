import P3GeneralWhere
import P3GeneralConditionCases

namespace Production.Standard.General.Application.Conditions.Where.Tests
open PartC Callable Callable.Examples Control.Cases Functions.Cases Conditions.Tests
set_option autoImplicit false

-- Two occurrences may share a site. The second requires N to be even.
-- Its answer comes from this candidate's substitution, never its rank.
def exampleContext : Context where
  clauses d := if d == site 23 then some [site 41,site 41] else none
  operand e i loc := do
    guard (loc == site 41)
    if i == 0 then return .constantBool true
    guard (i == 1)
    let n ← fromKey e.instanceKey "N"
    return .constantBool (n % 2 == 0)

noncomputable def filtered (ctx : Context) : Option (List Candidate) := do
  let first ← instantiate ctx 0 (body 5) names [] rfl
  let second ← instantiate ctx 9 (body 4) names [] rfl
  collect [first,second]

theorem exactInstance :
    filtered exampleContext = some [candidate (proposal 4 9)] := rfl

theorem openCheck :
    filtered {exampleContext with clauses := fun _ => none} = none ∧
    filtered {exampleContext with operand := fun _ i _ => if i == 0 then none else some (.constantBool false)} = none ∧
    filtered {exampleContext with operand := fun _ i _ => if i == 0 then some (.constantBool true) else none} = none :=
  ⟨rfl,rfl,rfl⟩

theorem stop :
    filtered {exampleContext with operand := fun _ i _ => if i == 0 then some (.constantBool false) else none} = some [] ∧
    filtered {exampleContext with operand := fun _ _ _ => some .other} = some [] ∧
    filtered {exampleContext with clauses := fun _ => some [], operand := fun _ _ _ => none} =
      some [candidate (proposal 5 0),candidate (proposal 4 9)] :=
  ⟨rfl,rfl,rfl⟩

end Production.Standard.General.Application.Conditions.Where.Tests
