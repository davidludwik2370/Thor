import P3GeneralServiceCall
import P3GeneralFoldOriginCases
import P3GeneralLibraryCases

namespace Production.Standard.General.Services.Library.Tests
open PartC Control Control.Cases Source.Sequence.Fold.Origin Source.Sequence.Fold.Origin.Tests
set_option autoImplicit false

-- Same original binding through an alias. Even a registered primitive
-- cannot replace a source body at this specialization.
theorem precedence (c : Packages.Context) (form : Source.Wiring.Form) :
    let env := dictionary (source c (.alias qualified))
    selects (fun _ => some form) env useAlias instanceKey (.inl instanceKey) ∧
    ¬selects (fun _ => some form) env useAlias instanceKey (.inr (.core .cloneText)) ∧
    selects (fun _ => none) env useAlias instanceKey (.inr (.core .cloneText)) := by
  intro env
  have bound : Denotes env.environment useAlias (.original decl) :=
    .follow (a := .original localName) (y := qualified) rfl rfl
      (.terminal (a := .original decl) rfl rfl)
  refine ⟨⟨_,sdk,bound,rfl,rfl,rfl⟩,?_,_,sdk,bound,rfl,rfl,rfl⟩
  intro h
  cases (intrinsic h).1

theorem foreignKey (v : Vocabulary Source.Sequence.Fold.Primitive) (name) (key) (form : Source.Wiring.Form) :
    target (fun _ => some form) v (.builtin name) key = none := rfl

def comparison (a b : W) :=
  ordering (fun x y => sequence (emit (x*10+y)) (values [if x < y then 1 else 0]))
    (fun vs => vs == [1]) a b (emit 1) (emit 2) (emit 3)

theorem direction :
    ok (comparison 2 3) [23,1] ∧ ok (comparison 3 2) [32,23,2] ∧
    ok (comparison 4 4) [44,44,3] ∧ ¬ok (comparison 4 4) [44,3] := by
  repeat' apply And.intro
  all_goals decide +kernel

end Production.Standard.General.Services.Library.Tests
