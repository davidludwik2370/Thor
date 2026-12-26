import ExprIndex
import ExprSource

namespace Practical.Expr.Checks
open ThorIndex ThorSemantics ThorIndexSource ThorIndexDelivery ThorIndexBytes ThorIndexRoute ThorInput
set_option autoImplicit false

def st := (allocate 0 [2,7,13] {}).2
def view : View := ⟨⟨0,true⟩,1,2,false⟩
def mark (i : Nat) (s : World) := {s with trace := s.trace ++ [i]}
def base : Work View := fun s => .value view (mark 1 s)
def bound (n : Int) : Work Int := fun s => .value n (mark 2 s)
def altered := Target.helper ⟨base⟩ base (.scalar (bound (-1))) [.saveIndex,.saveBase,.load]

theorem trace :
    target (translate (.index base (.leaf (bound (-1))))) st =
      .value 13 (mark 2 (mark 1 st)) ∧
    target altered st = .value 13 (mark 1 (mark 2 st)) ∧
    (mark 2 (mark 1 st)).trace ≠ (mark 1 (mark 2 st)).trace ∧
    target (translate (.index base (.leaf (bound (-3))))) st =
      .abrupt .trap (mark 2 (mark 1 st)) ∧
    target (translate (.index base (.leaf (bound (-2))))) st =
      .value 7 (mark 2 (mark 1 st)) := by
  exact ⟨rfl,rfl,by decide +kernel,rfl,rfl⟩

theorem mismatch :
    let salt := "123456abcdef"
    let path := "f.thor"
    let file := word "f.odin"
    let d := packageFile file (layout (raw .left) (expected .left) salt path)
    accepts (raw .left) (packet .left) salt path file d ∧
    accepts (raw .left) (packet .left) salt path file {d with checked := false} = false ∧
    accepts (raw .left) (packet .left) salt path file {d with files := []} = false := by
  intro salt path file d
  have ok := (all_paths .left salt path file d (by unfold ImageInputs; exact ⟨rfl,rfl⟩)).mpr rfl
  exact ⟨ok,different ok (by intro eq; have e : true = false := congrArg ThorIndexDelivery.Delivery.checked eq; cases e),
    different ok (by intro eq; have e : [(_, _)] = [] := congrArg ThorIndexDelivery.Delivery.files eq; cases e)⟩

theorem recurrence :
    emit 3 5 [65,66] [] = copies [65,66] 5 ∧
    emit 2 5 [65,66] [] ≠ copies [65,66] 5 ∧
    emit 3 5 [65,66] [] ≠ emit 3 4 [65,66] [] ∧
    emit 4 0 [65] [] = [] ∧ emit 3 6 [] [] = [] ∧
    ThorValues.allowed true 16 2 8 = true ∧
    ThorValues.allowed true 16 2 9 = false ∧ ThorValues.allowed true 16 0 (-1) = false := by
  decide +kernel

end Practical.Expr.Checks
