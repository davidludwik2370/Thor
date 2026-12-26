import ExprRepeat
import P3GeneralSpecExpressions

namespace Practical.Expr
open Production.Standard General General.Spec General.Spec.Calculus
set_option autoImplicit false

theorem bits (n : Nat) (s : Bytes) :
    emit (n.log2+1) n s [] = copies s n ∧
    (n < 2^128 → emit 128 n s [] = copies s n) := by
  refine ⟨?_,fun fit => ?_⟩
  · rw [emitted _ _ _ _ Nat.lt_log2_self,List.nil_append]
  · rw [emitted _ _ _ _ fit,List.nil_append]

theorem guard_size (s : Bytes) (n : Int) :
    Constants.repeatable ⟨s.map UInt8.toNat,none⟩ n =
      decide (0 ≤ n ∧ (s.length = 0 ∨ n.toNat ≤ Constants.limit/(max s.length 1))) := by
  rw [Constants.repeatable,← ThorValues.size_guard]
  by_cases empty : s.length = 0
  · simp [ThorValues.allowed,empty]
  · simp [ThorValues.allowed,show max s.length 1 = s.length by omega]

-- The same template supplies both source placements. Resolve the two
-- child roles before interpreting the operand bytes.
theorem operand_order {m c s} {i : Input} {x y a b text k out} (first : Bool)
    (tag : i.here.rule = .extension "expr-repeat") (groups : i.groups = constArgs [x,y])
    (route : pairAt m i x y a b "*" (.times first))
    (arg : knownText c s (if first then x else y) = some text)
    (count : knownInt c s (if first then y else x) = some k)
    (ok : Operators.repetition m.types text (Operators.fixedType (if first then b else a)) k = some out)
    (slots : Nat) (fits : k.toNat < 2^slots) :
    let actual : Operators.Text := ⟨emit slots k.toNat text.bytes [],text.ty⟩
    ExpressionAt m c s (.binary "*") i [x,y] [actual.supply]
      (join [] (fun _ => textTerm s actual) [clear]) := by
  obtain ⟨bytes,ty,_⟩ := delivery ok slots fits
  simp only [bytes,← ty]
  exact .repeatText x y first text out k tag groups route arg count ok

end Practical.Expr
