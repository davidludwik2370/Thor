import ThorFrontInfer

/- Lexical resolution for the body projection. Keep the caller's environment
   immutable. Local initializer results get keys from declaration offsets,
   not spellings, so flattening calls cannot make sibling bindings collide. -/
namespace ThorFrontScope
open ThorFrontInfer

structure Scope where
  outer : Params
  localNames : Params := []
  deriving Repr, DecidableEq

def visible (s : Scope) := s.localNames ++ s.outer
def enter (s : Scope) : Scope := ⟨visible s,[]⟩
def resolve (s : Scope) (key : String) := (visible s).lookup key
def declare (s : Scope) (name : String) (ty : Ty) : Option Scope := do
  guard ((s.localNames.lookup name).isNone)
  return {s with localNames := (name,ty)::s.localNames}

theorem inherited (s key) : resolve (enter s) key = resolve s key := by
  simp [resolve,enter,visible]

theorem shadows {s key ty inner} (ok : declare s key ty = some inner) :
    resolve inner key = some ty ∧ inner.outer = s.outer ∧
    s.localNames.lookup key = none := by
  simp [declare,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨free,rfl⟩ := ok
  refine ⟨by simp [resolve,visible],rfl,?_⟩
  simp
  intro a b mem eq
  exact free b (eq.symm ▸ mem)

theorem unrelated {s key ty inner other} (ok : declare s key ty = some inner)
    (diff : other ≠ key) : resolve inner other = resolve s other := by
  simp [declare,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rfl⟩ := ok
  simp [resolve,visible,List.lookup,beq_eq_false_iff_ne.mpr diff]

theorem duplicate {s key ty inner} (ok : declare s key ty = some inner) (again) :
    declare inner key again = none := by
  simp [declare,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rfl⟩ := ok
  simp [declare,guard,Alternative.failure]

theorem isolated (s : Scope) (key a b) :
    ∃ left right, declare (enter s) key a = some left ∧ declare (enter s) key b = some right ∧
      resolve left key = some a ∧ resolve right key = some b ∧
      left.outer.lookup key = resolve s key ∧ right.outer.lookup key = resolve s key := by
  exact ⟨⟨visible s,[(key,a)]⟩,⟨visible s,[(key,b)]⟩,by simp [declare,enter,resolve,visible,guard]⟩

end ThorFrontScope
