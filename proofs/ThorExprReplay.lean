import ThorExprComposition

namespace ThorExprReplay
open ThorInput ThorEvaluation ThorExprScope ThorExprCapture

-- No trusted incoming list of operands, site locations or helpers.
def produce (src path salt : Bytes) : Option Bytes :=
  (derive false src).bind (ThorExprEmission.image src path salt)

def accepts (src dst path salt : Bytes) : Bool :=
  decide (produce src path salt = some dst)

def Certificate (src dst path salt : Bytes) : Prop :=
  ∃ ps, derive false src = some ps ∧ ThorExprEmission.image src path salt ps = some dst ∧
    CheckedChildren ps ∧
    (∀ p ∈ ps, ∀ e ∈ p.events, ∀ t ∈ operands e.op,
      (∀ i ∈ ThorExprNative.slots (free t),
        visible e.locals .int i = true ∨ visible e.locals .slice i = true) ∧
      ∀ m f missing,
        execute m f (decode missing id (ThorExprNative.compile id t)) = evaluate m f t ∧
        pointer m f (decode missing id (ThorExprNative.compile id t)) = destination m f t) ∧
    (let u := single (operations ps)
     ∀ m depth name, bodyOf ThorExprComposition.engine m [u] depth u name =
       bodyOf statement m [u] depth u name)

theorem checked {src dst path salt} (ok : accepts src dst path salt = true) :
    Certificate src dst path salt := by
  unfold accepts produce at ok
  obtain ⟨ps,parsed,bytes⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true ok)
  refine ⟨ps,parsed,bytes,file_children parsed,?_,fun m n name =>
    ThorExprComposition.bodies m _ n _ name⟩
  intro p hp e he t ht
  constructor
  · rw [ThorExprNative.loaded]
    exact fun _ hi => ThorExprScope.source parsed hp he ht hi
  · intro m f missing
    rw [ThorExprNative.exact,expression,pinning]
    exact ⟨rfl,rfl⟩

theorem only {src dst path salt}
    (h : Certificate src dst path salt) : produce src path salt = some dst := by
  obtain ⟨ps,parsed,bytes,_⟩ := h
  rw [produce,parsed]
  exact bytes

theorem unique {src path salt a b} (ha : Certificate src a path salt)
    (hb : Certificate src b path salt) : a = b :=
  Option.some.inj ((only ha).symm.trans (only hb))

theorem changed {src path salt a b} (ok : accepts src a path salt = true) (ne : b ≠ a) :
    accepts src b path salt = false := by
  exact Bool.eq_false_iff.mpr (fun h => ne (unique (checked h) (checked ok)))

end ThorExprReplay
