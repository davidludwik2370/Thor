import P3GeneralApplication

namespace Production.Standard.General.Application
set_option autoImplicit false
variable {α : Type}

theorem mapSlots {xs : List Nat} {f : Nat → Option α} {ys : List α}
    (ok : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ i : Nat, ys[i]? = xs[i]?.bind f := by
  induction xs generalizing ys with
  | nil =>
    simp at ok
    subst ys
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,next,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    obtain ⟨size,slots⟩ := ih next
    constructor
    · simp [size]
    · intro i
      cases i with
      | zero => simp [first]
      | succ i => exact slots i

-- Every value in a successful call has a unique declaration slot.
-- With omitted parameters, lookup includes exactly the filled positions.
theorem slotOrder {positions arity} {got : List (List α)} {extra result}
    (ok : reorder positions got arity extra = some result) :
    ∃ given, place positions got = some given ∧
      ((given ++ extra).map Prod.fst).Nodup ∧
      result.length = arity ∧ ∀ i, i < arity → result[i]? = (given ++ extra).lookup i := by
  unfold reorder at ok
  obtain ⟨given,placed,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,checked,done_⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard,failure] at checked
  obtain ⟨size,keys⟩ := mapSlots done_
  refine ⟨given,placed,?_,by simpa using size,?_⟩
  · simpa only [List.map_append] using checked.2
  · intro i lt
    rw [keys i,List.getElem?_range lt]
    rfl

end Production.Standard.General.Application
