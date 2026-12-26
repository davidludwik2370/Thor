import P3GeneralRowBindingCall

namespace Production.Standard.General.Resolved.Core.Transfer.Binding
open PartC Control Contracts.Rows
set_option autoImplicit false

theorem atEntry {s : Transfer.Slot} {h old} :
    s.contents h = some old ↔
      s.part.size = 16 ∧ s.epoch = h.shared.owners.lookup (Production.origin s.part.base) ∧
      h.shared.objects.lookup (Production.origin s.part.base) = some old ∧
      s.part.base.offset + 16 ≤ old.bits.length := by
  have same : s = freeze h s.part ↔
      s.epoch = h.shared.owners.lookup (Production.origin s.part.base) := by
    cases s
    simp [freeze]
  simp [Transfer.Slot.contents,readable,guard,failure,Option.bind_eq_some_iff,same,and_assoc]
  intro size
  rw [size]
  simp
  intro _
  constructor
  · rintro ⟨_,_,got,bound,rfl,_⟩
    exact ⟨got,bound⟩
  · rintro ⟨got,bound⟩
    exact ⟨_,old,got,bound,rfl,rfl⟩

theorem ticketAway {x y : Ref} (different : x ≠ y) (h t) :
    (Flow.reissue h y t).shared.owners.lookup x = h.shared.owners.lookup x := by
  have keep (xs : List (Ref × Nat)) :
      (xs.filter (·.1 != y)).lookup x = xs.lookup x := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      obtain ⟨key,v⟩ := a
      by_cases e : key = y
      · subst key
        simp [List.lookup,beq_eq_false_iff_ne.mpr different,ih]
      · rw [List.filter_cons_of_pos (by simp [e])]
        simp only [List.lookup,ih]
  simp [Flow.reissue,List.lookup,beq_eq_false_iff_ne.mpr different,keep]

def update (xs : List (Ref × Value)) (key : Ref) (fresh : Value) :=
  xs.map fun x => if x.1 == key then (key,fresh) else x

theorem skipKey {x key : Ref} (e : key ≠ x) (val v : Value) (tail) :
    update ((key,val)::tail) x v = (key,val)::update tail x v := by
  simp [update,e]

theorem replacement {xs : List (Ref × Value)} {x old}
    (present : xs.lookup x = some old) (v : Value) :
    (update xs x v).lookup x = some v := by
  induction xs with
  | nil => contradiction
  | cons a tail ih =>
    obtain ⟨key,val⟩ := a
    by_cases e : key = x
    · subst key
      simp [update]
    · have g := beq_eq_false_iff_ne.mpr (Ne.symm e)
      rw [skipKey e]
      simp [List.lookup,g] at present ⊢
      exact ih present

theorem unchanged {x y : Ref} (apart : x ≠ y) (xs v) :
    (update xs x v).lookup y = xs.lookup y := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨key,val⟩ := a
    by_cases e : key = x
    · subst key
      simpa [update,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm apart)] using ih
    · rw [skipKey e]
      simp only [List.lookup,ih]

end Production.Standard.General.Resolved.Core.Transfer.Binding
