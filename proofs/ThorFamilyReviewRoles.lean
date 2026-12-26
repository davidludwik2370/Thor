import ThorFrontResolve

/- Resolving a role changes a span to a row number and sorting puts
   the roles in lookup order. Neither operation can introduce a label. -/
namespace ThorFamilyReviewRoles
open ThorFrontResolve (insertRole)
open ThorIndexFrontend (Edges resolveEdges)
open ThorIndexRoute (Span)

def excludes {α : Type} (k : String) (xs : List (String × α)) :=
  xs.all fun x => k != x.1

theorem insert {k : String} {r : String × Nat} {xs} (head : (k != Prod.fst r) = true) (tail : excludes k xs) :
    excludes k (insertRole r xs) := by
  induction xs with
  | nil => exact Bool.and_eq_true_iff.mpr ⟨head,rfl⟩
  | cons y ys ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp tail
    rw [insertRole]
    split
    · exact Bool.and_eq_true_iff.mpr ⟨head,tail⟩
    · exact Bool.and_eq_true_iff.mpr ⟨a,ih b⟩

theorem sorted {k : String} {xs : List (String × Nat)} (h : excludes k xs) :
    (xs.foldr insertRole []).lookup k = none := by
  have keep : excludes k (xs.foldr insertRole []) := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact insert a (ih b)
  exact List.lookup_eq_none_iff.mpr (List.all_eq_true.mp keep)

theorem resolved {k : String} {e : Edges Span} (r : Span → Option Nat)
    (h : excludes k e.roles) :
    ((resolveEdges r e).roles.foldr insertRole []).lookup k = none := by
  apply sorted
  apply List.all_eq_true.mpr
  intro x m
  obtain ⟨⟨name,pos⟩,mem,eq⟩ := List.mem_filterMap.mp m
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact List.all_eq_true.mp h (name,pos) mem

end ThorFamilyReviewRoles
