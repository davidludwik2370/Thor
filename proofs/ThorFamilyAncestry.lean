import ThorFamilyRoles

/- Split the project scan at proven preorder boundaries. A procedure
   in a later top-level declaration cannot be inside an earlier body
   or its type, even though its row index is greater than both. -/
namespace ThorFamilyAncestry
open ThorIndexFrontend (Wire Row descends)
open ThorFrontFrames (tag)
open ThorFrontRoles (Ordered Parent Below)
open ThorFamilyRoles (Segment)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem before {w b i} (order : Ordered w) (le : i ≤ b) :
    descends w b w.length i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.not_lt_of_le le (ThorFamilyRoles.earlier order (ThorFrontRoles.sound h))

theorem sibling {w i j b} (order : Ordered w) (par : Parent w i j)
    (top : Parent w j 0) (nonzero : b ≠ 0) (other : b ≠ j) :
    descends w b w.length i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have under := ThorFrontRoles.sound h
  cases under with
  | direct here => exact other (Option.some.inj (here.symm.trans par))
  | @trans _ p here above =>
    have eq : p = j := Option.some.inj (here.symm.trans par)
    subst p
    cases above with
    | direct there => exact nonzero (Option.some.inj (there.symm.trans top))
    | @trans _ p there prior =>
      have eq : p = 0 := Option.some.inj (there.symm.trans top)
      subst p
      exact Nat.not_lt_zero _ (ThorFamilyRoles.earlier order prior)

theorem parent {w : Wire} {i r j} (h : w[i]? = some r) (p : r.parent = some j) :
    Parent w i j := by simp [Parent,h,p]

def procs (w : Wire) := (List.range w.length).filter (fun j => tag w j == "Procedure")

def locate (i : Nat) (rs : Wire) :=
  rs.zipIdx i |>.filterMap fun (r,n) => if r.kind == "Procedure" then some n else none

theorem scan (w : Wire) : procs w = locate 0 w := by
  have ids : List.range w.length = w.zipIdx.map Prod.snd := by
    rw [List.zipIdx_map_snd,List.range_eq_range']
  rw [procs,ids,locate,List.filter_map]
  have eq : (w.zipIdx.filter ((fun j => tag w j == "Procedure") ∘ Prod.snd)) =
      w.zipIdx.filter (fun r => r.1.kind == "Procedure") := by
    apply List.filter_congr
    rintro ⟨r,j⟩ mem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    simp only [List.getElem?_zipIdx,Nat.zero_add] at hi
    cases row : w[i]? with
    | none => simp [row] at hi
    | some t =>
      simp only [row,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hi
      obtain ⟨rfl,rfl⟩ := hi
      simp [tag,row]
  rw [eq]
  generalize w.zipIdx = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨r,n⟩ := a
    rw [List.filterMap_cons,List.filter_cons]
    cases p : r.kind == "Procedure" <;> simp [ih,p]

theorem split (i a b) : locate i (a ++ b) = locate i a ++ locate (i+a.length) b := by
  rw [locate,List.zipIdx_append,List.filterMap_append]
  rfl

end ThorFamilyAncestry
