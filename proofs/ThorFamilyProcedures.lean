import ThorFamilyBodyFilter
import ThorFamilyProject
import ThorFamilyReach

/- The two procedure rows have different positions and independent
   block/type children. In particular main is neither a default of the
   scalar procedure nor a continuation of its last local declaration. -/
namespace ThorFamilyProcedures
open ThorScalar (File admissible)
open ThorFamilyRoles (Segment adjacent child link)
open ThorFamilyAncestry (locate procs parent)
open ThorFamilyRegistry (wire input o ordered segments)
open ThorFamilyBindings (mainId)
open ThorFamilyRows (body header)
open ThorFamilyWorld (colon finish)
open ThorFamilyProject (project idx)
open ThorFamilyReach (key entry)
open ThorIndexFrontend (descends resolveEdges)
open ThorFrontResolve (interval edge links)
open ThorFrontProject (fetch)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def main (f : File) := mainId false f
def tail (lib : Bool) := if lib then 0 else 6

theorem extent (lib f) : (wire lib f).length = mainId lib f + tail lib := by
  rw [wire,input,ThorFamilyWire.resolved,ThorFamilyRows.rows]
  simp only [List.length_append,ThorFamilyRows.count]
  cases lib <;> rfl

theorem fetched (lib f) : fetch (project lib f) 0 = some (idx lib f) := rfl

theorem endRows (f) :
    Segment (wire false f) (main f) (ThorFamilyRows.entry (finish false f) (main f)) :=
  (segments false f).2.2

theorem ordinary (p x xs i j) : locate i (body p x xs i j) = [] := by
  induction xs generalizing p x i with
  | nil => rfl
  | cons a xs ih =>
    rw [body,ThorFamilyAncestry.split,show (ThorFamilyRows.binding p x a i j).length = 5 from rfl,ih]
    rfl

theorem owners (lib f) : procs (wire lib f) =
    o lib :: if lib then [] else [main f+2] := by
  rw [ThorFamilyAncestry.scan,wire,input,ThorFamilyWire.resolved,ThorFamilyRows.rows]
  have size : (header lib f).length = o lib+10 := by cases lib <;> rfl
  have proc : locate 0 (header lib f) = [o lib] := by cases lib <;> rfl
  have start : (ThorFamilyPlan.derived lib f).owner = o lib := rfl
  simp only [start,ThorFamilyAncestry.split,List.length_append,size,ThorFamilyRows.count,
    Nat.zero_add,ordinary,proc]
  cases lib <;> rfl

theorem position (lib f) :
    (interval (wire lib f) (o lib)).1 = (key lib f).proc.2 := by
  have h := (ThorFamilySignature.segment lib f).get 0 rfl
  simp only [Nat.add_zero] at h
  rw [interval,h]
  rfl

theorem entryPosition (f) :
    (interval (wire false f) (main f+2)).1 = (entry f).proc.2 := by
  rw [interval,(endRows f).get 2 rfl]
  rfl

theorem separate (f) : (key false f).proc.2 ≠ (entry f).proc.2 := by
  intro h
  exact ThorFamilyReach.apart f (Prod.ext rfl h)

theorem unique (lib f) :
    ThorFamilyBodyFilter.select (wire lib f) (key lib f).proc.2 = [o lib] := by
  rw [ThorFamilyBodyFilter.select,owners]
  cases lib
  · simp only [Bool.false_eq_true,ite_false,List.filter_cons,position,entryPosition,beq_self_eq_true,
      beq_eq_false_iff_ne.mpr (Ne.symm (separate f)),ite_true]
    rfl
  · simp [position]

theorem uniqueMain (f) :
    ThorFamilyBodyFilter.select (wire false f) (entry f).proc.2 = [main f+2] := by
  rw [ThorFamilyBodyFilter.select,owners]
  simp [position,entryPosition,separate]

theorem away {f b} (ok : admissible false f) (pos : 0 < b) (less : b < main f) :
    descends (wire false f) b (wire false f).length (main f+2) = false ∧
    descends (wire false f) b (wire false f).length (main f+1) = false := by
  have seg := endRows f
  have top := parent (j:=0) (seg.get 0 rfl) rfl
  exact ⟨ThorFamilyAncestry.sibling (ordered ok) (parent (seg.get 2 rfl) rfl) top
      (Nat.ne_of_gt pos) (Nat.ne_of_lt less),
    ThorFamilyAncestry.sibling (ordered ok) (parent (seg.get 1 rfl) rfl) top
      (Nat.ne_of_gt pos) (Nat.ne_of_lt less)⟩

theorem plain {lib f} (ok : admissible lib f) (j) (seen : j ∈ procs (wire lib f)) :
    descends (wire lib f) (o lib+1) (wire lib f).length j = false := by
  rw [owners] at seen
  rcases List.mem_cons.mp seen with rfl|m
  · exact ThorFamilyAncestry.before (ordered ok) (by omega)
  cases lib
  · simp at m; subst j
    exact (away ok (by omega) (by unfold main mainId; omega)).1
  · contradiction

theorem plainMain {f} (ok : admissible false f) (j) (seen : j ∈ procs (wire false f)) :
    descends (wire false f) (main f+3) (wire false f).length j = false := by
  simp [owners] at seen
  apply ThorFamilyAncestry.before (ordered ok)
  unfold main mainId at *
  omega

theorem edges {lib f} (ok : admissible lib f) :
    edge (idx lib f).edges (o lib) "body" = some (o lib+9) ∧
    edge (idx lib f).edges (o lib) "type" = some (o lib+1) := by
  have roles : (idx lib f).edges[o lib]? =
      some ⟨[("body",o lib+9),("type",o lib+1)],[("where",[])]⟩ :=
    (ThorFamilySignature.roleLinks ok).1
  simp only [edge,roles]
  exact ⟨rfl,rfl⟩

theorem mainEdges {f} (ok : admissible false f) :
    edge (idx false f).edges (main f+2) "body" = some (main f+5) ∧
    edge (idx false f).edges (main f+2) "type" = some (main f+3) := by
  have seg := endRows f
  have k := seg.get 2 rfl
  have a := seg.get 3 rfl
  have b := seg.get 4 rfl
  have c := seg.get 5 rfl
  have ty := adjacent (o:=main f+2) (ordered ok) a rfl
  have block := child (o:=main f+2) (ordered ok) c rfl (by
    intro j lo hi r hit
    have lt : j = main f+3 ∨ j = main f+4 := by omega
    rcases lt with rfl|rfl
    · rw [a] at hit; cases hit; intro eq; have x := congrArg Prod.fst eq; dsimp only at x; omega
    · rw [b] at hit; cases hit; intro eq; have x := congrArg Prod.fst eq; dsimp only at x; omega)
  have roles : (idx false f).edges[main f+2]? =
      some ⟨[("body",main f+5),("type",main f+3)],[("where",[])]⟩ := by
    refine (link (w:=wire false f) (p:=input false f) rfl k (by simp)).trans ?_
    simp only [resolveEdges,List.map_cons,List.filterMap_cons,ty,block]
    rfl
  simp only [edge,roles]
  exact ⟨rfl,rfl⟩

end ThorFamilyProcedures
