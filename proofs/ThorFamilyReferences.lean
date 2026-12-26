import ThorFamilyProcedures
import ThorFamilySchedule

/- Obtain links from real project answers. Use the slot of the selected
   name, even when the declaration and its name start at the same byte. -/
namespace ThorFamilyReferences
open ThorFamilyRegistry (wire ordered o)
open ThorFamilyProject (project idx)
open ThorFamilyDeclarations (catalog)
open ThorFamilyTargets (reads expected predicted)
open ThorFamilySchedule (record)
open ThorFamilyProcedures (fetched)
open ThorFrontProject (reference address replay)
open ThorFrontRoles (Below)
open ThorFrontFrames (tag upId)
open ThorFamilyAncestry (parent)
open ThorFamilyRoles (Segment)
open ThorFamilyRows (body)
open ThorFamilyTraversal (refs)
open ThorScalar (admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def ref (lib f block) :=
  reference (project lib f) 0 (idx lib f) block (replay (catalog lib f) (project lib f))

theorem same (lib f) : (idx lib f).wire = wire lib f := rfl

theorem answer {lib f n row b} (ok : admissible lib f) (hit : (wire lib f)[n]? = some row)
    (id : row.kind = "Ident") (mem : (n,some b) ∈ expected lib f) :
    (replay (catalog lib f) (project lib f)).lookup (0,n) = some (some (0,b)) := by
  have seen : ((0,n),some (0,b)) ∈ replay (catalog lib f) (project lib f) := by
    rw [ThorFamilySchedule.exactTrace ok]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f:=record) (List.mem_map_of_mem (f:=predicted) mem)))
  have site := ThorFrontProject.siteOfRow (fetched lib f) (n:=n) (r:=row) hit (by simp [id])
  exact (ThorFrontProject.answered site).trans (congrArg some (ThorFrontProject.traced seen))

theorem ignored {lib f n row} (block) (hit : (wire lib f)[n]? = some row)
    (no : (row.kind == "Ident") = false) : ref lib f block n = none := by
  simp only [ref,reference,same,hit,Option.bind_eq_bind,Option.bind_some,no,Bool.false_and]
  rfl

theorem read {lib f i block j r outer b target} (ok : admissible lib f)
    (hit : (wire lib f)[i]? = some r) (id : r.kind = "Ident") (par : r.parent = some j)
    (row : (wire lib f)[j]? = some outer)
    (no : ["Selector","FieldValue"].contains outer.kind = false)
    (under : Below (wire lib f) block i) (mem : (i,some b) ∈ expected lib f)
    (dest : (wire lib f)[b.2]? = some target) :
    ref lib f block i = some (r.span.1,(0,target.span.1)) := by
  have desc := ThorFrontRoles.complete (ordered ok) under (List.getElem?_eq_some_iff.mp hit).choose
  have up : upId (wire lib f) i = j := by simp [upId,hit,par]
  have kind : tag (wire lib f) j = outer.kind := by simp [tag,row]
  have addr : address (project lib f) (0,b) = some (0,target.span.1) := by
    simp only [address,fetched,same,dest,Option.bind_eq_bind,Option.bind_some]
    rfl
  simp only [ref,reference,same,hit,id,desc,up,kind,no,Bool.false_and,answer ok hit id mem,
    addr,Option.bind_eq_bind,Option.bind_some,beq_self_eq_true,Bool.true_and, Bool.not_false,
    guard,ite_true,Option.pure_def]

-- Each new binding emits its own link and then the previous name's link.
-- Carry the selected row through the induction, including the final return.
theorem inside {lib f i p x xs target} {prev : ThorFamilyTargets.Key}
    (ok : admissible lib f)
    (seg : Segment (wire lib f) i (body p x xs i (o lib+9)))
    (dest : (wire lib f)[prev.2]? = some target)
    (mem : ∀ a ∈ reads i prev xs.length, a ∈ expected lib f) :
    (List.range' i (xs.length*5+2)).filterMap (ref lib f (o lib+9)) =
      refs p x target.span.1 xs := by
  induction xs generalizing i p x prev target with
  | nil =>
    have ret : Below (wire lib f) (o lib+9) i := .direct (parent (seg.get 0 rfl) rfl)
    have value := read ok (seg.get 1 rfl) rfl (j:=i) rfl (seg.get 0 rfl) rfl
      (.trans (parent (seg.get 1 rfl) rfl) ret) (mem _ (.head _)) dest
    change [i,i+1].filterMap _ = _
    simp only [List.filterMap_cons,ignored (n:=i) (o lib+9) (seg.get 0 rfl) rfl,value]
    rfl
  | cons a xs ih =>
    rw [body] at seg
    obtain ⟨one,tail⟩ := seg.split
    change Segment _ (i+5) _ at tail
    simp only [List.length_cons,reads] at mem
    have decl : Below (wire lib f) (o lib+9) i := .direct (parent (one.get 0 rfl) rfl)
    have bin : Below (wire lib f) (o lib+9) (i+2) := .trans (parent (one.get 2 rfl) rfl) decl
    have name := read ok (one.get 1 rfl) rfl (j:=i) rfl (one.get 0 rfl) rfl
      (.trans (parent (one.get 1 rfl) rfl) decl) (b:=(i,i+1)) (mem _ (.head _)) (one.get 1 rfl)
    have value := read ok (one.get 4 rfl) rfl (j:=i+2) rfl (one.get 2 rfl) rfl
      (.trans (parent (one.get 4 rfl) rfl) bin) (mem _ (.tail _ (.head _))) dest
    have rest := ih (prev:=(i,i+1)) tail (one.get 1 rfl) (fun a m => mem a (.tail _ (.tail _ m)))
    rw [List.length_cons,show (xs.length+1)*5+2 = 5+(xs.length*5+2) by omega,
      ← List.range'_append,Nat.one_mul,List.filterMap_append,rest]
    change [i,i+1,i+2,i+3,i+4].filterMap _ ++ _ = _
    simp only [List.filterMap_cons,ignored (n:=i) (o lib+9) (one.get 0 rfl) rfl,name,
      ignored (o lib+9) (one.get 2 rfl) rfl,ignored (o lib+9) (one.get 3 rfl) rfl,value]
    rfl

end ThorFamilyReferences
