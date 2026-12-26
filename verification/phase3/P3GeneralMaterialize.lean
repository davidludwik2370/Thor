import P3GeneralRestore

/- A constructive witness for successful T22 publication. Generations
   are logical identities. This construction presumes available storage,
   never authorizes an allocator failure to return an empty owner. -/
namespace Production.Standard.General.Staging.Publication.Serial
open PartC Standard.Graph Safety
set_option autoImplicit false

-- Any slot can be reused. Each destination gets a distinct generation.
def reserve (slot lo : Nat) : List Ref → Moved
  | [] => []
  | r :: rs => (r,⟨slot,lo + rs.length,0⟩) :: reserve slot lo rs

theorem covers (slot lo rs) :
    (reserve slot lo rs).map Prod.fst = rs := by
  induction rs <;> simp_all [reserve]

theorem apart (slot lo rs) :
    Separate (reserve slot lo rs) lo (lo + rs.length) := by
  induction rs with
  | nil => exact ⟨by simp [reserve],by simp [reserve]⟩
  | cons r rs ih =>
    simpa only [reserve,List.length_cons,Nat.add_assoc] using
      ih.more r slot (Nat.le_add_right _ _)

def install (h : Heap) (cs : Cells) (m : Moved) (ticket : Ref → Nat) : Heap :=
  ⟨{h.shared with
    objects := rewriteCells m cs ++ h.shared.objects
    owners := (m.map fun e => (e.2,ticket e.2)) ++ h.shared.owners},h.next + m.length⟩

theorem grew {h : Heap} {cs : Cells} {m : Moved}
    (initial : Fresh h) (complete : Closed cs m)
    (distinct : Separate m h.next (h.next + m.length)) (ticket root) :
    unchanged h (install h cs m ticket) ⟨root,cs⟩ m := by
  refine ⟨initial,?_,rfl,ticket,rfl⟩
  intro e mem
  rcases List.mem_append.mp mem with more | old
  · obtain ⟨⟨a,x⟩,hit,rfl⟩ := List.mem_map.mp more
    obtain ⟨v,has,g,_⟩ := address (complete.member (List.mem_map_of_mem (f := Prod.fst) hit))
    change (moved m a).generation < h.next + m.length
    rw [← g]
    exact (distinct.range _ has).2.1
  · exact Nat.lt_of_lt_of_le (initial _ old) (Nat.le_add_right _ _)

variable {last src h : Heap} {root : Value} {ds : Ledger} {vs : List Value} {cs : Cells}

theorem allocate (ok : Output last src vs root ds)
    (initial : Fresh h) (image : cells src ds = some cs)
    (slot : Nat) (ticket : Ref → Nat) :
    let m := reserve slot h.next (bases ds)
    Materialized src h (install h cs m ticket) ⟨root,cs⟩ m (rewriteValue m root) := by
  intro m
  obtain ⟨seen,got,keysEq,_,_⟩ := serialized ok
  have eq := Option.some.inj (got.symm.trans image)
  subst seen
  have full : m.map Prod.fst = bases ds := covers _ _ _
  have length : m.length = (bases ds).length := by
    simpa using congrArg List.length full
  have distinct : Separate m h.next (h.next + m.length) := by
    rw [length]
    exact apart _ _ _
  have matchKeys : ∀ r, r ∈ m.map Prod.fst ↔ r ∈ keys cs := by simp [keysEq,full]
  exact restored ok image matchKeys (by rw [full]; exact ok.unique)
    distinct (grew initial ((edges ok image).2 m matchKeys) distinct _ _)

-- Success is constructive for every valid checked single result.
-- The image includes every owner exactly once, independent of how
-- many different paths led to the same storage before pure promotion.
theorem materialize {m : Flow.Machine} {l : Labels m} {a b log}
    (ok : correct l a b log vs ⟨src,ds,[root]⟩) (initial : Fresh h)
    (slot : Nat) (ticket : Ref → Nat) :
    ∃ img, cells src ds = some img ∧
      let addresses := reserve slot h.next (bases ds)
      Materialized src h (install h img addresses ticket) ⟨root,img⟩
        addresses (rewriteValue addresses root) := by
  obtain ⟨img,got,_⟩ := serialized (checked ok)
  exact ⟨img,got,allocate (checked ok) initial got slot ticket⟩

end Production.Standard.General.Staging.Publication.Serial
