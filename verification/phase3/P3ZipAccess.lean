import P3ZipProofs
import P3Allocation
import P3Access

namespace Production.Standard.Calls.Zip
open PartC
set_option autoImplicit false

-- Distinguish the instructions introduced by zip from the evaluation
-- of the arguments, which can itself allocate or have effects.
inductive Local : Step → Prop where
  | view (p) : Local (.view p)
  | read (p k) : Local (.read p k)
  | save (p k) : Local (.bind p k)
  | length : Local .measure
  | shortest (n) : Local (.reduce .minimum n [])
  | item (p form) : Local (.pick p form ⟨true,none⟩)

theorem operation {k} (ok : Local k) (s : Attributes.Analysis) (tail) :
    (Attributes.visit s tail k).effects = s.effects := by
  cases ok <;> simp [Attributes.visit,Attributes.Analysis.note,Attributes.Analysis.assign]

theorem ownWork (binder : Site) (cols : List Column) {k}
    (mem : k ∈ captureAll binder cols) :
    Local k ∨ ∃ col ∈ cols, k ∈ col.value := by
  simp only [captureAll,Column.capture,List.mem_append,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((⟨c,h,inValue|rfl|rfl⟩ | ⟨c,h,rfl|rfl⟩)|rfl|rfl)
  · exact .inr ⟨c,h,inValue⟩
  all_goals left; constructor

theorem selectWork (p binder slot : Site) (index : List Step) {k}
    (mem : k ∈ select p binder slot index) : Local k ∨ k ∈ index := by
  simp only [select,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((rfl|rfl|rfl)|h)|rfl
  all_goals first | exact .inr (by assumption) | left; constructor

open Access

-- The index and RHS below are arbitrary integer values. Saving a
-- destination and committing to it must trace the demand to this
-- column, including after a mutable alias has been formed.
theorem demand (fs : Package) (key : String) (s : Cursor) (p binder slot : Site)
    (masks : List (Site × List Site)) (lock : (masks.lookup slot).isSome)
    (i x : BitVec 64) :
    many fs key masks
      (select p binder slot [.push (.number i)] ++ [.push (.number x), .store p]) s =
    some {s with needs := s.needs ++
      [⟨(key,(s.aliases.lookup slot).getD slot),p,none⟩]} := by
  simp [select,many,one,Cursor.push,Subscript.arity,lock,withUse]

end Production.Standard.Calls.Zip
