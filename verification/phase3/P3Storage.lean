import P3History

/- Shared names refer to logical allocation generations. Transfer revokes
   authority even at a stable address. A borrow never recovers the authority
   to release a block by spanning its entire extent. -/
namespace Production
open PartC
open ThorInput (Bytes)
set_option autoImplicit false

structure Window where
  base : Ref
  size : Nat
  mutable : Bool
  owner : Option Nat
  deriving DecidableEq

def Window.project (w : Window) (start count : Nat) (write : Bool) : Option Window :=
  if start + count ≤ w.size ∧ (write → w.mutable) then
    some ⟨{ w.base with offset := w.base.offset + start }, count, write, none⟩
  else none

theorem cannotAmplify {w : Window} {start count v write} (p : w.project start count write = some v) :
    sameAllocation v.base w.base ∧ v.owner = none ∧ (v.mutable → w.mutable) ∧
    w.base.offset ≤ v.base.offset ∧ v.base.offset + v.size ≤ w.base.offset + w.size := by
  unfold Window.project at p
  split at p
  · rename_i h
    cases p
    exact ⟨⟨rfl,rfl⟩,rfl,h.2,Nat.le_add_right _ _,by dsimp; omega⟩
  · contradiction

def origin (r : Ref) : Ref := {r with offset := 0}

def Window.present (w : Window) (s : Shared) :=
  ∃ v, s.objects.lookup (origin w.base) = some v ∧ w.base.offset + w.size ≤ v.bits.length

def Window.owns (w : Window) (s : Shared) :=
  w.base.offset = 0 ∧ w.mutable ∧
  (∃ t, w.owner = some t ∧ s.owners.lookup w.base = some t) ∧
  (∃ v, s.objects.lookup w.base = some v ∧ w.size = v.bits.length)

def freeOfLoans (s : Shared) (r : Ref) :=
  (∀ t ∈ s.loans, ¬sameAllocation t.1 r) ∧ (∀ t ∈ s.pins, ¬sameAllocation t.1 r)

theorem viewNotOwner {w : Window} {start count v write}
    (p : w.project start count write = some v) (s : Shared) : ¬v.owns s := by
  rintro ⟨_,_,⟨_,h,_⟩,_⟩
  rw [(cannotAmplify p).2.1] at h
  contradiction

-- Byte contents and embedded pointer provenance form one value. The
-- entire reference representation must be present. Partial overwrite
-- removes every reference whose representation intersects the write.
def bytesAt (width : Nat) (v : Value) (start length : Nat) (ty : String) : Value :=
  ⟨ty, (v.bits.drop start).take length,
    v.references.filterMap fun (i,r) =>
      if 0 < width ∧ start ≤ i ∧ i + width ≤ start + length ∧ i + width ≤ v.bits.length
      then some (i-start,r) else none⟩

theorem copiedReference (v : Value) (width start len ty j r)
    (h : (j,r) ∈ (bytesAt width v start len ty).references) :
    0 < width ∧ j + width ≤ len ∧ start + j + width ≤ v.bits.length ∧
      (start+j,r) ∈ v.references := by
  obtain ⟨⟨i,q⟩,mem,eq⟩ := List.mem_filterMap.mp h
  simp only at eq
  split at eq
  · cases eq
    have idx : start + (i - start) = i := by omega
    rw [idx]
    exact ⟨by omega,by omega,by omega,mem⟩
  · contradiction

example (r : Ref) :
    let v : Value := ⟨"p",[1,2,3,4,5,6,7,8,9],[(1,r)]⟩
    (bytesAt 8 v 1 7 "part").references = [] ∧
    (bytesAt 8 v 2 7 "tail").references = [] ∧
    (bytesAt 8 v 1 8 "p").references = [(0,r)] := by simp [bytesAt]

def overwrite (pointerSize : Nat) (v : Value) (i : Nat) (rhs : Value) : Value :=
  { v with
    bits := v.bits.take i ++ rhs.bits ++ v.bits.drop (i+rhs.bits.length)
    references := (v.references.filter fun (j,_) =>
      decide (rhs.bits.isEmpty ∨ j + pointerSize ≤ i ∨ i + rhs.bits.length ≤ j)) ++
      rhs.references.filterMap fun (j,r) =>
        if 0 < pointerSize ∧ j + pointerSize ≤ rhs.bits.length then some (i+j,r) else none }

theorem writtenPointer {width i dst src off ptr} (found :
    (off,ptr) ∈ (overwrite width dst i src).references) :
    ((off,ptr) ∈ dst.references ∧
      (src.bits.isEmpty ∨ off + width ≤ i ∨ i + src.bits.length ≤ off)) ∨
    (∃ j, off = i+j ∧ (j,ptr) ∈ src.references ∧ 0 < width ∧ j+width ≤ src.bits.length) := by
  rcases List.mem_append.mp found with old | added
  · exact .inl (by simpa using List.mem_filter.mp old)
  · obtain ⟨⟨j,p⟩,inside,hit⟩ := List.mem_filterMap.mp added
    simp only at hit
    split at hit
    · rename_i ok
      cases hit
      exact .inr ⟨j,rfl,inside,ok⟩
    · contradiction

example (r : Ref) :
    let v : Value := ⟨"pointer",[0,0,0,0],[(0,r)]⟩
    let fragment : Value := ⟨"byte",[1],[(0,r)]⟩
    (overwrite 4 v 1 fragment).references = [] ∧
    (overwrite 4 v 1 ⟨"empty",[],[(0,r)]⟩).references = [(0,r)] := by
  simp [overwrite]

theorem overwriteSize (width : Nat) (v rhs : Value) (i : Nat)
    (ok : i + rhs.bits.length ≤ v.bits.length) :
    (overwrite width v i rhs).bits.length = v.bits.length := by
  simp only [overwrite,List.length_append,List.length_take,List.length_drop]
  omega

-- Allocation and relocation advance the generation. A transfer in place
-- changes the ownership ticket instead. Generation watermarks
-- survive release and must include the generations in an initial context.
structure Heap where
  shared : Shared
  next : Nat
  deriving DecidableEq

def Fresh (h : Heap) := ∀ x ∈ h.shared.objects, x.1.generation < h.next

def claim (h : Heap) (slot ticket : Nat) (v : Value) : Window × Heap :=
  let r : Ref := ⟨slot,h.next,0⟩
  (⟨r,v.bits.length,true,some ticket⟩,
   ⟨{ h.shared with objects := (r,v)::h.shared.objects, owners := (r,ticket)::h.shared.owners },h.next+1⟩)

theorem claimFresh {h : Heap} (good : Fresh h) (slot ticket v) :
    Fresh (claim h slot ticket v).2 ∧ ¬live h.shared (claim h slot ticket v).1.base := by
  constructor
  · intro x m
    rcases List.mem_cons.mp m with rfl|p
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (good _ p)
  · rintro ⟨x,m,_,g⟩
    exact Nat.ne_of_lt (good _ m) g

def retire (h : Heap) (old : Ref) := { h with shared := release h.shared old }

def replaceBlock (h : Heap) (old : Ref) (slot ticket : Nat) (v : Value) :=
  claim (retire h old) slot ticket v

theorem revokeAllViews {h : Heap} (good : Fresh h) {old aliasRef : Ref}
    (owned : live h.shared old) (same : sameAllocation old aliasRef) (slot ticket v) :
    ¬live (replaceBlock h old slot ticket v).2.shared aliasRef := by
  obtain ⟨p,mem,_,eq⟩ := owned
  rintro ⟨x,inNew,ident⟩
  rcases List.mem_cons.mp inNew with rfl|m
  · have clash : h.next = aliasRef.generation := ident.2
    exact Nat.ne_of_lt (good _ mem) (eq.trans (same.2.trans clash.symm))
  · exact (releasedViews _ _ _).mp ⟨x,m,ident⟩ |>.2 same

def readable (h : Heap) (w : Window) (i n : Nat) : Option (Value × Nat) := do
  let block ← h.shared.objects.lookup (origin w.base)
  guard (w.base.offset + w.size ≤ block.bits.length ∧ i+n ≤ w.size)
  return (block,w.base.offset+i)

def writeWindow (width : Nat) (h : Heap) (w : Window) (i : Nat) (rhs : Value) : Option Heap := do
  guard w.mutable
  let (block,j) ← readable h w i rhs.bits.length
  let key := origin w.base
  let cells := h.shared.objects.map (fun x =>
    if x.1 == key then (key, overwrite width block j rhs) else x)
  return { h with shared := {h.shared with objects := cells} }

theorem readFits {h : Heap} {w : Window} {i n v j}
    (s : readable h w i n = some (v,j)) :
    i+n ≤ w.size ∧ j = w.base.offset+i ∧ j+n ≤ v.bits.length := by
  unfold readable at s
  cases k : h.shared.objects.lookup (origin w.base) with
  | none => simp [k] at s
  | some x =>
    by_cases fit : w.base.offset + w.size ≤ x.bits.length ∧ i+n ≤ w.size
    · simp [k,guard,fit] at s
      obtain ⟨rfl,rfl⟩ := s
      exact ⟨fit.2,rfl,by omega⟩
    · simp [k,guard,fit] at s; cases s

theorem readonlyWrite {w : Window} (lock : w.mutable = false) (width h i rhs) :
    writeWindow width h w i rhs = none := by simp [writeWindow,guard,lock]

end Production
