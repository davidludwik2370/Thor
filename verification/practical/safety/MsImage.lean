import CleanupSlots
import P3GeneralLoanEvents

namespace Practical.Memory.Image
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Lifetime History.SourcePlace.Calls.Replay
open Practical.Cleanup Program
set_option autoImplicit false

-- Resolved, finite input representations. Padding and reference-free fields
-- are bytes. A pair preserves source order, including repeated aliases.
-- A header points to another representation, never to inline child data.
inductive Kind where
  | text | slice | buffer
  deriving DecidableEq

structure Header where
  kind : Kind
  width : Nat
  count : Nat
  capacity : Nat
  origin : Option Handle

inductive Image where
  | bytes (size : Nat)
  | pair (left right : Image)
  | indirect (header : Header) (payload : Image)

-- These are offsets in the normalized input, not an assertion about the
-- host ABI. A dynamic array has its own allocator descriptor.
def stride : Kind → Nat
  | .text | .slice => 16
  | .buffer => 40

def size : Image → Nat
  | .bytes n => n
  | .pair a b => size a + size b
  | .indirect r _ => stride r.kind

-- Only direct pointers occur in one byte image. Following them is a
-- separate recursive check. Other objects can contain the same pointer.
def refs (offset : Nat) : Image → List (Nat × Ref)
  | .bytes _ => []
  | .pair a b => refs offset a ++ refs (offset + size a) b
  | .indirect r _ => r.origin.toList.map fun v => (offset,v.window.base)

def view (r : Header) (v : Handle) : Handle :=
  {v with window := {v.window with size := r.width * r.count, mutable := false, owner := none}}

def args : Image → List Handle
  | .bytes _ => []
  | .pair a b => args a ++ args b
  | .indirect r child => r.origin.toList.map (view r) ++ args child

def shaped (r : Header) (child : Image) :=
  decide (r.count ≤ r.capacity ∧ size child = r.width * r.count ∧
    (r.kind ≠ .buffer → r.capacity = r.count) ∧
    (r.kind = .text → r.width = 1 ∧ refs 0 child = []))

def headerOK (h : Heap) (r : Header) (child : Image) : Bool :=
  shaped r child && match r.origin with
  | none => r.capacity == 0
  | some v =>
    v.window.size == r.width * r.capacity &&
    Loans.available h (path (.local 0) v) &&
    (h.shared.objects.lookup (Production.origin v.window.base)).any fun block =>
      (bytesAt 8 block v.window.base.offset (size child) "payload").references.isPerm (refs 0 child)

def validate (h : Heap) : Image → Bool
  | .bytes _ => true
  | .pair a b => validate h a && validate h b
  | .indirect r child => headerOK h r child && validate h child

-- A semantic selection does not depend on the flattening algorithm.
inductive Member : Image → Handle → Prop
  | left {a b v} : Member a v → Member (.pair a b) v
  | right {a b v} : Member b v → Member (.pair a b) v
  | head {r c v} : r.origin = some v → Member (.indirect r c) (view r v)
  | nested {r c v} : Member c v → Member (.indirect r c) v

variable {a b c : Image} {v w : Handle} {r : Header} {h k : Heap}

theorem exactArgs : v ∈ args a ↔ Member a v := by
  induction a with
  | bytes n => constructor <;> intro m <;> cases m
  | pair a b l r =>
    rw [args,List.mem_append,l,r]
    constructor
    · exact fun m => m.elim .left .right
    · intro m
      cases m with
      | left x => exact .inl x
      | right x => exact .inr x
  | indirect r c ih =>
    rw [args,List.mem_append,ih]
    constructor
    · rintro (m | m)
      · obtain ⟨w,inList,rfl⟩ := List.mem_map.mp m
        exact .head (by simpa using inList)
      · exact .nested m
    · intro m
      cases m with
      | head hit => exact .inl (List.mem_map.mpr ⟨_,by simpa using hit,rfl⟩)
      | nested x => exact .inr x

-- An accepted pointer field was copied in full from the current allocation.
theorem edge (ok : validate h (.indirect r c)) (someV : r.origin = some v)
    {offset ptr} (inField : (offset,ptr) ∈ refs 0 c) :
    ∃ block, h.shared.objects.lookup (Production.origin v.window.base) = some block ∧
      offset + 8 ≤ size c ∧ (v.window.base.offset + offset,ptr) ∈ block.references := by
  have top := (Bool.and_eq_true_iff.mp ok).1
  simp only [headerOK,someV,Bool.and_eq_true] at top
  cases hit : h.shared.objects.lookup (Production.origin v.window.base) with
  | none => simp [hit] at top
  | some block =>
    have eq : (bytesAt 8 block v.window.base.offset (size c) "payload").references.Perm
        (refs 0 c) := by simpa only [hit,Option.any_some,List.isPerm_iff] using top.2.2
    have proof := copiedReference _ _ _ _ _ _ _ (eq.mem_iff.mpr inField)
    exact ⟨block,rfl,proof.2.1,proof.2.2.2⟩

def usable (h : Heap) (v : Handle) :=
  v.window.owner = none ∧ v.window.mutable = false ∧
    (path (.local 0) v).current h ∧ v.window.present h.shared

theorem live (ok : validate h a) (pick : Member a v) : usable h v := by
  induction pick with
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | right _ ih | nested _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | @head r c v hit =>
    have top := (Bool.and_eq_true_iff.mp ok).1
    simp only [headerOK,hit,Bool.and_eq_true,beq_iff_eq,shaped,decide_eq_true_eq] at top
    obtain ⟨current,block,found,fits⟩ := Loans.live.mp top.2.1.2
    change v.window.base.offset + v.window.size ≤ block.bits.length at fits
    rw [top.2.1.1] at fits
    exact ⟨rfl,rfl,current,block,found,
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left r.width top.1.1) _) fits⟩

theorem keep (fresh : Fresh h) (frame : Functions.preserves h k)
    (valid : usable h v) : usable k v := by
  obtain ⟨a,b,stamp,block,found,fits⟩ := valid
  let key := Production.origin v.window.base
  have earlier : key.generation < h.next :=
    by
      obtain ⟨_,_,old,_⟩ := List.lookup_eq_some_iff.mp found
      exact fresh (key,block) (by rw [old]; simp [key])
  have same := frame.2.2 key earlier
  exact ⟨a,b,same.2.trans stamp,block,same.1.trans found,fits⟩

theorem readOnly (valid : usable h v) (p : Place) {i n : Nat} (fit : i+n ≤ v.window.size) :
    (path p v).read h i n ∧ ¬(path p v).release h ∧
      ¬Vetting.legal h (.write v.window i n) := by
  obtain ⟨_,fixed,cur,block,found,fits⟩ := valid
  refine ⟨⟨cur,⟨(block,v.window.base.offset+i),?_⟩⟩,?_,?_⟩
  · change readable h v.window i n = _
    simp [readable,found,fits,fit,guard]
  · exact fun can => Bool.noConfusion (fixed.symm.trans can.2.1.2.1)
  · exact fun can => Bool.noConfusion (fixed.symm.trans can.1)

-- Validate every column against the shared logical length. Empty column
-- groups are permitted. A pair inside one element may itself contain views.
abbrev Column := Header × Image
def columns (xs : List Column) : Image :=
  xs.foldr (fun x acc => .pair (.indirect x.1 x.2) acc) (.bytes 0)
def soa (h : Heap) (n : Nat) (xs : List Column) :=
  xs.all (fun x => x.1.count == n) && validate h (columns xs)

theorem projection {xs : List Column} {n i : Nat} (ok : soa h n xs)
    (picked : (r,c) ∈ xs) (stored : r.origin = some v) (bound : i < n) :
    Member (columns xs) (view r v) ∧
    (path (.local 0) (view r v)).read h (i*r.width) r.width := by
  obtain ⟨counts,checked⟩ := Bool.and_eq_true_iff.mp ok
  have sz : r.count = n := beq_iff_eq.mp (List.all_eq_true.mp counts _ picked)
  have part : Member (columns xs) (view r v) := by
    clear counts checked ok
    induction xs with
    | nil => contradiction
    | cons col more ih =>
      rcases List.mem_cons.mp picked with eq|mem
      · subst col
        exact .left (.head stored)
      · exact .right (ih mem)
  refine ⟨part,(readOnly (live checked part) _ ?_).1⟩
  change i*r.width+r.width ≤ r.width*r.count
  rw [← Nat.succ_mul,sz,Nat.mul_comm r.width]
  exact Nat.mul_le_mul_right _ bound

end Practical.Memory.Image
