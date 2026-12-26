import ThorPermitAccess

/- Logical epochs select backing objects. Aliases to the same generation
   map to the same object. The write theorem derives the old 8.4 precondition
   and maintains the representation even for overlapping ranges. -/
namespace ThorPermitStorage
open ThorPermitAccess
open ThorRegions (Heap Ref Valid)
open ThorPlaceMemory
open ThorPlaceBounds (Area)
open ThorCompositionPilot (World)
abbrev Roots := Nat → Nat → Nat

def area (r : Roots) (v : Ref) : Area :=
  ⟨r v.slot v.epoch,v.base,v.size,v.writable⟩

structure Image (r : Roots) (h : Heap) (w : World) : Prop where
  unique : ∀ i j k t, r i j = r k t → i = k ∧ j = t
  extent : ∀ i, (h i).live → w.state.memory.heap.alive (r i (h i).epoch) ∧
    (cells w (r i (h i).epoch)).length = (h i).initialized

theorem currentArea {r h w v} (rel : Image r h w) (ok : Valid h v) :
    current w (area r v) := by
  have := rel.extent v.slot ok.1
  simp [current,area,ok.2.1,this.1,this.2,Area.endPos,ok.2.2.2.1]

theorem readable {r h w pureFn l u} (rel : Image r h w) (ok : inspect pureFn l h u = none) :
    (load w (area r u.ref)).length = u.ref.size := by
  obtain ⟨_,_,_,_,_,v,_⟩ := (ThorPermitAccess.exact ..).mp ok
  have := (rel.extent u.ref.slot v.1).2
  have limit := v.2.2.2.1
  simp [load,area,v.2.1,this,Nat.min_eq_left (show u.ref.size ≤
    (h u.ref.slot).initialized - u.ref.base by omega)]

theorem writable {r h w pureFn l u ys} (rel : Image r h w)
    (ok : inspect pureFn l h u = none) (write : u.kind = .write)
    (width : List.length ys = u.ref.size) : permitted w (area r u.ref) ys := by
  obtain ⟨_,_,_,_,_,v,auth,_⟩ := (ThorPermitAccess.exact ..).mp ok
  have can := auth (by simp [write,ThorLocalAccess.demand])
  rw [permitted,currentArea rel v]
  simp [area,width,can]

theorem maintain {r h w a ys} (rel : Image r h w) (ok : permitted w a ys) :
    Image r h (put true w a ys) := by
  rw [putSame ok]
  refine ⟨rel.unique,?_⟩
  intro i live
  obtain ⟨alive,count⟩ := rel.extent i live
  refine ⟨alive,?_⟩
  have size := savedSize _ _ _ (extent ok)
  by_cases same : r i (h i).epoch = a.root
  · rw [same] at count ⊢
    simpa [cells,put,ThorSemantics.contents] using size.trans count
  · simpa [cells,put,ThorSemantics.contents,List.lookup,beq_eq_false_iff_ne.mpr same] using count

structure Store where
  use : Use
  data : Cells

def Allowed (pureFn l h) (s : Store) :=
  Lawful pureFn l h s.use ∧ s.use.kind = .write ∧ s.data.length = s.use.ref.size

def replay (target : Bool) (r : Roots) : World → List Store → Option World
  | w,[] => some w
  | w,s::ss =>
    let dest := area r s.use.ref
    if permitted w dest s.data then replay target r (put target w dest s.data) ss else none

theorem sequence {r h w pureFn l} (rel : Image r h w) (ss)
    (ok : ∀ s ∈ ss, Allowed pureFn l h s) :
    ∃ out, replay false r w ss = some out ∧ replay true r w ss = some out ∧ Image r h out := by
  induction ss generalizing w with
  | nil => exact ⟨_,rfl,rfl,rel⟩
  | cons s ss ih =>
    obtain ⟨yes,write,width⟩ := ok s (by simp)
    have pass := writable rel ((ThorPermitAccess.exact ..).mpr yes) write width
    obtain ⟨out,src,dst,image⟩ := ih (maintain rel pass) (fun x m => ok x (by simp [m]))
    exact ⟨out,by simpa [replay,pass,putSame pass] using src,
      by simpa [replay,pass] using dst,image⟩

end ThorPermitStorage
