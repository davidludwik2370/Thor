import P3GeneralSourceServices
import P3ArenaHeap

/- Separate the current allocator from the list of factories awaiting
   destruction. An explicit allocator need never become current. A child
   can be paid for by any active ancestor, including a parent other than
   the latest factory in this block. -/
namespace Production.Standard.General.Source.Raw.Regional
open PartC (Site Ref Value Callee)
open Arena (Region Stack)
set_option autoImplicit false

inductive Creation where
  | success | noRecord | noArena
  deriving DecidableEq

structure State where
  heap : Heap
  current : Option Ref := none
  regions : Stack := []
  handles : List (Callee × Option Ref) := []
  views : List (Callee × Window) := []

def region (rs : Stack) (id : Ref) : Option Region :=
  Reference.Surface.Opened.unique rs (·.management.base == id)

def replace (rs : Stack) (r : Region) :=
  rs.map fun x => if x.management.base == r.management.base then r else x

-- Allocation routing is independent of what triggered the operation.
-- Use the saved allocator for growth of a previously created container.
def account (rs : Stack) (payer : Option Ref) (w : Window) : Option Stack := do
  match payer with
  | none => return rs
  | some id =>
    let r ← region rs id
    return replace rs {r with blocks := w::r.blocks}

def backing (s : State) (payer : Option Ref) (slot : Nat) (v : Value) :
    Option (Window × State) := do
  let (w,h) := claim s.heap slot 0 v
  return (w,{s with heap := h,regions := ← account s.regions payer w})

-- A missing term is an unresolved use. An initialization failure is
-- a trap with an exact heap, including payment for the management cell.
def openRegion (s : State) (p : Site) (depth slot : Nat) (why : Creation) :
    Option (Except String Ref × State) := do
  if why == .noRecord then
    return (.error "scoped_arena: could not allocate arena management state",s)
  let (w,t) ← backing s s.current slot Arena.record
  if why == .noArena then
    let h := if s.current.isNone then retire t.heap w.base else t.heap
    return (.error "scoped_arena: could not initialize the growing arena",{t with heap := h})
  let r : Region := ⟨p,depth,s.current,w,[]⟩
  return (.ok w.base,{t with regions := r::t.regions})

-- A live child depends on its parent's management allocation. A
-- successful reset cannot invalidate that cell. Closed children leave
-- their cells with the paying parent until a reset or final drain.
def sweep (h : Heap) (blocks : List Window) : Option Heap := do
  guard ((blocks.map Window.base).Nodup && blocks.all (Flow.endable h))
  return Arena.after h blocks

def reset (s : State) (id : Ref) : Option State := do
  let r ← region s.regions id
  guard (Flow.endable s.heap r.management && !s.regions.any (·.parent == some id))
  let h ← sweep s.heap r.blocks
  return {s with heap := h,regions := replace s.regions {r with blocks := []}}

def destroy (s : State) (id : Ref) : Option State := do
  let r::more := s.regions | none
  guard (r.management.base == id)
  let t ← reset s id
  if let some payer := r.parent then
    let parent ← region more payer
    guard (parent.blocks.contains r.management)
    return {t with regions := more}
  return {t with heap := ← sweep t.heap [r.management],regions := more}

theorem managed {s p d i id t}
    (made : openRegion s p d i .success = some (.ok id,t)) :
    t.current = s.current ∧ ∃ r rs, t.regions = r::rs ∧ r.site = p ∧ r.depth = d ∧
      r.parent = s.current ∧ r.management.base = id ∧ r.blocks = [] := by
  simp [openRegion,backing,bind,Option.bind_eq_some_iff] at made
  obtain ⟨_,_,⟨rs,_,rfl,rfl⟩,rfl,rfl⟩ := made
  exact ⟨rfl,_,rs,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem failed (s p d i) :
    openRegion s p d i .noRecord =
      some (.error "scoped_arena: could not allocate arena management state",s) := by rfl

theorem resetEffect {s id t} (ok : reset s id = some t) :
    ∃ r, region s.regions id = some r ∧ t.current = s.current ∧
      t.regions = replace s.regions {r with blocks := []} ∧
      ∀ ref, PartC.live t.heap.shared ref ↔ Arena.lifetime s.heap r.blocks ref := by
  simp only [reset,sweep,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨r,selected,_,_,_,⟨_,_,rfl⟩,rfl⟩ := ok
  exact ⟨r,selected,rfl,rfl,Arena.changed _ _⟩

theorem dependent {s : State} {child : Region} {id} (here : child ∈ s.regions)
    (paid : child.parent = some id) : reset s id = none := by
  have hit : s.regions.any (·.parent == some id) := List.any_eq_true.mpr ⟨child,here,by simp [paid]⟩
  simp [reset,hit,guard,Option.bind_eq_none_iff]

theorem resetAlias {s id t r w ref} (ok : reset s id = some t)
    (selected : region s.regions id = some r) (inPool : w ∈ r.blocks)
    (same : PartC.sameAllocation w.base ref) : ¬PartC.live t.heap.shared ref := by
  obtain ⟨region',eq,_,_,effect⟩ := resetEffect ok
  rw [selected] at eq
  cases eq
  exact fun had => ((effect ref).mp had).2 w inPool same

theorem unrelated {s id t r ref} (ok : reset s id = some t)
    (selected : region s.regions id = some r)
    (untouched : ∀ w ∈ r.blocks, ¬PartC.sameAllocation w.base ref) :
    PartC.live t.heap.shared ref ↔ PartC.live s.heap.shared ref := by
  obtain ⟨region',eq,_,_,effect⟩ := resetEffect ok
  rw [selected] at eq
  cases eq
  exact (effect ref).trans ⟨And.left,fun h => ⟨h,untouched⟩⟩


end Production.Standard.General.Source.Raw.Regional
