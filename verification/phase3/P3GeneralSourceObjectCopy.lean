import P3GeneralSourceObjectRegions
import P3FlowChecks

namespace Production.Standard.General.Source.Raw.Objects
open PartC (Ref Value)
set_option autoImplicit false

inductive Operation where
  | clone | free
  deriving DecidableEq

-- Observations of the allocator, independent of the source program.
-- A refusal is keyed by object identity, never by an iteration number.
structure Resources where
  valid : Bool := true
  scratch : Bool := true
  failAfter : Option Nat := none
  refused : List Ref := []

structure Reply where
  result : Except Fault (Option Ref)
  heap : Heap

def failed (h : Heap) (e : Fault) : Reply := ⟨.error e,h⟩

-- Validate all group boundaries before consuming the first ticket.
-- No list of what used to be reachable is available to the operation.
def releaseAll (io : Resources) (h : Heap) (gs : List Group) : Option Reply := do
  for g in gs do
    let ticket ← h.shared.owners.lookup g.base
    guard (Flow.endable h ⟨g.base,max 1 g.width,true,some ticket⟩)
  let (k,bad) := gs.foldl (fun (k,bad) g =>
    if io.refused.contains g.base then (k,true) else (retire k g.base,bad)) (h,false)
  if bad then return failed k .freeFailed
  return ⟨.ok none,k⟩

-- Allocate all destinations before linking any of them. A disjoint
-- interior subrange has its own destination starting at offset zero.
def reserve (h : Heap) (gs : List Group) : Option (Moves × Heap) :=
  gs.foldlM (fun (moves,k) g => do
    let (v,_) ← readable h (Graph.view g.width g.base) 0 g.width
    let blank : Value := ⟨v.ty,List.replicate (max 1 g.width) 0,[]⟩
    let (w,l) := claim k 0 0 blank
    return ((g,w.base)::moves,l)) ([],h)

def fill (h : Heap) (moves : Moves) (k : Heap) (r : Region) : Option Heap := do
  let d ← translate moves r.base r.size
  let (v,i) ← readable h (Graph.view r.size r.base) 0 r.used
  -- Only the initialized spans overwrite zeros. Pointer relocation
  -- comes from typed, live slots, never from unused capacity.
  let data := bytesAt 8 v i r.used v.ty
  writeWindow 8 k (Graph.view r.size d) 0 {data with references := []}

def patch (moves : Moves) (k : Heap) (edge : Ref × Region) : Option Heap := do
  let field ← translate moves edge.1 8
  let target ← translate moves edge.2.base edge.2.size
  let w := Graph.view 8 field
  let (v,i) ← readable k w 0 8
  let slot := bytesAt 8 v i 8 "pointer"
  -- A descriptor in the clone cannot forward an original cleanup ticket.
  writeWindow 8 k w 0 {slot with bits := slot.bits.set 0 0,references := [(0,target)]}

def copyAll (io : Resources) (h : Heap) (root : Region) (s : Scan) (gs : List Group) :
    Option Reply := do
  if let some n := io.failAfter then
    -- The failed call has no live destinations. Successful reservations
    -- still consumed fresh generations before rollback.
    if n < gs.length then return failed {h with next := h.next+n} .allocationFailed
  let (moves,k) ← reserve h gs
  let out ← s.regions.foldlM (fill h moves) k
  let done ← s.links.foldlM (patch moves) out
  return ⟨.ok (some (← translate moves root.base root.size)),done⟩

theorem rollback {io : Resources} {n : Nat} (hit : io.failAfter = some n)
    (h : Heap) (root : Region) (s : Scan) (gs : List Group) (short : n < gs.length) :
    copyAll io h root s gs = some (failed {h with next := h.next+n} .allocationFailed) := by
  simp [copyAll,hit,short]

-- A single relation covers all finite schemas and data traversals.
inductive Phase where
  | start
  | schema (p : Ref) (q : Schema)
  | data (root : Region) (table : Table) (s : Scan)

structure Input where
  read : Description
  ty : Ground
  op : Operation
  source : Option Ref
  io : Resources
  heap : Heap

def advance (i : Input) : Phase → Option (Phase ⊕ Reply)
  | .start => do
    let some p := i.source | return .inr ⟨.ok none,i.heap⟩
    if !i.io.valid then return .inr (failed i.heap .invalidAllocator)
    if !i.io.scratch then return .inr (failed i.heap .allocationFailed)
    return .inl (.schema p {todo := [i.ty]})
  | .schema p q => do
    match ← expand i.read q with
    | .inl next => return .inl (.schema p next)
    | .inr none => return .inr (failed i.heap .unsupportedType)
    | .inr (some rows) =>
      let table ← layouts rows
      let s ← beginAt table i.ty p
      return .inl (.data (← s.regions.head?) table s)
  | .data root table s => do
    match ← step i.heap table s with
    | .inl q => return .inl (.data root table q)
    | .inr (.error e) => return .inr (failed i.heap e)
    | .inr (.ok done) =>
      match organize done.regions with
      | .error e => return .inr (failed i.heap e)
      | .ok gs =>
        match i.op with
        | .clone => return .inr (← copyAll i.io i.heap root done gs)
        | .free => return .inr (← releaseAll i.io i.heap gs)

def Computes (i : Input) := Yields (advance i) .start

theorem deterministic {i : Input} {x y : Reply} (a : Computes i x) (b : Computes i y) :
    x = y := unique a b

theorem nilSource (i : Input) :
    Computes {i with source := none} ⟨.ok none,i.heap⟩ := ⟨1,rfl⟩

end Production.Standard.General.Source.Raw.Objects
