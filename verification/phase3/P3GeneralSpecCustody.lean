import P3GeneralSpecContracts
import P3GeneralOwnerFate
import P3GeneralReserve

/- Storage rules for a collection of independently owned rows. The
   physical storage of the descriptor, its backing and each element
   are different resources. An ordinary shallow slice has no such
   promise. Apply these obligations only to established owners. -/
namespace Production.Standard.General.Spec.Custody
open PartC History Agreement Lifetime
set_option autoImplicit false

-- Logical extent excludes spare capacity. The descriptor can be a slot
-- within a larger record. An ordinary empty dynamic list can have no
-- backing, unlike a list whose live length happens to be zero.
structure Inventory where
  descriptor : AccessPath
  storage : Option Window
  capacity : Nat
  items : List Window

def valid (h : Heap) (v : Inventory) :=
  v.descriptor.current h ∧ v.descriptor.allocation.present h.shared ∧
  v.items.length ≤ v.capacity ∧
  v.items.Pairwise (fun a b => ¬sameAllocation a.base b.base) ∧
  (∀ w ∈ v.items, w.owns h.shared ∧ ¬sameAllocation v.descriptor.allocation.base w.base ∧
    Space.apart v.storage w) ∧
  ∀ outer, v.storage = some outer → outer.owns h.shared ∧
    ¬sameAllocation v.descriptor.allocation.base outer.base

-- A resize here is a reserve of a dynamic backing. Inline storage
-- cannot take this transition. Reuse or refusal preserves the very
-- same header. Growth copies the prefix and leaves all row tickets.
def reserve (unitBytes requested : Nat) (success : Bool)
    (h k : Heap) (a b : Inventory) :=
  valid h a ∧ valid k b ∧ 0 < unitBytes ∧
  a.descriptor = b.descriptor ∧ a.items = b.items ∧
  ∃ old fresh, Space.Backed h a.storage old ∧ Space.Backed k b.storage fresh ∧
    old.bits.length = a.capacity * unitBytes ∧ fresh.bits.length = b.capacity * unitBytes ∧
    Space.Reserve h a.storage old (requested * unitBytes) success k b.storage fresh ∧
    ∀ w ∈ a.items, k.shared.objects.lookup w.base = h.shared.objects.lookup w.base

-- Insertion, replacement and removal at a captured range. The
-- displaced owners are actual obligations, even for an empty replacement.
def edit {α : Type} (xs : List α) (atIndex count : Nat) (inserted : List α) :
    Option (List α × List α) := do
  guard (atIndex + count ≤ xs.length)
  let rest := xs.drop atIndex
  return (xs.take atIndex ++ inserted ++ rest.drop count,rest.take count)

-- View expiration follows the containing generation. The origin of
-- an element is its own generation. Changing a ticket hands on that
-- same debt. Only a release, relocation or a whole escaping owner can
-- account for it. Rebinding or deleting the outer list is insufficient.
def owed (h : Heap) (xs : List Row) (escaping : List Window) (r : Ref) :=
  Pure.Settlement.Fate (fun ref => ∃ w ∈ escaping, w.base = ref ∧
    w.owns (finish h xs).shared) r xs

def replacement (a b : Inventory) (i count : Nat) (fresh : List Window)
    (h : Heap) (change later : List Row) (escaping : List Window) :=
  let k := finish h change
  connected h (change ++ later) ∧ authorized (change ++ later) ∧
  valid h a ∧ valid k b ∧ a.descriptor = b.descriptor ∧
  a.storage = b.storage ∧ a.capacity = b.capacity ∧
  ∃ displaced, edit a.items i count fresh = some (b.items,displaced) ∧
    (∀ w ∈ displaced, owed h (change ++ later) escaping (Production.origin w.base)) ∧
    (∀ w ∈ fresh, owed k later escaping (Production.origin w.base))

-- Associate every receipt with the actual call continuation. At a
-- normal enclosing exit, an owner can leave through an owned result
-- or through an owned component installed in a caller destination.
def passed (s : Contracts.Summary) (f : Frame) : List Window :=
  (f.outputs.filterMap fun y =>
    if s.returns.any (fun p => p.result == y.1 && p.origin == .owned) then
      some y.2.allocation else none) ++
  (f.inputs.flatMap fun d =>
    if s.demands.any (fun x => x.destination == some d.component) then
      d.finalContents.drop d.contents.length else [])

def settlement (summary : Contracts.Summary) (call : Frame) (escaping : List Window) :=
  ∀ debt ∈ receipts summary call, owed call.after call.later escaping debt.generation

-- Project the .owns pair onto a single descriptor. A failed guarded
-- insertion has no extra obligation. On success the old rows survive
-- in order and the added entry must be the transferred whole owner.
def install (f : Frame) (x dst : Argument) (active : Prop) :=
  (active → ∃ w, handoff f x.path w ∧
    edit dst.contents dst.contents.length 0 [w] = some (dst.finalContents,[])) ∧
  (¬active → dst.contents = dst.finalContents ∧ retains f x.path)

def rows (s : Contracts.Summary) (f : Frame) :=
  Holds s f ∧ ∀ d ∈ s.demands, ∀ x ∈ f.inputs, x.component = d.input →
    (∀ dst ∈ f.inputs, d.destination = some dst.component →
      install f x dst (matchesGuard f.flag d.clause.test)) ∧
    (d.clause.kind = .drain → retains f x.path ∧ ∀ a ∈ x.rows, spends f a) ∧
    (d.clause.kind = .consume → matchesGuard f.flag d.clause.test →
      ∀ a ∈ x.rows, releasesBefore a.allocation.base x.path.allocation.base f.body)

-- Discharge on a complete normal continuation, never at an arbitrary
-- prefix. Intermediate calls cannot cancel a receipt merely by passing
-- it again. For an entry with no ownership outputs use an empty exit.
def enclosing (s : Contracts.Summary) (inner : Frame)
    (outerSummary : Contracts.Summary) (outer : Frame) :=
  rows s inner ∧ rows outerSummary outer ∧
  (∃ pre, outer.body = pre ++ inner.body ++ inner.later ∧
    finish outer.before pre = inner.before) ∧
  settlement s inner (passed outerSummary outer)

def final (s : Contracts.Summary) (f : Frame) :=
  rows s f ∧ settlement s f []

end Production.Standard.General.Spec.Custody
