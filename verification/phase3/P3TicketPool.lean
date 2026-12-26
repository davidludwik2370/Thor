import P3Graph
import VetTickets

/- A handle denotes a ticket *in a particular generation of a cell*.
   Slot reuse and copying the bits of an existing handle must never
   manufacture authority. Payloads occupy the same heap as plain locals.
   The internal free list and capacity of the library are unobservable. -/
namespace Production.Standard.Tickets
open PartC
open VetTickets (Kind)
set_option autoImplicit false

inductive Base where
  | int | bool | slice
  deriving DecidableEq
structure Shape where
  base : Base
  depth : Nat := 0
  deriving DecidableEq

def Shape.parent (t : Shape) : Shape := {t with depth := t.depth + 1}

structure Key where
  generation : Ref
  ticket : VetTickets.Ticket
  deriving DecidableEq

abbrev Handle := Option Key

structure Cell where
  shape : Shape
  book : VetTickets.Book
  data : Window
  -- The parent's private retained ticket, never handed out directly.
  child : Handle := none

structure Pool where
  cells : List (Ref × Cell) := []
  counts : List (Shape × Nat) := []
  slots : List (Nat × Handle) := []

def Pool.bind (s : Pool) (dst : Nat) (v : Handle) :=
  {s with slots := (dst,v) :: s.slots.filter (·.1 != dst)}

def Pool.atSlot (s : Pool) (src : Nat) : Handle := (s.slots.lookup src).join

def Pool.cell (s : Pool) (k : Key) : Option Cell := do
  let c ← s.cells.lookup k.generation
  guard (c.book.active.contains k.ticket)
  return c

def Pool.valid (s : Pool) (src : Nat) := ((s.atSlot src).bind s.cell).isSome

-- The logical ticket serial is local to its allocation. Separate counters
-- account for the runtime's 64-bit generation limit for each payload type.
def Pool.count (s : Pool) (t : Shape) := (s.counts.lookup t).getD 0

def Pool.bump (s : Pool) (t : Shape) : Pool :=
  {s with counts := (t,s.count t+1)::s.counts.filter (·.1 != t)}

def Pool.insert (s : Pool) (r : Ref) (c : Cell) :=
  {s with cells := (r,c) :: s.cells.filter (·.1 != r)}

def Pool.install (s : Pool) (dst : Nat) (t : Shape) (child : Handle) (w : Window) :=
  let withCell := (s.bump t).insert w.base ⟨t,VetTickets.initial,w,child⟩
  withCell.bind dst (some ⟨w.base,⟨1,.strong⟩⟩)

-- The outer option signals exhaustion. A denied acquisition is an
-- ordinary result and can safely participate in a deferred release.
def Pool.issue (s : Pool) (h : Handle) (want : Kind) : Option (Pool × Handle) := do
  let some k := h | return (s,none)
  let some c := s.cells.lookup k.generation | return (s,none)
  if !VetTickets.allowed c.book k.ticket want then return (s,none)
  guard (s.count c.shape < 2^64-1)
  let book := c.book.issue want
  return ((s.bump c.shape).insert k.generation {c with book},
    some ⟨k.generation,⟨book.last,want⟩⟩)

structure Disposal where
  next : Pool
  reclaim : Option (Window × Handle)

def losesPin (b b' : VetTickets.Book) := VetOwnership.pinned b.cell && !VetOwnership.pinned b'.cell

-- A weak handle still validates after expiry, but can never expose
-- the freed window. Only the falling edge of the pin bit owns cleanup.
def Pool.close (s : Pool) (h : Handle) : Disposal :=
  match h with
  | none => ⟨s,none⟩
  | some k => match s.cell k with
    | none => ⟨s,none⟩
    | some c =>
      let after := c.book.close k.ticket
      let next := if after.active.isEmpty then
          {s with cells := s.cells.filter (·.1 != k.generation)}
        else s.insert k.generation {c with book := after}
      ⟨next,if losesPin c.book after then some (c.data,c.child) else none⟩

def Pool.access (s : Pool) (src : Nat) (write : Bool) : Option Cell := do
  let k ← s.atSlot src
  guard (k.ticket.kind == .write || (!write && k.ticket.kind == .read))
  return ← s.cell k

def Cell.view (c : Cell) (write : Bool) : Window :=
  {c.data with owner := none, mutable := write}

end Production.Standard.Tickets
