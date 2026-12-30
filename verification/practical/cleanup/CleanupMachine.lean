import CleanupSlots
import CleanupChecked

namespace Practical.Cleanup.Program
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Lifetime Order Publication

inductive Action where
  | alloc (p : Place) (allocator size : Nat)
  | read (p : Place) (offset count : Nat)
  | borrow (dst src : Place) (offset count : Nat)
  | bind (dst : List (Option Place)) (src : List Place)
  | erase (p : Place)
  | mark (i : Nat) (b : Bool)
  | output (operands : List Operand) (promote : Bool)
  | install (dst src : Place)
  | relocate (p : Place) (size : Nat)
  | release (p : Place) (allocator : Option Nat)
  | scoped (p : Place)
  | attach (parent : Place) (offset : Nat) (child : Place)

abbrev Cmd := Code Action
structure State where
  pc : Cursor Action
  data : Store
  names : Safety.BindingEvent := []

def defaultSite : Site := ("control",0,0)

def capture (s : Store) : Action → Option Action
  | .output .. => none  -- cleanup can write a named slot, never replace a frozen return
  | .scoped p => (s.slots.lookup p).map fun v => .release p (some v.arena)
  | a => some a

def fetch (s : Store) (p : Place) := s.slots.lookup p

def jumpTo (next : Cursor Action) (s : Store) (ns : Safety.BindingEvent := []) :
    Instruction State := .advance none none ⟨next,s,ns⟩

def owned (s : Store) (next : Cursor Action) (p : Place) (arena : Nat) (w : Window) : State :=
  ⟨next,put s p (issued w arena),named (some p,issued w arena)⟩

def payload (n : Nat) : Value := ⟨"bytes",List.replicate n 0,[]⟩
def pointer (v : Handle) : Value := ⟨"pointer",List.replicate 8 0,[(0,v.window.base)]⟩

-- Register the actual destination at the step that binds it. Each access
-- below uses the epoch retained in the handle, even after reassignment.
def action (s : Store) (k : Cursor Action) : Action → Option (Instruction State)
  | .alloc p a n => some (.allocate (source p) a 0 (payload n) (owned s k p a))
  | .mark i b => some (jumpTo k (flag s i b))
  | .erase p => some (jumpTo k (clear s p))
  | .output ps mode => do return jumpTo k (← save s ps mode)
  | .bind ps qs => do
    let (t,writes) ← assign s ps qs
    return jumpTo k t (writes.flatMap named)
  | .read p i n => do
    let v ← fetch s p
    return .load (source p) v.window i n "bytes" (fun _ => ⟨k,s,[]⟩)
  | .borrow d p i n => do
    let v ← fetch s p
    let w ← v.window.project i n false
    return jumpTo k (put s d {v with window := w})
  | .release p a => do
    let v ← fetch s p
    guard (a.all (· == v.arena))
    return .release (source p) v.window ⟨k,clear s p,[]⟩
  | .install d p => do
    let v ← fetch s p
    guard ((fetch s d).isNone)
    return .transfer (source p) v.window (owned (clear s p) k d v.arena)
  | .relocate p n => do
    let v ← fetch s p
    return .relocate (source p) v.window v.arena 0 (payload n) (owned s k p v.arena)
  | .attach d i p => do
    let dst ← fetch s d
    let child ← fetch s p
    let addr := (origin dst.window.base,dst.window.base.offset+i)
    let updated := {s with edges := (addr,child)::s.edges.filter (·.1 != addr)}
    return .store (source d) dst.window i (pointer child) ⟨k,updated,[]⟩
  | .scoped _ => none

def edge (s : State) (pick : Bool) :=
  Order.next (capture s.data) (fun i => s.data.flags.lookup i) pick s.pc

def execute (s : State) (pick : Bool) : Option (Instruction State) :=
  match edge s pick with
  | .finish _ => do return .stop (.returned ((← results s.data).map value))
  | .trap => some (.stop (.trapped defaultSite "trap"))
  | .invalid => none
  | .advance k => some (jumpTo k s.data)
  | .perform a k => action s.data k a

def instruction (s : State) (pick : Bool) :=
  (execute s pick).getD (.stop (.failed "unsupported edge"))

def fork : State → Bool
  | ⟨.run (.choose .. :: _) _ _,_,_⟩ => true
  | _ => false

-- Choice is only examined at a choice node. A second, identical child
-- everywhere else would make the cost exponential even on straight lines.
theorem fixed (s : State) (one : fork s = false) : edge s true = edge s false := by
  obtain ⟨pc,data,names⟩ := s
  cases pc with
  | drain _ pending => cases pending <;> rfl
  | run xs =>
    cases xs with
    | nil => rfl
    | cons c rest => cases c <;> first | rfl | contradiction

def machine : Machine where
  Control := State
  pointerBytes := 8
  positive := by decide
  start := fun _ => none
  next s i := instruction s (i != 0)

theorem complete (s : State) (i : Nat) :
    machine.next s i = machine.next s 0 ∨ fork s ∧ machine.next s i = machine.next s 1 := by
  change instruction s (i != 0) = instruction s false ∨ fork s ∧
    instruction s (i != 0) = instruction s true
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    cases pick : fork s with
    | true => exact Or.inr ⟨rfl,rfl⟩
    | false =>
      left
      change instruction s true = _
      simp only [instruction,execute,fixed s pick]

def via : Action → Option Place
  | .read p .. | .release p .. | .relocate p .. | .install _ p | .attach p .. => some p
  | _ => none

-- Pick does not affect which slot a memory instruction uses. A branch
-- node itself is silent. Failed instructions cannot supply a trace row.
def resolve : History.Resolve machine := fun q e =>
  let s : State := q.2
  if (accessed e.access).isNone then [] else
  match edge s false with
  | .perform a _ => ((via a).bind (fun p => (fetch s.data p).map (path p))).toList
  | _ => []

def labels : Labels machine := ⟨resolve,fun _ e => (show State from e.after.2).names⟩

theorem scopedCapture {s : Store} {p v} (found : s.slots.lookup p = some v) (rest pending outer b) :
    edge ⟨.run (.register (.scoped p)::rest) pending outer,s,[]⟩ b =
      .advance (.run rest (.release p (some v.arena)::pending) outer) := by
  apply Order.registered
  simp [capture,found]

theorem lastSlot {s : Store} {p v} (found : fetch s p = some v) (k a) :
    action s k (.release p (some a)) =
      if a = v.arena then some (.release (source p) v.window ⟨k,clear s p,[]⟩) else none := by
  by_cases eq : a = v.arena <;> simp [action,found,eq,guard,failure]

theorem installed {s : Store} {p d v} (found : fetch s p = some v) (k) :
    action s k (.install d p) =
      if (fetch s d).isNone then
        some (.transfer (source p) v.window (owned (clear s p) k d v.arena)) else none := by
  cases hit : fetch s d <;> simp [action,found,hit,guard,failure]

end Practical.Cleanup.Program
