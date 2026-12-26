import P3GeneralRecorded
import P3RowSound

/- Source provenance for the closed caller language. Keys are actual
   declaration sites from Caller.parse, not spellings or offsets at use.
   Each such declaration is reached at most once in this straight-line
   and branching fragment. Loops over rows vary the projected index. -/
namespace Production.Standard.General.History.Origins
open PartC (Site)
open Lifetime Contracts.Rows.Caller
set_option autoImplicit false

def localAt (key : Site) : Slot := General.slot (key,[]) false 0

-- A view retains the origin of its owning row. Look for a unique
-- declaration in the selected script, never in another branch.
def borrows (code : List Op) (key : Site) : List (Site × Nat) :=
  code.filterMap fun
    | .row _ dst parent i => if dst = key then some (parent,i) else none
    | _ => none

def direct (key : Site) (w : Window) (suffix : Route) : AccessPath :=
  ⟨localAt key,.backing :: suffix,w,w.owner,[]⟩

def operand (code : List Op) (s : Cursor) (key : Site) (w : Window)
    (suffix : Route) : Option AccessPath := do
  guard (s.cells.lookup key == some w)
  match borrows code key with
  | [] => return direct key w suffix
  | [(parent,i)] =>
    let row ← s.children.lookup (parent,i)
    guard (row.base == w.base && row.size == w.size && w.owner.isNone)
    return ⟨localAt key,.backing :: suffix,w,row.owner,[localAt parent]⟩
  | _ => none

-- After a successful header read the cursor has already advanced to
-- the next element. Recover the actual index from this continuation.
def dropping (s : Cursor) (w : Window) : Option AccessPath := do
  let .traverse _ key (i+1) _ :: _ := s.todo | none
  guard (s.children.lookup (key,i) == some w)
  return ⟨localAt key,[.backing,.item i,.backing],w,w.owner,[]⟩

def resolve (code : List Op) (s : Cursor) (w : Window) : Option AccessPath :=
  match s.phase with
  | .save _ key i _ => operand code s key w [.item i]
  | .grow _ key _ _ => operand code s key w []
  | .drop _ _ => dropping s w
  | .code =>
    match s.todo with
    | .write _ key i _ :: _ | .show _ key i :: _
    | .row _ _ key i :: _ | .traverse _ key i _ :: _ => operand code s key w [.item i]
    | .grow _ key .. :: _ | .move _ key .. :: _
    | .release _ key :: _ => operand code s key w []
    | _ => none
  | _ => none

variable {scripts : List (List Op)} {external : Entry}

def paths (code : List Op) : Resolve (machine scripts external) :=
  fun q e =>
    match (q.2 : State),accessed e.access with
    | .running cursor,some w => (resolve code cursor w).toList
    | _,_ => []

-- Heap tickets are consulted when validating a route, never used to
-- mint the route. Reissuing a live object cannot refresh an old alias.
theorem alias {code} {s : Cursor} {key} {w : Window} {suffix parent i} {row : Window}
    (bound : s.cells.lookup key = some w)
    (via : borrows code key = [(parent,i)])
    (held : s.children.lookup (parent,i) = some row)
    (ref : row.base = w.base) (size : row.size = w.size) (view : w.owner = none) :
    operand code s key w suffix =
      some ⟨localAt key,.backing :: suffix,w,row.owner,[localAt parent]⟩ := by
  simp [operand,bound,via,held,ref,size,view,guard]

theorem stale {code} {s : Cursor} {key} {w : Window} {suffix parent i} {row : Window} {ticket h}
    (bound : s.cells.lookup key = some w)
    (via : borrows code key = [(parent,i)])
    (held : s.children.lookup (parent,i) = some row)
    (ref : row.base = w.base) (size : row.size = w.size) (view : w.owner = none)
    (old : row.owner = some ticket) :
    ∀ a ∈ operand code s key w suffix, ¬a.current (Flow.reissue h (Production.origin w.base) ticket) := by
  rw [alias bound via held ref size view]
  intro a mem
  cases Option.mem_def.mp mem
  exact Lifetime.expired rfl old h

theorem rowIndex {s : Cursor} {w p key i n todo}
    (next : s.todo = .traverse p key (i+1) n :: todo)
    (member : s.children.lookup (key,i) = some w) :
    dropping s w = some ⟨localAt key,[.backing,.item i,.backing],w,w.owner,[]⟩ := by
  simp [dropping,next,member,guard]

end Production.Standard.General.History.Origins
