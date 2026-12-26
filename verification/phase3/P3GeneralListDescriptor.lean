import P3GeneralRowRetry
import P3GeneralRowBindingCall

/- One inline dynamic list of integer slices. The place of a descriptor
   is distinct from the allocation named by its current contents.
   The typed store maps canonical inline paths to live descriptor cells.
   It carries the owner ledger, never a cached copy of backing bytes. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor
open PartC Control
set_option autoImplicit false

abbrev Place := General.Slot × Route

structure Pointer where
  place : Place
  writable : Bool
  deriving DecidableEq

-- Capture permission at argument evaluation. Following a backing edge
-- requires the identity of another allocation and a different rule.
def address (root : General.Slot) (path : Route) (access : Authority) : Option Pointer :=
  if .backing ∈ path then none else some ⟨(root,path),(access path).isNone⟩

structure Cell where
  storage : Option Window
  owners : List Window
  deriving DecidableEq

abbrev Store := Place → Option Cell

def reflect (s : State) : Cell := ⟨s.outer,s.rows⟩

-- Reload the descriptor *after* all actuals have been evaluated. Use
-- the current backing image even if a previous read saw another block.
def read (h : Heap) (cells : Store) (loc : Place) : Option State := do
  let c ← cells loc
  let raw := match c.storage with
    | none => some Space.vacant
    | some w => h.shared.objects.lookup w.base
  raw.map (fun v => ⟨h,c.storage,v,c.owners⟩)

def put (cells : Store) (loc : Place) (s : State) : Store :=
  fun probe => if probe = loc then some (reflect s) else cells probe

variable {cells : Store} {loc : Place} {s : State} {h : Heap}

theorem inverse (valid : s.valid) (found : cells loc = some (reflect s)) :
    read s.heap cells loc = some s := by
  have agrees := valid.backing
  unfold Space.Backed at agrees
  cases eq : s.outer with
  | none =>
    rw [eq] at agrees
    simp [read,found,reflect,eq,← show s.block = Space.vacant from agrees]
    rw [← eq]
  | some w =>
    rw [eq] at agrees
    simp [read,found,reflect,eq,agrees.2]
    rw [← eq]

theorem frame (cells : Store) (loc : Place) (s : State) :
    put cells loc s loc = some (reflect s) ∧
    ∀ other, other ≠ loc → put cells loc s other = cells other :=
  ⟨by simp [put],fun _ ne => by simp [put,ne]⟩

theorem reread (cells : Store) (loc : Place) (ok : s.valid) :
    read s.heap (put cells loc s) loc = some s :=
  inverse ok (frame cells loc s).1

theorem unchanged (ok : read h cells loc = some s) :
    s.heap = h ∧ put cells loc s = cells := by
  unfold read at ok
  obtain ⟨c,found,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,_,more⟩ := Option.map_eq_some_iff.mp more
  cases more
  refine ⟨rfl,?_⟩
  funext p
  by_cases same : p = loc
  · subst p; rw [(frame ..).1,found]; rfl
  · exact (frame ..).2 p same

end Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor
