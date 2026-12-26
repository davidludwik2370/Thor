import P3GeneralSourceArrayStorage

namespace Production.Standard.General.Source.Raw.Slot
open PartC (Site Value Ref)
open Control Resolved.Core
set_option autoImplicit false

-- A pointer stores one relocation, including the allocation generation
-- and interior offset. It cannot be constructed by an integer cast.
-- Ordinary addresses require write permission and carry no release right.
def pointerImage (r : Ref) : Value :=
  ⟨Types.pointerWord.layout.identity,List.replicate 8 0,[(0,r)]⟩

def addressOf (ty : Calls.Ty) (x : Item) : Option Value := do
  let w ← match x with
    | .backing slot => pure slot
    | .cell t slot => do guard (t == ty); pure slot
    | .scalarSlot rep slot => do guard (rep.abi == .base ty); pure slot
    | _ => none
  guard (w.size == ty.width)
  let loan ← w.project 0 w.size true
  return pointerImage loan.base

def pointed (ty : Calls.Ty) (raw : Value) : Option Window := do
  let [(0,r)] := raw.references | none
  guard (raw == pointerImage r)
  return ⟨r,ty.width,true,none⟩

theorem borrowed {ty w v} (ok : addressOf ty (.cell ty w) = some v) :
    w.mutable ∧ w.size = ty.width ∧
    pointed ty v = some {w with owner := none} := by
  cases w with
  | mk base size access owner =>
    cases access <;> by_cases h : size = ty.width <;>
      simp [addressOf,Window.project,guard,h,Alternative.failure] at ok
    subst v
    simp [pointed,pointerImage,h,guard]

def takeAddress (ty : Calls.Ty) (x : Item) : Term Item :=
  match addressOf ty x with
  | some raw => values [.data (.record raw)]
  | none => Resolved.malformed "address of non-writable place"

-- The pointer cell and the referenced object are distinct. Reading
-- the former never snapshots the latter. The ordinary load or store
-- observes whether that generation of storage is still present.
def dereference (p : Site) (ty : Calls.Ty) (role : Wiring.Role) (v : Value)
    (elem : Ground) : Term Item :=
  match pointed ty v with
  | none => .action (.opaque p none (Resolved.malformed "no live pointer target"))
  | some w =>
    match ofType elem,role with
    | some (s@(.fixed ..)),.value => snapshot p s w
    | some (.fixed ..),.place true _ => values [.backing w]
    | _,.value => operations.prim p .load [.cell ty w]
    | _,.place true _ => values [.cell ty w]
    | _,_ => Resolved.malformed "pointer destination"

end Production.Standard.General.Source.Raw.Slot
