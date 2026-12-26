import P3GeneralTextHeader

/- The general sequential allocator uses ticket 0 and a fresh generation
   at every allocation. Inside an inline aggregate, reserve one bit of
   the *logical* pointer slot for whether this very ticket came with the
   header. As elsewhere the address lives in the relocation, never in
   the bytes. There is no extra native field or numeric address. -/
namespace Production.Standard.General.Resolved.Core.Rights
open PartC Control
set_option autoImplicit false

def granted (w : Window) : Bool :=
  w.mutable && w.base.offset == 0 && w.owner == some 0

def mark (w : Window) (v : Value) : Value :=
  if granted w then {v with bits := v.bits.set 0 1} else v

def encode (d : Calls.Datum) : Option Value :=
  match d with
  | .textOwner w | .view w => (Calls.encode d).map (mark w)
  | _ => Calls.encode d

def marked (v : Value) := v.bits.head? == some 1

def strip (v : Value) : Value :=
  if marked v then {v with bits := v.bits.set 0 0} else v

-- Other field kinds can start with any byte. Only header projections
-- pass through this function. A read never recovers cleanup authority.
def read (t : Calls.Ty) (raw : Value) : Option Calls.Datum := do
  let v := strip raw
  match t with
  | .info .text => Text.readHeader v
  | .slice =>
    guard (v.bits.take 8 == List.replicate 8 0)
    Calls.decode .slice v
  | _ => none

-- The store still checks the complete identity, extent, loans and
-- original live ticket. Two copies can only refer to the same ticket.
def permission (raw : Value) (w : Window) : Window :=
  if marked raw then {w with mutable := true, owner := some 0} else w

-- Copying out a complete local string header can forward the existing
-- allocation ticket. A projection borrows the bytes. In either case a
-- ticket is never inferred just from the base or the length.
def localString (slot : Window) (raw : Value) : Option Calls.Datum := do
  let d ← read (.info .text) raw
  match d with
  | .textOwner w =>
    return .textOwner (if granted slot then permission raw w else w)
  | _ => return d

def dispose (p : Site) (t : Calls.Ty) (raw : Value) : Code :=
  match read t raw with
  | some (.textOwner w) => .action (.release p (permission raw w) skip)
  | some (.view w) =>
    if w.base = ⟨0,0,0⟩ ∧ w.size = 0 ∧ !marked raw then skip
    else .action (.release p (permission raw w) skip)
  | some (.record _) => if marked raw then malformed "missing string relocation" else skip
  | _ => malformed "invalid member header"

theorem unmark (w : Window) (v : Value) (zero : v.bits.head? = some 0) :
    strip (mark w v) = v ∧ marked (mark w v) = granted w := by
  rcases v with ⟨ty,_ | ⟨x,xs⟩,refs⟩
  · contradiction
  · simp at zero
    subst x
    by_cases has : granted w <;> simp [strip,marked,mark,has]

theorem sameBlock (raw : Value) (w : Window) :
    (permission raw w).base = w.base ∧ (permission raw w).size = w.size := by
  unfold permission
  split <;> exact ⟨rfl,rfl⟩

theorem noUpgrade {s : Shared} (raw : Value) (w : Window) (absent : w.owner = none)
    (has : (permission raw w).owns s) : marked raw ∧ s.owners.lookup w.base = some 0 := by
  obtain ⟨_,_,⟨t,ticket,ok⟩,_⟩ := has
  unfold permission at ticket
  split at ticket
  · rename_i h
    simp at ticket
    subst t
    rw [(sameBlock raw w).1] at ok
    exact ⟨h,ok⟩
  · rw [absent] at ticket
    contradiction

end Production.Standard.General.Resolved.Core.Rights
