import P3GeneralSourceShareScope

namespace Production.Standard.General.Source.Raw.Sharing
open PartC (Ref Site)
open VetTickets (Book Event Ticket play Valid)
open Tickets (History Tracks Pool)
set_option autoImplicit false

variable {s : Store} {f : Family} {before : Pool} {r : Ref}
    {b : VetTickets.Book} {es : List Event} {n : Nat}

-- Connect actual access at the selected base type to the history
-- theorem. Copying the caller's key to the transient slot cannot add
-- rights. An access must also have the correct payload depth.
theorem rights (start : Tracks before r b) (path : History r before es (s.pool f) n)
    {t : Ticket} {write : Bool} {c : Tickets.Cell}
    (ok : access s f (some ⟨r,t⟩) write = some c) :
    c.shape = f.shape ∧ t ∈ (play b es).active ∧
    (t.kind = .write ∨ (write = false ∧ t.kind = .read)) := by
  let tmp := (s.pool f).bind 0 (some ⟨r,t⟩)
  have track : Tracks tmp r (play b es) := (Tickets.history start path).1
  have atKey : tmp.atSlot 0 = some ⟨r,t⟩ := by simp [tmp,Pool.bind,Pool.atSlot]
  obtain ⟨cell,active,eq⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at eq
  obtain ⟨shape,rfl⟩ := eq
  exact ⟨shape,(Tickets.guardRights track (.nil tmp) atKey write).mp (by rw [active]; rfl)⟩

-- Even an unavailable allocator cannot turn a denied upgrade into a
-- failure, a live ticket or a state change.
theorem denied (start : Tracks before r b) (path : History r before es (s.pool f) n)
    (valid : Valid b) (zero : b.count .strong = 0) (t : Ticket)
    (io : Support) (p : Site) :
    (issue io p f (some ⟨r,t⟩) .strong).run s = some (.ok none,s) := by
  have refused := Tickets.noUpgrade start path valid zero t
  change (grant io p f ((s.pool f).issue (some ⟨r,t⟩) .strong)).run s = _
  rw [refused]
  rfl

end Production.Standard.General.Source.Raw.Sharing
