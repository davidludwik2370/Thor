import P3TicketProofs

/- Count releases of the payload, independently of slot copies, weak
   references or updates in other cells. The trace is a projection on
   one allocated generation, not a bound on the number of operations. -/
namespace Production.Standard.Tickets
open PartC (Ref)
open VetTickets (Ticket Event play step Valid)
set_option autoImplicit false

inductive History (r : Ref) : Pool → List Event → Pool → Nat → Prop where
  | nil (s) : History r s [] s 0
  | acquire {s mid u t k h es n} :
      s.issue (some ⟨r,t⟩) k = some (mid,h) →
      History r mid es u n → History r s (.acquire t k::es) u n
  | release {s u es n} (t : Ticket) :
      History r (s.close (some ⟨r,t⟩)).next es u n →
      History r s (.release t::es) u ((s.close (some ⟨r,t⟩)).reclaim.isSome.toNat + n)
  | other {s mid u es n} :
      (s.cells.lookup r).map Cell.book = (mid.cells.lookup r).map Cell.book →
      History r mid es u n → History r s es u n

variable {s u : Pool} {r : Ref} {b : VetTickets.Book} {es : List Event} {n : Nat}

theorem History.alias (dst : Nat) (h : Handle) (later : History r (s.bind dst h) es u n) :
    History r s es u n := .other (mid := s.bind dst h) rfl later

theorem History.unrelated {a : Ref} (sep : r ≠ a) (c : Cell)
    (later : History r (s.insert a c) es u n) : History r s es u n :=
  .other (by rw [separate s a c sep]) later

theorem acquireKeeps (book : VetTickets.Book) (t : Ticket) (k : VetTickets.Kind) :
    losesPin book (step book (.acquire t k)) = false := by
  by_cases h : VetTickets.allowed book t k
  · have owner : book.count .strong ≠ 0 := by
      simp [VetTickets.allowed,VetTickets.canIssue] at h
      exact h.2.1
    simp [losesPin,step,h,VetOwnership.pinned,VetTickets.Book.cell,VetTickets.issued,owner]
  · simp [losesPin,step,h]

theorem history (start : Tracks s r b) (trace : History r s es u n) :
    Tracks u r (play b es) ∧ n = VetTickets.destructions b es := by
  induction trace generalizing b with
  | nil => exact ⟨start,rfl⟩
  | @acquire s mid u t k h es n call _ ih =>
    obtain ⟨last,count⟩ := ih (issue start call).1
    refine ⟨last,?_⟩
    rw [VetTickets.destructions, count]
    have same := acquireKeeps b t k
    unfold losesPin at same
    simp only [same,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
  | @release s u es n t _ ih =>
    have one := close start t
    obtain ⟨last,count⟩ := ih one.1
    refine ⟨last,?_⟩
    rw [VetTickets.destructions, one.2,count]
    dsimp only [losesPin]
    cases VetOwnership.pinned b.cell <;>
      cases VetOwnership.pinned (step b (.release t)).cell <;> rfl
  | @other s mid u es n same _ ih =>
    apply ih
    unfold Tracks at *
    cases a : s.cells.lookup r <;> cases z : mid.cells.lookup r <;> simp_all

theorem onePayload {dst ty child w}
    (trace : History w.base (s.install dst ty child w) es u n) :
    let last := play VetTickets.initial es
    Tracks u w.base last ∧ Valid last ∧ n + (VetOwnership.pinned last.cell).toNat = 1 := by
  obtain ⟨endpoint,count⟩ := history (created s dst ty child w) trace
  obtain ⟨v,_,total⟩ := VetTickets.account _ es VetTickets.initial_valid
  exact ⟨endpoint,v,count ▸ total⟩

theorem neverAgain (state : Tracks s r b) (trace : History r s es u n)
    (t : Ticket) (old : t.id ≤ b.last) (dead : t ∉ b.active) :
    u.cell ⟨r,t⟩ = none := by
  have expired := VetTickets.expired_forever b es t old dead
  have missing := mt (alive (history state trace).1).mp expired
  simpa using missing

theorem noUpgrade (state : Tracks s r b) (trace : History r s es u n)
    (valid : Valid b) (zero : b.count .strong = 0) (t : Ticket) :
    u.issue (some ⟨r,t⟩) .strong = some (u,none) := by
  have endState := (history state trace).1
  have zero' := VetTickets.no_resurrection b es valid zero
  unfold Tracks at endState
  cases hit : u.cells.lookup r with
  | none => simp [Pool.issue,hit]
  | some c =>
    simp only [hit] at endState
    have denied : VetTickets.allowed c.book t .strong = false := by
      simp [endState,VetTickets.allowed,VetTickets.canIssue,zero']
    simp [Pool.issue,hit,denied]

-- A slot may still contain the bits of a released guard. Access requires
-- both the proper role and membership in the final generation's book.
theorem guardRights (state : Tracks s r b) (trace : History r s es u n)
    {slot : Nat} {t : Ticket} (atEnd : u.atSlot slot = some ⟨r,t⟩) (write : Bool) :
    (u.access slot write).isSome ↔ t ∈ (play b es).active ∧
      (t.kind = .write ∨ (write = false ∧ t.kind = .read)) := by
  have live := alive (t := t) (history state trace).1
  cases role : t.kind <;> cases write <;>
    simp [Pool.access,atEnd,guard,role,live]

end Production.Standard.Tickets
