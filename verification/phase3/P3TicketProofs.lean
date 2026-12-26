import P3TicketPool

/- Project one generation out of the runtime pool. After the final
   release the physical cell is removed, but the logical book retains
   its serial number. This never permits a newly issued ticket at a
   recycled source slot to match a handle from a different generation. -/
namespace Production.Standard.Tickets
open PartC
set_option autoImplicit false

variable {s u : Pool} {r : Ref} {b : VetTickets.Book} {t : VetTickets.Ticket}
    {k : VetTickets.Kind} {h : Handle}

def Tracks (p : Pool) (atRef : Ref) (book : VetTickets.Book) :=
  match p.cells.lookup atRef with
  | none => book.active = []
  | some c => c.book = book

theorem inserted (p : Pool) (a : Ref) (c : Cell) :
    (p.insert a c).cells.lookup a = some c := by simp [Pool.insert]

theorem erased (cs : List (Ref × Cell)) (a : Ref) :
    (cs.filter (·.1 != a)).lookup a = none := by
  simp
  exact fun _ _ _ h => Ne.symm h

theorem other (cs : List (Ref × Cell)) {a : Ref} (sep : r ≠ a) :
    (cs.filter (·.1 != a)).lookup r = cs.lookup r := by
  induction cs with
  | nil => rfl
  | cons item tail ih =>
    by_cases hit : item.1 = a
    · simp [List.lookup,hit,ih,beq_eq_false_iff_ne.mpr sep]
    · simp [List.lookup,hit,ih]

theorem separate (p : Pool) (a : Ref) (c : Cell) (sep : r ≠ a) :
    (p.insert a c).cells.lookup r = p.cells.lookup r := by
  simp [Pool.insert,List.lookup,beq_eq_false_iff_ne.mpr sep,other _ sep]

theorem created (p : Pool) (dst ty child w) :
    Tracks (p.install dst ty child w) w.base VetTickets.initial := by
  simp [Tracks,Pool.install,Pool.bind,inserted]

theorem initialSlot (p : Pool) (dst ty child w) :
    (p.install dst ty child w).atSlot dst = some ⟨w.base,⟨1,.strong⟩⟩ := by
  simp [Pool.install,Pool.atSlot,Pool.bind]

theorem alive (state : Tracks s r b) :
    (s.cell ⟨r,t⟩).isSome ↔ t ∈ b.active := by
  unfold Tracks at state
  cases hit : s.cells.lookup r with
  | none => simp only [hit] at state; simp [Pool.cell,hit,state]
  | some c =>
    simp only [hit] at state
    by_cases mem : t ∈ b.active <;> simp [Pool.cell,hit,state,mem,guard]

theorem issue (state : Tracks s r b)
    (call : s.issue (some ⟨r,t⟩) k = some (u,h)) :
    Tracks u r (VetTickets.step b (.acquire t k)) ∧
      h = if VetTickets.allowed b t k then some ⟨r,⟨b.last+1,k⟩⟩ else none := by
  unfold Tracks at state
  cases hit : s.cells.lookup r with
  | none =>
    simp only [hit] at state
    simp [Pool.issue,hit] at call
    obtain ⟨rfl,rfl⟩ := call
    simp [Tracks,hit,VetTickets.step,VetTickets.allowed,state]
  | some c =>
    simp only [hit] at state
    subst b
    by_cases ok : VetTickets.allowed c.book t k
    · by_cases room : s.count c.shape < 2^64-1
      · simp [Pool.issue,hit,ok,room,guard] at call
        obtain ⟨rfl,rfl⟩ := call
        simp [Tracks,inserted,VetTickets.step,ok,VetTickets.Book.issue]
      · simp [Pool.issue,hit,ok,room,guard] at call
        contradiction
    · simp [Pool.issue,hit,ok] at call
      obtain ⟨rfl,rfl⟩ := call
      simp [Tracks,hit,VetTickets.step,ok]

theorem close (state : Tracks s r b) (t : VetTickets.Ticket) :
    let after := s.close (some ⟨r,t⟩)
    let target := VetTickets.step b (.release t)
    Tracks after.next r target ∧ after.reclaim.isSome = losesPin b target := by
  unfold Tracks at state
  cases hit : s.cells.lookup r with
  | none =>
    simp only [hit] at state
    simp [Tracks,Pool.close,Pool.cell,hit,VetTickets.step,state,losesPin]
  | some c =>
    simp only [hit] at state
    subst b
    by_cases active : t ∈ c.book.active
    · have cell : s.cell ⟨r,t⟩ = some c := by simp [Pool.cell,hit,active,guard]
      have next : VetTickets.step c.book (.release t) = c.book.close t := by
        simp [VetTickets.step,active]
      simp only [Pool.close,cell,next]
      constructor
      · cases empty : (c.book.close t).active.isEmpty
        · simp [Tracks,inserted]
        · simp [Tracks,erased]
          exact List.isEmpty_iff.mp empty
      · split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.not_eq_true]
    · have cell : s.cell ⟨r,t⟩ = none := by
        simp [Pool.cell,hit,active,guard]
      simp [Tracks,Pool.close,cell,hit,VetTickets.step,active,losesPin]

end Production.Standard.Tickets
