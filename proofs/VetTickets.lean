/-
One shared cell. A logical ticket is identified by its generation and kind,
independent of the physical slot used by a pool. Copies share one ticket.
-/
import VetOwnership

namespace VetTickets
open VetOwnership

inductive Kind where
  | strong | weak | read | write
  deriving DecidableEq, Repr

structure Ticket where
  id : Nat
  kind : Kind
  deriving DecidableEq, Repr

structure Book where
  last : Nat
  active : List Ticket
  deriving DecidableEq

def initial : Book := ⟨1,[⟨1,.strong⟩]⟩
def Book.count (b : Book) (k : Kind) := b.active.countP (fun x => x.kind == k)
def Book.cell (b : Book) : Cell := ⟨b.count .strong,b.count .read,b.count .write != 0⟩
def Book.issue (b : Book) (k : Kind) : Book := ⟨b.last+1,⟨b.last+1,k⟩::b.active⟩
def Book.close (b : Book) (t : Ticket) : Book := {b with active := b.active.erase t}

def Valid (b : Book) : Prop :=
  b.active.Nodup ∧ (∀ t ∈ b.active, t.id ≤ b.last) ∧
  b.count .write ≤ 1 ∧ b.cell.consistent

theorem initial_valid : Valid initial := by
  simp [Valid,initial,Book.cell,Book.count,Cell.consistent]

theorem issued (b : Book) (k j : Kind) :
    (b.issue k).count j = b.count j + if k = j then 1 else 0 := by
  simp [Book.issue,Book.count,List.countP_cons]

theorem closed (b : Book) (t : Ticket) (present : t ∈ b.active) (j : Kind) :
    b.count j = (b.close t).count j + if t.kind = j then 1 else 0 := by
  have h := (List.perm_cons_erase present).countP_eq (fun x => x.kind == j)
  simpa [Book.close,Book.count,List.countP_cons] using h

-- Only a live owner can issue guards or a weak reference. Upgrade
-- additionally requires that a strong ticket still exists.
def canIssue (fromKind k : Kind) (owners readers writer : Bool) : Bool :=
  owners && match k with
    | .strong => fromKind == .strong || fromKind == .weak
    | .weak => fromKind == .strong
    | .read => fromKind == .strong && !writer
    | .write => fromKind == .strong && !writer && !readers

def allowed (b : Book) (fromTicket : Ticket) (k : Kind) :=
  b.active.contains fromTicket && canIssue fromTicket.kind k
    (b.count .strong != 0) (b.count .read != 0) (b.count .write != 0)

inductive Event where
  | acquire (source : Ticket) (want : Kind)
  | release (t : Ticket)

def step (b : Book) : Event → Book
  | .acquire t k => if allowed b t k then b.issue k else b
  | .release t => if b.active.contains t then b.close t else b

theorem acquire_rule (b : Book) (t : Ticket) (k : Kind) (h : allowed b t k)
    (one : b.count .write ≤ 1) :
    Change b.cell (b.issue k).cell ∧ (b.issue k).count .write ≤ 1 := by
  have owners : b.count .strong ≠ 0 := by
    simp [allowed,canIssue] at h
    exact h.2.1
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero owners
  cases k with
  | strong =>
    simp only [Book.cell,issued,hs]
    simp
    exact ⟨.retain _ _ _,by omega⟩
  | weak =>
    simp [Book.cell,issued]
    exact ⟨.same _,by omega⟩
  | read =>
    simp [allowed,canIssue] at h
    have noWriter : b.count .write = 0 := by grind
    simp [Book.cell,issued,hs,noWriter]
    exact .read _ _
  | write =>
    simp [allowed,canIssue] at h
    have noWriter : b.count .write = 0 := by grind
    have noReader : b.count .read = 0 := by grind
    simp [Book.cell,issued,hs,noWriter,noReader]
    exact .write _

theorem close_rule (b : Book) (t : Ticket) (h : t ∈ b.active)
    (one : b.count .write ≤ 1) (consistent : b.cell.consistent) :
    Change b.cell (b.close t).cell ∧ (b.close t).count .write ≤ 1 := by
  have s := closed b t h .strong
  have r := closed b t h .read
  have w := closed b t h .write
  cases hk : t.kind <;> simp [hk] at s r w
  · rw [w] at one
    simp only [Book.cell,s,r,w]
    exact ⟨.release _ _ _,one⟩
  · rw [w] at one
    simp only [Book.cell,s,r,w]
    exact ⟨.same _,one⟩
  · rw [w] at one
    have noWriter : (b.close t).count .write = 0 := by
      simp [Cell.consistent,Book.cell,r,w] at consistent
      exact consistent
    simp [Book.cell,s,r,w,noWriter]
    exact .closeRead _ _
  · have noWriter : (b.close t).count .write = 0 := by omega
    have noReader : (b.close t).count .read = 0 := by
      simpa [Cell.consistent,Book.cell,r,w] using consistent
    simp [Book.cell,s,r,w,noWriter,noReader]
    exact .closeWrite _

theorem corresponds (b : Book) (valid : Valid b) (e : Event) :
    Change b.cell (step b e).cell ∧ Valid (step b e) := by
  obtain ⟨unique,bound,one,consistent⟩ := valid
  cases e with
  | acquire t k =>
    simp only [step]
    split
    next allowed =>
      obtain ⟨change,next⟩ := acquire_rule b t k allowed one
      refine ⟨change,?_,?_,next,(borrow_step consistent change).1⟩
      · apply List.nodup_cons.mpr
        exact ⟨fun h => Nat.not_succ_le_self _ (bound _ h),unique⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | prev
        · exact Nat.le_refl _
        · exact Nat.le_succ_of_le (bound x prev)
    next => exact ⟨.same _,unique,bound,one,consistent⟩
  | release t =>
    simp only [step,List.contains_iff_mem]
    split
    next present =>
      obtain ⟨change,next⟩ := close_rule b t present one consistent
      exact ⟨change,unique.erase _,fun x m => bound x (List.erase_subset m),next,
        (borrow_step consistent change).1⟩
    next => exact ⟨.same _,unique,bound,one,consistent⟩

end VetTickets

namespace VetTickets
open VetOwnership

def play (b : Book) (events : List Event) := events.foldl step b

def destructions (b : Book) : List Event → Nat
  | [] => 0
  | e :: rest =>
    let next := step b e
    (if pinned b.cell && !pinned next.cell then 1 else 0) + destructions next rest

-- Count the falling edge of the pin bit. There is exactly one such edge
-- when the payload dies, even with outstanding weak tickets.
theorem account (b : Book) (events : List Event) (valid : Valid b) :
    Valid (play b events) ∧ History b.cell (play b events).cell ∧
    destructions b events + (pinned (play b events).cell).toNat = (pinned b.cell).toNat := by
  induction events generalizing b with
  | nil => exact ⟨valid,.refl,by simp [play,destructions]⟩
  | cons e rest ih =>
    obtain ⟨change,v⟩ := corresponds b valid e
    obtain ⟨last,h,count⟩ := ih _ v
    have append (a c d : Cell) (first : Change a c) (later : History c d) :
        History a d := by
      induction later with
      | refl => exact .tail .refl first
      | tail _ hop prev => exact .tail prev hop
    refine ⟨last, append _ _ _ change h, ?_⟩
    change destructions b (e::rest) + (pinned (play (step b e) rest).cell).toNat = _
    rw [destructions,Nat.add_assoc,count]
    have closed := payload_lifetime (.tail .refl change)
    cases x : pinned b.cell <;> cases y : pinned (step b e).cell <;> simp_all

theorem no_resurrection (b : Book) (events : List Event) (valid : Valid b)
    (zero : b.count .strong = 0) : (play b events).count .strong = 0 :=
  (borrow_history valid.2.2.2 (account b events valid).2.1).2 zero

theorem expired_forever (b : Book) (events : List Event) (t : Ticket)
    (old : t.id ≤ b.last) (expired : t ∉ b.active) : t ∉ (play b events).active := by
  induction events generalizing b with
  | nil => exact expired
  | cons e rest ih =>
    apply ih (step b e)
    · cases e <;> simp only [step] <;> split
      · exact Nat.le_succ_of_le old
      all_goals exact old
    · cases e <;> simp only [step] <;> split
      · intro h
        rcases List.mem_cons.mp h with h|h
        · rw [h] at old
          exact Nat.not_succ_le_self _ old
        · exact expired h
      · exact expired
      · exact fun h => expired (List.erase_subset h)
      · exact expired

theorem copied_ticket_closes_once (b : Book) (events : List Event) (t : Ticket)
    (valid : Valid b) (active : t ∈ b.active) :
    let endBook := play (step b (.release t)) events
    step endBook (.release t) = endBook ∧ ∀ k, step endBook (.acquire t k) = endBook := by
  have retired := expired_forever (b.close t) events t
    (valid.2.1 t active) (valid.1.not_mem_erase)
  simp [step,allowed,active,retired]

end VetTickets

namespace VetTickets
open VetOwnership

-- A small language for the guards actually used in the library. Rendering
-- and evaluation traverse the same syntax. Inputs mean nonzero counts.
inductive Gate where
  | owners | readers | writer
  | neg (p : Gate)
  | both (p q : Gate)

def evalGate (s r w : Bool) : Gate → Bool
  | .owners => s
  | .readers => r
  | .writer => w
  | .neg p => !evalGate s r w p
  | .both p q => evalGate s r w p && evalGate s r w q

def render : Gate → String
  | .owners => "owners"
  | .readers => "readers"
  | .writer => "writer"
  | .neg p => "!" ++ render p
  | .both p q => "(" ++ render p ++ " && " ++ render q ++ ")"

def readGate := Gate.neg .writer
def writeGate := Gate.both (.neg .writer) (.neg .readers)
def upgradeGate := Gate.owners
def destroyGate := Gate.both (.neg .owners) writeGate

theorem owner_present (b : Book) (t : Ticket) (present : t ∈ b.active)
    (kind : t.kind = .strong) : b.count .strong ≠ 0 := by
  simp [closed b t present .strong,kind]

-- A current strong handle already supplies the nonzero-owners premise.
theorem library_guards (s r w : Bool) :
    evalGate s r w readGate = canIssue .strong .read true r w ∧
    evalGate s r w writeGate = canIssue .strong .write true r w ∧
    evalGate s r w upgradeGate = canIssue .weak .strong s r w ∧
    evalGate s r w destroyGate = !(s || r || w) := by
  cases s <;> cases r <;> cases w <;> decide

theorem destroy_exact (c : Cell) :
    evalGate (c.strong != 0) (c.readers != 0) c.writing destroyGate = !pinned c :=
  (library_guards ..).2.2.2

def emit : IO Unit := do
  IO.println "// Generated by tools/check_vet_proof.py --write from VetTickets.lean. Do not edit."
  IO.println "package shared"
  for (name,p) in [("can_read",readGate), ("can_write",writeGate),
                   ("can_upgrade",upgradeGate), ("unpinned",destroyGate)] do
    IO.println "\n@(private=\"package\")"
    IO.println s!"{name} :: #force_inline proc(owners, readers, writer: bool) -> bool \{"
    IO.println ("    return " ++ render p)
    IO.println "}"

end VetTickets
