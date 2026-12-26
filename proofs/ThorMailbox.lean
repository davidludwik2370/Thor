/- One channel, one matching receiver. Atomic publication includes the
   mutex and signal. A wait step parks the receiver, never the sender.
   A scheduled continuation abstracts away OS ticks and spurious wakes.
   Inline delivery is deferred until the producer joins. -/
namespace ThorMailbox

inductive Phase where
  | armed | waiting | published | ran | joined | destroyed | closed
  deriving DecidableEq, Repr

inductive Event where
  | park | send | cancel | invoke | join | destroy | free
  deriving DecidableEq, Repr

structure Choice where
  remote : Bool
  cancel : Bool

def publish (c : Choice) := if c.cancel then Event.cancel else Event.send

def advance (c : Choice) (waitFirst : Bool) : Phase → Option (Event × Phase)
  | .armed => if c.remote && waitFirst then some (.park,.waiting) else some (publish c,.published)
  | .waiting => some (publish c,.published)
  | .published =>
    if c.cancel then
      if c.remote then some (.join,.joined) else some (.free,.closed)
    else some (.invoke,.ran)
  | .ran => if c.remote then some (.join,.joined) else some (.free,.closed)
  | .joined => some (.destroy,.destroyed)
  | .destroyed => some (.free,.closed)
  | .closed => none

def rank : Phase → Nat
  | .armed => 6 | .waiting => 5 | .published => 4 | .ran => 3
  | .joined => 2 | .destroyed => 1 | .closed => 0

theorem progress (c : Choice) (w : Bool) (s : Phase) :
    match advance c w s with
    | none => s = .closed
    | some (_,r) => rank r < rank s := by
  obtain ⟨a,b⟩ := c
  cases s <;> cases a <;> cases b <;> cases w <;> simp [advance,rank]

def cleanup (c : Choice) : List Event :=
  if c.remote then [.join,.destroy,.free] else [.free]

def expected (c : Choice) : Phase → List Event
  | .armed | .waiting => [publish c] ++ (if c.cancel then [] else [.invoke]) ++ cleanup c
  | .published => (if c.cancel then [] else [.invoke]) ++ cleanup c
  | .ran => cleanup c
  | .joined => [.destroy,.free]
  | .destroyed => [.free]
  | .closed => []

theorem remaining (c : Choice) (w : Bool) (s : Phase) :
    match advance c w s with
    | none => expected c s = []
    | some (e,r) => (if e = .park then [] else [e]) ++ expected c r = expected c s := by
  obtain ⟨a,b⟩ := c
  cases s <;> cases a <;> cases b <;> cases w <;> simp [advance,publish,expected,cleanup]

inductive Run (c : Choice) : Phase → List Event → Prop where
  | finish {s w} : advance c w s = none → Run c s []
  | next {s w e t es} : advance c w s = some (e,t) → Run c t es → Run c s (e::es)

theorem possible (c : Choice) (s : Phase) (waitFirst : Bool) :
    ∃ es, Run c s es ∧ es.head? = (advance c waitFirst s).map Prod.fst := by
  induction s using (measure rank).wf.induction with
  | h s ih =>
    have less := progress c waitFirst s
    cases step : advance c waitFirst s with
    | none => exact ⟨[],.finish step,rfl⟩
    | some pair =>
      obtain ⟨e,t⟩ := pair
      rw [step] at less
      obtain ⟨es,run,_⟩ := ih t less
      exact ⟨e::es,.next step run,rfl⟩

theorem history {c s es} (h : Run c s es) :
    es.filter (· != .park) = expected c s := by
  induction h with
  | @finish s w stop =>
    have a := remaining c w s
    rw [stop] at a
    exact Eq.symm a
  | @next s w e t es step _ ih =>
    have a := remaining c w s
    rw [step] at a
    cases e <;> simp_all

theorem cancel {remote es} (h : Run ⟨remote,true⟩ .armed es) :
    Event.invoke ∉ es ∧ es.filter (· != .park) =
      if remote then [.cancel,.join,.destroy,.free] else [.cancel,.free] := by
  have a := history h
  constructor
  · intro mem
    have x : Event.invoke ∈ es.filter (· != .park) := List.mem_filter.mpr ⟨mem,rfl⟩
    cases remote <;> simp [a,expected,publish,cleanup] at x
  · cases remote <;> exact history h

theorem deliver {remote es} (h : Run ⟨remote,false⟩ .armed es) :
    es.filter (· != .park) =
      if remote then [.send,.invoke,.join,.destroy,.free] else [.send,.invoke,.free] := by
  cases remote <;> exact history h

-- Queue insertion uses the first free physical slot. Receiving clears
-- the head, and moving the cursor reindexes every remaining ticket.
def slot (cap head i : Nat) := (head+i)%cap

theorem ring (cap head i : Nat) (hh : head < cap) (hi : i < cap) :
    slot cap head i = if head+i < cap then head+i else head+i-cap := by
  unfold slot
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem vacant {cap head used i : Nat} (hh : head < cap) (room : used < cap) (live : i < used) :
    slot cap head used ≠ slot cap head i := by
  rw [ring _ _ _ hh room,ring _ _ _ hh (by omega)]
  split <;> split <;> omega

theorem fifo (cap head i : Nat) (hh : head < cap) :
    slot cap head 0 = head ∧ slot cap ((head+1)%cap) i = slot cap head (i+1) := by
  unfold slot
  rw [Nat.add_zero,Nat.mod_eq_of_lt hh,Nat.mod_add_mod, Nat.add_assoc,Nat.add_comm 1]
  exact ⟨rfl,rfl⟩

-- The jobs themselves may complete out of order. The parent controls the
-- ring, and finish is assumed to return the matching job's result.
structure Ring (α : Type) where
  head : Nat
  used : Nat
  cells : Nat → Option α

def Represents (cap : Nat) (r : Ring α) (xs : List α) : Prop :=
  r.head < cap ∧ r.used = xs.length ∧ r.used ≤ cap ∧
  ∀ i < cap, r.cells (slot cap r.head i) = xs[i]?

def insert (cap : Nat) (r : Ring α) (x : α) : Ring α :=
  ⟨r.head,r.used+1,fun j => if j = slot cap r.head r.used then some x else r.cells j⟩

def remove (cap : Nat) (r : Ring α) : Ring α :=
  ⟨(r.head+1)%cap,r.used-1,fun j => if j = r.head then none else r.cells j⟩

theorem inserted {cap r xs} (rep : Represents cap r xs) (x : α) (room : r.used < cap) :
    Represents cap (insert cap r x) (xs ++ [x]) := by
  obtain ⟨hh,hu,_,values⟩ := rep
  refine ⟨hh,by simp [insert,hu],room,?_⟩
  intro i hi
  simp only [insert]
  by_cases same : i = r.used
  · simp [same,hu]
  · have diff : slot cap r.head i ≠ slot cap r.head r.used := by
      rcases Nat.lt_or_gt_of_ne same with lt | gt
      · exact (vacant hh room lt).symm
      · exact vacant hh hi gt
    rw [ite_eq_right diff,values i hi]
    by_cases before : i < xs.length
    · exact (List.getElem?_append_left before).symm
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]

theorem removed {cap r xs} {x : α} (rep : Represents cap r (x::xs)) :
    r.cells r.head = some x ∧ Represents cap (remove cap r) xs := by
  obtain ⟨hh,hu,bound,values⟩ := rep
  rw [List.length_cons] at hu
  refine ⟨?_,Nat.mod_lt _ (by omega),by simp [remove,hu],by simp [remove]; omega,?_⟩
  · have h := values 0 (by omega)
    rwa [(fifo cap r.head 0 hh).1,List.getElem?_cons_zero] at h
  · intro i hi
    simp only [remove,(fifo cap r.head i hh).2]
    by_cases last : i+1 = cap
    · have wrap : slot cap r.head (i+1) = r.head := by
        rw [last,slot,Nat.add_mod_right,Nat.mod_eq_of_lt hh]
      rw [ite_eq_left wrap,List.getElem?_eq_none (by omega)]
    · have diff := vacant (used := i+1) (i := 0) hh (by omega) (by omega)
      rw [(fifo cap r.head i hh).1] at diff
      rw [ite_eq_right diff,values _ (by omega),List.getElem?_cons_succ]

inductive Command (α : Type) where
  | submit (x : α) | receive

inductive Outcome (α : Type) where
  | full | empty | pending | closed | got (x : α) (rest : Outcome α)
  deriving DecidableEq, Repr

-- End of the command list attempts close. Retain all earlier deliveries
-- even if a later operation fails.
def logical (cap : Nat) (xs : List α) : List (Command α) → Outcome α
  | [] => if xs.isEmpty then .closed else .pending
  | .submit x :: more =>
    if xs.length < cap then logical cap (xs ++ [x]) more else .full
  | .receive :: more =>
    match xs with
    | [] => .empty
    | x :: ys => .got x (logical cap ys more)

def physical (cap : Nat) (r : Ring α) : List (Command α) → Outcome α
  | [] => if r.used = 0 then .closed else .pending
  | .submit x :: more =>
    if r.used = cap then .full else physical cap (insert cap r x) more
  | .receive :: more =>
    if r.used = 0 then .empty else
    match r.cells r.head with
    | none => .empty
    | some x => .got x (physical cap (remove cap r) more)

theorem commands {cap r xs} (rep : Represents cap r xs) (ops : List (Command α)) :
    physical cap r ops = logical cap xs ops := by
  induction ops generalizing xs r with
  | nil => cases xs <;> simp [physical,logical,rep.2.1]
  | cons op ops ih =>
    have hu := rep.2.1
    have bound := rep.2.2.1
    cases op with
    | submit x =>
      by_cases room : r.used < cap
      · rw [physical,logical,ite_eq_right (by omega),ite_eq_left (by omega)]
        exact ih (inserted rep x room)
      · rw [physical,logical,ite_eq_left (by omega),ite_eq_right (by omega)]
    | receive =>
      cases xs with
      | nil => simp [physical,logical,hu]
      | cons x xs =>
        obtain ⟨value,rest⟩ := removed rep
        simp [physical,logical,hu,value,ih rest]

theorem queue {cap : Nat} (positive : 0 < cap) (ops : List (Command α)) :
    physical cap ⟨0,0,fun _ => none⟩ ops = logical cap [] ops :=
  commands ⟨positive,rfl,Nat.zero_le _,by simp⟩ ops

end ThorMailbox
