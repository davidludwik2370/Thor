import P3HostAlignment

/- Prepending any finite amount of administrative work preserves
   the job. Remember the source clock to keep time-dependent choices
   unchanged when executing the real instructions. -/
namespace Production.Host.Alignment
open PartC
set_option autoImplicit false

def countdown (p : Process) : Nat ⊕ Cursor p → Tick (Nat ⊕ Cursor p)
  | .inl 0 => .advance none (.inr (beginAt p))
  | .inl (n+1) => .advance none (.inl n)
  | .inr c =>
    match tick c with
    | .advance e s => .advance e (.inr (move c s))
    | .halt why final => .halt why final

def padded (p : Process) (n : Nat) : Process :=
  ⟨Nat ⊕ Cursor p,.inl n,fun _ => countdown p⟩

def waiting (p : Process) (n k t : Nat) : Cursor (padded p n) := ⟨t,.inl k⟩
def active (p : Process) (n t : Nat) (c : Cursor p) : Cursor (padded p n) := ⟨t,.inr c⟩

theorem starts (p n k t) :
    ∃ u, Quiet (waiting p n k t) (active p n u (beginAt p)) := by
  induction k generalizing t with
  | zero =>
    exact ⟨t+1,.step (r := Sum.inr (beginAt p)) rfl (.stay _)⟩
  | succ k ih =>
    obtain ⟨u,later⟩ := ih (t+1)
    exact ⟨u,.step (r := Sum.inl k) rfl later⟩

def padding (p : Process) (n : Nat) : Rel p (padded p n) :=
  fun x y => ∃ t, Quiet y (active p n t x)

theorem aligned (p : Process) (n : Nat) : Align (padding p n) := by
  rintro a b ⟨t,quiet⟩
  refine ⟨a,active p n t a,.stay _,quiet,?_⟩
  cases h : tick a with
  | halt why final =>
    apply Pair.halt h
    change countdown p (.inr a) = _
    simp only [countdown,h]
    rfl
  | advance ev state =>
    refine .more (s := Sum.inr (move a state)) h ?_ ⟨t+1,.stay _⟩
    change countdown p (.inr a) = _
    simp only [countdown,h]
    rfl

theorem insensitive (p n) : Equivalent p (padded p n) :=
  ⟨padding p n, aligned p n, starts p n n 0⟩

example (p n) : (padded p n).result = p.result := (exactResult (insensitive p n)).symm
example (p n) : (padded p n).Continues ↔ p.Continues := (bothDiverge (insensitive p n)).symm

end Production.Host.Alignment
