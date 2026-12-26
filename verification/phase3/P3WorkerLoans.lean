import P3PackageSyntax

/- The borrower key is the allocation generation, never the name chosen by
   the caller. A projection keeps this key. Ranges are in owner coordinates.
   An inline action has finished executing but still owes a wait or join. -/
namespace Production.Standard.Workers
open PartC
set_option autoImplicit false

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Span.inside (r : Span) (i : Nat) := r.lo ≤ i ∧ i < r.hi

inductive Mode where
  | read | write | part (bounds : Span) | move
  deriving DecidableEq, Repr

def Mode.fits (n : Nat) : Mode → Bool
  | .part s => s.lo ≤ s.hi && s.hi ≤ n
  | _ => true

def Mode.compatible : Mode → Mode → Bool
  | .read,.read => true
  -- An empty interval still starts a callback but touches no element,
  -- even when its endpoint lies strictly inside the other loan.
  | .part a,.part b => a.lo == a.hi || b.lo == b.hi || a.hi ≤ b.lo || b.hi ≤ a.lo
  | _,_ => false

theorem separate {r t : Span} (good : Mode.compatible (.part r) (.part t))
    {i} (left : r.inside i) : ¬ t.inside i := by
  simp only [Mode.compatible,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at good
  unfold Span.inside at *
  omega

theorem exactlyDisjoint (r t : Span) (left : r.lo ≤ r.hi) (right : t.lo ≤ t.hi) :
    Mode.compatible (.part r) (.part t) = true ↔
      ∀ i, r.inside i → ¬ t.inside i := by
  refine ⟨fun good _ => separate good,fun h => ?_⟩
  specialize h (max r.lo t.lo)
  simp only [Span.inside,Mode.compatible,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at *
  omega

inductive Launch where
  | remote | inlineHere | unavailable
  deriving DecidableEq, Repr

structure Task where
  job : Nat
  allocation : Nat
  mode : Mode
  deriving DecidableEq, Repr

abbrev Active := List Task

def admits (q : Active) (t : Task) : Bool :=
  q.all fun old => old.job != t.job &&
    (old.allocation != t.allocation || old.mode.compatible t.mode)

def reserve (q : Active) (t : Task) (how : Launch) : Option Active :=
  if how != .unavailable && admits q t then some (t::q) else none

def parent (q : Active) (key : Nat) (writing : Bool) : Bool :=
  q.all fun j => j.allocation != key || (!writing && j.mode == .read)

-- Removing an arbitrary job with equal mode, equal callback or even the
-- same allocation would be unsound. Match the exact token and operation.
def complete (q : Active) (id : Nat) (take : Bool) : Option Active := do
  let [t] := q.filter (·.job == id) | none
  guard ((t.mode == .move) == take)
  return q.filter (·.job != id)

theorem allocationFailure (q t) : reserve q t .unavailable = none := by
  simp [reserve]

theorem creationFailure (q t) : reserve q t .inlineHere = reserve q t .remote := by
  rfl

theorem retained {q t k out} (new : reserve q t k = some out) :
    out = t::q ∧ k ≠ .unavailable ∧ parent out t.allocation true = false ∧
    ∀ old ∈ q, old.job ≠ t.job ∧
      (old.allocation = t.allocation → old.mode.compatible t.mode = true) := by
  simp [reserve,admits] at new
  obtain ⟨⟨how,all⟩,rfl⟩ := new
  refine ⟨rfl,how,by simp [parent],?_⟩
  intro old mem
  obtain ⟨key,rest⟩ := all old mem
  exact ⟨key,fun eq => rest.resolve_left (fun d => d eq)⟩

theorem completeExactly {q id take after} (done : complete q id take = some after) :
    (∃ t ∈ q, t.job = id ∧ (t.mode == .move) = take) ∧
    ∀ t, t ∈ after ↔ t ∈ q ∧ t.job ≠ id := by
  unfold complete at done
  cases hit : q.filter (·.job == id) with
  | nil => simp [hit] at done
  | cons t tail =>
    cases tail with
    | cons => simp [hit] at done
    | nil =>
      simp [hit,guard,Option.bind_eq_some_iff] at done
      have mem : t ∈ q.filter (·.job == id) := by simp [hit]
      simp at mem
      obtain ⟨take,rfl⟩ := done
      exact ⟨⟨t,mem.1,mem.2,take⟩,by simp⟩

theorem stillHeld {q id take after t} (done : complete q id take = some after)
    (old : t ∈ q) (other : t.job ≠ id) : parent after t.allocation true = false := by
  have mem := (completeExactly done).2 t |>.mpr ⟨old,other⟩
  cases e : parent after t.allocation true with
  | false => rfl
  | true =>
    have clash := List.all_eq_true.mp e t mem
    simp at clash

-- Floor division with the remainder spread over the initial jobs.
def boundary (size jobs i : Nat) := size / jobs * i + min i (size % jobs)
def piece (size jobs i : Nat) : Span :=
  ⟨boundary size jobs i,boundary size jobs (i+1)⟩

theorem limits {size jobs} (pos : jobs > 0) :
    boundary size jobs 0 = 0 ∧ boundary size jobs jobs = size := by
  simp [boundary,Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt size pos)),Nat.mul_comm,Nat.div_add_mod]

theorem previous {size jobs i j : Nat} (earlier : i < j) :
    (piece size jobs i).hi ≤ (piece size jobs j).lo := by
  unfold piece boundary
  dsimp
  exact Nat.add_le_add (Nat.mul_le_mul_left _ earlier) (by omega)

end Production.Standard.Workers
