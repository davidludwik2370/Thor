import CallStack

namespace Practical.Calls.Table
open Stack
set_option autoImplicit false

-- A finite inductive certificate can cover an unbounded stack. A row
-- carries both the input and current state. Return rows are derived from
-- actual instructions, so a guessed empty postcondition cannot hide done.
variable {K S : Type} [DecidableEq K] [DecidableEq S]

structure Row (K S : Type) where
  key : K
  entry : S
  now : S
  deriving DecidableEq

abbrev Rows (K S : Type) := List (Row K S)
structure Block (K S : Type) where
  moves : K → S → List (Move K S)
  legal : K → S → Move K S → Bool

def program (b : Block K S) : Stack.Code K S where
  next k s i := let xs := b.moves k s
                (xs[i]?.or xs.head?).getD .gap
  legal k s m := b.legal k s m

def atEnd : Move K S → Bool
  | .done => true
  | _ => false

def ends (b : Block K S) (r : Row K S) := (b.moves r.key r.now).any atEnd

def summary (b : Block K S) (rows : Rows K S) : Spec K S where
  enter k s := ⟨k,s,s⟩ ∈ rows
  here k e s := ⟨k,e,s⟩ ∈ rows
  post k e s := ⟨k,e,s⟩ ∈ rows ∧ ends b ⟨k,e,s⟩

def follows (b : Block K S) (rows : Rows K S) (r : Row K S) : Move K S → Bool
  | .step s => decide (Row.mk r.key r.entry s ∈ rows)
  | .invoke k args resume =>
    decide (Row.mk k args args ∈ rows) && rows.all fun child =>
      if child.key = k ∧ child.entry = args ∧ ends b child then
        decide (Row.mk r.key r.entry (resume child.now) ∈ rows)
      else true
  | .done | .trap => true
  | .gap => false

def check (b : Block K S) (rows : Rows K S) := rows.all fun r =>
  let ms := b.moves r.key r.now
  !ms.isEmpty && ms.all fun m => b.legal r.key r.now m && follows b rows r m

variable {b : Block K S} {rows : Rows K S}

omit [DecidableEq K] [DecidableEq S] in
theorem covered {k s} (nonempty : !(b.moves k s).isEmpty) (i : Nat) :
    (program b).next k s i ∈ b.moves k s := by
  simp only [program]
  cases found : (b.moves k s)[i]? with
  | some m => exact List.mem_of_getElem? found
  | none =>
    cases h : b.moves k s with
    | nil => simp [h] at nonempty
    | cons m ms => exact List.mem_cons_self

theorem closed (ok : check b rows) : Closed (program b) (summary b rows) := by
  refine ⟨fun _ _ h => h,?_⟩
  intro k e s here i
  have good := List.all_eq_true.mp ok ⟨k,e,s⟩ here
  obtain ⟨nonempty,approved⟩ := Bool.and_eq_true_iff.mp good
  have mem := covered (b := b) (k := k) (s := s) nonempty i
  obtain ⟨legal,follow⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp approved _ mem)
  refine ⟨legal,?_,fun done => ⟨here,List.any_eq_true.mpr ⟨_,mem,by rw [done]; rfl⟩⟩⟩
  cases op : (program b).next k s i <;> rw [op] at follow
  · simp only [follows,decide_eq_true_eq] at follow; exact follow
  · rename_i child args resume
    obtain ⟨start,all⟩ := Bool.and_eq_true_iff.mp follow
    simp only [decide_eq_true_eq] at start
    refine ⟨start,?_⟩
    rintro out ⟨present,finished⟩
    have go := List.all_eq_true.mp all ⟨child,args,out⟩ present
    rw [ite_eq_left ⟨rfl,rfl,finished⟩] at go
    simp only [decide_eq_true_eq] at go
    exact go
  · trivial
  · trivial
  · contradiction

-- Search is external to the local proof. Never promote a partial or
-- oscillating approximation, even when its last row looks plausible.
def search (b : Block K S) (advance : Rows K S → Option (Rows K S)) :
    Nat → Rows K S → Option (Rows K S)
  | 0,_ => none
  | n+1,x => do
    let y ← advance x
    if y = x then if check b x then some x else none
    else search b advance n y

theorem accepted {f n seed} (hit : search b f n seed = some rows) :
    f rows = some rows ∧ Closed (program b) (summary b rows) := by
  induction n generalizing seed with
  | zero => contradiction
  | succ n ih =>
    simp only [search] at hit
    cases got : f seed with
    | none => rw [got] at hit; contradiction
    | some y =>
      simp only [got,Option.bind_eq_bind,Option.bind] at hit
      by_cases h : y = seed
      · subst y
        simp only [ite_true] at hit
        split at hit
        · rename_i pass
          cases hit
          exact ⟨got,closed pass⟩
        · contradiction
      · rw [ite_eq_right h] at hit
        exact ih hit

def certify (b : Block K S) (f : Rows K S → Option (Rows K S)) (n : Nat)
    (seed : Rows K S) (root : K) (input : S) :=
  (search b f n seed).any fun rs => decide (Row.mk root input input ∈ rs)

theorem safe {f n seed root input} (ok : certify b f n seed root input)
    {q} (ran : Prefix (program b) root input q) (i : Nat) :
    (program b).legal q.key q.now ((program b).next q.key q.now i) ∧
      (program b).next q.key q.now i ≠ .gap := by
  unfold certify at ok
  cases hit : search b f n seed with
  | none => rw [hit] at ok; contradiction
  | some rs =>
    simp only [hit,Option.any,decide_eq_true_eq] at ok
    exact attempted (accepted hit).2 ok ran i

end Practical.Calls.Table
