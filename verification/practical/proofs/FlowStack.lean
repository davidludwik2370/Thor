import FlowExit

namespace Practical.Exits
open PartC Production Production.Standard.General Production.Standard.General.Control
set_option autoImplicit false
variable {α Env : Type} {p : Control.Project α}

structure Registration (α : Type) where
  key : Nat
  delayed : Option Site → Term α

-- The lexical location is closed over now. Its read (including any
-- effects) runs on the exit heap, not on the registration heap.
def held (key : Nat) (scope : Env) (action : Env → Option Site → Term α) :
    Registration α := ⟨key,action scope⟩

def install (items : List (Registration α)) (body : Term α) :=
  items.foldr (fun d t => Term.ensure t d.delayed) body

theorem lexical (ds : List (Nat × (Env → Option Site → Term α)))
    (scope : Env) (after : Env → Term α) :
    block after (ds.map (fun d => Statement.later d.2)) scope =
      install (ds.map (fun d => held d.1 scope d.2)) (after scope) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [block, ih, install, held]

abbrev Trace := List (Nat × List Effect)

-- A serial per dynamic registration distinguishes repeated source sites.
-- Each step is a real run against the state left by its predecessor.
inductive Drain (p : Control.Project α) (cause : Exit α) :
    List (Registration α) → Heap → Nat → Trace → Heap → Nat → Prop where
  | empty (h n) : Drain p cause [] h n [] h n
  | step {d : Registration α} {ds h n xs vs t l ys u j}
      (perform : Runs p (d.delayed cause.place) h n xs (.normal vs) t l)
      (tail : Drain p cause ds t l ys u j) :
      Drain p cause (d::ds) h n ((d.key,xs)::ys) u j

theorem drained {ds : List (Registration α)} {h n trace t l body a i es r}
    (work : Runs p body a i es r h n)
    (finishers : Drain p r ds h n trace t l) :
    trace.map Prod.fst = ds.map Registration.key ∧
    Runs p (install ds.reverse body) a i (es ++ trace.flatMap Prod.snd) r t l := by
  induction finishers generalizing body es with
  | empty => exact ⟨rfl, by simpa [install] using work⟩
  | step fire _ ih =>
    obtain ⟨ids,run⟩ := ih (unwind work fire)
    refine ⟨by simp [ids], ?_⟩
    simpa [install, List.reverse_cons, List.foldr_append, List.append_assoc] using run

theorem reverse_once {ds : List (Registration α)} {h n trace t l body a i es r}
    (work : Runs p body a i es r h n) (finishers : Drain p r ds.reverse h n trace t l) :
    trace.map Prod.fst = (ds.map Registration.key).reverse ∧
    Runs p (install ds body) a i (es ++ trace.flatMap Prod.snd) r t l := by
  simpa using drained work finishers

theorem early {body h n es r k j} (work : Runs p body h n es r k j)
    (out : ∀ vs, r ≠ .normal vs) (late : List (Registration α)) (endTerm : Term α) :
    Runs p (sequence body (install late endTerm)) h n es r k j :=
  Control.escape work out _

theorem branch_cleanup {test yes no truth a i gs guard h n es r k j trace t l}
    (ds : List (Registration α))
    (choose : Runs p test a i gs (.normal guard) h n)
    (work : Runs p (if (truth : List α → Bool) guard then yes else no) h n es r k j)
    (done : Drain p r ds.reverse k j trace t l) :
    Runs p (install ds (branch truth test yes no)) a i
      ((gs ++ es) ++ trace.flatMap Prod.snd) r t l :=
  (reverse_once (selected choose work) done).2

end Practical.Exits
