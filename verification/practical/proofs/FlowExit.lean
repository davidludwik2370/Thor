import P3GeneralStatements

namespace Practical.Exits
open PartC Production Production.Standard.General Production.Standard.General.Control
set_option autoImplicit false
variable {α : Type} {p : Control.Project α}

-- One matching break is consumed. All other structured exits propagate.
def consume (label : Site) : Exit α → Exit α
  | .leave pos key => if key = label then .normal [] else .leave pos key
  | r => r

theorem label_step {a h n es r k j} (lab : Site) (work : Runs p a h n es r k j) :
    Runs p (labelled lab a) h n es (consume lab r) k j := by
  unfold labelled
  conv => arg 5; rw [← List.append_nil es]
  apply Control.handle work
  cases r <;> simp [consume]
  all_goals first | exact finish _ _ _ | split <;> exact finish _ _ _

theorem nested {a h n es r k j} (labs : List Site) (work : Runs p a h n es r k j) :
    Runs p (labs.foldl (fun t l => labelled l t) a) h n es
      (labs.foldl (fun x l => consume l x) r) k j := by
  induction labs generalizing a r with
  | nil => exact work
  | cons l labs ih => exact ih (label_step l work)

theorem route (labs : List Site) (r : Exit α) :
    labs.foldl (fun x l => consume l x) r =
      match r with
      | .leave pos key => if key ∈ labs then .normal [] else .leave pos key
      | other => other := by
  induction labs generalizing r with
  | nil => cases r <;> simp
  | cons l ls ih =>
    rw [List.foldl_cons, ih]
    cases r <;> simp [consume]
    grind

-- Default rows are remembered while scanning, not selected eagerly. A
-- matched arm may fall into the immediately following body without a test.
inductive Scan (p : Control.Project α) (lab : Site) (truth : List α → Bool) :
    List (Arm α) → Term α → Heap → Nat → List Effect → Term α → Heap → Nat → Prop where
  | endRows (fallback h n) : Scan p lab truth [] fallback h n [] fallback h n
  | save {body rest old h n es term k j}
      (tail : Scan p lab truth rest (chain lab (⟨none,body⟩::rest)) h n es term k j) :
      Scan p lab truth (⟨none,body⟩::rest) old h n es term k j
  | skipTest {test body rest old h n xs vs t b es term k j}
      (run : Runs p test h n xs (.normal vs) t b) (off : truth vs = false)
      (tail : Scan p lab truth rest old t b es term k j) :
      Scan p lab truth (⟨some test,body⟩::rest) old h n (xs ++ es) term k j
  | hit {test body rest old h n es vs k j}
      (run : Runs p test h n es (.normal vs) k j) (onGuard : truth vs = true) :
      Scan p lab truth (⟨some test,body⟩::rest) old h n es
        (chain lab (⟨some test,body⟩::rest)) k j

theorem search_path {lab truth rows old h n es term k j fs r t l}
    (path : Scan p lab truth rows old h n es term k j)
    (body : Runs p term k j fs r t l) :
    Runs p (search lab truth rows old) h n (es ++ fs) r t l := by
  induction path with
  | endRows => exact body
  | save _ ih => exact ih body
  | skipTest run off _ ih =>
    rw [List.append_assoc]
    simp only [search]
    apply selected run
    simpa [off] using ih body
  | hit run yes =>
    simp only [search]
    apply selected run
    simpa [yes] using body

theorem chain_exit {a : Arm α} {h n es r k j} (lab : Site) (rest : List (Arm α))
    (work : Runs p a.body h n es r k j) (leave : ∀ pos, r ≠ .fall pos lab) :
    Runs p (chain lab (a::rest)) h n es r k j := by
  rw [Control.chain]
  conv => arg 5; rw [← List.append_nil es]
  apply Control.handle work
  cases r with
  | fall pos key =>
    have no : key ≠ lab := by intro eq; exact leave pos (by rw [eq])
    simp only [ite_eq_right no]
    exact finish _ _ _
  | _ => exact finish _ _ _

theorem fall {a : Arm α} {lab rest h n es pos k j fs r t l}
    (body : Runs p a.body h n es (.fall pos lab) k j)
    (next : Runs p (chain lab rest) k j fs r t l) :
    Runs p (chain lab (a::rest)) h n (es ++ fs) r t l := by
  rw [Control.chain]
  apply Control.handle body
  simpa using next

theorem selected_path {lab truth rows old h n es term k j fs r t l}
    (path : Scan p lab truth rows old h n es term k j)
    (body : Runs p term k j fs r t l) (outer : List Site) :
    Runs p ((lab::outer).foldl (fun a x => labelled x a) (search lab truth rows old))
      h n (es ++ fs) ((lab::outer).foldl (fun acc x => consume x acc) r) t l :=
  nested _ (search_path path body)

end Practical.Exits
