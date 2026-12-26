import P3Subscript

/- A captured indexed place occupies one operand. A lexical slot or a
   known record offset needs no operand. The same permutation applies
   to runtime data, the permission graph and both ownership judgments.
   No synthetic source name can collide with a user's binding. -/
namespace Production.Standard.Calls.Parallel
set_option autoImplicit false

variable {α : Type}

def weave : List Bool → List α → List α → Option (List α)
  | [],[],[] => some []
  | false::ps,v::vs,ds => (weave ps vs ds).map (v::·)
  | true::ps,v::vs,d::ds => (weave ps vs ds).map (fun t => v::d::t)
  | _,_,_ => none

def arrange (ps : List Bool) (st : List α) : Option (List α) := do
  let remaining := st.drop ps.length
  let n := ps.count true
  let ordered ← weave ps (st.take ps.length).reverse (remaining.take n).reverse
  return ordered ++ remaining.drop n

-- The specification pairs each value with its own optional address,
-- independently of the order in which the machine stacks operands.
def pattern (xs : List (α × Option α)) := xs.map (·.2.isSome)
def places (xs : List (α × Option α)) := xs.filterMap Prod.snd
def commits (xs : List (α × Option α)) :=
  xs.flatMap fun x => x.1 :: x.2.toList

theorem addresses (xs : List (α × Option α)) :
    (pattern xs).count true = (places xs).length := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨v,_|d⟩ <;>
      simp [pattern,places] at ih ⊢ <;> omega

theorem order (xs : List (α × Option α)) :
    weave (pattern xs) (xs.map Prod.fst) (places xs) = some (commits xs) := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨v,_|d⟩ <;>
      simp [weave,pattern,places,commits] at ih ⊢ <;> rw [ih] <;> rfl

theorem captured (xs : List (α × Option α)) (tail : List α) :
    arrange (pattern xs) ((xs.map Prod.fst).reverse ++ ((places xs).reverse ++ tail)) =
      some (commits xs ++ tail) := by
  have pop (vs rest : List α) :
      (vs.reverse ++ rest).drop vs.length = rest ∧
      ((vs.reverse ++ rest).take vs.length).reverse = vs := by
    simp
  have count : (pattern xs).length = (xs.map Prod.fst).length := by simp [pattern]
  unfold arrange
  dsimp only
  rw [addresses,count,(pop _ _).1,(pop _ _).2,(pop _ _).2,(pop _ _).1,order]
  rfl

end Production.Standard.Calls.Parallel
