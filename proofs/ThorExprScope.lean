import ThorEvaluation

/- Stacks and closure conversion over the parsed ThorInput expression fragment.
   Keep slice identities and cells as well as scalar slots. Name equality
   never substitutes for symbol equality in a capture list. -/
namespace ThorExprScope
open ThorInput

def lookup (name : Bytes) : List Env → Option Local
  | [] => none
  | e :: es => (resolve name e).or (lookup name es)

theorem prepend (name : Bytes) (e tail : Env) :
    resolve name (e ++ tail) = (resolve name e).or (resolve name tail) := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    simp only [List.cons_append,resolve]
    split
    · rfl
    · exact ih

theorem scopes (name : Bytes) (es : List Env) :
    lookup name es = resolve name es.flatten := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp only [lookup,ih,List.flatten_cons,prepend]

theorem shadow {name : Bytes} {e : Env} {x : Local}
    (hit : resolve name e = some x) (tail : List Env) :
    lookup name (e :: tail) = some x := by rw [lookup,hit]; rfl

def free : Term → List Nat
  | .literal _ => []
  | .localRef n => [n]
  | .neg x | .call _ x => free x
  | .subscript i x => i :: free x
  | .replace _ i j => [i,j]

def layout : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (layout xs).filter (· != x)

theorem member (i : Nat) (xs : List Nat) : i ∈ layout xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [layout]
  | cons x xs ih =>
    by_cases h : i = x <;> simp [layout,ih,h]

theorem distinct (xs : List Nat) : (layout xs).Nodup := by
  induction xs with
  | nil => simp [layout]
  | cons x xs ih =>
    rw [layout,List.nodup_cons]
    exact ⟨by simp,ih.filter _⟩

-- The native scan can carry the node at the first occurrence as payload.
def collect {α : Type} (seen : List Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | p :: rest =>
    if p.1 ∈ seen then collect seen rest
    else p :: collect (p.1 :: seen) rest

theorem order {α : Type} (seen : List Nat) (xs : List (Nat × α)) :
    (collect seen xs).map Prod.fst =
      (layout (xs.map Prod.fst)).filter (fun i => !seen.contains i) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons p xs ih =>
    rw [collect,List.map_cons,layout]
    split
    · rename_i h
      rw [ih,List.filter_cons_of_neg (by simp [h]), List.filter_filter]
      apply List.filter_congr
      intro i _
      by_cases e : i = p.1 <;> simp [e,h]
    · rename_i h
      rw [List.map_cons,ih,List.filter_cons_of_pos (by simp [h]),List.filter_filter]
      congr 1
      apply List.filter_congr
      intro i _
      by_cases e : i = p.1 <;> simp [e]

theorem captures {α : Type} (xs : List (Nat × α)) :
    (collect [] xs).map Prod.fst = layout (xs.map Prod.fst) := by simp [order]

theorem typed {env calls t} (ok : Integer env calls t) :
    ∀ i ∈ free t, visible env .int i = true ∨ visible env .slice i = true := by
  induction ok with
  | literal => simp [free]
  | scalar h => simp [free,h]
  | neg _ ih | call _ _ _ ih => exact ih
  | subscript h _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | rest
    · exact .inr h
    · exact ih i rest
  | replace _ _ h _ k _ =>
    intro i hi
    simp only [free,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact .inr h
    · exact .inr k

theorem source {native raw ps p e t i}
    (read : derive native raw = some ps) (proc : p ∈ ps) (event : e ∈ p.events)
    (operand : t ∈ operands e.op) (captured : i ∈ layout (free t)) :
    visible e.locals .int i = true ∨ visible e.locals .slice i = true :=
  typed (operands_typed read proc event t operand) i ((member i _).mp captured)

end ThorExprScope
