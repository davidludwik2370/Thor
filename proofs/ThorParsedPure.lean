import ThorSemanticArithmetic

/- A single returned expression can be storage-free without introducing
   an intermediate declaration. Permit only literal integers and resolved
   by-value int formals composed with builtin arithmetic. -/
namespace ThorParsedPure
open ThorSemanticSites
open ThorFrontResolve (edge ids)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def plain (u : File) (field : Nat) : Bool := Id.run do
  let some t := edge u.l field "type" | return false
  let ns := ids u.l field
  return kind u field == "Field" && builtin u t "int" && !ns.isEmpty &&
    children u field == ns ++ [t]

def arithmetic (u : File) (ps : List Nat) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,i => Id.run do
    if kind u i == "Literal" then return op u i == "integer"
    if kind u i == "Ident" then
      let some (d,x) := target u i | return false
      return ps.contains d && (ids u.l d).contains x && name u i == name u x
    if kind u i == "Paren" || (kind u i == "Unary" && ["+","-"].contains (op u i)) then
      let [a] := children u i | return false
      return arithmetic u ps k a
    if kind u i != "Binary" || !["+","-","*"].contains (op u i) then return false
    let [x,y] := children u i | return false
    return arithmetic u ps k x && arithmetic u ps k y

inductive Plain (u : File) (ps : List Nat) : Nat → Prop where
  | lit : kind u i = "Literal" → op u i = "integer" → Plain u ps i
  | input : kind u i = "Ident" → target u i = some (d,x) → d ∈ ps →
      x ∈ ids u.l d → name u i = name u x → Plain u ps i
  | unary : (kind u i = "Paren" ∨ kind u i = "Unary" ∧ op u i ∈ ["+","-"]) →
      children u i = [a] → Plain u ps a → Plain u ps i
  | binary : kind u i = "Binary" → op u i ∈ ["+","-","*"] → children u i = [a,b] →
      Plain u ps a → Plain u ps b → Plain u ps i

theorem onlyInputs {u ps k i} (ok : arithmetic u ps k i) : Plain u ps i := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    simp only [arithmetic,Id.run,pure] at ok
    split at ok
    · apply Plain.lit (by simpa using ‹(kind u i == "Literal") = true›)
      simpa using ok
    split at ok
    · rename_i isId
      split at ok <;> try contradiction
      rename_i d x ref
      simp at ok
      exact .input (by simpa using isId) ref ok.1.1 ok.1.2 ok.2
    split at ok
    · rename_i un
      split at ok <;> try contradiction
      rename_i a h
      exact .unary (by simpa using un) h (ih ok)
    split at ok <;> try contradiction
    rename_i bin
    split at ok <;> try contradiction
    rename_i a b h
    simp at bin ok
    exact .binary bin.1 (by simp; grind) h (ih ok.1) (ih ok.2)

def resultAt (u : File) (proc : Nat) : Option Nat := do
  let sig ← edge u.l proc "type"
  let ps := children u (← edge u.l sig "params")
  guard (ps.all (plain u))
  let [out] := children u (← edge u.l sig "results") | none
  let t ← edge u.l out "type"
  guard (builtin u t "int" && children u out == [t])
  let [ret] := children u (← edge u.l proc "body") | none
  guard (kind u ret == "Return")
  let [x] ← group u ret "values" | none
  guard (arithmetic u ps (u.w.length+1) x)
  return ret

theorem returned {u proc ret} (ok : resultAt u proc = some ret) :
    ∃ sig ps x, edge u.l proc "type" = some sig ∧ edge u.l sig "params" = some ps ∧
      (∀ p ∈ children u ps, plain u p) ∧
      group u ret "values" = some [x] ∧ Plain u (children u ps) x := by
  simp [resultAt,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨sig,s,ps,p,g,_,_,rest⟩ := ok
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨_,_,_,_,_,_,h⟩ := rest
  split at h <;> try contradiction
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨_,_,values,rest⟩ := h
  split at rest <;> try contradiction
  simp [Option.bind_eq_some_iff] at rest
  obtain ⟨a,rfl⟩ := rest
  exact ⟨sig,ps,_,s,p,g,values,onlyInputs a⟩
end ThorParsedPure
