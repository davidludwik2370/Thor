import P3ConstantProofs

namespace Production.Standard.Constants
open PartC
set_option autoImplicit false

-- An array needs no backing slice identity. A slice keeps its nominal
-- identity but receives a new outer site. This never retags inner cells.
def atUse (p : Site) : Container → Container
  | .array => .array
  | .slice key _ => .slice key p

theorem again (p : Site) (a : Container) : atUse p (atUse p a) = atUse p a := by
  cases a <;> rfl

theorem shapes (p : Site) (a b : Container) :
    outer p a b = if atUse p a = atUse p b then some (atUse p a) else none := by
  cases a <;> cases b <;> simp [outer,atUse]

def Accepts (p : Site) (base : Container) (k : Kind) (q : Sequence) :=
  atUse p base = atUse p q.outer ∧ q.suitable k = true

theorem pair {p : Site} {a : Container} {k : Kind} (known : k ≠ .unknown)
    (bs : List Cell) (q : Sequence) (r : Sequence) :
    concat p ⟨a,k,bs,false⟩ q = some r ↔ Accepts p a k q ∧
      r = ⟨atUse p a,k,bs ++ q.content,false⟩ := by
  have ty : element ⟨a,k,bs,false⟩ q = if q.suitable k then some k else none := by
    have self : Sequence.suitable ⟨a,k,bs,false⟩ k = true := by simp [Sequence.suitable]
    by_cases h : q.suitable k = true <;> simp [element,known,self,h,guard] <;> rfl
  unfold concat
  rw [ty,shapes]
  by_cases shape : atUse p a = atUse p q.outer <;> cases good : q.suitable k <;>
    simp [shape,good,Accepts] <;> exact eq_comm

theorem chain_rule {p : Site} {k : Kind} (known : k ≠ .unknown)
    (q : Sequence) (xs : List Sequence) (a : Container) (bs : List Cell) (r : Sequence) :
    (q::xs).foldlM (concat p) ⟨a,k,bs,false⟩ = some r ↔
      (∀ v ∈ q::xs, Accepts p a k v) ∧
      r = ⟨atUse p a,k,bs ++ (q::xs).flatMap Sequence.content,false⟩ := by
  induction xs generalizing q a bs with
  | nil =>
    simpa [List.foldlM_cons] using (pair (p := p) (a := a) known bs q r)
  | cons head tail ih =>
    rw [List.foldlM_cons]
    change (concat p ⟨a,k,bs,false⟩ q).bind _ = some r ↔ _
    simp only [Option.bind_eq_some_iff,pair known]
    constructor
    · rintro ⟨out,⟨left,rfl⟩,more⟩
      obtain ⟨right,eq⟩ := (ih _ _ _).mp more
      simp only [Accepts,again] at right
      exact ⟨List.forall_mem_cons.mpr ⟨left,right⟩,by simpa [again,List.append_assoc] using eq⟩
    · rintro ⟨all,eq⟩
      refine ⟨_,⟨all q (by simp),rfl⟩,(ih _ _ _).mpr ⟨?_,?_⟩⟩
      · intro v hit
        simpa [Accepts,again] using all v (List.mem_cons_of_mem _ hit)
      · simpa [again,List.append_assoc] using eq

theorem exact_chain {p : Site} {xs : List Sequence} {q r : Sequence}
    (chosen : anchor xs = some q) (known : q.elem ≠ .unknown) :
    chain p xs = some r ↔ (∀ v ∈ xs, Accepts p q.outer q.elem v) ∧
      r = ⟨atUse p q.outer,q.elem,xs.flatMap Sequence.content,false⟩ := by
  cases xs with
  | nil => cases chosen
  | cons x xs =>
    unfold chain
    rw [chosen]
    exact chain_rule known x xs q.outer [] r

end Production.Standard.Constants
