import ThorFrontApply

namespace ThorFrontResults
open ThorFrontCatalog ThorFrontInfer ThorFrontRead

def instantiate (env : Bindings) : List Output → Option (List Output)
  | [] => some []
  | o::xs => do
    let t ← substitute env o.ty
    let tail ← instantiate env xs
    return {o with ty := t}::tail

theorem slot {env xs ys} (ok : instantiate env xs = some ys) :
    xs.length = ys.length ∧ ∀ (i : Nat) (o : Output), xs[i]? = some o →
      ∃ y : Output, ys[i]? = some y ∧ y.label = o.label ∧ substitute env o.ty = some y.ty := by
  induction xs generalizing ys with
  | nil => simp [instantiate] at ok; subst ys; simp
  | cons x xs ih =>
    simp only [instantiate,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨t,h,tail,b,eq⟩ := ok
    cases eq
    obtain ⟨len,all⟩ := ih b
    refine ⟨by simp [len],?_⟩
    rintro (_|i) o k
    · simp at k; subst o; exact ⟨_,rfl,rfl,h⟩
    · exact all i o k

def compatible : List Output → List Ty → Bool
  | [],[] => true
  | o::os,t::ts => (concrete o.ty t).isSome && compatible os ts
  | _,_ => false

theorem ordered {xs ts} (ok : compatible xs ts = true) :
    xs.length = ts.length ∧ ∀ (i : Nat) (o : Output) (t : Ty), xs[i]? = some o → ts[i]? = some t →
      (concrete o.ty t).isSome := by
  induction xs generalizing ts with
  | nil => cases ts <;> simp_all [compatible]
  | cons o xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [compatible,Bool.and_eq_true] at ok
      obtain ⟨len,all⟩ := ih ok.2
      refine ⟨by simp [len],?_⟩
      rintro (_|i) a b ha hb
      · simp at ha hb; subst a b; exact ok.1
      · exact all i a b ha hb

end ThorFrontResults
