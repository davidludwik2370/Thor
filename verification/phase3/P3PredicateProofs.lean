import P3Instances

namespace Production.Standard.Packages
open PartC Calls
set_option autoImplicit false

private theorem allResults {α β : Type} {f : α → Option β} {xs : List α}
    {ys : List β} (ok : xs.mapM f = some ys) {x : α} (m : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a tail step =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨b,got,rest,more,rfl⟩ := ok
    rcases List.mem_cons.mp m with same | later
    · subst x
      exact ⟨b,List.mem_cons_self,got⟩
    · obtain ⟨y,mem,hit⟩ := step more later
      exact ⟨y,List.mem_cons_of_mem _ mem,hit⟩

theorem everyPredicate {c w rows} (ok : Predicate.violations c w rows = some [])
    {xs} (included : xs ∈ rows) :
    Predicate.eval c w xs = some (.flag true) ∧ ∃ p, region xs = some p := by
  unfold Predicate.violations at ok
  obtain ⟨values,read,done⟩ := Option.bind_eq_some_iff.mp ok
  have noneFalse : values.find? (fun p => !p.1) = none := by
    cases h : values.find? (fun p => !p.1) with
    | none => rfl
    | some pair => rw [h] at done; cases done
  obtain ⟨⟨v,p⟩,seen,checked⟩ := allResults read included
  have yes := List.find?_eq_none.mp noneFalse _ seen
  simp only [bind,Option.bind_eq_some_iff] at checked
  obtain ⟨s,hit,meaning⟩ := checked
  cases s with
  | integer | text | sequence => contradiction
  | flag b =>
    cases v with
    | false => contradiction
    | true =>
      simp [Option.bind_eq_some_iff] at meaning
      exact ⟨by rw [hit,meaning.2],p,meaning.1⟩

-- The substituted catalogue is fixed by the successful instantiation.
-- No choice of another call or a locally shadowed alias is available.
theorem specializationRequires {fs u result}
    (made : instantiate fs u = some result) (clean : result.errors = []) :
    ∃ r i, fs.lookup u.symbol = some r ∧ specialize r.header u.args = some i ∧
      ∀ row ∈ r.predicates,
        Predicate.eval {r.catalogue with names := i.vars ++ r.catalogue.names}
          i.head.weight row = some (.flag true) := by
  simp only [instantiate,checkBody,bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at made
  obtain ⟨r,hit,_,_,i,chosen,_,_,errors,checked,_,_,rfl⟩ := made
  have h := (List.append_eq_nil_iff.mp clean).1
  subst errors
  exact ⟨r,i,hit,chosen,fun _ incl => (everyPredicate checked incl).1⟩

end Production.Standard.Packages
