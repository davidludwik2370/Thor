import P3GeneralQueries

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

-- An unavailable member, even under negative polarity, cannot admit
-- a specialization. The check is on the key used by the body.
theorem allowedAtKey {h : Header} {key selected} (ok : h.atKey key = some selected) :
    ∀ c ∈ h.constraints, c.accepts h key = some true := by
  unfold Header.atKey at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bound,_⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure,Header.allAllowed] at bound
  exact bound

theorem checkedTypeDomain {h : Header} {key : Callee} {name witness t}
    (found : key.2.lookup ("$" ++ name) = some witness)
    (typed : typeWitness h.catalogue witness.ty = some t) (negative domain) :
    Restriction.accepts h key (.types name negative domain) =
      some (decide (t ∈ domain) != negative) := by
  simp [Restriction.accepts,found,typed,Collection.constraintHit]

namespace Query

-- Typing the target is insufficient. The full invocation must yield
-- precisely the ordered results used to construct the new type.
theorem checkedPack {s : Scope} {call rs} (ok : outputs s call = some rs) :
    rs ≠ [] ∧ s.pack call = some (Resolved.Formation.valueTypes (rs.map Result.type)) := by
  unfold outputs at ok
  obtain ⟨actual,typed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨selected,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,agreed,final⟩ := Option.bind_eq_some_iff.mp ok
  cases final
  simp [guard,failure] at agreed
  exact ⟨agreed.1,typed.trans (congrArg some agreed.2)⟩

theorem formalOnly {s : Scope} {entry : String × Local}
    (found : entry ∈ (declarationScope s).names) :
    entry ∈ s.names ∧ ∃ f ∈ s.here.head.inputs, entry.2.key = (f.binder,s.here.head.key.2) := by
  simpa [declarationScope,List.mem_filter] using found

theorem noHostEvaluation (s : Scope) (ts : Terms) (other) :
    inspect {s with stagedValue := other} ts = inspect s ts := by rfl

theorem exactOne (c : SourceTypes) (key : String) (r : Result Abi) :
    describe c key [r] = some (c,plain r.type) := by rfl

theorem emptyForbidden (c : SourceTypes) (key : String) :
    describe c key [] = none := by rfl

-- A forward declaration cannot silently change the result names,
-- their sites, their types, or the instances selected inside the
-- unevaluated argument list.
theorem checkedAgain {hs : Table} {q : Selection} {ks} (ok : recheck hs q = some ks) :
    ∃ actual, inFile hs q.row q.rhs = some actual ∧ actual.facts = q.checked.facts ∧
      ks = actual.required ∧ ks = q.checked.required := by
  unfold recheck at ok
  obtain ⟨actual,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,agreed,final⟩ := Option.bind_eq_some_iff.mp ok
  cases final
  simp [guard,failure] at agreed
  exact ⟨actual,found,agreed,rfl,congrArg Prod.snd agreed⟩

end Query
end Production.Standard.General.Reference.Surface
