import P3GeneralOperands

/- The declaration controls both projections. Removing compile-time
arguments changes only formal positions. The complete specialization key
determines every bound type and every staged value, even when the body
does not mention the parameter. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

theorem spellingRecovers {c : SourceTypes} {t : Abi} {key : String}
    (ok : spelling c t = some key) : typeWitness c key = some t := by
  simp only [spelling] at ok
  split at ok <;> simp [Option.bind_eq_some_iff,guard,failure] at ok
  all_goals
    obtain ⟨hit,rfl⟩ := ok
    exact hit

private def entry (c : SourceTypes) (env : Substitution) (name : String) :
    Option (String × Value) := do
  let key ← spelling c (← env.lookup name)
  return ("$" ++ name,Value.mk key [] [])

private theorem entryDetermines {c : SourceTypes} {x y : Substitution}
    {name : String} {v : String × Value}
    (l : entry c x name = some v) (r : entry c y name = some v) :
    x.lookup name = y.lookup name := by
  unfold entry at l r
  obtain ⟨a,la,l⟩ := Option.bind_eq_some_iff.mp l
  obtain ⟨b,rb,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨k,ka,l⟩ := Option.bind_eq_some_iff.mp l
  obtain ⟨j,jb,r⟩ := Option.bind_eq_some_iff.mp r
  cases l
  cases r
  rw [la,rb,← spellingRecovers ka,← spellingRecovers jb]

private theorem fullList {c : SourceTypes} {x y : Substitution} {names : List String}
    {xs ys a b : List (String × Value)} (l : names.mapM (entry c x) = some xs)
    (r : names.mapM (entry c y) = some ys) (same : xs ++ a = ys ++ b) :
    a = b ∧ ∀ name ∈ names, x.lookup name = y.lookup name := by
  induction names generalizing xs ys with
  | nil =>
    simp at l r
    simp [l,r] at same
    exact ⟨same,by simp⟩
  | cons name ns ih =>
    rw [List.mapM_cons] at l r
    obtain ⟨_,first,l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨_,second,r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨_,left,l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨_,right,r⟩ := Option.bind_eq_some_iff.mp r
    cases l
    cases r
    simp only [List.cons_append,List.cons.injEq] at same
    obtain ⟨equal,rest⟩ := same
    cases equal
    obtain ⟨tail,agree⟩ := ih left right rest
    refine ⟨tail,?_⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl|inTail
    · exact entryDetermines first second
    · exact agree k inTail

theorem sameInstance {h : Header} {x y : Substitution} {a b : List (String × Value)}
    {key : Callee} (l : typeKey h x a = some key) (r : typeKey h y b = some key) :
    a = b ∧ ∀ name ∈ h.variables, x.lookup name = y.lookup name := by
  unfold typeKey at l r
  obtain ⟨_,_,l⟩ := Option.bind_eq_some_iff.mp l
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨xs,left,l⟩ := Option.bind_eq_some_iff.mp l
  obtain ⟨ys,right,r⟩ := Option.bind_eq_some_iff.mp r
  cases l
  have same : xs ++ a = ys ++ b := (congrArg Prod.snd (Option.some.inj r)).symm
  exact fullList (c := h.catalogue) left right same

-- Use the actual argument span as the effect identity. No type slot
-- can duplicate, reorder or replace an operand.
theorem retainedSource (labels hidden : List String) (args : List Actual) :
    (dropSlots labels hidden args).map (fun a => (a.saved,a.expr,a.named)) =
      (args.filter (retainedAt labels hidden)).map (fun a => (a.saved,a.expr,a.named)) := by
  simp only [dropSlots,List.map_map]
  rfl

theorem retainedOrder (labels hidden : List String) (args : List Actual) :
    ((dropSlots labels hidden args).map Actual.saved).Sublist (args.map Actual.saved) := by
  simp only [dropSlots,List.map_map]
  exact List.filter_sublist.map Actual.saved

theorem onceAfterBoth (params types names staged : List String) (args : List Actual)
    (distinct : (args.map Actual.saved).Nodup) :
    let remaining := dropSlots names staged (dropSlots params types args)
    (remaining.map Actual.saved).Sublist (args.map Actual.saved) ∧
    (remaining.map Actual.saved).Nodup := by
  have ordered := (retainedOrder names staged (dropSlots params types args)).trans
    (retainedOrder params types args)
  exact ⟨ordered,ordered.nodup distinct⟩

end Production.Standard.General.Reference.Surface
