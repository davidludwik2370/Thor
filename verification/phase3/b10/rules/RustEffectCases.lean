import RustEffectTransport

namespace Production.Standard.Final.Binding.Effects.Tests
open Boundary Boundary.Contracts RustOps
set_option autoImplicit false

private def start : Snapshot := ⟨[],[]⟩

-- Both variants can exit successfully on the first step. A check of
-- that run alone misses a dropped fault or a reachable dead end.
private def branch (after : Step Bool → Prop) : Machine where
  State := Bool
  visible _ := start
  step q op := if q then after op else op = .exit 3 ∨ op = .next none true
  required _ _ _ := False

theorem preservesBranch {f g : Step Bool → Prop}
    {rel : Bool → Bool → Prop} (ok : Match (branch f) (branch g) rel)
    (root : rel false false) (code : Int) (reached : f (.exit code)) : g (.exit code) := by
  have live : (branch f).step false (.next none true) := Or.inr rfl
  obtain ⟨q,pair,step⟩ := ok.forth _ _ root _ live
  change Step.next none q = Step.exit 3 ∨ Step.next none q = Step.next none true at step
  rcases step with h|h
  · cases h
  · cases h
    exact ok.forth _ _ pair (.exit code) reached

theorem cannotDropFault {rel : Bool → Bool → Prop}
    (ok : Match (branch (fun op => op = .exit 3 ∨ op = .fault "late"))
      (branch (· = .exit 3)) rel) (root : rel false false) : False := by
  obtain ⟨q,pair,step⟩ := ok.forth _ _ root (.next none true) (Or.inr rfl)
  change Step.next none q = Step.exit 3 ∨ Step.next none q = Step.next none true at step
  rcases step with h|h
  · cases h
  · cases h
    have impossible : Step.fault (σ := Bool) "late" = Step.exit 3 :=
      ok.forth _ _ pair (.fault "late") (Or.inr rfl)
    cases impossible

theorem hiddenDeadEnd : ¬ (branch (fun _ => False)).Defined false := by
  intro ok
  obtain ⟨_,step⟩ := (ok true (.advance .initial (Or.inr rfl))).1
  exact step

theorem hiddenUndefined : ¬ (branch (· = .undefined)).Defined false := by
  intro ok
  have wrong := (ok true (.advance .initial (Or.inr rfl))).2 .undefined rfl
  cases wrong

private def silent (needed : Prop) : Machine where
  State := Unit
  visible _ := start
  step _ op := op = .next none ()
  required _ _ _ := needed

private theorem forever (p : Prop) :
    (silent p).Path () (fun _ => some ()) (fun _ => none) := by
  refine ⟨rfl,fun _ => ⟨.next none (),rfl,rfl,rfl,?_⟩⟩
  simp [privateStep,silent]

-- Both machines have precisely the same transitions. Dropping a
-- requirement on an infinite path still changes the semantics.
theorem requiredDivergence {rel : Unit → Unit → Prop}
    (ok : Match (silent True) (silent False) rel) (root : rel () ()) : False :=
  (ok.required () () root _ _ _ (forever True) (forever False) (fun _ => root)).mp trivial

theorem silentOutcome : ((silent True).outcomes ()).must (fun _ => none) := by
  refine ⟨_,_,forever True,?_,trivial⟩
  intro i f
  have empty (l : List Nat) : l.filterMap (fun _ => (none : Option Frame)) = [] := by
    induction l <;> simp_all
  simp [empty]

end Production.Standard.Final.Binding.Effects.Tests
