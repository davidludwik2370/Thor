import FnCoverage
import FnProfile
import CallGraph

namespace Practical.CheckedFn.Project
open PartC Production Production.Standard Production.Standard.General
open Flow History Practical.Calls
set_option autoImplicit false

-- The heterogeneous representations of individual specializations are
-- indexed by code identity. Calls and effects come from the resolved
-- program, independently of any proposed regions or entry witnesses.
structure UnitBody where
  machine : Machine
  input : Type
  source : Coverage.Source machine input

structure Project where
  cat : Graph.Catalog Nat
  resolve : Profile.Mode → Nat → UnitBody
  mode : Profile.Mode
  root : Callee

def Project.unitAt (p : Project) : Nat → UnitBody := p.resolve p.mode

def impl (p : Project) (id : Nat) := Coverage.body (p.unitAt id).source
def model (p : Project) := Graph.model p.cat (impl p)

-- Membership is decidable even if the admission domain is infinite.
def member (p : Project) (_ : Bool) (id : Nat) :=
  p.cat.rows.any fun r => id == r.code

structure Accepted (p : Project) : Prop where
  checked : p.mode.checked
  signatures : Graph.slots p.cat
  graph : Graph.validate p.cat (member p) false p.root
  entries : ∀ r ∈ p.cat.rows, Coverage.accept (p.unitAt r.code).source

variable {p : Project} {k : Callee}

theorem allBodies (ok : Accepted p) : Functions.obligations (model p) p.root := by
  refine Graph.assembled ok.graph ok.signatures ?_
  intro id found
  obtain ⟨r,inside,eq⟩ := List.any_eq_true.mp found
  rw [beq_iff_eq.mp eq]
  exact Coverage.whole (ok.entries r inside)

theorem reachable (ok : Accepted p) (seen : Functions.Reaches (model p) p.root k) :
    ∃ r, Graph.find p.cat k = some r ∧ r.key = k ∧
    Coverage.accept (p.unitAt r.code).source ∧
    Safety.Proper (impl p r.code).labels (impl p r.code).inputs ∧
    Functions.PureBody (impl p r.code) := by
  obtain ⟨r,hit⟩ := Graph.reach ok.graph seen
  have good := ok.entries _ (Graph.unique hit).1
  exact ⟨_,hit,(Graph.unique hit).2.1,good,(Coverage.whole good).checked.1,Coverage.whole good⟩

theorem everyInput (ok : Accepted p) (seen : Functions.Reaches (model p) p.root k)
    {r} (hit : Graph.find p.cat k = some r)
    {i} (valid : (p.unitAt r.code).source.valid i)
    {q} (path : Kernel.Prefix (p.unitAt r.code).machine
      ((p.unitAt r.code).source.beginAt i) q) {e} (attempt : Tried (p.unitAt r.code).machine q e) :
    (∀ a, e.access = some a → Vetting.legal q.1 a) ∧
    (∀ a ∈ (p.unitAt r.code).source.rules.p.labels.paths q e, a.current q.1) ∧
    Functions.preserves ((p.unitAt r.code).source.beginAt i).1 q.1 := by
  obtain ⟨_,found,_,yes,_⟩ := reachable ok seen
  cases found.symm.trans hit
  obtain ⟨frame,more⟩ := Coverage.prefixSafe yes valid path
  exact ⟨(more e attempt).1,(more e attempt).2.1,frame⟩

-- Compile-time evaluation is held to the very same prefix and publication
-- checks. The effect summary must include indirect callees. A rejected
-- required computation cannot be classified as omission or retention.
theorem staged (ok : Accepted p) (seen : Functions.Reaches (model p) p.root k)
    {mode debug active need c demand}
    (effects : Staging.complete (Functions.graph (model p)) k c)
    (execute : Staging.schedule mode debug active need c = .execute demand) :
    active ∧ (∀ e, Staging.Has (Functions.graph (model p)) k e →
      Staging.allowed mode (need == .explicitValue || need == .statement || c.pureFn) e) ∧
    ∃ r, Graph.find p.cat k = some r ∧ Functions.PureBody (impl p r.code) := by
  obtain ⟨r,hit,_,_,_,pureBody⟩ := reachable ok seen
  refine ⟨?_,fun _ h => Staging.transitive effects execute h,_,hit,pureBody⟩
  cases active <;> first | rfl | contradiction

theorem required {mode debug need call}
    (hard : need ≠ Staging.Need.optional) :
    Staging.schedule mode debug true need call = .reject ∨
    ∃ demand, Staging.schedule mode debug true need call = .execute demand := by
  unfold Staging.schedule
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, beq_eq_false_iff_ne.mpr hard]
  split
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl

end Practical.CheckedFn.Project
