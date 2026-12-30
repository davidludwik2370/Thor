import VtTable
import FnWhole
import FnProject

namespace Practical.Verdicts.Composition
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Rights
variable {m d : Machine}

-- A summary must justify the operations at every visited state.
-- A mere successful return or non-null indirect target cannot do it.
-- Control frames may use different representations, but the site,
-- attempted operation, effect and both heaps must coincide exactly.
def same (move : Move m) (other : Move d) :=
  move.site = other.site ∧ move.access = other.access ∧ move.out = other.out ∧
    move.after.1 = other.after.1

inductive Stopped : Stop → Prop where
  | done (vs) : Stopped (.returned vs)
  | trap (p msg) : Stopped (.trapped p msg)

-- A reusable local row. All its successors are obligations of the
-- enclosing proof. Project and callee states use distinct type indices.
open Practical.CheckedFn Production.Standard.General
inductive ProbeValid : (d : Machine) → Config d → Prop where
  | body {d : Machine} {I : Type} {s : Coverage.Source d I} {i q} :
      Coverage.accept s → s.valid i → Kernel.Prefix d (s.beginAt i) q → ProbeValid d q
  | invocation {f x q} : Splice.check f x → Whole.Visit f x q →
      ProbeValid Practical.Cleanup.Program.machine q

theorem permits {q : Config d} (yes : ProbeValid d q) {e} (hit : Tried d q e) :
    passes q.1 e.access := by
  cases yes with
  | body ok valid path => exact passesIff.mpr (((Coverage.prefixSafe ok valid path).2 e hit).1)
  | invocation ok path => exact passesIff.mpr (((Whole.checked ok path).2.1 e hit).1)

theorem fromGraph {p : Project.Project} {k} (ok : Project.Accepted p)
    (seen : Functions.Reaches (Project.model p) p.root k)
    {r} (hit : Practical.Calls.Graph.find p.cat k = some r)
    {i} (valid : (p.unitAt r.code).source.valid i)
    {q} (path : Kernel.Prefix (p.unitAt r.code).machine
      ((p.unitAt r.code).source.beginAt i) q) :
    ProbeValid (p.unitAt r.code).machine q := by
  obtain ⟨_,found,_,yes,_⟩ := Project.reachable ok seen
  cases found.symm.trans hit
  exact .body yes valid path

inductive Justified (q : Config m) (inv : Config m → Bool) :
    Stop ⊕ Move m → Prop where
  | stop {s} : Stopped s → Justified q inv (.inl s)
  | plain {e} (k : Method) (notes : Notes) :
      Region.test k notes q.1 inv e → Justified q inv e
  | checked {e : Move m} {d : Machine} {here : Config d} {other : Move d} :
      q.1 = here.1 → same e other → Tried d here other →
      ProbeValid d here → inv e.after → Justified q inv (.inr e)

theorem checkedStep {q : Config m} {inv act} (ok : Justified q inv act) :
    Reach.step m q.1 (fun x => inv x) act := by
  cases ok with
  | stop h => cases h <;> trivial
  | plain _ _ good => exact Region.legalStep good
  | checked before link hit verified next =>
    refine ⟨?_,next⟩
    rw [before,link.2.1]
    exact permits verified hit

structure Certificate (m : Machine) where
  first : Path.Start
  admitted : (Reach.beginAt m first).isSome
  covered : Config m → Bool
  initial : ∀ q, Entry m q → covered q
  rows : ∀ q, covered q → ∀ i, Justified q covered (Path.action (m := m) q i)

def region (c : Certificate m) : Region.Local m where
  start := c.first
  admitted := c.admitted
  mark := fun q => c.covered q
  entry := c.initial
  next q hit i := checkedStep (c.rows q hit i)

theorem safe (c : Certificate m) : Safe (memory m) := Region.unbounded (region c)

end Practical.Verdicts.Composition
