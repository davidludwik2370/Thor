import P3GeneralLifetime
import P3Clauses

/- A trace for the contract layer records every attempted operation
   from the same transition system used by the command obligations.
   The independently resolved origin at a step distinguishes an access
   through one formal from an access through another aliased formal. -/
namespace Production.Standard.General.History
open PartC Vetting Lifetime
set_option autoImplicit false

structure Row where
  site : Option Site
  before : Heap
  op : Option Access
  after : Heap
  routes : List AccessPath

def Resolve (m : Flow.Machine) := Flow.Config m → Flow.Move m → List AccessPath
def row {m : Flow.Machine} (locate : Resolve m) (q : Flow.Config m) (e : Flow.Move m) : Row :=
  ⟨e.site,q.1,e.access,e.after.1,locate q e⟩

variable {m : Flow.Machine} {locate : Resolve m}

inductive Segment (locate : Resolve m) :
    Flow.Config m → List Row → Flow.Config m → Prop where
  | done (q) : Segment locate q [] q
  | more {q e xs last} (tried : Flow.Tried m q e)
      (legalStep : ∀ a, e.access = some a → legal q.1 a)
      (rest : Segment locate e.after xs last) :
      Segment locate q (row locate q e :: xs) last

theorem reachable {q xs k} (trace : Segment locate q xs k) {start prefixSites}
    (entry : Vetting.Reach (Flow.fromStarts m start) q prefixSites) :
    Vetting.Reach (Flow.fromStarts m start) k (prefixSites ++ xs.flatMap (fun x => x.site.toList)) := by
  induction trace generalizing prefixSites with
  | done => simpa using entry
  | @more q e xs last tried step rest ih =>
    have next : Vetting.Reach (Flow.fromStarts m start) e.after (prefixSites ++ e.site.toList) :=
      .next (op := e.access) entry ⟨e,tried,rfl,rfl,rfl⟩ step
    simpa [row] using ih next

-- A contract must cover the actual path. Unproved access knowledge
-- cannot be supplied by a contract. Even a final failing instruction
-- is reached from a segment that may have no normal continuation.
theorem checkedAttempt {q xs k} (trace : Segment locate q xs k) {start : Flow.Config m → Prop}
    (entry : start q) (safe : Safe (Flow.fromStarts m start))
    {e} (next : Flow.Tried m k e) {a} (operation : e.access = some a) :
    legal k.1 a := by
  have first : Vetting.Reach (Flow.fromStarts m start) q [] := .start entry
  exact safe.2 k _ (reachable trace first) e.site a e.after ⟨e,next,rfl,operation,rfl⟩

def accessed : Option Access → Option Window
  | some (.read w ..) | some (.write w ..) | some (.release w)
  | some (.transfer w) | some (.relocate w) => some w
  | _ => none

def current (x : Row) :=
  (∀ w, accessed x.op = some w → ∃ p ∈ x.routes, p.allocation = w) ∧
  (∀ p ∈ x.routes, p.current x.before)

theorem noOmission {x : Row} {w} (touch : accessed x.op = some w)
    (absent : x.routes = []) : ¬current x := by
  intro ok
  obtain ⟨p,inside,_⟩ := ok.1 w touch
  simp [absent] at inside
def authorized (xs : List Row) := ∀ r ∈ xs, current r

theorem noOldUse {h r epoch} {a : AccessPath} {step : Row}
    (same : Production.origin a.allocation.base = r) (issued : a.epoch = some epoch)
    (moved : step.before = Flow.reissue h r epoch) (via : a ∈ step.routes)
    {xs} (mem : step ∈ xs) : ¬authorized xs := by
  intro good
  have hNow := (good step mem).2 a via
  rw [moved] at hNow
  exact expired same issued h hNow

def released (r : Ref) (x : Row) : Prop :=
  ∃ w, x.op = some (.release w) ∧ sameAllocation w.base r

def once (r : Ref) (xs : List Row) : Prop :=
  ∃ before step after, xs = before ++ step::after ∧ released r step ∧
    (∀ x ∈ before, ¬released r x) ∧ (∀ x ∈ after, ¬released r x)

theorem notOmitted {r xs} (single : once r xs) : ∃ x ∈ xs, released r x := by
  obtain ⟨pre,op,post,rfl,h,_⟩ := single
  exact ⟨op,by simp,h⟩

def ends (r : Ref) (x : Row) : Prop :=
  ∃ w, sameAllocation w.base r ∧ (x.op = some (.release w) ∨
    x.op = some (.transfer w) ∨ x.op = some (.relocate w))

def preserved (r : Ref) (xs : List Row) := ∀ x ∈ xs, ¬ends r x

theorem noRelease {r xs} (kept : preserved r xs) : ¬once r xs := by
  intro spent
  obtain ⟨x,mem,w,step,alias⟩ := notOmitted spent
  exact kept x mem ⟨w,alias,Or.inl step⟩

-- Loan expiry is defined by *future* use, including cleanup. A prior
-- last use never competes with a later conflicting operation.
def loan (borrow : AccessPath) (isConflict : Row → Prop) (future : List Row) :=
  ∀ before op rest, future = before ++ op::rest → isConflict op →
    ∀ later ∈ rest, ∀ use ∈ later.routes, ¬use.descends borrow.localSlot

theorem endsHere (borrow : AccessPath) (f : Row → Prop) (x : Row) :
    loan borrow f [x] := by
  intro before op rest eq _ later mem
  have size := congrArg List.length eq
  have positive := List.length_pos_of_mem mem
  simp at size
  omega

end Production.Standard.General.History
