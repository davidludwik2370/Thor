import P3GeneralRowOwners
import P3RowTraceTests

namespace Production.Standard.General.Resolved.Core.Nested.Tests
open PartC Control
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def first := claim ⟨Literal.initial,1⟩ 10 0 (Pilot.encode 17)
def next := claim first.2 11 0 (Pilot.encode 23)
def last := claim next.2 12 0 (Pilot.encode 29)

def install (ws : List Window) : Option (Window × Heap) := do
  let value ← pack 0 (ws.map (item 0))
  return claim last.2 13 0 value

def extract (ws : List Window) :=
  (install ws).bind fun (w,h) => owners h w

theorem presentRows :
    extract [] = some [] ∧
    extract [first.1] = some [first.1] ∧
    extract [next.1,first.1] = some [next.1,first.1] ∧
    extract [next.1,first.1,last.1] ≠ some [first.1,next.1,last.1] := by
  decide +kernel

-- Check token loss separately from aliasing. In particular a full cut
-- has identical base and length but no authority to release.
theorem missingRights :
    extract [first.1,first.1] = none ∧
    extract [first.1,next.1,first.1] = none ∧
    extract [Fixed.borrow first.1] = none ∧
    extract [Fixed.protect next.1] = none ∧
    extract [{last.1 with size := 0}] = none ∧
    extract [{last.1 with owner := some 1}] = none ∧
    extract [Grow.nil] = none := by
  decide +kernel

def filled := install [first.1,next.1]

def edit (update : Window → Heap → Option (Window × Heap)) : Option (List Window) := do
  let (outer,h) ← filled
  let (after,k) ← update outer h
  owners k after

def replace (new : Window) (i : Nat) := edit fun outer h => do
  let img ← encode 0 new
  return (outer,← writeWindow 8 h outer (i*16) img)

theorem replacement :
    replace last.1 0 = some [last.1,next.1] ∧
    replace last.1 1 = some [first.1,last.1] ∧
    replace first.1 1 = none ∧
    replace (Fixed.borrow last.1) 0 = none ∧
    (edit fun outer h => do
      let k ← writeWindow 8 h outer 1 ⟨"byte",[0],[]⟩
      return (outer,k)) = none := by
  decide +kernel

-- A later allocation can reuse a slot but must not revive its old
-- generation. A reissued owner at the same address is also distinct.
theorem staleTable :
    (edit fun outer h => some (outer,retire h first.1.base)) = none ∧
    (edit fun outer h => some (outer,retire h outer.base)) = none ∧
    (edit fun outer h => some (Fixed.borrow outer,h)) = none ∧
    (edit fun outer h => some (outer,
      (replaceBlock h first.1.base first.1.base.object 0 (Pilot.encode 17)).2)) = none ∧
    (edit fun outer h => some (outer,
      {h with shared.owners := (first.1.base,1)::h.shared.owners})) = none := by
  decide +kernel

-- Read the declaration from the existing unmodified row_contracts source.
-- No arbitrary traversal or successful contract is supplied to the lemma.
open Packages.RowExample Contracts.Rows

def checkedSource : Option (Procedure × Contracts.Demand × Contracts.Rows.Path) := do
  let p ← atName "clear_rows"
  let [] ← Contracts.Rows.audit p | none
  let [d] := p.obligations | none
  guard (d.clause.kind == .drain && d.destination.isNone)
  let [x] ← exits p | none
  return (p,d,x)

theorem fixtureBody :
    ∃ p d, atName "clear_rows" = some p ∧
      Contracts.Rows.Checked p Packages.RowExample.log d ∧
      d.clause.kind = .drain ∧ d.destination = none ∧ d.input.binder = formal := by
  have checked : (checkedSource.map fun (_,d,x) => (x,d.input.binder)) =
      some (Packages.RowExample.log,formal) := by decide +kernel
  obtain ⟨⟨p,d,x⟩,found,w⟩ := Option.map_eq_some_iff.mp checked
  unfold checkedSource at found
  obtain ⟨p',source,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨issues,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨paths,run,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  cases rest
  simp [guard,failure] at guarded
  simp only [Prod.mk.injEq] at w
  obtain ⟨path,binder⟩ := w
  subst x
  refine ⟨_,_,source,⟨ok,?_,⟨_,run,?_⟩⟩,guarded.1,guarded.2,binder⟩
  all_goals simp_all

theorem sourceDrain {h outer rows} (seen : owners h outer = some rows) :
    ∃ p d, atName "clear_rows" = some p ∧
      Contracts.Rows.Checked p Packages.RowExample.log d ∧
      cleanupPlan Packages.RowExample.log d.input.binder outer rows =
        rows.map (clearing,·) ∧
      Authority.CanEnd (dropRows h rows) outer ∧
      ∀ r, live (dropRows h rows).shared r ↔ live h.shared r ∧
        ∀ row ∈ rows, ¬sameAllocation row.base r := by
  obtain ⟨p,d,found,body,kind,absent,binder⟩ := fixtureBody
  have spec := drainAliases seen body kind absent
  refine ⟨p,d,found,body,?_,?_⟩
  · simp [binder,Packages.RowExample.log,cleanupPlan]
  · simpa [binder,Packages.RowExample.log,Contracts.Rows.Path.actions,applyTable] using spec.2

end Production.Standard.General.Resolved.Core.Nested.Tests
