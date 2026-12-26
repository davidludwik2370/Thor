import PhaseTwo
import Lean

/- The checked claims are imported as propositions **and** terms, not
   labels, flags or truth values obtained from a coverage report. A
   polymorphic lemma is applied at Type 0, the universe of the pipeline. -/
namespace Production.Register
open PartC
set_option autoImplicit false

structure Claim where
  label : String
  statement : Prop
  proof : statement

open Lean Elab Term in
elab "modelLemma% " n:ident : term => do
  let name := n.getId
  let some (.thmInfo info) := (← getEnv).find? name
    | throwErrorAt n "reviewed claim is not a theorem: {name}"
  let us := info.levelParams.map fun _ => Level.zero
  let ty := info.type.instantiateLevelParams info.levelParams us
  return mkApp3 (mkConst ``Claim.mk) (mkStrLit name.toString) ty (mkConst name us)

structure Row where
  key : Ticket
  claims : List Claim
  -- For the uncovered parts the inventory supplies one or more inputs,
  -- not a model theorem. A composition has several such inputs.
  needs : List Ticket

def scope (row : Row) : Prop :=
  (∀ c ∈ row.claims, c.statement) ∧
  (row.claims ≠ [] ∨ row.needs ≠ [])

theorem evidence (r : Row) (h : r.claims ≠ [] ∨ r.needs ≠ []) : scope r :=
  ⟨fun c _ => c.proof,h⟩

-- A checked lemma for a fragment is insufficient. The caller must
-- discharge the full extent and every link to a companion separately.
def justifies (rows : List Row) (extent : Ticket → Prop) (t : Ticket) :=
  ∃ r ∈ rows, r.key = t ∧ scope r ∧ extent t ∧ ∀ u ∈ r.needs, extent u

theorem cannotSubstitute {rows extent t} (proof : justifies rows extent t) :
    extent t ∧ ∃ r ∈ rows, r.key = t ∧ ∀ u ∈ r.needs, extent u := by
  obtain ⟨r,mem,eq,_,h,all⟩ := proof
  exact ⟨h,r,mem,eq,all⟩

theorem needsCompanion {r : Row} {rows : List Row} {extent : Ticket → Prop}
    (unique : ∀ s ∈ rows, s.key = r.key → s = r)
    {u : Ticket} (needed : u ∈ r.needs) (gap : ¬extent u) :
    ¬justifies rows extent r.key := by
  intro ok
  obtain ⟨_,s,h,eq,uses⟩ := cannotSubstitute ok
  exact gap (uses _ ((unique s h eq).symm ▸ needed))

-- Reconstruct the precise Subtype witness required by nativeRegister.
-- No separate ordering, deduplication or count-based shortcut.
theorem submit (tickets : List Ticket) (e : Ticket → Prop) :
    (∃ entries : List (Subtype e), audit tickets entries = true) ↔ ∀ t ∈ tickets, e t := by
  constructor
  · rintro ⟨xs,h⟩
    exact closeRegister _ _ h
  · intro h
    refine ⟨tickets.attach.map (fun t => ⟨t.val,h _ t.property⟩), (auditExact ..).mpr ?_⟩
    intro t mem
    exact ⟨⟨t,h _ mem⟩,List.mem_map.mpr ⟨⟨t,mem⟩,by simp,rfl⟩,rfl⟩

end Production.Register
