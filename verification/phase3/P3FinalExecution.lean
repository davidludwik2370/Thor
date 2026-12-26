import P3FinalActivations

namespace Production.Standard.Final.Execution
open PartC (Callee Site Value Shared Ref)
open General General.Spec General.Spec.Calculus General.Source Source.Sequence.Fold
open Lifetime Scopes
set_option autoImplicit false

-- The native cell protocol records a named initialization at the
-- declaration site. Anonymous scratch, a discarded value and a loan
-- are not named owners. A view doesn't mint a new release ticket.
def whole (h : Shared) (r : Ref) : Option Window := do
  guard (r.offset == 0)
  let value ← h.objects.lookup r
  let token ← h.owners.lookup r
  return ⟨r,value.bits.length,true,some token⟩

def namedCell (s : Raw.Universe) (m : Final.Project) (site : Site) :=
  ∃ v, atSource s m v ∧ v.owners ≠ [] ∧
    ∃ bs, Written.binders v (Written.ascribed s m.basis.names.answers v) = some bs ∧
    ∃ b ∈ bs, b.site = site ∧ b.name ≠ "_"

def writes : Code → Option (Site × Value)
  | .located via (.store _ _ _ v _) => some (via.localSlot.declared.1,v)
  | .action (.allocate site _ _ v _) | .located _ (.allocate site _ _ v _) => some (site,v)
  | _ => none

noncomputable def labels (s : Raw.Universe) (m : Final.Project)
    (p : Control.Project Value) : Safety.Labels p.machine := by
  classical
  exact ⟨History.SourcePlace.Calls.paths p,fun q e =>
    match writes q.2.current with
    | none => []
    | some (site,v) =>
      if namedCell s m site then
        v.references.filterMap fun (_,r) => do
          guard (e.after.1.shared.owners.lookup r == q.1.shared.owners.lookup r)
          return (site,← whole q.1.shared r)
      else []⟩

-- activate already publishes the returned values and closes scratch.
-- At the external boundary observe that heap, without a second copy.
def delivery (h : Heap) (vs : List Value) (d : Pure.Delivery) :=
  d.published = d.original ∧
    ∃ pos r, Safety.At h vs pos r ∧ whole h.shared (Production.origin r) = some d.original

def published (p : Control.Project Value) (q : Flow.Config p.machine)
    (vs : List Value) (answer : Safety.Return) :=
  answer.caller = q.1 ∧ answer.results = vs ∧
    (answer.owners.map (·.original.base)).Nodup ∧
    ∀ d, d ∈ answer.owners ↔ delivery q.1 vs d

def attempted (c : Effects.Model) (k : Callee) (r : History.Row) :=
  ∃ entry, c.root entry ∧ ∃ state log rest move, Active c.project entry state log (k :: rest) ∧
    Flow.Tried c.project.machine state move ∧
    r = History.row (History.SourcePlace.Calls.paths c.project) state move

def formal (c : Effects.Model) (x : Lifetime.Port) :=
  ∃ h f, c.program.head x.instanceKey = some h ∧ f ∈ h.inputs ∧ f.binder = x.parameter

def carries (x : Lifetime.Port) (slot : Slot) :=
  slot.declared = (x.parameter,x.instanceKey.2)

-- Permission propagation is by an actual use through a formal or
-- through an ancestor of that formal. No spelling comparisons.
def uses (c : Effects.Model) : Uses where
  direct x := formal c x ∧ ∃ k r, attempted c k r ∧ Agreement.modifies r ∧
    ∃ a ∈ r.routes, carries x a.localSlot ∧ a.path = x.path
  flows x y := formal c x ∧ formal c y ∧ ∃ k r, attempted c k r ∧
    ∃ a ∈ r.routes, carries y a.localSlot ∧ a.path = y.path ∧
      ∃ prev ∈ a.lineage, carries x prev ∧ x.path = a.path
  unknown x := formal c x ∧ ∃ r, attempted c x.instanceKey r ∧
    (r.op = some .unsupported ∨ ((History.accessed r.op).isSome ∧ r.routes = []))

def observed (s : Raw.Universe) (m : Final.Project) :=
  let c := m.basis.calls.phase.context
  c.program.permissions.uses = uses c ∧
  (∀ k site, c.program.permissions.inspected k site ↔
    ∃ d ∈ m.program.source, d.key = k ∧ ∃ f ∈ d.header.inputs, f.binder = site) ∧
  (∀ k b, c.program.body k = some b →
    HEq b.labels (labels s m c.project) ∧ HEq b.publish (published c.project)) ∧
  (∀ k, (c.program.body k).isSome ↔ (c.program.head k).isSome)

end Production.Standard.Final.Execution
