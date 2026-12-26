import P3GeneralAgreement

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
open PartC Lifetime Agreement Contracts
set_option autoImplicit false

-- These tests inspect finite histories. They cannot manufacture a
-- call frame, a legal transition, or a proof of caller reachability.
def available (h : Heap) (a : AccessPath) : Bool :=
  h.shared.owners.lookup (Production.origin a.allocation.base) == a.epoch &&
    (h.shared.objects.lookup (Production.origin a.allocation.base)).any fun v =>
      decide (a.allocation.base.offset + a.allocation.size ≤ v.bits.length)

theorem live {h a} : available h a ↔ a.current h ∧ a.allocation.present h.shared := by
  cases eq : h.shared.objects.lookup (Production.origin a.allocation.base) <;>
    simp [available,AccessPath.current,Window.present,eq]

def cut (r : Ref) (x : Row) : Bool :=
  match x.op with
  | some (.release w) | some (.transfer w) | some (.relocate w) =>
    decide (sameAllocation w.base r)
  | _ => false

theorem cutIff {r x} : cut r x ↔ ends r x := by
  unfold cut ends
  cases x.op with
  | none => simp
  | some op => cases op <;> simp

def affects (x : Row) : Bool :=
  match x.op with
  | some (.write ..) | some (.release _) | some (.transfer _) | some (.relocate _) => true
  | _ => false

theorem affectsIff {x} : affects x ↔ modifies x := by
  unfold affects modifies
  cases x.op with
  | none => simp
  | some op => cases op <;> simp

def via (k : Slot) (r : AccessPath) : Bool :=
  r.localSlot == k || r.lineage.contains k

theorem viaIff {k r} : via k r ↔ r.descends k := by
  simp [via,AccessPath.descends]

def competing (src y : AccessPath) (exclusive : Bool) (x : Row) : Bool :=
  cut src.allocation.base x || (exclusive && (accessed x.op).any fun w =>
    decide (sameAllocation w.base src.allocation.base) &&
      x.routes.any fun a => a.allocation == w && !via y.localSlot a)

theorem competingIff {src y exclusive x} :
    competing src y exclusive x ↔ Agreement.conflict src y exclusive x := by
  cases eq : accessed x.op <;>
    simp [competing,Agreement.conflict,eq,cutIff,← Bool.not_eq_true,viaIff]


end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans
