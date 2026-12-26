import P3GeneralFoldRoute

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- Independent lower bound on a specialization's effect summary.
-- Follow all legal prefixes from entry with the ordinary vet machine.
-- The next attempt counts, even when it fails or never returns. This
-- bound supplements the static rule over *all* admissible inputs.
def fromEntry {m : Flow.Machine} (q : Flow.Config m) :=
  Flow.fromStarts m (fun state => state = q)

def localWrite {m : Flow.Machine} (before : Heap) (q : Flow.Config m) (e : Flow.Move m) :=
  Functions.privateStep before (History.row (fun _ _ => []) q e)

inductive Observed {m : Flow.Machine} (before : Heap) (q : Flow.Config m) (e : Flow.Move m) :
    Staging.Effect → Prop where
  | output {port bytes} : e.out = some (.io port bytes) → Observed before q e .io
  | external {op args state} : e.out = some (.visible op args state) → Observed before q e .global
  | opaqueEdge : e.access = some .unsupported → Observed before q e .uncheckedForeign
  | change : ¬localWrite before q e → Observed before q e .escapingWrite

def Covers {m : Flow.Machine} (entry : Flow.Config m) (g : Staging.Graph) (key : Callee) :=
  ∀ q trace, Vetting.Reach (fromEntry entry) q trace →
    ∀ e, Flow.Tried m q e → ∀ effect, Observed entry.1 q e effect → Staging.Has g key effect

-- Neither override mode nor a scratch allocator excuses these effects.
theorem excluded {m : Flow.Machine} {before q} {e : Flow.Move m} {effect}
    (seen : Observed before q e effect) (mode scratch) :
    Staging.allowed mode scratch effect = false := by
  cases seen <;> rfl

theorem everyPrefix {m : Flow.Machine} {entry : Flow.Config m} {g} {h : Header} {a mode debug need d}
    (closed : Covers entry g h.key)
    (scheduled : Staging.schedule mode debug true need (work g h a) = .execute d)
    {q trace e} (prefixOk : Vetting.Reach (fromEntry entry) q trace)
    (attempt : Flow.Tried m q e) {effect} : ¬Observed entry.1 q e effect := by
  intro seen
  have permit := Staging.transitive (allEffects _ _ _) scheduled
    (closed q trace prefixOk e attempt effect seen)
  exact Bool.false_ne_true ((excluded seen _ _).symm.trans permit)

end Production.Standard.General.Source.Sequence.Fold
