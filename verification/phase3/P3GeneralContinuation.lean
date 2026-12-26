import P3GeneralFoldResult

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- A parent receives the logical answer, not the helper's store. Keep
-- exactly the reachable object bindings and no ownership authority.
def Visible (vs : List Value) (s : Shared) (r : Ref) : Prop :=
  ∃ p a, Safety.At (Authority.enter s vs) vs p a ∧ Production.origin a = r

noncomputable def snapshot (vs : List Value) (s : Shared) : Shared := by
  classical
  exact {Literal.initial with objects :=
    (s.objects.filter fun x => decide (Visible vs s x.1 ∧ s.objects.lookup x.1 = some x.2)).eraseDups}

theorem snapshotCells {vs s r v} :
    (r,v) ∈ (snapshot vs s).objects ↔ Visible vs s r ∧ s.objects.lookup r = some v := by
  classical
  simp only [snapshot,List.mem_eraseDups,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun ok => ⟨Standard.Graph.visible ok.2,ok⟩⟩

theorem snapshotLookup {vs s r} (seen : Visible vs s r) :
    (snapshot vs s).objects.lookup r = s.objects.lookup r := by
  cases read : (snapshot vs s).objects.lookup r with
  | some v => exact (snapshotCells.mp (Standard.Graph.visible read)).2.symm
  | none =>
    cases got : s.objects.lookup r with
    | none => rfl
    | some v =>
      have present : ((snapshot vs s).objects.lookup r).isSome :=
        List.lookup_isSome_iff.mpr ⟨(r,v),snapshotCells.mpr ⟨seen,got⟩,by simp⟩
      simp [read] at present

theorem snapshotPaths {vs s p a} :
    Safety.At (Authority.enter (snapshot vs s) vs) vs p a ↔
    Safety.At (Authority.enter s vs) vs p a := by
  constructor
  · intro held
    induction held with
    | root pos edge => exact .root pos edge
    | child _ found edge ih =>
      have same := snapshotLookup ⟨_,_,ih,rfl⟩
      exact .child ih (same.symm.trans found) edge
  · intro held
    induction held with
    | root pos edge => exact .root pos edge
    | child path found edge ih =>
      have same := snapshotLookup ⟨_,_,path,rfl⟩
      exact .child ih (same.trans found) edge

theorem snapshotClosed {vs s} : Complete (snapshot vs s) vs ↔ Complete s vs := by
  constructor
  · rintro ⟨bytes,cells⟩
    refine ⟨bytes,fun p a edge => ?_⟩
    rw [← snapshotLookup ⟨p,a,edge,rfl⟩]
    exact cells p a (snapshotPaths.mpr edge)
  · rintro ⟨bytes,cells⟩
    refine ⟨bytes,fun p a edge => ?_⟩
    have held := snapshotPaths.mp edge
    rw [snapshotLookup ⟨p,a,held,rfl⟩]
    exact cells p a held

theorem noAuthority (vs s) :
    (snapshot vs s).owners = [] ∧ (snapshot vs s).loans = [] ∧
    (snapshot vs s).callbacks = [] ∧ (snapshot vs s).pins = [] ∧
    (snapshot vs s).external = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

def answered (u : Use) :=
  if u.need == .statement then Host.Demand.statement else Host.Demand.value

noncomputable def privateReply (z : Host.End) (vs : List Value) : Host.End :=
  {z with final := snapshot vs z.final}

theorem snapshotImage {z x} (ok : ImageOf z x) :
    ImageOf (privateReply z [x.value]) x := by
  refine ⟨ok.answer,snapshotClosed.mpr ok.contents,?_,ok.distinct,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨a,v⟩ mem
      obtain ⟨p,edge⟩ := ok.stored.used a (List.mem_map_of_mem (f := Prod.fst) mem)
      exact (snapshotLookup ⟨p,a,edge,rfl⟩).trans (ok.stored.stored (a,v) mem)
    · intro a inside
      obtain ⟨p,edge⟩ := ok.stored.used a inside
      exact ⟨p,snapshotPaths.mpr edge⟩
    · exact fun p a seen => ok.stored.whole p a (snapshotPaths.mp seen)
    · exact fun p q a b left right => ok.stored.tree p q a b
        (snapshotPaths.mp left) (snapshotPaths.mp right)
  · exact fun p a seen => ok.covers p a (snapshotPaths.mp seen)

theorem snapshotResult {u s z h k out vs} (done : Deliver u s z h k out)
    (yes : Host.answer (answered u) z.reason = some vs) :
    Deliver u s (privateReply z vs) h k out := by
  cases done with
  | statement noValue sent => exact .statement noValue sent
  | direct value ordinary portable sent bytes plain => exact .direct value ordinary portable sent bytes plain
  | constant forced portable image size =>
    have mode : answered u = .value := by
      cases e : u.demand <;> simp_all only [Use.constant,answered,Use.need,Bool.false_eq_true] <;> rfl
    rw [mode,image.answer] at yes
    cases yes
    exact .constant forced portable (snapshotImage image) size
  | operand value input portable image size =>
    have mode : answered u = .value := by simp [answered,value]
    rw [mode,image.answer] at yes
    cases yes
    exact .operand value input portable (snapshotImage image) size
  | owned value ordinary kind image copy =>
    have mode : answered u = .value := by simp [answered,value]
    rw [mode,image.answer] at yes
    cases yes
    have view := snapshotImage image
    exact .owned value ordinary kind view ⟨view.stored,copy.movedCells,copy.frame⟩

-- Use this adapter for Thor expressions. The general job machine
-- transports a full reply, including bookkeeping for replay. Only the
-- logical answer and its reachable contents pass to a source context.
noncomputable def resume {α : Type} (next : List Value → Shared → Steps α)
    (vs : List Value) (store : Shared) := next vs (snapshot vs store)

theorem sourceContinuation {α : Type} {c cfg r h s entry after out log}
    (hit : Produced c cfg r h s entry after out log)
    (off keep : Steps α) (next : List Value → Shared → Steps α) (w es) :
    Static.compile (site c cfg r s) true off keep (resume next) =
      some (.stage (Static.job (site c cfg r s) h) off keep (resume next)) ∧
    ∃ z vs,
      Host.Process.result (launch c r.atUse r.placed h.key r.choices) = some z ∧
      Host.answer (answered r.demand) z.reason = some vs ∧
      Deliver r.demand s (privateReply z vs) entry after out ∧
      Flow.resolve w es (plan cfg (.stage (Static.job (site c cfg r s) h) off keep (resume next))) =
        decision (finish cfg (next vs (snapshot vs z.final)) (es ++ log)) := by
  obtain ⟨ok,z,vs,ran,done,yes,eq⟩ := continues hit off keep (resume next) w es
  exact ⟨ok,z,vs,ran,yes,snapshotResult done yes,eq⟩

end Production.Standard.General.Source.Sequence.Fold

