import ThorCompositeClients

/- Stronger observations for successful assembly. Site or value equality
   cannot distinguish two equal requests, so retain their list positions.
   Allocation numbers are private but the absence of overlap is not. -/
namespace ThorCompositeEvidence
open ThorCompositeAssembly (Config Source read emit lower buildTable prepareStages stages values restore)
open ThorCompositeSelection (Row scan source receipt permit demand)
open ThorCompositeStage (original run replay evaluateAt)
open ThorStageSchedule (Stream spec step proceed Ready Task)
open ThorStageMaterial (allocate issued execute)
open ThorStageCache (Meaning)
open ThorPlaceMemory (Cells)
open ThorCompositeBehavior (valid composition left right)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
variable {n : Nat}

-- Reconstruct addresses from the same increasing pool as restore.
def addresses : Stream → List Cells → List Nat
  | [],_ => []
  | (_,.residual)::xs,pool | (_,.ready (.literal _))::xs,pool => addresses xs pool
  | (_,.ready (.constructor v))::xs,pool =>
    issued v pool ++ addresses xs (execute pool (.constructor v)).2
  | _,_ => []

def blocks : Stream → Nat
  | [] => 0
  | (_,.residual)::xs | (_,.ready (.literal _))::xs => blocks xs
  | (_,.ready (.constructor v))::xs => ThorStageSnapshot.count v.shape + blocks xs
  | _ => 0

theorem interval (rows pool) : addresses rows pool = List.range' pool.length (blocks rows) := by
  induction rows generalizing pool with
  | nil => rfl
  | cons r xs ih =>
    rcases r with ⟨p,act⟩
    cases act with
    | residual => exact ih pool
    | ready out =>
      cases out with
      | literal v => exact ih pool
      | constructor v =>
        simp only [addresses,ih,blocks,issued,execute,allocate,ThorStageMaterial.blocks,List.length_append]
        simp
    | _ => rfl

theorem fresh (rows pool) :
    (addresses rows pool).Nodup ∧ ∀ i ∈ addresses rows pool, pool.length ≤ i := by
  rw [interval]
  refine ⟨List.nodup_range' 1 (by decide),?_⟩
  simp only [List.mem_range']
  rintro _ ⟨_,_,rfl⟩
  omega

def row (f : Meaning) (ready : Ready) (j : Task) :=
  (j.facts.site,step f ready j)

-- No residual, error or pending prefix can silently drop a later job
-- and still produce a complete value list.
theorem exactRows (f ready js vs) (ok : values (spec f ready js) = some vs) :
    spec f ready js = js.map (row f ready) ∧ vs.map Prod.fst = js.map (fun j => j.facts.site) := by
  induction js generalizing vs with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons j js ih =>
    simp only [spec,ThorStageSchedule.record,List.map_cons,row] at ok ⊢
    cases e : step f ready j <;> rw [e] at ok <;>
      simp only [proceed,↓reduceIte,values,Option.map_eq_some_iff] at ok ⊢ <;> try contradiction
    all_goals
      obtain ⟨ys,m,rfl⟩ := ok
      obtain ⟨r,s⟩ := ih ys m
      simp only [r,List.map_cons,s,and_self]

theorem evidence (c : Config) (rs : List (Row n)) {vs}
    (ok : stages c rs = some vs) (h pool) :
    let r := prepareStages c rs
    let js := rs.flatMap fun x => ThorStagePlan.demand x.2.2.stages
    ∃ rows, run r h = some rows ∧ restore rows pool = some vs ∧
      rows = js.map (row (evaluateAt false r) r.ready) ∧
      vs.map Prod.fst = js.map (fun j => j.facts.site) ∧
      (addresses rows pool).Nodup ∧ ∀ i ∈ addresses rows pool, pool.length ≤ i := by
  let r := prepareStages c rs
  change (original r).bind values = some vs at ok
  obtain ⟨rows,o,v⟩ := Option.bind_eq_some_iff.mp ok
  have ran := (replay r h).trans o
  have same := (ThorCompositeAssembly.restored ran pool).trans v
  refine ⟨rows,ran,same,?_,?_,fresh rows pool⟩
  all_goals
    unfold original at o
    split at o <;> try contradiction
    cases o
    have z := exactRows _ _ _ _ v
    have ord : ThorStagePlan.demand r.plan =
        rs.flatMap (fun x => ThorStagePlan.demand x.2.2.stages) := by
      rw [← ThorStagePlan.once]
      exact ThorCompositeSelection.demanded rs
    rw [ord] at z
    try rw [ord]
    first | exact z.1 | exact z.2

-- Start at a source-only validity derivation. Quantify over prior cache
-- traffic and initial materialization storage *after* choosing the image.
theorem whole (c) (s : Source n) (ok : valid c s) :
    ∃ rs vs u obj, scan (source c.engine.workspace.config) s.files = some rs ∧
      permit rs ∧ u = (⟨receipt rs,buildTable rs vs,s.entry⟩ : ThorCompositeAssembly.Unit n) ∧
      read c s = some u ∧ obj = lower c u ∧
      ThorBoundary.Refines (ThorCompositeBehavior.thor n) (ThorCompositeBehavior.odin n) c s obj ∧
      (∀ x, right c obj x = left c u x ∧
        (ThorInvokeHistory.Diverges (right c obj x) ↔ ¬∃ r, ThorInvokeHistory.Completes (left c u x) r)) ∧
      ∀ h pool, emit {c with history := h,pool := pool} s = some obj ∧
        let r := prepareStages c rs
        let js := rs.flatMap fun x => ThorStagePlan.demand x.2.2.stages
        ∃ rows, run r h = some rows ∧ restore rows pool = some vs ∧
          rows = js.map (row (evaluateAt false r) r.ready) ∧
          vs.map Prod.fst = js.map (fun j => j.facts.site) ∧
          (addresses rows pool).Nodup ∧ ∀ i ∈ addresses rows pool, pool.length ≤ i := by
  obtain ⟨u,obj,got,out,target,law,_,same⟩ := composition c s ok
  have reading := got
  simp only [ThorCompositeAssembly.read,bind,Option.bind_eq_some_iff,guard,Option.pure_def,Option.some.injEq] at reading
  obtain ⟨rs,sel,_,pass,vs,ready,_,_,eq⟩ := reading
  refine ⟨rs,vs,u,obj,sel,?_,eq.symm,got,target,law,
    fun x => ⟨(same x).1,(same x).2.2⟩,
    fun h pool => ⟨(ThorCompositeBehavior.reuse c s h pool).trans out,evidence c rs ready h pool⟩⟩
  split at pass <;> first | assumption | contradiction

end ThorCompositeEvidence
