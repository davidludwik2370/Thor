import P3GeneralProductMachine

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- Even a well-typed prefix cannot perform a write when pack sizes
-- disagree. A successful field write charges exactly the new leaves.
theorem wrongArity {dst src : List Operand} (c : Catalogue) (p : Site)
    (s : Cells) (later : Cells → Replay.Code) (bad : dst.length ≠ src.length) :
    store c p dst src s later = malformed "assignment arity" := by
  simp [store,bad]

theorem storeHead {c : Catalogue} {a : Address} {s after : Cells} {x : Operand}
    {vs charges} (p : Site) {dst src : List Operand} (later : Cells → Replay.Code)
    (same : dst.length = src.length)
    (value : x.payload a.type = some vs)
    (write : a.write c vs s = some (after,charges)) :
    store c p (.place a::dst) (x::src) s later =
      sequence (Replay.register charges) (store c p dst src after later) := by
  simp only [store,List.length_cons,same,ite_true]
  rw [storePairs,value,Option.bind_some,write]

theorem savedAt {c : Catalogue} {a : Address} {s after : Cells} {v : Operand}
    {vs charges} (p : Site) (ret : Returning)
    (value : v.payload a.type = some vs)
    (write : a.write c vs s = some (after,charges)) :
    save c p [.place a] [v] s ret =
      sequence (Replay.register charges) (ret after p [v]) := by
  unfold save
  rw [storeHead p _ rfl value write]
  simp [store,storePairs]

-- Cleanup can emit effects and change any of the cells. It can also
-- stop before reaching its continuation. Only a normal, empty result
-- reaches the next cleanup. The selected values never get read again.
def cleanAt (cleanup : Task) (env : Env Operand) (s : Cells)
    (ret : Returning) (resume : Cells → Replay.Code) : Replay.Code :=
  cleanup env s ret fun next vs =>
    if vs.isEmpty then resume next else malformed "nonempty cleanup"

theorem exitTwice (earlier later : Task) (p : Site) (vs : List Operand)
    (env : Env Operand) (s : Cells) (ret : Returning) (more : Next) :
    unwind (unwind (fun _ state finish _ => finish state p vs) later) earlier env s ret more =
      cleanAt later env s (fun z q xs => cleanAt earlier env z ret fun last => ret last q xs)
        (fun z => cleanAt earlier env z ret fun last => ret last p vs) := by
  rfl

-- An explicit return has two phases before the unwind. Evaluate the
-- locations, then the RHS. An early exit while doing either skips
-- the save and still takes the same cleanup continuation.
theorem beforeCleanup (p : Program) (d : Ports) (site : Site)
    (lhs rhs : List Core.Expr) (cleanup : Core.Expr) (env : Env Operand) (s : Cells)
    (ret : Returning) (more : Next) :
    let finish : Returning := fun z q xs =>
      cleanAt (evaluate p d cleanup) env z ret fun last => ret last q xs
    evaluate p d (.ensure (.namedReturn site lhs rhs) cleanup) env s ret more =
      series p d lhs env s finish fun mid dest =>
        series p d rhs env mid finish fun after vs =>
          store d.catalogue site dest vs after fun saved => finish saved site vs := by
  rw [evaluate,evaluate]
  rfl

-- The same pair is sent to both result slots, to the cleanup continuation,
-- and to publication. A cleanup can alter either slot, but cannot thereby
-- substitute a different operand for the return already selected.
theorem savePairAndUnwind {d : Ports} {a b : Address} {s mid after : Cells}
    {x y : Operand} {xs ys left right objects raw} (p : Site) (cleanup : Task)
    (env : Env Operand)
    (first : x.payload a.type = some xs) (second : y.payload b.type = some ys)
    (writeA : a.write d.catalogue xs s = some (mid,left))
    (writeB : b.write d.catalogue ys mid = some (after,right))
    (material : [x,y].mapM Operand.material = some objects)
    (layout : flatten d.catalogue d.results objects = some raw) :
    unwind (fun _ state ret _ => save d.catalogue p [.place a,.place b] [x,y] state ret)
      cleanup env s (publish d) endBlock =
      sequence (Replay.register left) (sequence (Replay.register right)
        (cleanAt cleanup env after (publish d) fun _ => .finish (.ret p raw))) := by
  simp only [unwind,save]
  rw [storeHead (dst := [.place b]) (src := [y]) p _ rfl first writeA,
    storeHead (dst := []) (src := []) p _ rfl second writeB]
  have frozen : ∀ z, publish d z p [x,y] = .finish (.ret p raw) := by
    intro z
    unfold publish
    rw [material]
    exact show exitAt d p objects = _ from by simp [exitAt,layout]
  simp only [store,storePairs,ite_true,frozen]
  rfl

theorem partialLock {c : Catalogue} {t xs f ty n r} (p : Site) (s : Cells) (more : Next)
    (read : projectField c t xs f = some (.value (.atom (.slice ty n r)))) :
    operate c p (.field f true) s [.partialValue t xs] more =
      more s [.value (.atom (.slice ty n (Replay.protect r)))] := by
  simp [operate,read]

end Production.Standard.General.History.SourcePlace.Calls.Products
