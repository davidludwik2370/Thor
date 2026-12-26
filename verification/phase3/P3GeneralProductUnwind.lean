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

theorem partialLock {c : Catalogue} {t xs f ty n r} (p : Site) (s : Cells) (more : Next)
    (read : projectField c t xs f = some (.value (.atom (.slice ty n r)))) :
    operate c p (.field f true) s [.partialValue t xs] more =
      more s [.value (.atom (.slice ty n (Replay.protect r)))] := by
  simp [operate,read]

end Production.Standard.General.History.SourcePlace.Calls.Products
