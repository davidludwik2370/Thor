import ThorParallel

/- Project the scheduler's partial order onto each work record. A successful
   start publishes the capture. Join publishes the writes. Ordering between
   independent workers, OS liveness and allocator behavior are external.
   The result allocator must succeed. A panic has no completion trace. -/
namespace ThorWorkers
open ThorParallel

inductive Event where
  | start | run | join | destroy | retire
  deriving DecidableEq

-- retire ends the lifetime of the logical work item (including local
-- variables for serial fallback), not ownership of the result buffer.
def history (tasks : Bool) (created : Nat → Bool) (i : Nat) : List Event :=
  (if remote tasks created i then [.start] else []) ++
  (if localRun tasks created i then [.run] else []) ++
  (if remote tasks created i then [.run] else []) ++
  (if joined tasks created i then [.join,.destroy] else []) ++ [.retire]

def protocol (spawned : Bool) : List Event :=
  if spawned then [.start,.run,.join,.destroy,.retire] else [.run,.retire]

theorem lifecycle (tasks : Bool) (created : Nat → Bool) (i : Nat) :
    history tasks created i = protocol (remote tasks created i) ∧
    (history tasks created i).count .run = 1 := by
  obtain ⟨h,j⟩ := fallback tasks created i
  simp only [history,h,j]
  cases remote tasks created i <;> decide

-- Worker callbacks may share read-only inputs. Writes are exactly the
-- partitioned output slots. Neither unsigned addresses nor field names
-- are used as evidence of separation. The caller supplies logical IDs.
structure Capture where
  shared : List Nat
  output : Nat
  privateScratch : Bool
  borrowsEscape : Bool

def admit (c : Capture) :=
  !(c.shared.contains c.output) && c.privateScratch && !c.borrowsEscape

theorem completion (n w j : Nat) (r cores : Int) (threads nested space tasks : Bool)
    (created : Nat → Bool) (c : Capture) (safe : admit c)
    (hw : workers n r cores threads nested space = some w) (hj : j < n) :
    c.output ∉ c.shared ∧ c.privateScratch ∧ ¬ c.borrowsEscape ∧
    ∃ i, owns n w i j ∧ (∀ k, owns n w k j → k = i) ∧
      history tasks created i = protocol (remote tasks created i) ∧
      (history tasks created i).count .run = 1 := by
  simp [admit] at safe
  obtain ⟨i,hi,one,_⟩ := schedule n w j r cores threads nested space tasks created hw hj
  exact ⟨safe.1.1,safe.1.2,by simp [safe.2],i,hi,one,lifecycle tasks created i⟩

-- A write stores at its input index, independent of completion order.
-- The action/value of a callback is arbitrary but fixed per logical job.
-- Here we check the placement of completed values, not their purity.
def place (rows : Nat → α) (order : List Nat) (i : Nat) : Option α :=
  order.foldl (fun old j => if j = i then some (rows j) else old) none

theorem written (rows : Nat → α) (order : List Nat) (i : Nat) :
    place rows order i = if i ∈ order then some (rows i) else none := by
  suffices ∀ acc : Option α,
      order.foldl (fun old j => if j = i then some (rows j) else old) acc =
        if i ∈ order then some (rows i) else acc from this none
  induction order with
  | nil => simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons,ih,List.mem_cons]
    by_cases eq : x = i
    · simp [eq]
    · simp [eq,Ne.symm eq]

theorem in_order (rows : Nat → α) (order : List Nat) (n : Nat)
    (complete : order.Perm (List.range n)) :
    order.Nodup ∧ (List.range n).map (place rows order) =
      ((List.range n).map rows).map some := by
  refine ⟨complete.nodup_iff.mpr List.nodup_range,?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [written, complete.mem_iff.mpr hi]

end ThorWorkers
